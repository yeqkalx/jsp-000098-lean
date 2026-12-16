import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Product Probability and Pippenger Hypergraph Matching

This module develops two completely self-contained, unconditional probabilistic tools over finite
product spaces (with zero measure-theory overhead):

1. **Finite product probability (`prodWeight`, `prodExpect`, `prodProb`)** over finite coordinate
   spaces `I → C`, including exact product-factorization of expectations, cylinder event
   probabilities for Bernoulli products, Markov's inequality, union bounds, and an elementary
   **Hoeffding concentration bound** (`prodProb_catCount_abs_ge_le`) proved solely from
   `Real.add_one_le_exp`.
2. **Pippenger's near-perfect hypergraph matching theorem (`pippenger_matching`)**, proved
   unconditionally by backward induction on Rödl nibble steps with Bernoulli survival padding and
   an elementary second-moment high-degree cleanup (requiring no Chernoff bounds, no Lovász Local
   Lemma, and no martingales).
-/

namespace JSP000098

/-! ### Part 1: Finite Product Probability and Hoeffding's Inequality -/

section FiniteProb

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

/-- Product weight of an assignment `ω : I → C` under coordinate distributions `q : I → C → ℝ`. -/
def prodWeight (q : I → C → ℝ) (ω : I → C) : ℝ :=
  ∏ i : I, q i (ω i)

/-- Expectation of a real-valued function on `I → C` under `prodWeight q`. -/
def prodExpect (q : I → C → ℝ) (f : (I → C) → ℝ) : ℝ :=
  ∑ ω : I → C, prodWeight q ω * f ω

/-- Probability of an event `P` on `I → C` under `prodWeight q`. -/
def prodProb (q : I → C → ℝ) (P : (I → C) → Prop) [DecidablePred P] : ℝ :=
  prodExpect q (fun ω => if P ω then (1 : ℝ) else 0)

lemma prodWeight_nonneg {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c) (ω : I → C) :
    0 ≤ prodWeight q ω :=
  Finset.prod_nonneg (fun i _ => hq0 i (ω i))

lemma sum_prodWeight {q : I → C → ℝ} (hq1 : ∀ i, ∑ c : C, q i c = 1) :
    ∑ ω : I → C, prodWeight q ω = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one (fun i _ => hq1 i)

lemma prodExpect_const {q : I → C → ℝ} (hq1 : ∀ i, ∑ c : C, q i c = 1) (a : ℝ) :
    prodExpect q (fun _ => a) = a := by
  unfold prodExpect
  rw [← Finset.sum_mul, sum_prodWeight hq1, one_mul]

lemma prodExpect_add (q : I → C → ℝ) (f g : (I → C) → ℝ) :
    prodExpect q (fun ω => f ω + g ω) = prodExpect q f + prodExpect q g := by
  unfold prodExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma prodExpect_sub (q : I → C → ℝ) (f g : (I → C) → ℝ) :
    prodExpect q (fun ω => f ω - g ω) = prodExpect q f - prodExpect q g := by
  unfold prodExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma prodExpect_mul_left (q : I → C → ℝ) (a : ℝ) (f : (I → C) → ℝ) :
    prodExpect q (fun ω => a * f ω) = a * prodExpect q f := by
  unfold prodExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  ring

lemma prodExpect_mul_right (q : I → C → ℝ) (f : (I → C) → ℝ) (a : ℝ) :
    prodExpect q (fun ω => f ω * a) = prodExpect q f * a := by
  unfold prodExpect
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  ring

lemma prodExpect_sum {ι : Type*} (q : I → C → ℝ) (S : Finset ι) (f : ι → (I → C) → ℝ) :
    prodExpect q (fun ω => ∑ x ∈ S, f x ω) = ∑ x ∈ S, prodExpect q (f x) := by
  unfold prodExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma prodExpect_mono {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c) {f g : (I → C) → ℝ}
    (hfg : ∀ ω, f ω ≤ g ω) :
    prodExpect q f ≤ prodExpect q g := by
  unfold prodExpect
  exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (prodWeight_nonneg hq0 ω))

lemma prodExpect_nonneg {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c) {f : (I → C) → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ prodExpect q f := by
  unfold prodExpect
  exact Finset.sum_nonneg (fun ω _ => mul_nonneg (prodWeight_nonneg hq0 ω) (hf ω))

lemma prodExpect_prod_factor (q : I → C → ℝ) (g : I → C → ℝ) :
    prodExpect q (fun ω => ∏ i : I, g i (ω i)) = ∏ i : I, ∑ c : C, q i c * g i c := by
  unfold prodExpect prodWeight
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i c => q i c * g i c)).symm

/-- First-moment method: there exists an outcome `ω` with `f ω ≥ 𝔼[f]`. -/
lemma exists_ge_prodExpect {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c)
    (hq1 : ∀ i, ∑ c : C, q i c = 1) (f : (I → C) → ℝ) :
    ∃ ω : I → C, prodExpect q f ≤ f ω := by
  by_contra h
  push Not at h
  have hsum_pos : (0 : ℝ) < ∑ ω : I → C, prodWeight q ω := by
    rw [sum_prodWeight hq1]; norm_num
  have hex : ∃ ω : I → C, 0 < prodWeight q ω := by
    by_contra h0
    push Not at h0
    have hle : ∑ ω : I → C, prodWeight q ω ≤ 0 :=
      Finset.sum_nonpos (fun ω _ => h0 ω)
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex
  have hlt : prodExpect q f < prodExpect q (fun _ => prodExpect q f) := by
    unfold prodExpect
    exact Finset.sum_lt_sum
      (fun ω _ => mul_le_mul_of_nonneg_left (h ω).le (prodWeight_nonneg hq0 ω))
      ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (h ω₀) hω₀⟩
  rw [prodExpect_const hq1] at hlt
  exact lt_irrefl _ hlt

lemma prodProb_nonneg {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c)
    (P : (I → C) → Prop) [DecidablePred P] :
    0 ≤ prodProb q P :=
  prodExpect_nonneg hq0 (fun ω => by split_ifs <;> norm_num)

lemma prodProb_mono {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c)
    {P Q : (I → C) → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ ω, P ω → Q ω) :
    prodProb q P ≤ prodProb q Q := by
  refine prodExpect_mono hq0 (fun ω => ?_)
  by_cases hP : P ω
  · simp [hP, hPQ ω hP]
  · simp only [hP, ↓reduceIte]
    split_ifs <;> norm_num

lemma prodProb_or_le {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c)
    (P Q : (I → C) → Prop) [DecidablePred P] [DecidablePred Q] :
    prodProb q (fun ω => P ω ∨ Q ω) ≤ prodProb q P + prodProb q Q := by
  unfold prodProb
  rw [← prodExpect_add]
  refine prodExpect_mono hq0 (fun ω => ?_)
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ]

lemma prodProb_exists_le_sum {ι : Type*} {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c)
    (S : Finset ι) (P : ι → (I → C) → Prop) [∀ a, DecidablePred (P a)] :
    prodProb q (fun ω => ∃ a ∈ S, P a ω) ≤ ∑ a ∈ S, prodProb q (P a) := by
  unfold prodProb
  rw [← prodExpect_sum]
  refine prodExpect_mono hq0 (fun ω => ?_)
  by_cases h : ∃ a ∈ S, P a ω
  · rw [if_pos h]
    obtain ⟨a₀, ha₀, hPa₀⟩ := h
    have hle := Finset.single_le_sum (f := fun a => if P a ω then (1 : ℝ) else 0)
      (fun a _ => by split_ifs <;> norm_num) ha₀
    simpa [hPa₀] using hle
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun a _ => by split_ifs <;> norm_num)

lemma exists_not_of_prodProb_lt_one {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c)
    (hq1 : ∀ i, ∑ c : C, q i c = 1) (P : (I → C) → Prop) [DecidablePred P]
    (hlt : prodProb q P < 1) :
    ∃ ω : I → C, ¬ P ω := by
  by_contra hall
  push Not at hall
  have h1 : prodProb q P = 1 := by
    unfold prodProb
    have hfun : (fun ω => if P ω then (1 : ℝ) else 0) = fun _ => 1 := by
      funext ω; rw [if_pos (hall ω)]
    rw [hfun, prodExpect_const hq1]
  linarith

lemma prodProb_markov {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c)
    {f : (I → C) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    prodProb q (fun ω => t ≤ f ω) ≤ prodExpect q f / t := by
  unfold prodProb
  rw [le_div_iff₀ ht, ← prodExpect_mul_right]
  refine prodExpect_mono hq0 (fun ω => ?_)
  by_cases h : t ≤ f ω
  · simp [h]
  · simp [h, hf ω]

/-! #### Bernoulli Product Specialization -/

/-- Coordinate distribution for independent Bernoulli random variables with probabilities `p : I → ℝ`. -/
def bernQ (p : I → ℝ) (i : I) (b : Bool) : ℝ :=
  if b then p i else 1 - p i

lemma bernQ_nonneg {p : I → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (i : I) (b : Bool) :
    0 ≤ bernQ p i b := by
  unfold bernQ; cases b <;> simp <;> [linarith [hp1 i]; exact hp0 i]

lemma bernQ_sum_one (p : I → ℝ) (i : I) : ∑ b : Bool, bernQ p i b = 1 := by
  simp [bernQ]

/-- Exact probability of a cylinder event `(∀ i ∈ A, ω i = true) ∧ (∀ i ∈ B, ω i = false)`
for disjoint index finsets `A` and `B` under independent Bernoulli trials. -/
lemma bernProb_cylinder (p : I → ℝ) {A B : Finset I} (hAB : Disjoint A B) :
    prodProb (bernQ p) (fun ω => (∀ i ∈ A, ω i = true) ∧ (∀ i ∈ B, ω i = false)) =
      (∏ i ∈ A, p i) * (∏ i ∈ B, (1 - p i)) := by
  let g : I → Bool → ℝ := fun i b =>
    if i ∈ A then (if b then 1 else 0)
    else if i ∈ B then (if b then 0 else 1)
    else 1
  have hfun : (fun ω : I → Bool =>
      if (∀ i ∈ A, ω i = true) ∧ (∀ i ∈ B, ω i = false) then (1 : ℝ) else 0) =
      fun ω => ∏ i : I, g i (ω i) := by
    funext ω
    by_cases h : (∀ i ∈ A, ω i = true) ∧ (∀ i ∈ B, ω i = false)
    · rw [if_pos h]
      symm
      refine Finset.prod_eq_one (fun i _ => ?_)
      dsimp only [g]
      by_cases hiA : i ∈ A
      · simp [hiA, h.1 i hiA]
      · by_cases hiB : i ∈ B
        · simp [hiA, hiB, h.2 i hiB]
        · simp [hiA, hiB]
    · rw [if_neg h]
      symm
      have hex : ∃ i : I, g i (ω i) = 0 := by
        by_contra hno
        push Not at hno
        apply h
        refine ⟨fun i hiA => ?_, fun i hiB => ?_⟩
        · have hne := hno i
          dsimp only [g] at hne
          rw [if_pos hiA] at hne
          cases hω : ω i
          · simp [hω] at hne
          · rfl
        · have hne := hno i
          have hiA : i ∉ A := Finset.disjoint_right.mp hAB hiB
          dsimp only [g] at hne
          rw [if_neg hiA, if_pos hiB] at hne
          cases hω : ω i
          · rfl
          · simp [hω] at hne
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
  unfold prodProb
  rw [hfun, prodExpect_prod_factor]
  have hterm : ∀ i : I, ∑ c : Bool, bernQ p i c * g i c =
      if i ∈ A then p i else if i ∈ B then 1 - p i else 1 := by
    intro i
    dsimp only [bernQ, g]
    by_cases hiA : i ∈ A
    · simp [hiA]
    · by_cases hiB : i ∈ B
      · simp [hiA, hiB]
      · simp [hiA, hiB]
  simp_rw [hterm]
  have hsplit : ∏ i : I, (if i ∈ A then p i else if i ∈ B then 1 - p i else 1) =
      ∏ i ∈ A ∪ B, (if i ∈ A then p i else if i ∈ B then 1 - p i else 1) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    have hiA : i ∉ A := fun h => hi (Finset.mem_union_left _ h)
    have hiB : i ∉ B := fun h => hi (Finset.mem_union_right _ h)
    simp [hiA, hiB]
  rw [hsplit, Finset.prod_union hAB]
  congr 1
  · exact Finset.prod_congr rfl (fun i hi => by simp [hi])
  · exact Finset.prod_congr rfl (fun i hi => by
      have hiA : i ∉ A := Finset.disjoint_right.mp hAB hi
      simp [hiA, hi])

/-! #### Elementary Hoeffding Bound for Categorical Indicators -/

/-- Elementary exponential upper bound: for `|x| ≤ 1/2`, `exp x ≤ 1 + x + 2 x^2`. -/
lemma exp_le_one_add_add_two_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have hx_le : x ≤ 1 / 2 := (abs_le.mp hx).2
  have h1mx : (1 : ℝ) / 2 ≤ 1 - x := by linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have hbound : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x); linarith
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos x).le
      _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
      _ = 1 := by simp
  have hexp_le : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ h1mx_pos, mul_comm]; exact hmul
  have hrat : 1 / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
    rw [div_le_iff₀ h1mx_pos]
    have hsq : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    nlinarith
  exact hexp_le.trans hrat

/-- Elementary single-variable MGF bound: for `0 ≤ p ≤ 1` and `|l| ≤ 1/2`,
`p * exp (l * (1 - p)) + (1 - p) * exp (- l * p) ≤ exp (l^2 / 2)`. -/
lemma bernoulli_mgf_le {p l : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : |l| ≤ 1 / 2) :
    p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (-l * p) ≤ Real.exp (l ^ 2 / 2) := by
  have hx1 : |l * (1 - p)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
    nlinarith [abs_nonneg l]
  have hx2 : |-l * p| ≤ 1 / 2 := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hp0]
    nlinarith [abs_nonneg l]
  have he1 := exp_le_one_add_add_two_sq hx1
  have he2 := exp_le_one_add_add_two_sq hx2
  have hcomb : p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (-l * p) ≤
      1 + 2 * l ^ 2 * p * (1 - p) := by
    have hlin : p * (1 + l * (1 - p) + 2 * (l * (1 - p)) ^ 2) +
        (1 - p) * (1 + (-l * p) + 2 * (-l * p) ^ 2) = 1 + 2 * l ^ 2 * p * (1 - p) := by ring
    nlinarith [mul_le_mul_of_nonneg_left he1 hp0,
      mul_le_mul_of_nonneg_left he2 (by linarith : 0 ≤ 1 - p)]
  have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hstep : 1 + 2 * l ^ 2 * p * (1 - p) ≤ 1 + l ^ 2 / 2 := by
    have : 2 * l ^ 2 * (p * (1 - p)) ≤ 2 * l ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hpq (by positivity)
    linarith
  have hexp := Real.add_one_le_exp (l ^ 2 / 2)
  linarith

/-- One-sided exponential tail bound for categorical indicator sums with `|l| ≤ 1/2`. -/
lemma prodExpect_exp_catCount_le {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c)
    (hq1 : ∀ i, ∑ c : C, q i c = 1) (S : Finset I) (c₀ : C) {p₀ : ℝ}
    (hp₀ : ∀ i ∈ S, q i c₀ = p₀) {l : ℝ} (hl : |l| ≤ 1 / 2) :
    prodExpect q (fun ω => Real.exp (l * ((∑ i ∈ S, if ω i = c₀ then (1 : ℝ) else 0) -
        p₀ * (S.card : ℝ)))) ≤ Real.exp ((S.card : ℝ) * (l ^ 2 / 2)) := by
  have hfun : (fun ω : I → C =>
      Real.exp (l * ((∑ i ∈ S, if ω i = c₀ then (1 : ℝ) else 0) - p₀ * (S.card : ℝ)))) =
      fun ω => ∏ i : I, (if i ∈ S then Real.exp (l * ((if ω i = c₀ then (1 : ℝ) else 0) - p₀))
        else 1) := by
    funext ω
    have hsum : l * ((∑ i ∈ S, if ω i = c₀ then (1 : ℝ) else 0) - p₀ * (S.card : ℝ)) =
        ∑ i ∈ S, l * ((if ω i = c₀ then (1 : ℝ) else 0) - p₀) := by
      rw [mul_sub, Finset.mul_sum]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum, Real.exp_sum]
    symm
    calc ∏ i : I, (if i ∈ S then Real.exp (l * ((if ω i = c₀ then (1 : ℝ) else 0) - p₀)) else 1)
        = ∏ i ∈ S, (if i ∈ S then Real.exp (l * ((if ω i = c₀ then (1 : ℝ) else 0) - p₀)) else 1) := by
          symm; exact Finset.prod_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi])
      _ = ∏ i ∈ S, Real.exp (l * ((if ω i = c₀ then (1 : ℝ) else 0) - p₀)) :=
          Finset.prod_congr rfl (fun i hi => by simp [hi])
  rw [hfun, prodExpect_prod_factor q (fun i c =>
    if i ∈ S then Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) else 1)]
  have hprod_S : ∏ i : I, ∑ c : C, q i c *
      (if i ∈ S then Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) else 1) =
      ∏ i ∈ S, ∑ c : C, q i c * Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) := by
    calc _ = ∏ i ∈ S, ∑ c : C, q i c *
            (if i ∈ S then Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) else 1) := by
          symm
          refine Finset.prod_subset (Finset.subset_univ S) (fun i _ hi => ?_)
          simp [hi, hq1 i]
      _ = _ := Finset.prod_congr rfl (fun i hi => by simp [hi])
  rw [hprod_S]
  have hfactor : ∀ i ∈ S, ∑ c : C, q i c * Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) ≤
      Real.exp (l ^ 2 / 2) := by
    intro i hi
    have hq_c₀ : q i c₀ = p₀ := hp₀ i hi
    have hp_ge0 : 0 ≤ p₀ := hq_c₀ ▸ hq0 i c₀
    have hp_le1 : p₀ ≤ 1 := by
      have hle : q i c₀ ≤ ∑ c : C, q i c :=
        Finset.single_le_sum (fun c _ => hq0 i c) (Finset.mem_univ c₀)
      linarith [hq1 i]
    have hsplit : ∑ c : C, q i c * Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) =
        p₀ * Real.exp (l * (1 - p₀)) + (1 - p₀) * Real.exp (-l * p₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
      have hfirst : q i c₀ * Real.exp (l * ((if c₀ = c₀ then (1 : ℝ) else 0) - p₀)) =
          p₀ * Real.exp (l * (1 - p₀)) := by simp [hq_c₀]
      have hrest : ∑ c ∈ Finset.univ.erase c₀,
          q i c * Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) =
          (1 - p₀) * Real.exp (-l * p₀) := by
        have hcongr : ∑ c ∈ Finset.univ.erase c₀,
            q i c * Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) =
            ∑ c ∈ Finset.univ.erase c₀, q i c * Real.exp (-l * p₀) := by
          refine Finset.sum_congr rfl (fun c hc => ?_)
          have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
          simp [hne]
        rw [hcongr, ← Finset.sum_mul]
        have hsum_er : ∑ c ∈ Finset.univ.erase c₀, q i c = 1 - p₀ := by
          have := Finset.add_sum_erase Finset.univ (fun c => q i c) (Finset.mem_univ c₀)
          linarith [hq1 i]
        rw [hsum_er]
      rw [hfirst, hrest]
    rw [hsplit]
    exact bernoulli_mgf_le hp_ge0 hp_le1 hl
  have hprod_le : ∏ i ∈ S, ∑ c : C, q i c * Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) ≤
      ∏ _i ∈ S, Real.exp (l ^ 2 / 2) := by
    have hgen : ∀ T : Finset I, T ⊆ S →
        ∏ i ∈ T, ∑ c : C, q i c * Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) ≤
        ∏ _i ∈ T, Real.exp (l ^ 2 / 2) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a T ha ih =>
        intro hsub
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have haS : a ∈ S := hsub (Finset.mem_insert_self a T)
        have hTS : T ⊆ S := (Finset.subset_insert a T).trans hsub
        have h1 := hfactor a haS
        have h2 := ih hTS
        have hnn1 : 0 ≤ ∑ c : C, q a c * Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) :=
          Finset.sum_nonneg (fun c _ => mul_nonneg (hq0 a c) (Real.exp_pos _).le)
        have hnn2 : 0 ≤ ∏ i ∈ T, ∑ c : C, q i c * Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀)) :=
          Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun c _ => mul_nonneg (hq0 i c) (Real.exp_pos _).le))
        exact mul_le_mul h1 h2 hnn2 (Real.exp_pos _).le
    exact hgen S (Finset.Subset.refl S)
  calc ∏ i ∈ S, ∑ c : C, q i c * Real.exp (l * ((if c = c₀ then (1 : ℝ) else 0) - p₀))
      ≤ ∏ _i ∈ S, Real.exp (l ^ 2 / 2) := hprod_le
    _ = Real.exp (l ^ 2 / 2) ^ S.card := by rw [Finset.prod_const]
    _ = Real.exp ((S.card : ℝ) * (l ^ 2 / 2)) := by rw [← Real.exp_natCast_mul]

/-- **Elementary Hoeffding Inequality** on a finite categorical product space:
for any nonempty index subset `S` where coordinate `i ∈ S` takes value `c₀` with probability `p₀`,
and any `t ≥ 0`,
`P[ |∑_{i ∈ S} 1_{ω i = c₀} - p₀ |S|| ≥ t ] ≤ 2 * exp(- t^2 / (4 |S|))`. -/
theorem prodProb_catCount_abs_ge_le {q : I → C → ℝ} (hq0 : ∀ i c, 0 ≤ q i c)
    (hq1 : ∀ i, ∑ c : C, q i c = 1) {S : Finset I} (hS : S.Nonempty) (c₀ : C) {p₀ : ℝ}
    (hp₀ : ∀ i ∈ S, q i c₀ = p₀) {t : ℝ} (ht : 0 ≤ t) :
    prodProb q (fun ω => t ≤ |(∑ i ∈ S, if ω i = c₀ then (1 : ℝ) else 0) - p₀ * (S.card : ℝ)|) ≤
      2 * Real.exp (- t ^ 2 / (4 * (S.card : ℝ))) := by
  let N : ℝ := (S.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hS.card_pos
  obtain ⟨i₀, hi₀⟩ := hS
  have hp_ge0 : 0 ≤ p₀ := hp₀ i₀ hi₀ ▸ hq0 i₀ c₀
  have hp_le1 : p₀ ≤ 1 := by
    have hle : q i₀ c₀ ≤ ∑ c : C, q i₀ c :=
      Finset.single_le_sum (fun c _ => hq0 i₀ c) (Finset.mem_univ c₀)
    linarith [hq1 i₀, hp₀ i₀ hi₀]
  let X : (I → C) → ℝ := fun ω => ∑ i ∈ S, if ω i = c₀ then (1 : ℝ) else 0
  -- Case 1: `t > N` — impossible since `0 ≤ X ω ≤ N` and `0 ≤ p₀ * N ≤ N`.
  by_cases htN : N < t
  · have hzero : prodProb q (fun ω => t ≤ |X ω - p₀ * N|) = 0 := by
      unfold prodProb prodExpect
      refine Finset.sum_eq_zero (fun ω _ => ?_)
      have hX0 : 0 ≤ X ω := Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
      have hXN : X ω ≤ N := by
        calc X ω ≤ ∑ _i ∈ S, (1 : ℝ) :=
              Finset.sum_le_sum (fun i _ => by split_ifs <;> norm_num)
          _ = N := by simp [N]
      have habs : |X ω - p₀ * N| ≤ N := by
        rw [abs_le]; constructor <;> nlinarith
      have hnot : ¬ (t ≤ |X ω - p₀ * N|) := by linarith
      simp [hnot]
    rw [hzero]
    positivity
  · push Not at htN
    -- Split `|X - p₀ N| ≥ t` into upper and lower tails.
    have hunion : prodProb q (fun ω => t ≤ |X ω - p₀ * N|) ≤
        prodProb q (fun ω => t ≤ X ω - p₀ * N) + prodProb q (fun ω => t ≤ -(X ω - p₀ * N)) := by
      calc prodProb q (fun ω => t ≤ |X ω - p₀ * N|)
          ≤ prodProb q (fun ω => t ≤ X ω - p₀ * N ∨ t ≤ -(X ω - p₀ * N)) :=
            prodProb_mono hq0 (fun ω h => le_abs.mp h)
        _ ≤ _ := prodProb_or_le hq0 _ _
    -- Pick `l = min (t / N) (1 / 2) ∈ [0, 1/2]`.
    let l : ℝ := min (t / N) (1 / 2)
    have hl0 : 0 ≤ l := le_min (div_nonneg ht hN_pos.le) (by norm_num)
    have hl_half : l ≤ 1 / 2 := min_le_right _ _
    have hlt_exp : -l * t + N * (l ^ 2 / 2) ≤ -t ^ 2 / (4 * N) := by
      by_cases hcase : t / N ≤ 1 / 2
      · have hl_eq : l = t / N := min_eq_left hcase
        rw [hl_eq]
        have hcalc : -(t / N) * t + N * ((t / N) ^ 2 / 2) = -t ^ 2 / (2 * N) := by
          field_simp; ring
        rw [hcalc, neg_div, neg_div]
        have : t ^ 2 / (4 * N) ≤ t ^ 2 / (2 * N) := by
          have h1 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      · have hl_eq : l = 1 / 2 := min_eq_right (le_of_not_ge hcase)
        rw [hl_eq, neg_div]
        have h2t : N < 2 * t := by
          have hlt : 1 / 2 < t / N := lt_of_not_ge hcase
          rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hN_pos] at hlt
          linarith
        have h1 : -(1 / 2 : ℝ) * t + N * ((1 / 2 : ℝ) ^ 2 / 2) ≤ -t / 4 := by linarith
        have h2 : t ^ 2 / (4 * N) ≤ t / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          nlinarith
        rw [neg_div] at h1
        linarith
    have htail : ∀ (s : ℝ), |s| = 1 →
        prodProb q (fun ω => t ≤ s * (X ω - p₀ * N)) ≤ Real.exp (-t ^ 2 / (4 * N)) := by
      intro s hs
      have hsl : |s * l| ≤ 1 / 2 := by
        rw [abs_mul, hs, one_mul, abs_of_nonneg hl0]; exact hl_half
      have hmarkov : prodProb q (fun ω => t ≤ s * (X ω - p₀ * N)) ≤
          prodExpect q (fun ω => Real.exp (s * l * (X ω - p₀ * N))) / Real.exp (l * t) := by
        calc prodProb q (fun ω => t ≤ s * (X ω - p₀ * N))
            ≤ prodProb q (fun ω => Real.exp (l * t) ≤ Real.exp (s * l * (X ω - p₀ * N))) := by
              refine prodProb_mono hq0 (fun ω h => ?_)
              refine Real.exp_le_exp.mpr ?_
              have : l * t ≤ l * (s * (X ω - p₀ * N)) := mul_le_mul_of_nonneg_left h hl0
              linarith
          _ ≤ _ := prodProb_markov hq0 (fun ω => (Real.exp_pos _).le) (Real.exp_pos _)
      have hmgf := prodExpect_exp_catCount_le hq0 hq1 S c₀ hp₀ hsl
      have hsl_sq : (s * l) ^ 2 = l ^ 2 := by
        have hs2 : s ^ 2 = 1 := by
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hs with rfl | rfl <;> norm_num
        calc (s * l) ^ 2 = s ^ 2 * l ^ 2 := by ring
          _ = l ^ 2 := by rw [hs2, one_mul]
      rw [hsl_sq] at hmgf
      calc prodProb q (fun ω => t ≤ s * (X ω - p₀ * N))
          ≤ Real.exp (N * (l ^ 2 / 2)) / Real.exp (l * t) :=
            hmarkov.trans (div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le)
        _ = Real.exp (-l * t + N * (l ^ 2 / 2)) := by
            rw [← Real.exp_sub]; congr 1; ring
        _ ≤ Real.exp (-t ^ 2 / (4 * N)) := Real.exp_le_exp.mpr hlt_exp
    have hpos := htail 1 (by norm_num)
    have hneg := htail (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at hpos hneg
    linarith

end FiniteProb

/-! ### Part 2: Elementary Second-Moment Pippenger Hypergraph Matching -/

section PippengerMatching

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Degree of vertex `v` in a hypergraph `H : Finset (Finset U)`. -/
def hDeg (H : Finset (Finset U)) (v : U) : ℕ :=
  (H.filter (fun e => v ∈ e)).card

/-- Codegree of two vertices `u, v` in a hypergraph `H : Finset (Finset U)`. -/
def hCodeg (H : Finset (Finset U)) (u v : U) : ℕ :=
  (H.filter (fun e => u ∈ e ∧ v ∈ e)).card

/-- `M` is a matching in `H`: `M ⊆ H` and distinct hyperedges in `M` are pairwise disjoint. -/
def IsHMatching (H M : Finset (Finset U)) : Prop :=
  M ⊆ H ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂

lemma hDeg_mono {H₁ H₂ : Finset (Finset U)} (hsub : H₁ ⊆ H₂) (v : U) :
    hDeg H₁ v ≤ hDeg H₂ v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

lemma hCodeg_mono {H₁ H₂ : Finset (Finset U)} (hsub : H₁ ⊆ H₂) (u v : U) :
    hCodeg H₁ u v ≤ hCodeg H₂ u v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

/-- Bernoulli inequality for `1 - p`: `1 - m * p ≤ (1 - p) ^ m` when `0 ≤ p ≤ 1`. -/
lemma one_sub_mul_le_one_sub_pow {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
  have h := one_add_mul_le_pow (a := -p) (by linarith) m
  have heq1 : 1 + (m : ℝ) * -p = 1 - (m : ℝ) * p := by ring
  have heq2 : 1 + -p = 1 - p := by ring
  rw [heq1, heq2] at h
  exact h

/-- Elementary inverse-Bernoulli bound: if `0 ≤ p ≤ 1` and `m * p ≤ 1 / 2`, then
`((1 - p) ^ m)⁻¹ - 1 ≤ 2 * m * p`. -/
lemma inv_one_sub_pow_sub_one_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ)
    (hmp : (m : ℝ) * p ≤ 1 / 2) :
    ((1 - p) ^ m)⁻¹ - 1 ≤ 2 * (m : ℝ) * p := by
  have hbern := one_sub_mul_le_one_sub_pow hp1 m
  have hpos : (1 : ℝ) / 2 ≤ (1 - p) ^ m := by linarith
  have hpos0 : 0 < (1 - p) ^ m := by linarith
  have hle1 : (1 - p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hdiff : 1 - (1 - p) ^ m ≤ (m : ℝ) * p := by linarith
  have hinv : ((1 - p) ^ m)⁻¹ - 1 = (1 - (1 - p) ^ m) / (1 - p) ^ m := by
    field_simp
  rw [hinv, div_le_iff₀ hpos0]
  have : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg m) hp0
  nlinarith

/-- Overlap bound: for any vertex set `S`, the discrepancy between `∑_{v ∈ S} deg(v)` and
the number of edges touching `S` is nonnegative and bounded by `|S|^2 * Δ₂`. -/
lemma touching_card_bounds (H : Finset (Finset U)) (S : Finset U) {Δ₂ : ℕ}
    (hΔ₂ : ∀ u v : U, u ≠ v → hCodeg H u v ≤ Δ₂) :
    let E_S := H.filter (fun f => ∃ v ∈ S, v ∈ f)
    E_S.card ≤ ∑ v ∈ S, hDeg H v ∧
    (∑ v ∈ S, hDeg H v) - E_S.card ≤ S.card * S.card * Δ₂ := by
  intro E_S
  have hsum_deg : ∑ v ∈ S, hDeg H v = ∑ f ∈ E_S, (f ∩ S).card := by
    simp only [hDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hsplit : ∑ f ∈ H, ∑ v ∈ S, (if v ∈ f then 1 else 0) =
        ∑ f ∈ E_S, ∑ v ∈ S, (if v ∈ f then 1 else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ H) (fun f hf hnot => ?_)
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hvf : v ∉ f := fun hvf => hnot (Finset.mem_filter.mpr ⟨hf, v, hv, hvf⟩)
      simp [hvf]
    rw [hsplit]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    have hset : S.filter (fun v => v ∈ f) = f ∩ S := by
      ext v; rw [Finset.mem_filter, Finset.mem_inter]; exact and_comm
    rw [← Finset.sum_filter, hset]
  have hge1 : ∀ f ∈ E_S, 1 ≤ (f ∩ S).card := by
    intro f hf
    obtain ⟨_, v, hvS, hvf⟩ := Finset.mem_filter.mp hf
    exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvf, hvS⟩⟩
  have hle : E_S.card ≤ ∑ v ∈ S, hDeg H v := by
    rw [hsum_deg, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hge1
  refine ⟨hle, ?_⟩
  have hdiff : (∑ v ∈ S, hDeg H v) - E_S.card = ∑ f ∈ E_S, ((f ∩ S).card - 1) := by
    rw [hsum_deg, Finset.card_eq_sum_ones]
    have hadd : ∑ f ∈ E_S, ((f ∩ S).card - 1) + ∑ _f ∈ E_S, 1 = ∑ f ∈ E_S, (f ∩ S).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun f hf => Nat.sub_add_cancel (hge1 f hf))
    omega
  rw [hdiff]
  have hstep1 : ∑ f ∈ E_S, ((f ∩ S).card - 1) ≤ ∑ f ∈ H, ((f ∩ S).offDiag).card := by
    calc ∑ f ∈ E_S, ((f ∩ S).card - 1)
        ≤ ∑ f ∈ E_S, ((f ∩ S).card * (f ∩ S).card - (f ∩ S).card) := by
          refine Finset.sum_le_sum (fun f hf => ?_)
          have h1 := hge1 f hf
          have h2 : (f ∩ S).card - 1 ≤ (f ∩ S).card * ((f ∩ S).card - 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          rwa [Nat.mul_sub_left_distrib, mul_one] at h2
      _ = ∑ f ∈ E_S, ((f ∩ S).offDiag).card := by
          refine Finset.sum_congr rfl (fun f _ => (Finset.offDiag_card (s := f ∩ S)).symm)
      _ ≤ ∑ f ∈ H, ((f ∩ S).offDiag).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ H)
  have hstep2 : ∑ f ∈ H, ((f ∩ S).offDiag).card = ∑ p ∈ S.offDiag, hCodeg H p.1 p.2 := by
    have hcard : ∀ f ∈ H, ((f ∩ S).offDiag).card =
        ∑ p ∈ S.offDiag, if p.1 ∈ f ∧ p.2 ∈ f then 1 else 0 := by
      intro f _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_offDiag, Finset.mem_inter, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp [hCodeg]
  calc ∑ f ∈ E_S, ((f ∩ S).card - 1)
      ≤ ∑ p ∈ S.offDiag, hCodeg H p.1 p.2 := hstep1.trans hstep2.le
    _ ≤ ∑ _p ∈ S.offDiag, Δ₂ :=
        Finset.sum_le_sum (fun p hp => hΔ₂ p.1 p.2 (Finset.mem_offDiag.mp hp).2.2)
    _ = S.offDiag.card * Δ₂ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ S.card * S.card * Δ₂ := by
        refine Nat.mul_le_mul_right Δ₂ ?_
        rw [Finset.offDiag_card]
        exact Nat.sub_le _ _

/-- Number of ordered pairs `(e₁, e₂)` of hyperedges containing `v` whose intersection has
cardinality at least `2` is at most `k₀ * D * Δ₂`. -/
lemma card_overlapping_pairs_le (H : Finset (Finset U)) (v : U) {k₀ D Δ₂ : ℕ}
    (hk₀ : ∀ e ∈ H, e.card = k₀) (hD : hDeg H v ≤ D)
    (hΔ₂ : ∀ u w : U, u ≠ w → hCodeg H u w ≤ Δ₂) :
    let Hv := H.filter (fun e => v ∈ e)
    ((Hv ×ˢ Hv).filter (fun p => 2 ≤ (p.1 ∩ p.2).card)).card ≤ k₀ * D * Δ₂ := by
  intro Hv
  let big := Hv.biUnion (fun e₁ => (e₁.erase v).biUnion (fun u =>
    (H.filter (fun e₂ => v ∈ e₂ ∧ u ∈ e₂)).image (fun e₂ => (e₁, e₂))))
  have hsub : (Hv ×ˢ Hv).filter (fun p => 2 ≤ (p.1 ∩ p.2).card) ⊆ big := by
    rintro ⟨e₁, e₂⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨he₁, he₂⟩, hcard⟩ := hp
    have hv1 : v ∈ e₁ := (Finset.mem_filter.mp he₁).2
    have hv2 : v ∈ e₂ := (Finset.mem_filter.mp he₂).2
    have hv_int : v ∈ e₁ ∩ e₂ := Finset.mem_inter.mpr ⟨hv1, hv2⟩
    have her_pos : 0 < ((e₁ ∩ e₂).erase v).card := by
      rw [Finset.card_erase_of_mem hv_int]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp her_pos
    obtain ⟨huv, hu_int⟩ := Finset.mem_erase.mp hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu_int
    refine Finset.mem_biUnion.mpr ⟨e₁, he₁, Finset.mem_biUnion.mpr ⟨u,
      Finset.mem_erase.mpr ⟨huv, hu1⟩, Finset.mem_image.mpr ⟨e₂,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he₂).1, hv2, hu2⟩, rfl⟩⟩⟩
  calc ((Hv ×ˢ Hv).filter (fun p => 2 ≤ (p.1 ∩ p.2).card)).card
      ≤ big.card := Finset.card_le_card hsub
    _ ≤ ∑ e₁ ∈ Hv, ((e₁.erase v).biUnion (fun u =>
          (H.filter (fun e₂ => v ∈ e₂ ∧ u ∈ e₂)).image (fun e₂ => (e₁, e₂)))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ e₁ ∈ Hv, ∑ u ∈ e₁.erase v,
          ((H.filter (fun e₂ => v ∈ e₂ ∧ u ∈ e₂)).image (fun e₂ => (e₁, e₂))).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ e₁ ∈ Hv, ∑ u ∈ e₁.erase v, Δ₂ := by
        refine Finset.sum_le_sum (fun e₁ _ => Finset.sum_le_sum (fun u hu => ?_))
        have hne : v ≠ u := (Finset.mem_erase.mp hu).1.symm
        exact Finset.card_image_le.trans (hΔ₂ v u hne)
    _ ≤ ∑ _e₁ ∈ Hv, k₀ * Δ₂ := by
        refine Finset.sum_le_sum (fun e₁ he₁ => ?_)
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right Δ₂ ?_
        exact (Finset.card_erase_le).trans (hk₀ e₁ (Finset.mem_filter.mp he₁).1).le
    _ = Hv.card * (k₀ * Δ₂) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ D * (k₀ * Δ₂) := Nat.mul_le_mul_right _ hD
    _ = k₀ * D * Δ₂ := by ring

/-- Pointwise quadratic inequality for high-degree cleanup:
if `0 < q * D`, `0 < η`, `0 ≤ μ ≤ q * D`, and `(1 + η) * q * D ≤ D'`, then for any `y : ℕ`
and indicator `b ∈ {0, 1}` with `y > 0 → b = 1`:
`(if D' < y then (y : ℝ) else 0) ≤ ((1 + η) / (η^2 * q * D)) * (y - μ * b)^2`. -/
lemma high_deg_pointwise_bound {q D η μ D' : ℝ} (hqD : 0 < q * D) (hη : 0 < η)
    (hμ : μ ≤ q * D) (hD' : (1 + η) * q * D ≤ D') {y : ℝ} {b : ℝ}
    (hb : D' < y → b = 1) :
    (if D' < y then y else 0) ≤ ((1 + η) / (η ^ 2 * q * D)) * (y - μ * b) ^ 2 := by
  have hdenom : 0 < η ^ 2 * q * D := by
    rw [mul_assoc]; exact mul_pos (sq_pos_of_pos hη) hqD
  by_cases hgt : D' < y
  · rw [if_pos hgt, hb hgt, mul_one]
    have hy_gt : (1 + η) * q * D < y := lt_of_le_of_lt hD' hgt
    have hdiff1 : η * q * D ≤ y - μ := by nlinarith
    have hdiff2 : η * y ≤ (1 + η) * (y - μ) := by nlinarith
    have hprod : (η * q * D) * (η * y) ≤ (y - μ) * ((1 + η) * (y - μ)) :=
      mul_le_mul hdiff1 hdiff2 (by nlinarith) (by nlinarith)
    have hmul_lhs : (η * q * D) * (η * y) = y * (η ^ 2 * q * D) := by ring
    have hmul_rhs : (y - μ) * ((1 + η) * (y - μ)) = (1 + η) * (y - μ) ^ 2 := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
    linarith
  · rw [ite_eq_right hgt]
    exact mul_nonneg (div_nonneg (by linarith) hdenom.le) (sq_nonneg _)

/-- Step-level error constant in the elementary second-moment nibble. -/
noncomputable def pippengerStepConst (k₀ : ℕ) (η : ℝ) : ℝ :=
  36 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2

lemma pippengerStepConst_nonneg (k₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    0 ≤ pippengerStepConst k₀ η := by
  unfold pippengerStepConst; positivity

set_option maxHeartbeats 800000 in
/-- **Single Rödl Nibble Step with Second-Moment High-Degree Cleanup:**
Given a `k₀`-uniform hypergraph `H` (`k₀ ≥ 2`) with max degree `≤ D` (`D ≥ 1`) and max codegree
`≤ Δ₂`, and any linear objective weights `0 ≤ A ≤ 1` and `B`, there exist a matching `M₀ ⊆ H`
and a vertex-disjoint residual subhypergraph `H' ⊆ H` with max degree `≤ D'` such that
`(Δ₂ + 1) / D' ≤ 2 * ρ` and the potential advances according to the nibble recurrence. -/
theorem pippenger_one_step (H : Finset (Finset U)) {k₀ D Δ₂ : ℕ}
    {α η ρ A B : ℝ}
    (hk₀_ge : 2 ≤ k₀)
    (hk₀ : ∀ e ∈ H, e.card = k₀)
    (hD_pos : 1 ≤ D)
    (hD : ∀ v : U, hDeg H v ≤ D)
    (hΔ₂ : ∀ u v : U, u ≠ v → hCodeg H u v ≤ Δ₂)
    (hα0 : 0 < α) (hα_ub : 2 * (k₀ : ℝ) * α ≤ 1)
    (hη0 : 0 < η)
    (hρ_bound : ((Δ₂ : ℝ) + 1) / (D : ℝ) ≤ ρ)
    (hρ_eta : ρ ≤ η / 2)
    (hρ_codeg : 8 * (k₀ : ℝ) ^ 2 * α * ρ ≤ 1 / 2)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    ∃ (M₀ H' : Finset (Finset U)) (D' : ℕ),
      IsHMatching H M₀ ∧
      H' ⊆ H ∧
      (∀ e₁ ∈ M₀, ∀ e₂ ∈ H', Disjoint e₁ e₂) ∧
      (1 ≤ D') ∧
      (∀ v : U, hDeg H' v ≤ D') ∧
      (((Δ₂ : ℝ) + 1) / (D' : ℝ) ≤ 2 * ρ) ∧
      (α * (1 - (k₀ : ℝ) * α) + ((1 - α) / (1 + 2 * η)) * A) * ((H.card : ℝ) / (D : ℝ)) -
        (B + pippengerStepConst k₀ η * ρ) * (Fintype.card U : ℝ) ≤
      (M₀.card : ℝ) + A * ((H'.card : ℝ) / (D' : ℝ)) - B * (Fintype.card U : ℝ) := by
  classical
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk₀_pos_r : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk₀_ge2 : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge
  have hα_le_half : α ≤ 1 / 2 := by nlinarith
  let p : ℝ := α / (D : ℝ)
  have hp0 : 0 ≤ p := div_nonneg hα0.le hD_pos_r.le
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp only [p]; rw [div_le_iff₀ hD_pos_r]
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    nlinarith
  have hp1 : p ≤ 1 := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have h1mp_le1 : 1 - p ≤ 1 := by linarith
  let q : ℝ := (1 - p) ^ ((k₀ - 1) * D)
  have hq_ge_half : (1 : ℝ) / 2 ≤ q := by
    have hbern := one_sub_mul_le_one_sub_pow hp1 ((k₀ - 1) * D)
    have hcast : (((k₀ - 1) * D : ℕ) : ℝ) * p = ((k₀ : ℝ) - 1) * α := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k₀), Nat.cast_one]
      dsimp only [p]; field_simp
    rw [hcast] at hbern
    nlinarith
  have hq_pos : 0 < q := by linarith
  have hq_le1 : q ≤ 1 := pow_le_one₀ h1mp_pos.le h1mp_le1
  let D' : ℕ := Nat.ceil ((1 + η) * q * (D : ℝ))
  have hD'_ge_real : (1 + η) * q * (D : ℝ) ≤ (D' : ℝ) := Nat.le_ceil _
  have hD'_ge_half : (D : ℝ) / 2 ≤ (D' : ℝ) := by
    have hqD_pos : 0 < q * (D : ℝ) := mul_pos hq_pos hD_pos_r
    have h1 : q * (D : ℝ) ≤ (1 + η) * q * (D : ℝ) := by nlinarith
    have h2 : (D : ℝ) / 2 ≤ q * (D : ℝ) := by nlinarith
    linarith
  have hD'_pos_r : (0 : ℝ) < (D' : ℝ) := by linarith
  have hD'_pos : 1 ≤ D' := by
    have h0 : 0 < D' := Nat.cast_pos.mp hD'_pos_r
    omega
  have hD'_le_real : (D' : ℝ) ≤ (1 + 2 * η) * q * (D : ℝ) := by
    have hlt : (D' : ℝ) < (1 + η) * q * (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hinvD : 1 / (D : ℝ) ≤ ρ := by
      have : (1 : ℝ) / (D : ℝ) ≤ ((Δ₂ : ℝ) + 1) / (D : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) Δ₂]) hD_pos_r.le
      exact this.trans hρ_bound
    have h1_le : (1 : ℝ) ≤ η * q * (D : ℝ) := by
      have h1 : 1 ≤ ρ * (D : ℝ) := (div_le_iff₀ hD_pos_r).mp hinvD
      have h2 : ρ * (D : ℝ) ≤ (η / 2) * (D : ℝ) := mul_le_mul_of_nonneg_right hρ_eta hD_pos_r.le
      have h3 : (η / 2) * (D : ℝ) ≤ η * q * (D : ℝ) := by nlinarith
      linarith
    linarith
  have hρ_next : ((Δ₂ : ℝ) + 1) / (D' : ℝ) ≤ 2 * ρ := by
    have h1 : ((Δ₂ : ℝ) + 1) / (D' : ℝ) ≤ ((Δ₂ : ℝ) + 1) / ((D : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hD'_ge_half
    have h2 : ((Δ₂ : ℝ) + 1) / ((D : ℝ) / 2) = 2 * (((Δ₂ : ℝ) + 1) / (D : ℝ)) := by ring
    linarith
  -- Define product probability space on `I := Sum {e : Finset U // e ∈ H} U → Bool`.
  let I := Sum {e : Finset U // e ∈ H} U
  let probs : I → ℝ := fun i =>
    match i with
    | Sum.inl _ => p
    | Sum.inr v => (1 - p) ^ (D - hDeg H v)
  have hprobs0 : ∀ i : I, 0 ≤ probs i := by
    rintro (e | v)
    · exact hp0
    · exact pow_nonneg h1mp_pos.le _
  have hprobs1 : ∀ i : I, probs i ≤ 1 := by
    rintro (e | v)
    · exact hp1
    · exact pow_le_one₀ h1mp_pos.le h1mp_le1
  let Q := bernQ probs
  have hQ0 : ∀ i b, 0 ≤ Q i b := bernQ_nonneg hprobs0 hprobs1
  have hQ1 : ∀ i, ∑ b : Bool, Q i b = 1 := bernQ_sum_one probs
  -- Random sets as functions of `ω : I → Bool`.
  let X (ω : I → Bool) (e : Finset U) : Bool :=
    if h : e ∈ H then ω (Sum.inl ⟨e, h⟩) else false
  let survV (ω : I → Bool) : Finset U :=
    Finset.univ.filter (fun v => ω (Sum.inr v) = true ∧ ∀ e ∈ H, v ∈ e → X ω e = false)
  let Mstep (ω : I → Bool) : Finset (Finset U) :=
    H.filter (fun e => X ω e = true ∧ ∀ f ∈ H, f ≠ e → ¬ Disjoint e f → X ω f = false)
  let Hsurv (ω : I → Bool) : Finset (Finset U) :=
    H.filter (fun e => ∀ v ∈ e, v ∈ survV ω)
  let Ebad (ω : I → Bool) : Finset (Finset U) :=
    (Hsurv ω).filter (fun e => ∃ v ∈ e, D' < hDeg (Hsurv ω) v)
  let Hnext (ω : I → Bool) : Finset (Finset U) :=
    (Hsurv ω).filter (fun e => ∀ v ∈ e, hDeg (Hsurv ω) v ≤ D')
  -- Structural properties holding for EVERY `ω : I → Bool`.
  have hMstep_match : ∀ ω, IsHMatching H (Mstep ω) := by
    intro ω
    refine ⟨Finset.filter_subset _ H, fun e₁ he₁ e₂ he₂ hne => ?_⟩
    obtain ⟨he₁H, _, hdisj₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₂H, hX₂, _⟩ := Finset.mem_filter.mp he₂
    by_contra hnd
    have := hdisj₁ e₂ he₂H hne.symm hnd
    rw [this] at hX₂; cases hX₂
  have hHnext_sub : ∀ ω, Hnext ω ⊆ H := fun ω =>
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ H)
  have hM_Hnext_disj : ∀ ω, ∀ e₁ ∈ Mstep ω, ∀ e₂ ∈ Hnext ω, Disjoint e₁ e₂ := by
    intro ω e₁ he₁ e₂ he₂
    obtain ⟨he₁H, hX₁, _⟩ := Finset.mem_filter.mp he₁
    have he₂S : e₂ ∈ Hsurv ω := Finset.mem_of_mem_filter _ he₂
    obtain ⟨_, hsurv₂⟩ := Finset.mem_filter.mp he₂S
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hvS := (Finset.mem_filter.mp (hsurv₂ v hv₂)).2.2 e₁ he₁H hv₁
    rw [hvS] at hX₁; cases hX₁
  have hHnext_deg : ∀ ω, ∀ v : U, hDeg (Hnext ω) v ≤ D' := by
    intro ω v
    by_cases hgt : D' < hDeg (Hsurv ω) v
    · have h0 : hDeg (Hnext ω) v = 0 := by
        unfold hDeg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hve
        have hle := (Finset.mem_filter.mp he).2 v hve
        omega
      omega
    · exact (hDeg_mono (Finset.filter_subset _ _) v).trans (by omega)
  have hHnext_card : ∀ ω, ((Hsurv ω).card : ℝ) - ((Ebad ω).card : ℝ) ≤ ((Hnext ω).card : ℝ) := by
    intro ω
    have hdisj : Disjoint (Hnext ω) (Ebad ω) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨_, hle⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, v, hv, hgt⟩ := Finset.mem_filter.mp h2
      exact absurd (hle v hv) (not_le.mpr hgt)
    have hunion : Hnext ω ∪ Ebad ω = Hsurv ω := by
      ext e
      simp only [Hnext, Ebad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hall : ∀ v ∈ e, hDeg (Hsurv ω) v ≤ D'
        · exact Or.inl ⟨h, hall⟩
        · push Not at hall; exact Or.inr ⟨h, hall⟩
    have hsum : (Hnext ω).card + (Ebad ω).card = (Hsurv ω).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsum_r : ((Hnext ω).card : ℝ) + ((Ebad ω).card : ℝ) = ((Hsurv ω).card : ℝ) := by
      exact_mod_cast hsum
    linarith
  -- Helper: Exact probability `P[S ⊆ survV ω]` for any `S : Finset U`.
  have hsurv_prob : ∀ S : Finset U,
      let E_S := H.filter (fun f => ∃ v ∈ S, v ∈ f)
      prodProb Q (fun ω => ∀ v ∈ S, v ∈ survV ω) =
        (1 - p) ^ (S.card * D - ((∑ v ∈ S, hDeg H v) - E_S.card)) := by
    intro S E_S
    let A : Finset I := S.image Sum.inr
    let B : Finset I := (E_S.attach.image (fun f => Sum.inl ⟨f.1, (Finset.mem_filter.mp f.2).1⟩))
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨v, _, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨f, _, hf⟩
      cases hf
    have hev_iff : ∀ ω : I → Bool,
        (∀ v ∈ S, v ∈ survV ω) ↔ ((∀ i ∈ A, ω i = true) ∧ (∀ i ∈ B, ω i = false)) := by
      intro ω
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · intro i hi
          rcases Finset.mem_image.mp hi with ⟨v, hvS, rfl⟩
          exact (Finset.mem_filter.mp (h v hvS)).2.1
        · intro i hi
          rcases Finset.mem_image.mp hi with ⟨⟨f, hfE⟩, _, rfl⟩
          obtain ⟨hfH, v, hvS, hvf⟩ := Finset.mem_filter.mp hfE
          have hXf := (Finset.mem_filter.mp (h v hvS)).2.2 f hfH hvf
          simpa [X, hfH] using hXf
      · rintro ⟨hA, hB⟩ v hvS
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          hA (Sum.inr v) (Finset.mem_image_of_mem _ hvS), ?_⟩
        intro f hfH hvf
        have hfE : f ∈ E_S := Finset.mem_filter.mpr ⟨hfH, v, hvS, hvf⟩
        have hmemB : Sum.inl ⟨f, hfH⟩ ∈ B :=
          Finset.mem_image.mpr ⟨⟨f, hfE⟩, Finset.mem_attach _ _, rfl⟩
        have hBf := hB _ hmemB
        simpa [X, hfH] using hBf
    have hprob_eq : prodProb Q (fun ω => ∀ v ∈ S, v ∈ survV ω) =
        prodProb Q (fun ω => (∀ i ∈ A, ω i = true) ∧ (∀ i ∈ B, ω i = false)) := by
      unfold prodProb; congr 1; funext ω; simp [hev_iff ω]
    rw [hprob_eq, bernProb_cylinder probs hAB]
    have hprodA : ∏ i ∈ A, probs i = (1 - p) ^ (∑ v ∈ S, (D - hDeg H v)) := by
      rw [Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
      simp only [probs]
      rw [Finset.prod_pow_eq_pow_sum]
    have hB_card : B.card = E_S.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro ⟨f₁, _⟩ ⟨f₂, _⟩ h
        dsimp only at h
        have h1 := Sum.inl.inj h
        exact Subtype.ext (congrArg (Subtype.val : {e : Finset U // e ∈ H} → Finset U) h1)
    have hprodB : ∏ i ∈ B, (1 - probs i) = (1 - p) ^ E_S.card := by
      have hconst : ∀ i ∈ B, 1 - probs i = 1 - p := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩
        rfl
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hB_card]
    rw [hprodA, hprodB, ← pow_add]
    congr 1
    have hsum_sub : ∑ v ∈ S, (D - hDeg H v) = S.card * D - ∑ v ∈ S, hDeg H v := by
      have hadd : ∑ v ∈ S, (D - hDeg H v) + ∑ v ∈ S, hDeg H v = S.card * D := by
        rw [← Finset.sum_add_distrib]
        calc ∑ v ∈ S, (D - hDeg H v + hDeg H v) = ∑ _v ∈ S, D :=
              Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (hD v))
          _ = S.card * D := by rw [Finset.sum_const, smul_eq_mul]
      omega
    have hle1 : E_S.card ≤ ∑ v ∈ S, hDeg H v := (touching_card_bounds H S hΔ₂).1
    have hle2 : ∑ v ∈ S, hDeg H v ≤ S.card * D := by
      calc ∑ v ∈ S, hDeg H v ≤ ∑ _v ∈ S, D := Finset.sum_le_sum (fun v _ => hD v)
        _ = S.card * D := by rw [Finset.sum_const, smul_eq_mul]
    omega
  -- 1. Lower bound on `𝔼[|Mstep|]`.
  have hE_Mstep : (α * (1 - (k₀ : ℝ) * α) / (D : ℝ)) * (H.card : ℝ) ≤
      prodExpect Q (fun ω => (Mstep ω).card) := by
    have hcard_eq : (fun ω : I → Bool => ((Mstep ω).card : ℝ)) =
        fun ω => ∑ e ∈ H, if X ω e = true ∧ ∀ f ∈ H, f ≠ e → ¬ Disjoint e f → X ω f = false
          then (1 : ℝ) else 0 := by
      funext ω; simp [Mstep]
    rw [hcard_eq, prodExpect_sum]
    have hterm : ∀ e ∈ H, α * (1 - (k₀ : ℝ) * α) / (D : ℝ) ≤
        prodProb Q (fun ω => X ω e = true ∧ ∀ f ∈ H, f ≠ e → ¬ Disjoint e f → X ω f = false) := by
      intro e heH
      let Ne := H.filter (fun f => f ≠ e ∧ ¬ Disjoint e f)
      let A : Finset I := {Sum.inl ⟨e, heH⟩}
      let B : Finset I := Ne.attach.image (fun f => Sum.inl ⟨f.1, (Finset.mem_filter.mp f.2).1⟩)
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_singleton_left]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨f, hfNe⟩, _, heq⟩
        have hfe : f = e := congrArg Subtype.val (Sum.inl.inj heq)
        exact (Finset.mem_filter.mp hfNe).2.1 hfe
      have hev : ∀ ω : I → Bool,
          (X ω e = true ∧ ∀ f ∈ H, f ≠ e → ¬ Disjoint e f → X ω f = false) ↔
          ((∀ i ∈ A, ω i = true) ∧ (∀ i ∈ B, ω i = false)) := by
        intro ω
        constructor
        · rintro ⟨hXe, hXf⟩
          refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · rw [Finset.mem_singleton.mp hi]; simpa [X, heH] using hXe
          · rcases Finset.mem_image.mp hi with ⟨⟨f, hfNe⟩, _, rfl⟩
            obtain ⟨hfH, hne, hnd⟩ := Finset.mem_filter.mp hfNe
            simpa [X, hfH] using hXf f hfH hne hnd
        · rintro ⟨hA, hB⟩
          refine ⟨?_, fun f hfH hne hnd => ?_⟩
          · have := hA _ (Finset.mem_singleton_self _); simpa [X, heH] using this
          · have hfNe : f ∈ Ne := Finset.mem_filter.mpr ⟨hfH, hne, hnd⟩
            have := hB _ (Finset.mem_image.mpr ⟨⟨f, hfNe⟩, Finset.mem_attach _ _, rfl⟩)
            simpa [X, hfH] using this
      have hpeq : prodProb Q (fun ω => X ω e = true ∧ ∀ f ∈ H, f ≠ e → ¬ Disjoint e f → X ω f = false) =
          prodProb Q (fun ω => (∀ i ∈ A, ω i = true) ∧ (∀ i ∈ B, ω i = false)) := by
        unfold prodProb; congr 1; funext ω; simp [hev ω]
      rw [hpeq, bernProb_cylinder probs hAB]
      have hprodA : ∏ i ∈ A, probs i = p := by simp [A, probs]
      have hB_card : B.card = Ne.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro ⟨f₁, _⟩ ⟨f₂, _⟩ h
          dsimp only at h
          exact Subtype.ext (congrArg (Subtype.val : {e : Finset U // e ∈ H} → Finset U) (Sum.inl.inj h))
      have hprodB : ∏ i ∈ B, (1 - probs i) = (1 - p) ^ Ne.card := by
        have hc : ∀ i ∈ B, 1 - probs i = 1 - p := by
          intro i hi; rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩; rfl
        rw [Finset.prod_congr rfl hc, Finset.prod_const, hB_card]
      rw [hprodA, hprodB]
      have hNe_le : Ne.card ≤ k₀ * D := by
        have hsub : Ne ⊆ e.biUnion (fun v => H.filter (fun f => v ∈ f)) := by
          intro f hf
          obtain ⟨hfH, _, hnd⟩ := Finset.mem_filter.mp hf
          obtain ⟨v, hve, hvf⟩ := Finset.not_disjoint_iff.mp hnd
          exact Finset.mem_biUnion.mpr ⟨v, hve, Finset.mem_filter.mpr ⟨hfH, hvf⟩⟩
        calc Ne.card ≤ (e.biUnion (fun v => H.filter (fun f => v ∈ f))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ v ∈ e, hDeg H v := Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ e, D := Finset.sum_le_sum (fun v _ => hD v)
          _ = e.card * D := by rw [Finset.sum_const, smul_eq_mul]
          _ = k₀ * D := by rw [hk₀ e heH]
      have hpow_ge : (1 - p) ^ (k₀ * D) ≤ (1 - p) ^ Ne.card :=
        pow_le_pow_of_le_one h1mp_pos.le h1mp_le1 hNe_le
      have hbern := one_sub_mul_le_one_sub_pow hp1 (k₀ * D)
      have hkp : ((k₀ * D : ℕ) : ℝ) * p = (k₀ : ℝ) * α := by
        rw [Nat.cast_mul]; dsimp only [p]; field_simp
      rw [hkp] at hbern
      calc α * (1 - (k₀ : ℝ) * α) / (D : ℝ) = p * (1 - (k₀ : ℝ) * α) := by
            dsimp only [p]; ring
        _ ≤ p * (1 - p) ^ (k₀ * D) := mul_le_mul_of_nonneg_left hbern hp0
        _ ≤ p * (1 - p) ^ Ne.card := mul_le_mul_of_nonneg_left hpow_ge hp0
    calc (α * (1 - (k₀ : ℝ) * α) / (D : ℝ)) * (H.card : ℝ)
        = ∑ _e ∈ H, (α * (1 - (k₀ : ℝ) * α) / (D : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ H, prodProb Q (fun ω =>
            X ω e = true ∧ ∀ f ∈ H, f ≠ e → ¬ Disjoint e f → X ω f = false) :=
          Finset.sum_le_sum hterm
  -- 2. Lower bound on `𝔼[|Hsurv|]`.
  have hE_Hsurv : (1 - p) ^ (k₀ * D) * (H.card : ℝ) ≤
      prodExpect Q (fun ω => ((Hsurv ω).card : ℝ)) := by
    have hcard_eq : (fun ω : I → Bool => ((Hsurv ω).card : ℝ)) =
        fun ω => ∑ e ∈ H, if ∀ v ∈ e, v ∈ survV ω then (1 : ℝ) else 0 := by
      funext ω; simp [Hsurv]
    rw [hcard_eq, prodExpect_sum]
    have hterm : ∀ e ∈ H, (1 - p) ^ (k₀ * D) ≤ prodProb Q (fun ω => ∀ v ∈ e, v ∈ survV ω) := by
      intro e heH
      rw [hsurv_prob e, hk₀ e heH]
      exact pow_le_pow_of_le_one h1mp_pos.le h1mp_le1 (Nat.sub_le _ _)
    calc (1 - p) ^ (k₀ * D) * (H.card : ℝ) = ∑ _e ∈ H, (1 - p) ^ (k₀ * D) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ H, prodProb Q (fun ω => ∀ v ∈ e, v ∈ survV ω) := Finset.sum_le_sum hterm
  -- 3. Second-moment upper bound on `𝔼[|Ebad|]`.
  have hE_Ebad : prodExpect Q (fun ω => ((Ebad ω).card : ℝ)) ≤
      (18 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2) * (Fintype.card U : ℝ) * ((Δ₂ : ℝ) + 1) := by
    let Y (v : U) (ω : I → Bool) : ℝ := (hDeg (Hsurv ω) v : ℝ)
    let Iv (v : U) (ω : I → Bool) : ℝ := if v ∈ survV ω then 1 else 0
    let μ (v : U) : ℝ := q * (hDeg H v : ℝ)
    -- Pointwise `|Ebad ω| ≤ ∑ v, if D' < Y v ω then Y v ω else 0`.
    have hEbad_pw : ∀ ω, ((Ebad ω).card : ℝ) ≤
        ∑ v : U, if (D' : ℝ) < Y v ω then Y v ω else 0 := by
      intro ω
      have hsub : Ebad ω ⊆ (Finset.univ.filter (fun v : U => D' < hDeg (Hsurv ω) v)).biUnion
          (fun v => (Hsurv ω).filter (fun e => v ∈ e)) := by
        intro e he
        obtain ⟨heS, v, hve, hgt⟩ := Finset.mem_filter.mp he
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hgt⟩,
          Finset.mem_filter.mpr ⟨heS, hve⟩⟩
      have hnat : (Ebad ω).card ≤
          ∑ v ∈ Finset.univ.filter (fun v : U => D' < hDeg (Hsurv ω) v), hDeg (Hsurv ω) v :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hcast : ((Ebad ω).card : ℝ) ≤
          ∑ v ∈ Finset.univ.filter (fun v : U => D' < hDeg (Hsurv ω) v), (hDeg (Hsurv ω) v : ℝ) := by
        exact_mod_cast hnat
      refine hcast.trans_eq ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp only [Y, Nat.cast_lt]
    -- Variance bound per vertex `v`: `𝔼[(Y v - μ v * Iv v)^2] ≤ 9 * k₀^2 * D * (Δ₂ + 1)`.
    have hvar_v : ∀ v : U, prodExpect Q (fun ω => (Y v ω - μ v * Iv v ω) ^ 2) ≤
        9 * (k₀ : ℝ) ^ 2 * (D : ℝ) * ((Δ₂ : ℝ) + 1) := by
      intro v
      let Hv := H.filter (fun e => v ∈ e)
      have hHv_card : (Hv.card : ℝ) = (hDeg H v : ℝ) := rfl
      have hdeg_leD : (hDeg H v : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD v
      -- Observe `Y v ω * Iv v ω = Y v ω` and `Iv v ω ^ 2 = Iv v ω`.
      have hY_Iv : ∀ ω, Y v ω * Iv v ω = Y v ω := by
        intro ω
        by_cases hv : v ∈ survV ω
        · simp [Iv, hv]
        · have hY0 : hDeg (Hsurv ω) v = 0 := by
            unfold hDeg
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he hve
            exact hv ((Finset.mem_filter.mp he).2 v hve)
          simp [Y, Iv, hv, hY0]
      have hsq_expand : (fun ω => (Y v ω - μ v * Iv v ω) ^ 2) =
          fun ω => Y v ω ^ 2 - 2 * μ v * Y v ω + μ v ^ 2 * Iv v ω := by
        funext ω
        have h1 := hY_Iv ω
        have h2 : Iv v ω ^ 2 = Iv v ω := by dsimp only [Iv]; split_ifs <;> norm_num
        have : (Y v ω - μ v * Iv v ω) ^ 2 =
            Y v ω ^ 2 - 2 * μ v * (Y v ω * Iv v ω) + μ v ^ 2 * (Iv v ω ^ 2) := by ring
        rw [this, h1, h2]
      rw [hsq_expand, prodExpect_add, prodExpect_sub, prodExpect_mul_left, prodExpect_mul_left]
      -- Compute `𝔼[Iv v] = (1 - p)^D`.
      have hE_Iv : prodExpect Q (Iv v) = (1 - p) ^ D := by
        have heq : prodExpect Q (Iv v) = prodProb Q (fun ω => ∀ u ∈ ({v} : Finset U), u ∈ survV ω) := by
          unfold prodProb prodExpect Iv
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          simp
        rw [heq, hsurv_prob {v}]
        simp [hDeg]
      -- Lower bound `𝔼[Y v] ≥ (1 - p)^D * μ v`.
      have hY_sum : ∀ ω, Y v ω = ∑ e ∈ Hv, if ∀ u ∈ e, u ∈ survV ω then (1 : ℝ) else 0 := by
        intro ω
        dsimp only [Y, hDeg, Hsurv, Hv]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
        exact congrArg Finset.card (by ext e; simp only [Finset.mem_filter]; tauto)
      have hE_Y : (1 - p) ^ D * μ v ≤ prodExpect Q (Y v) := by
        have hfunY : Y v = fun ω => ∑ e ∈ Hv, if ∀ u ∈ e, u ∈ survV ω then (1 : ℝ) else 0 :=
          funext hY_sum
        rw [hfunY, prodExpect_sum]
        have hterm : ∀ e ∈ Hv, (1 - p) ^ D * q ≤ prodProb Q (fun ω => ∀ u ∈ e, u ∈ survV ω) := by
          intro e he
          have heH : e ∈ H := (Finset.mem_filter.mp he).1
          rw [hsurv_prob e, hk₀ e heH]
          have hpow : (1 - p) ^ D * q = (1 - p) ^ (k₀ * D) := by
            dsimp only [q]; rw [← pow_add]; congr 1
            have : D + (k₀ - 1) * D = (1 + (k₀ - 1)) * D := by ring
            rw [this, Nat.add_sub_cancel' (by omega : 1 ≤ k₀)]
          rw [hpow]
          exact pow_le_pow_of_le_one h1mp_pos.le h1mp_le1 (Nat.sub_le _ _)
        calc (1 - p) ^ D * μ v = ∑ _e ∈ Hv, (1 - p) ^ D * q := by
              rw [Finset.sum_const, nsmul_eq_mul, hHv_card]; dsimp only [μ]; ring
          _ ≤ ∑ e ∈ Hv, prodProb Q (fun ω => ∀ u ∈ e, u ∈ survV ω) := Finset.sum_le_sum hterm
      -- Upper bound `𝔼[Y v ^ 2]`.
      let M : ℕ := 4 * k₀ * k₀ * Δ₂
      have hMp : (M : ℝ) * p ≤ 1 / 2 := by
        have hM_cast : (M : ℝ) = 4 * (k₀ : ℝ) ^ 2 * (Δ₂ : ℝ) := by
          dsimp only [M]; push_cast; ring
        rw [hM_cast]
        have hΔD : (Δ₂ : ℝ) / (D : ℝ) ≤ ρ := by
          have : (Δ₂ : ℝ) / (D : ℝ) ≤ ((Δ₂ : ℝ) + 1) / (D : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hD_pos_r.le
          exact this.trans hρ_bound
        have hcalc : 4 * (k₀ : ℝ) ^ 2 * (Δ₂ : ℝ) * p = 4 * (k₀ : ℝ) ^ 2 * α * ((Δ₂ : ℝ) / (D : ℝ)) := by
          dsimp only [p]; ring
        rw [hcalc]
        nlinarith [mul_le_mul_of_nonneg_left hΔD (by positivity : 0 ≤ 4 * (k₀ : ℝ) ^ 2 * α)]
      have h1mpM_pos : 0 < (1 - p) ^ M := pow_pos h1mp_pos M
      have hE_Y2 : prodExpect Q (fun ω => Y v ω ^ 2) ≤
          (1 - p) ^ D * μ v ^ 2 * ((1 - p) ^ M)⁻¹ +
          (k₀ : ℝ) * (D : ℝ) * (Δ₂ : ℝ) := by
        have hY2_sum : (fun ω => Y v ω ^ 2) =
            fun ω => ∑ pair ∈ Hv ×ˢ Hv, if ∀ u ∈ pair.1 ∪ pair.2, u ∈ survV ω then (1 : ℝ) else 0 := by
          funext ω
          rw [sq, hY_sum ω, Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_congr rfl (fun pair _ => ?_)
          by_cases h1 : ∀ u ∈ pair.1, u ∈ survV ω <;> by_cases h2 : ∀ u ∈ pair.2, u ∈ survV ω
          · have hu : ∀ u ∈ pair.1 ∪ pair.2, u ∈ survV ω := by
              intro u hu; rcases Finset.mem_union.mp hu with ha | hb
              · exact h1 u ha
              · exact h2 u hb
            rw [if_pos h1, if_pos h2, if_pos hu]; norm_num
          · have hnu : ¬ ∀ u ∈ pair.1 ∪ pair.2, u ∈ survV ω :=
              fun hu => h2 (fun u hb => hu u (Finset.mem_union_right _ hb))
            rw [if_pos h1, if_neg h2, if_neg hnu]; norm_num
          · have hnu : ¬ ∀ u ∈ pair.1 ∪ pair.2, u ∈ survV ω :=
              fun hu => h1 (fun u ha => hu u (Finset.mem_union_left _ ha))
            rw [if_neg h1, if_pos h2, if_neg hnu]; norm_num
          · have hnu : ¬ ∀ u ∈ pair.1 ∪ pair.2, u ∈ survV ω :=
              fun hu => h1 (fun u ha => hu u (Finset.mem_union_left _ ha))
            rw [if_neg h1, if_neg h2, if_neg hnu]; norm_num
        rw [hY2_sum, prodExpect_sum]
        -- Split pairs into disjoint-outside-v (`|e₁ ∩ e₂| < 2`) and overlapping (`2 ≤ |e₁ ∩ e₂|`).
        let P_ov := (Hv ×ˢ Hv).filter (fun pair => 2 ≤ (pair.1 ∩ pair.2).card)
        let P_disj := (Hv ×ˢ Hv).filter (fun pair => ¬ 2 ≤ (pair.1 ∩ pair.2).card)
        rw [← Finset.sum_filter_add_sum_filter_not (Hv ×ˢ Hv) (fun pair => 2 ≤ (pair.1 ∩ pair.2).card)]
        have hov_sum : ∑ pair ∈ P_ov, prodProb Q (fun ω => ∀ u ∈ pair.1 ∪ pair.2, u ∈ survV ω) ≤
            (k₀ : ℝ) * (D : ℝ) * (Δ₂ : ℝ) := by
          have h1 : ∀ pair ∈ P_ov,
              prodProb Q (fun ω => ∀ u ∈ pair.1 ∪ pair.2, u ∈ survV ω) ≤ 1 := by
            intro pair _
            rw [hsurv_prob (pair.1 ∪ pair.2)]
            exact pow_le_one₀ h1mp_pos.le h1mp_le1
          calc ∑ pair ∈ P_ov, prodProb Q (fun ω => ∀ u ∈ pair.1 ∪ pair.2, u ∈ survV ω)
              ≤ ∑ _pair ∈ P_ov, (1 : ℝ) := Finset.sum_le_sum h1
            _ = (P_ov.card : ℝ) := by simp
            _ ≤ (k₀ : ℝ) * (D : ℝ) * (Δ₂ : ℝ) := by
                have hc := card_overlapping_pairs_le H v hk₀ (hD v) hΔ₂
                exact_mod_cast hc
        have hdisj_sum : ∑ pair ∈ P_disj, prodProb Q (fun ω => ∀ u ∈ pair.1 ∪ pair.2, u ∈ survV ω) ≤
            (1 - p) ^ D * μ v ^ 2 * ((1 - p) ^ M)⁻¹ := by
          have hterm : ∀ pair ∈ P_disj,
              prodProb Q (fun ω => ∀ u ∈ pair.1 ∪ pair.2, u ∈ survV ω) ≤
                (1 - p) ^ D * q ^ 2 * ((1 - p) ^ M)⁻¹ := by
            intro pair hpair
            obtain ⟨hprod, hlt2⟩ := Finset.mem_filter.mp hpair
            obtain ⟨he₁, he₂⟩ := Finset.mem_product.mp hprod
            have he₁H := (Finset.mem_filter.mp he₁).1
            have he₂H := (Finset.mem_filter.mp he₂).1
            have hv1 := (Finset.mem_filter.mp he₁).2
            have hv2 := (Finset.mem_filter.mp he₂).2
            have hint_ge1 : 1 ≤ (pair.1 ∩ pair.2).card :=
              Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
            have hint_eq1 : (pair.1 ∩ pair.2).card = 1 := by omega
            have hunion_card : (pair.1 ∪ pair.2).card = 2 * k₀ - 1 := by
              have hci := Finset.card_union_add_card_inter pair.1 pair.2
              rw [hk₀ pair.1 he₁H, hk₀ pair.2 he₂H, hint_eq1] at hci
              omega
            rw [hsurv_prob (pair.1 ∪ pair.2)]
            set S := pair.1 ∪ pair.2
            set ov := (∑ u ∈ S, hDeg H u) - (H.filter (fun f => ∃ u ∈ S, u ∈ f)).card
            have hov_le_M : ov ≤ M := by
              have hbound := (touching_card_bounds H S hΔ₂).2
              have hS_le : S.card ≤ 2 * k₀ := by omega
              calc ov ≤ S.card * S.card * Δ₂ := hbound
                _ ≤ (2 * k₀) * (2 * k₀) * Δ₂ :=
                    Nat.mul_le_mul_right Δ₂ (Nat.mul_le_mul hS_le hS_le)
                _ = M := by dsimp only [M]; ring
            have hpow_goal : (1 - p) ^ (S.card * D) = (1 - p) ^ D * q ^ 2 := by
              dsimp only [q]
              rw [← pow_mul, ← pow_add]
              congr 1
              rw [hunion_card]
              have h1 : (2 * k₀ - 1) * D + D = 2 * k₀ * D := by
                have : (2 * k₀ - 1) + 1 = 2 * k₀ := by omega
                calc (2 * k₀ - 1) * D + D = ((2 * k₀ - 1) + 1) * D := by ring
                  _ = 2 * k₀ * D := by rw [this]
              have h2 : D + (k₀ - 1) * D * 2 + D = 2 * k₀ * D := by
                have : (k₀ - 1) + 1 = k₀ := by omega
                calc D + (k₀ - 1) * D * 2 + D = 2 * ((k₀ - 1) + 1) * D := by ring
                  _ = 2 * k₀ * D := by rw [this]
              omega
            have hpow_mul : (1 - p) ^ (S.card * D - ov) * (1 - p) ^ M ≤ (1 - p) ^ (S.card * D) := by
              rw [← pow_add]
              exact pow_le_pow_of_le_one h1mp_pos.le h1mp_le1 (by omega)
            rw [← hpow_goal, le_mul_inv_iff₀ h1mpM_pos]
            exact hpow_mul
          calc ∑ pair ∈ P_disj, prodProb Q (fun ω => ∀ u ∈ pair.1 ∪ pair.2, u ∈ survV ω)
              ≤ ∑ _pair ∈ P_disj, ((1 - p) ^ D * q ^ 2 * ((1 - p) ^ M)⁻¹) :=
                Finset.sum_le_sum hterm
            _ = (P_disj.card : ℝ) * ((1 - p) ^ D * q ^ 2 * ((1 - p) ^ M)⁻¹) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((Hv ×ˢ Hv).card : ℝ) * ((1 - p) ^ D * q ^ 2 * ((1 - p) ^ M)⁻¹) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            _ = (1 - p) ^ D * μ v ^ 2 * ((1 - p) ^ M)⁻¹ := by
                rw [Finset.card_product, Nat.cast_mul, hHv_card]; dsimp only [μ]; ring
        unfold prodProb at hov_sum hdisj_sum
        dsimp only [P_ov, P_disj] at hov_sum hdisj_sum
        linarith
      -- Combine `𝔼[Y^2] - 2 μ 𝔼[Y] + μ^2 𝔼[Iv]`.
      have hinv_le := inv_one_sub_pow_sub_one_le hp0 hp1 M hMp
      have hcomb : prodExpect Q (fun ω => Y v ω ^ 2) - 2 * μ v * prodExpect Q (Y v) +
          μ v ^ 2 * prodExpect Q (Iv v) ≤
          (1 - p) ^ D * μ v ^ 2 * (((1 - p) ^ M)⁻¹ - 1) +
          (k₀ : ℝ) * (D : ℝ) * (Δ₂ : ℝ) := by
        have hμ0 : 0 ≤ μ v := by dsimp only [μ]; positivity
        have h2 := mul_le_mul_of_nonneg_left hE_Y (by linarith : 0 ≤ 2 * μ v)
        rw [hE_Iv]
        linarith
      have hμ_le_D : μ v ≤ (D : ℝ) := by
        dsimp only [μ]
        calc q * (hDeg H v : ℝ) ≤ 1 * (D : ℝ) :=
              mul_le_mul hq_le1 hdeg_leD (Nat.cast_nonneg _) zero_le_one
          _ = (D : ℝ) := one_mul _
      have h1mpD_le1 : (1 - p) ^ D ≤ 1 := pow_le_one₀ h1mp_pos.le h1mp_le1
      have hM_term : (1 - p) ^ D * μ v ^ 2 * (((1 - p) ^ M)⁻¹ - 1) ≤
          8 * (k₀ : ℝ) ^ 2 * (D : ℝ) * (Δ₂ : ℝ) := by
        have hμ2 : μ v ^ 2 ≤ (D : ℝ) ^ 2 := by
          have hμ0 : 0 ≤ μ v := by dsimp only [μ]; positivity
          nlinarith
        have h1 : (1 - p) ^ D * μ v ^ 2 ≤ (D : ℝ) ^ 2 := by nlinarith [sq_nonneg (μ v)]
        have h2 : (((1 - p) ^ M)⁻¹ - 1) ≤ 8 * (k₀ : ℝ) ^ 2 * (Δ₂ : ℝ) / (D : ℝ) := by
          have hM_cast : (M : ℝ) = 4 * (k₀ : ℝ) ^ 2 * (Δ₂ : ℝ) := by
            dsimp only [M]; push_cast; ring
          have hα_le1 : α ≤ 1 := by linarith
          calc (((1 - p) ^ M)⁻¹ - 1) ≤ 2 * (M : ℝ) * p := hinv_le
            _ = 8 * (k₀ : ℝ) ^ 2 * (Δ₂ : ℝ) * α / (D : ℝ) := by
                rw [hM_cast]; dsimp only [p]; ring
            _ ≤ 8 * (k₀ : ℝ) ^ 2 * (Δ₂ : ℝ) * 1 / (D : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ hD_pos_r.le
                exact mul_le_mul_of_nonneg_left hα_le1 (by positivity)
            _ = 8 * (k₀ : ℝ) ^ 2 * (Δ₂ : ℝ) / (D : ℝ) := by ring
        have hinv_nn : 0 ≤ ((1 - p) ^ M)⁻¹ - 1 := by
          have hle1 : (1 - p) ^ M ≤ 1 := pow_le_one₀ h1mp_pos.le h1mp_le1
          have : 1 ≤ ((1 - p) ^ M)⁻¹ := (one_le_inv₀ h1mpM_pos).mpr hle1
          linarith
        calc (1 - p) ^ D * μ v ^ 2 * (((1 - p) ^ M)⁻¹ - 1)
            ≤ (D : ℝ) ^ 2 * (8 * (k₀ : ℝ) ^ 2 * (Δ₂ : ℝ) / (D : ℝ)) :=
              mul_le_mul h1 h2 hinv_nn (sq_nonneg _)
          _ = 8 * (k₀ : ℝ) ^ 2 * (D : ℝ) * (Δ₂ : ℝ) := by field_simp
      have hk₀_le_sq : (k₀ : ℝ) ≤ (k₀ : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀)
        nlinarith
      have hrem : (k₀ : ℝ) * (D : ℝ) * (Δ₂ : ℝ) ≤ (k₀ : ℝ) ^ 2 * (D : ℝ) * (Δ₂ : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk₀_le_sq hD_pos_r.le) (Nat.cast_nonneg _)
      have hΔ_nn : (0 : ℝ) ≤ 9 * (k₀ : ℝ) ^ 2 * (D : ℝ) := by positivity
      linarith
    -- Apply pointwise bound + linearity of expectation.
    have hcoeff_nn : 0 ≤ (1 + η) / (η ^ 2 * q * (D : ℝ)) := by positivity
    calc prodExpect Q (fun ω => ((Ebad ω).card : ℝ))
        ≤ prodExpect Q (fun ω => ∑ v : U, if (D' : ℝ) < Y v ω then Y v ω else 0) :=
          prodExpect_mono hQ0 hEbad_pw
      _ = ∑ v : U, prodExpect Q (fun ω => if (D' : ℝ) < Y v ω then Y v ω else 0) :=
          prodExpect_sum Q Finset.univ _
      _ ≤ ∑ v : U, prodExpect Q (fun ω =>
            ((1 + η) / (η ^ 2 * q * (D : ℝ))) * (Y v ω - μ v * Iv v ω) ^ 2) := by
          refine Finset.sum_le_sum (fun v _ => prodExpect_mono hQ0 (fun ω => ?_))
          refine high_deg_pointwise_bound (mul_pos hq_pos hD_pos_r) hη0 ?_ hD'_ge_real ?_
          · dsimp only [μ]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD v) hq_pos.le
          · intro hgt
            have hv : v ∈ survV ω := by
              by_contra hnv
              have hY0 : hDeg (Hsurv ω) v = 0 := by
                unfold hDeg
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro e he hve
                exact hnv ((Finset.mem_filter.mp he).2 v hve)
              have hD'0 : (0 : ℝ) ≤ (D' : ℝ) := Nat.cast_nonneg _
              simp only [Y, hY0, Nat.cast_zero] at hgt
              linarith
            simp [Iv, hv]
      _ = ∑ v : U, ((1 + η) / (η ^ 2 * q * (D : ℝ))) *
            prodExpect Q (fun ω => (Y v ω - μ v * Iv v ω) ^ 2) := by
          refine Finset.sum_congr rfl (fun v _ => prodExpect_mul_left Q _ _)
      _ ≤ ∑ _v : U, ((1 + η) / (η ^ 2 * q * (D : ℝ))) *
            (9 * (k₀ : ℝ) ^ 2 * (D : ℝ) * ((Δ₂ : ℝ) + 1)) :=
          Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hvar_v v) hcoeff_nn)
      _ = (Fintype.card U : ℝ) *
            (((1 + η) / (η ^ 2 * q * (D : ℝ))) * (9 * (k₀ : ℝ) ^ 2 * (D : ℝ) * ((Δ₂ : ℝ) + 1))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (18 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2) * (Fintype.card U : ℝ) * ((Δ₂ : ℝ) + 1) := by
          have hsimp : (Fintype.card U : ℝ) *
              (((1 + η) / (η ^ 2 * q * (D : ℝ))) * (9 * (k₀ : ℝ) ^ 2 * (D : ℝ) * ((Δ₂ : ℝ) + 1))) =
              (9 * (1 + η) * (k₀ : ℝ) ^ 2 / (η ^ 2 * q)) * (Fintype.card U : ℝ) * ((Δ₂ : ℝ) + 1) := by
            field_simp
          rw [hsimp]
          have hq_inv : 9 * (1 + η) * (k₀ : ℝ) ^ 2 / (η ^ 2 * q) ≤
              18 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hnum : 0 ≤ (1 + η) * (k₀ : ℝ) ^ 2 * η ^ 2 := by positivity
            nlinarith
          have hrest : 0 ≤ (Fintype.card U : ℝ) * ((Δ₂ : ℝ) + 1) := by positivity
          have := mul_le_mul_of_nonneg_right hq_inv hrest
          linarith
  -- 4. Combine expectations via linearity and pick a witnessing `ω`.
  let F : (I → Bool) → ℝ := fun ω =>
    ((Mstep ω).card : ℝ) + A * (((Hsurv ω).card : ℝ) - ((Ebad ω).card : ℝ)) / (D' : ℝ) -
      B * (Fintype.card U : ℝ)
  have hE_F : (α * (1 - (k₀ : ℝ) * α) + ((1 - α) / (1 + 2 * η)) * A) * ((H.card : ℝ) / (D : ℝ)) -
      (B + pippengerStepConst k₀ η * ρ) * (Fintype.card U : ℝ) ≤ prodExpect Q F := by
    have hEF_eq : prodExpect Q F =
        prodExpect Q (fun ω => ((Mstep ω).card : ℝ)) +
        (A / (D' : ℝ)) * (prodExpect Q (fun ω => ((Hsurv ω).card : ℝ)) -
          prodExpect Q (fun ω => ((Ebad ω).card : ℝ))) -
        B * (Fintype.card U : ℝ) := by
      have hF_rw : F = fun ω =>
          (((Mstep ω).card : ℝ) + (A / (D' : ℝ)) * (((Hsurv ω).card : ℝ) - ((Ebad ω).card : ℝ))) -
            B * (Fintype.card U : ℝ) := by
        funext ω; dsimp only [F]; ring
      rw [hF_rw, prodExpect_sub, prodExpect_add, prodExpect_mul_left, prodExpect_sub,
        prodExpect_const hQ1]
    rw [hEF_eq]
    have hcoeff_AD' : 0 ≤ A / (D' : ℝ) := div_nonneg hA0 hD'_pos_r.le
    -- Main surviving-edges coefficient bound: `(1 - p)^(k₀ D) / D' ≥ ((1 - α) / (1 + 2 η)) / D`.
    have hsurv_ratio : ((1 - α) / (1 + 2 * η)) / (D : ℝ) ≤ (1 - p) ^ (k₀ * D) / (D' : ℝ) := by
      have hpow_split : (1 - p) ^ (k₀ * D) = (1 - p) ^ D * q := by
        dsimp only [q]; rw [← pow_add]; congr 1
        have : D + (k₀ - 1) * D = (1 + (k₀ - 1)) * D := by ring
        rw [this, Nat.add_sub_cancel' (by omega : 1 ≤ k₀)]
      have h1mpD_ge : 1 - α ≤ (1 - p) ^ D := by
        have h := one_sub_mul_le_one_sub_pow hp1 D
        have hDp : (D : ℝ) * p = α := by dsimp only [p]; field_simp
        rwa [hDp] at h
      rw [hpow_split, div_le_div_iff₀ hD_pos_r hD'_pos_r]
      have h1 : ((1 - α) / (1 + 2 * η)) * (D' : ℝ) ≤ (1 - α) * q * (D : ℝ) := by
        calc ((1 - α) / (1 + 2 * η)) * (D' : ℝ)
            ≤ ((1 - α) / (1 + 2 * η)) * ((1 + 2 * η) * q * (D : ℝ)) :=
              mul_le_mul_of_nonneg_left hD'_le_real (div_nonneg (by linarith) (by positivity))
          _ = (1 - α) * q * (D : ℝ) := by field_simp
      have h2 : (1 - α) * q * (D : ℝ) ≤ (1 - p) ^ D * q * (D : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1mpD_ge hq_pos.le) hD_pos_r.le
      linarith
    have hbad_div : (A / (D' : ℝ)) * prodExpect Q (fun ω => ((Ebad ω).card : ℝ)) ≤
        pippengerStepConst k₀ η * ρ * (Fintype.card U : ℝ) := by
      have hstep1 : (A / (D' : ℝ)) * prodExpect Q (fun ω => ((Ebad ω).card : ℝ)) ≤
          (1 / (D' : ℝ)) * ((18 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2) * (Fintype.card U : ℝ) *
            ((Δ₂ : ℝ) + 1)) := by
        calc _ ≤ (A / (D' : ℝ)) * ((18 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2) * (Fintype.card U : ℝ) *
              ((Δ₂ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hE_Ebad hcoeff_AD'
          _ ≤ (1 / (D' : ℝ)) * _ :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA1 hD'_pos_r.le) (by positivity)
      have hstep2 : (1 / (D' : ℝ)) * ((18 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2) * (Fintype.card U : ℝ) *
            ((Δ₂ : ℝ) + 1)) =
          (18 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2) * (((Δ₂ : ℝ) + 1) / (D' : ℝ)) *
            (Fintype.card U : ℝ) := by ring
      rw [hstep2] at hstep1
      have hstep3 : (18 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2) * (((Δ₂ : ℝ) + 1) / (D' : ℝ)) *
            (Fintype.card U : ℝ) ≤
          pippengerStepConst k₀ η * ρ * (Fintype.card U : ℝ) := by
        unfold pippengerStepConst
        have hconst_nn : 0 ≤ 18 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hρ_next hconst_nn
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (Fintype.card U))
        have hring : 18 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2 * (2 * ρ) * (Fintype.card U : ℝ) =
            36 * (1 + η) * (k₀ : ℝ) ^ 2 / η ^ 2 * ρ * (Fintype.card U : ℝ) := by ring
        linarith
      exact hstep1.trans hstep3
    have hsurv_term : ((1 - α) / (1 + 2 * η)) * A * ((H.card : ℝ) / (D : ℝ)) ≤
        (A / (D' : ℝ)) * prodExpect Q (fun ω => ((Hsurv ω).card : ℝ)) := by
      calc ((1 - α) / (1 + 2 * η)) * A * ((H.card : ℝ) / (D : ℝ))
          = A * (H.card : ℝ) * (((1 - α) / (1 + 2 * η)) / (D : ℝ)) := by ring
        _ ≤ A * (H.card : ℝ) * ((1 - p) ^ (k₀ * D) / (D' : ℝ)) :=
            mul_le_mul_of_nonneg_left hsurv_ratio (by positivity)
        _ = (A / (D' : ℝ)) * ((1 - p) ^ (k₀ * D) * (H.card : ℝ)) := by ring
        _ ≤ (A / (D' : ℝ)) * prodExpect Q (fun ω => ((Hsurv ω).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hE_Hsurv hcoeff_AD'
    have hM_rw : (α * (1 - (k₀ : ℝ) * α) / (D : ℝ)) * (H.card : ℝ) =
        α * (1 - (k₀ : ℝ) * α) * ((H.card : ℝ) / (D : ℝ)) := by ring
    linarith
  obtain ⟨ω, hω⟩ := exists_ge_prodExpect hQ0 hQ1 F
  refine ⟨Mstep ω, Hnext ω, D', hMstep_match ω, hHnext_sub ω, hM_Hnext_disj ω,
    hD'_pos, hHnext_deg ω, hρ_next, ?_⟩
  have hF_le : F ω ≤ ((Mstep ω).card : ℝ) + A * (((Hnext ω).card : ℝ) / (D' : ℝ)) -
      B * (Fintype.card U : ℝ) := by
    dsimp only [F]
    have h1 : A * (((Hsurv ω).card : ℝ) - ((Ebad ω).card : ℝ)) / (D' : ℝ) =
        (A / (D' : ℝ)) * (((Hsurv ω).card : ℝ) - ((Ebad ω).card : ℝ)) := by ring
    have h2 : A * (((Hnext ω).card : ℝ) / (D' : ℝ)) =
        (A / (D' : ℝ)) * ((Hnext ω).card : ℝ) := by ring
    rw [h1, h2]
    have hmono := mul_le_mul_of_nonneg_left (hHnext_card ω) (div_nonneg hA0 hD'_pos_r.le)
    linarith
  exact (hE_F.trans hω).trans hF_le

/-- Recurrence sequence `A_m` tracking the fraction of `|H| / D` matched after `m` nibble steps. -/
noncomputable def pippengerA (k₀ : ℕ) (α η : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => α * (1 - (k₀ : ℝ) * α) + ((1 - α) / (1 + 2 * η)) * pippengerA k₀ α η m

lemma pippengerA_nonneg (k₀ : ℕ) {α η : ℝ} (hα0 : 0 < α) (hαk : (k₀ : ℝ) * α ≤ 1)
    (hα1 : α ≤ 1) (hη0 : 0 < η) (m : ℕ) :
    0 ≤ pippengerA k₀ α η m := by
  induction m with
  | zero => simp [pippengerA]
  | succ m ih =>
    simp only [pippengerA]
    have h1 : 0 ≤ α * (1 - (k₀ : ℝ) * α) := mul_nonneg hα0.le (by linarith)
    have h2 : 0 ≤ (1 - α) / (1 + 2 * η) := div_nonneg (by linarith) (by linarith)
    nlinarith

lemma pippengerA_le_one (k₀ : ℕ) {α η : ℝ} (hα0 : 0 < α) (hαk : (k₀ : ℝ) * α ≤ 1)
    (hα1 : α ≤ 1) (hη0 : 0 < η) (m : ℕ) :
    pippengerA k₀ α η m ≤ 1 := by
  induction m with
  | zero => simp [pippengerA]
  | succ m ih =>
    simp only [pippengerA]
    have hc : α * (1 - (k₀ : ℝ) * α) ≤ α := by
      have : 0 ≤ (k₀ : ℝ) * α ^ 2 := by positivity
      nlinarith
    have hr : (1 - α) / (1 + 2 * η) ≤ 1 - α := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * η)]
      nlinarith
    have hA0 := pippengerA_nonneg k₀ hα0 hαk hα1 hη0 m
    have hr0 : 0 ≤ (1 - α) / (1 + 2 * η) := div_nonneg (by linarith) (by linarith)
    calc α * (1 - (k₀ : ℝ) * α) + ((1 - α) / (1 + 2 * η)) * pippengerA k₀ α η m
        ≤ α + (1 - α) * 1 := by nlinarith
      _ = 1 := by ring

lemma pippengerA_closed_form (k₀ : ℕ) {α η : ℝ} (hα0 : 0 < α) (hη0 : 0 < η) (m : ℕ) :
    let c := α * (1 - (k₀ : ℝ) * α)
    let r := (1 - α) / (1 + 2 * η)
    pippengerA k₀ α η m = (c / (1 - r)) * (1 - r ^ m) := by
  intro c r
  have h1mr : 1 - r ≠ 0 := by
    have : 1 - r = (α + 2 * η) / (1 + 2 * η) := by dsimp only [r]; field_simp; ring
    rw [this]; positivity
  induction m with
  | zero => simp [pippengerA]
  | succ m ih =>
    simp only [pippengerA]
    change c + r * pippengerA k₀ α η m = (c / (1 - r)) * (1 - r ^ (m + 1))
    rw [ih]
    field_simp
    ring

/-- Multi-step Rödl nibble induction on `m` steps. -/
theorem pippenger_nibble_ind (m : ℕ) {k₀ : ℕ} {α η : ℝ}
    (hk₀_ge : 2 ≤ k₀) (hα0 : 0 < α) (hα_ub : 2 * (k₀ : ℝ) * α ≤ 1) (hη0 : 0 < η) :
    ∀ (H : Finset (Finset U)) (D Δ₂ : ℕ) (ρ : ℝ),
      (∀ e ∈ H, e.card = k₀) →
      (1 ≤ D) →
      (∀ v : U, hDeg H v ≤ D) →
      (∀ u v : U, u ≠ v → hCodeg H u v ≤ Δ₂) →
      (((Δ₂ : ℝ) + 1) / (D : ℝ) ≤ ρ) →
      ((2 : ℝ) ^ m * ρ ≤ η / 2) →
      ((2 : ℝ) ^ m * (8 * (k₀ : ℝ) ^ 2 * α * ρ) ≤ 1 / 2) →
      ∃ M : Finset (Finset U), IsHMatching H M ∧
        pippengerA k₀ α η m * ((H.card : ℝ) / (D : ℝ)) -
          pippengerStepConst k₀ η * ((2 : ℝ) ^ m - 1) * ρ * (Fintype.card U : ℝ) ≤
        (M.card : ℝ) := by
  have hk₀_ge2 : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge
  have hαk : (k₀ : ℝ) * α ≤ 1 := by linarith
  have hα1 : α ≤ 1 := by nlinarith
  induction m with
  | zero =>
    intro H _ _ _ _ _ _ _ _ _ _
    refine ⟨∅, ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩, ?_⟩
    simp [pippengerA]
  | succ m ih =>
    intro H D Δ₂ ρ hk₀ hD_pos hD hΔ₂ hρ_bound hρ_eta hρ_codeg
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_bound
    have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hρ_eta0 : ρ ≤ η / 2 := by nlinarith
    have hρ_codeg0 : 8 * (k₀ : ℝ) ^ 2 * α * ρ ≤ 1 / 2 := by
      have : 0 ≤ 8 * (k₀ : ℝ) ^ 2 * α * ρ := by positivity
      nlinarith
    let A := pippengerA k₀ α η m
    let B := pippengerStepConst k₀ η * ((2 : ℝ) ^ m - 1) * (2 * ρ)
    have hA0 := pippengerA_nonneg k₀ hα0 hαk hα1 hη0 m
    have hA1 := pippengerA_le_one k₀ hα0 hαk hα1 hη0 m
    obtain ⟨M₀, H', D', hM₀, hH'_sub, hdisj, hD'_pos, hD', hρ_next, hpot⟩ :=
      pippenger_one_step (B := B) H hk₀_ge hk₀ hD_pos hD hΔ₂ hα0 hα_ub hη0 hρ_bound hρ_eta0 hρ_codeg0 hA0 hA1
    have h2m_eta : (2 : ℝ) ^ m * (2 * ρ) ≤ η / 2 := by
      have : (2 : ℝ) ^ m * (2 * ρ) = (2 : ℝ) ^ (m + 1) * ρ := by rw [pow_succ]; ring
      linarith
    have h2m_codeg : (2 : ℝ) ^ m * (8 * (k₀ : ℝ) ^ 2 * α * (2 * ρ)) ≤ 1 / 2 := by
      have : (2 : ℝ) ^ m * (8 * (k₀ : ℝ) ^ 2 * α * (2 * ρ)) =
          (2 : ℝ) ^ (m + 1) * (8 * (k₀ : ℝ) ^ 2 * α * ρ) := by rw [pow_succ]; ring
      linarith
    obtain ⟨M₁, hM₁, hM₁_card⟩ :=
      ih H' D' Δ₂ (2 * ρ)
        (fun e he => hk₀ e (hH'_sub he))
        hD'_pos hD'
        (fun u v huv => (hCodeg_mono hH'_sub u v).trans (hΔ₂ u v huv))
        hρ_next h2m_eta h2m_codeg
    -- Combine `M₀ ∪ M₁`.
    have hM_disj : Disjoint M₀ M₁ := by
      rw [Finset.disjoint_left]
      intro e he₀ he₁
      have hd := hdisj e he₀ e (hM₁.1 he₁)
      have hne : e.Nonempty := Finset.card_pos.mp (by rw [hk₀ e (hM₀.1 he₀)]; omega)
      obtain ⟨v, hv⟩ := hne
      exact Finset.disjoint_left.mp hd hv hv
    refine ⟨M₀ ∪ M₁, ⟨Finset.union_subset hM₀.1 (hM₁.1.trans hH'_sub), ?_⟩, ?_⟩
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
      · exact hM₀.2 e₁ h1 e₂ h2 hne
      · exact hdisj e₁ h1 e₂ (hM₁.1 h2)
      · exact (hdisj e₂ h2 e₁ (hM₁.1 h1)).symm
      · exact hM₁.2 e₁ h1 e₂ h2 hne
    · rw [Finset.card_union_of_disjoint hM_disj, Nat.cast_add]
      have hB_eq : B + pippengerStepConst k₀ η * ρ =
          pippengerStepConst k₀ η * ((2 : ℝ) ^ (m + 1) - 1) * ρ := by
        dsimp only [B]; rw [pow_succ]; ring
      rw [hB_eq] at hpot
      change pippengerA k₀ α η (m + 1) * ((H.card : ℝ) / (D : ℝ)) -
          pippengerStepConst k₀ η * ((2 : ℝ) ^ (m + 1) - 1) * ρ * (Fintype.card U : ℝ) ≤
        (M₀.card : ℝ) + (M₁.card : ℝ)
      simp only [pippengerA]
      dsimp only [A, B] at hpot
      linarith

/-- **Unconditional Pippenger Hypergraph Matching Theorem:**
For every uniformity `k₀ ≥ 2` and every `δ > 0`, there exists `ρ > 0` such that every `k₀`-uniform
hypergraph `H` on a finite vertex set `U` with max degree `≤ D` (`D ≥ 1`), max codegree `≤ Δ₂`,
and `(Δ₂ + 1) / D ≤ ρ` admits a matching `M ⊆ H` of size
`|M| ≥ (1 - δ) * (|H| / D) - δ * |U|`. -/
theorem pippenger_matching {k₀ : ℕ} (hk₀_ge : 2 ≤ k₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {U : Type*} [Fintype U] [DecidableEq U]
      (H : Finset (Finset U)) (D Δ₂ : ℕ),
      (∀ e ∈ H, e.card = k₀) →
      (1 ≤ D) →
      (∀ v : U, hDeg H v ≤ D) →
      (∀ u v : U, u ≠ v → hCodeg H u v ≤ Δ₂) →
      (((Δ₂ : ℝ) + 1) / (D : ℝ) ≤ ρ) →
      ∃ M : Finset (Finset U), IsHMatching H M ∧
        (1 - δ) * ((H.card : ℝ) / (D : ℝ)) - δ * (Fintype.card U : ℝ) ≤ (M.card : ℝ) := by
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := min (δ / (4 * ((k₀ : ℝ) + 2))) (1 / (4 * (k₀ : ℝ)))
  have hα0 : 0 < α := lt_min (by positivity) (by positivity)
  have hα_ub : 2 * (k₀ : ℝ) * α ≤ 1 := by
    have h1 : α ≤ 1 / (4 * (k₀ : ℝ)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (k₀ : ℝ))
    have h3 : 2 * (k₀ : ℝ) * (1 / (4 * (k₀ : ℝ))) = 1 / 2 := by field_simp; ring
    linarith
  have hα_delta : ((k₀ : ℝ) + 2) * α ≤ δ / 4 := by
    have h1 : α ≤ δ / (4 * ((k₀ : ℝ) + 2)) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (k₀ : ℝ) + 2)
    have h3 : ((k₀ : ℝ) + 2) * (δ / (4 * ((k₀ : ℝ) + 2))) = δ / 4 := by field_simp
    linarith
  let η : ℝ := α ^ 2
  have hη0 : 0 < η := sq_pos_of_pos hα0
  let r : ℝ := (1 - α) / (1 + 2 * η)
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by positivity : (0 : ℝ) < 1 + 2 * η)]
    linarith
  have hr_pos : 0 ≤ r := by
    dsimp only [r]
    have hα_le1 : α ≤ 1 := by
      have : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge
      nlinarith
    exact div_nonneg (by linarith) (by positivity)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 2 by linarith) hr_lt1
  have hAm_ge : 1 - δ ≤ pippengerA k₀ α η m := by
    rw [pippengerA_closed_form k₀ hα0 hη0 m]
    have h1mr : 1 - r = (α + 2 * η) / (1 + 2 * η) := by dsimp only [r]; field_simp; ring
    have hfp : α * (1 - (k₀ : ℝ) * α) / (1 - r) ≥ 1 - δ / 2 := by
      rw [h1mr]
      have hcalc : α * (1 - (k₀ : ℝ) * α) / ((α + 2 * η) / (1 + 2 * η)) =
          (1 - (k₀ : ℝ) * α) * (1 + 2 * α ^ 2) / (1 + 2 * α) := by
        dsimp only [η]; field_simp
      rw [hcalc, ge_iff_le, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + 2 * α)]
      have h1 : (1 - ((k₀ : ℝ) + 2) * α) * (1 + 2 * α) ≤ 1 - (k₀ : ℝ) * α := by
        have : 0 ≤ 2 * ((k₀ : ℝ) + 2) * α ^ 2 := by positivity
        nlinarith
      have h2 : 1 - (k₀ : ℝ) * α ≤ (1 - (k₀ : ℝ) * α) * (1 + 2 * α ^ 2) := by
        have h1mk : 0 ≤ 1 - (k₀ : ℝ) * α := by nlinarith
        nlinarith [sq_nonneg α]
      have h3 : (1 - δ / 2) * (1 + 2 * α) ≤ (1 - ((k₀ : ℝ) + 2) * α) * (1 + 2 * α) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h1mrm : 1 - δ / 2 ≤ 1 - r ^ m := by linarith
    have h1mrm0 : 0 ≤ 1 - r ^ m := by
      have : r ^ m ≤ 1 := pow_le_one₀ hr_pos hr_lt1.le
      linarith
    by_cases hδ2 : δ / 2 ≤ 1
    · have hprod : (1 - δ / 2) * (1 - δ / 2) ≤ (α * (1 - (k₀ : ℝ) * α) / (1 - r)) * (1 - r ^ m) :=
        mul_le_mul hfp h1mrm (by linarith) (by linarith)
      nlinarith [sq_nonneg (δ / 2)]
    · have h0 : 0 ≤ (α * (1 - (k₀ : ℝ) * α) / (1 - r)) * (1 - r ^ m) := by
        have h1 : 0 ≤ α * (1 - (k₀ : ℝ) * α) / (1 - r) :=
          div_nonneg (mul_nonneg hα0.le (by nlinarith)) (by linarith)
        exact mul_nonneg h1 h1mrm0
      linarith
  let Cstep := pippengerStepConst k₀ η
  have hCstep_pos : 0 < Cstep := by unfold Cstep pippengerStepConst; positivity
  let ρ : ℝ := min (min (η / (2 * (2 : ℝ) ^ m)) (1 / (16 * (k₀ : ℝ) ^ 2 * α * (2 : ℝ) ^ m)))
    (δ / (Cstep * (2 : ℝ) ^ m + 1))
  have hρ_pos : 0 < ρ := by
    refine lt_min (lt_min ?_ ?_) ?_ <;> positivity
  refine ⟨ρ, hρ_pos, ?_⟩
  intro U _ _ H D Δ₂ hk₀ hD_pos hD hΔ₂ hρ_bound
  have hρ_eta : (2 : ℝ) ^ m * ρ ≤ η / 2 := by
    have h1 : ρ ≤ η / (2 * (2 : ℝ) ^ m) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 : ℝ) ^ m)
    have h3 : (2 : ℝ) ^ m * (η / (2 * (2 : ℝ) ^ m)) = η / 2 := by field_simp
    linarith
  have hρ_codeg : (2 : ℝ) ^ m * (8 * (k₀ : ℝ) ^ 2 * α * ρ) ≤ 1 / 2 := by
    have h1 : ρ ≤ 1 / (16 * (k₀ : ℝ) ^ 2 * α * (2 : ℝ) ^ m) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 : ℝ) ^ m * (8 * (k₀ : ℝ) ^ 2 * α))
    have h3 : (2 : ℝ) ^ m * (8 * (k₀ : ℝ) ^ 2 * α) * (1 / (16 * (k₀ : ℝ) ^ 2 * α * (2 : ℝ) ^ m)) = 1 / 2 := by
      field_simp; ring
    linarith
  have hρ_err : Cstep * ((2 : ℝ) ^ m - 1) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (Cstep * (2 : ℝ) ^ m + 1) := min_le_right _ _
    have h2 : Cstep * ((2 : ℝ) ^ m - 1) ≤ Cstep * (2 : ℝ) ^ m + 1 := by
      have : 0 ≤ Cstep * 1 := by linarith
      linarith
    calc Cstep * ((2 : ℝ) ^ m - 1) * ρ
        ≤ (Cstep * (2 : ℝ) ^ m + 1) * (δ / (Cstep * (2 : ℝ) ^ m + 1)) := by
          refine mul_le_mul h2 h1 hρ_pos.le (by positivity)
      _ = δ := by field_simp
  obtain ⟨M, hM, hM_card⟩ :=
    pippenger_nibble_ind m hk₀_ge hα0 hα_ub hη0 H D Δ₂ ρ hk₀ hD_pos hD hΔ₂ hρ_bound hρ_eta hρ_codeg
  refine ⟨M, hM, ?_⟩
  have h1 : (1 - δ) * ((H.card : ℝ) / (D : ℝ)) ≤ pippengerA k₀ α η m * ((H.card : ℝ) / (D : ℝ)) :=
    mul_le_mul_of_nonneg_right hAm_ge (by positivity)
  have h2 : Cstep * ((2 : ℝ) ^ m - 1) * ρ * (Fintype.card U : ℝ) ≤ δ * (Fintype.card U : ℝ) :=
    mul_le_mul_of_nonneg_right hρ_err (Nat.cast_nonneg _)
  dsimp only [Cstep] at h2
  linarith

end PippengerMatching

end JSP000098
