import JSP000098.HypergraphMatching
import JSP000098.MixedPacking
import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Bipartite Regularity, Random Edge-Splitting, and Regular `K_3` / `K_4` Packings

This module builds the three deterministic combinatorial bridges from Szemerédi regularity and
Pippenger hypergraph matching to near-full edge-disjoint `K_3` and `K_4` packings:

1. **`BipRegular`** and degree concentration (`bipRegular_bad_deg_subset_le`): in a `γ`-regular
   bipartite pair `(A, B)` of density `p`, every subset `B' ⊆ B` of size `≥ γ |B|` has all but
   `< 2 γ |A|` vertices of `A` seeing `(p ± γ) |B'|` neighbors in `B'`.
2. **Deterministic Regular Edge-Splitting (`exists_regular_edge_splitting`)**: proved
   unconditionally from our finite-product Hoeffding inequality (`prodProb_catCount_abs_ge_le`),
   partitioning the edges of a `BipRegular` pair `(A, B)` of density `d` into pairwise
   edge-disjoint `BipRegular` subgraphs of prescribed densities `w i` (`∑ w i ≤ d`).
3. **Near-Full Regular `K_3` and `K_4` Packing (`regular_tri_packing`, `regular_k4_packing`)**:
   cleans a regular 3-partite or 4-partite graph to an almost-regular small-codegree 3-uniform or
   6-uniform hypergraph and applies `pippenger_matching` to extract `(p - ε₀) s^2` edge-disjoint
   triangles or `K_4`s.
-/

namespace JSP000098

open SimpleGraph

/-! ### Part 1: Bipartite Regularity and Degree Concentration -/

section BipRegular

variable {V : Type*} [DecidableEq V]

/-- Real-valued bipartite regularity: `H` has density `p ± γ` between every subpair `X ⊆ A, Y ⊆ B`
with `|X| ≥ γ |A|` and `|Y| ≥ γ |B|`. -/
def BipRegular (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) (p γ : ℝ) : Prop :=
  ∀ X ⊆ A, ∀ Y ⊆ B,
    γ * (A.card : ℝ) ≤ (X.card : ℝ) →
    γ * (B.card : ℝ) ≤ (Y.card : ℝ) →
    |((H.interedges X Y).card : ℝ) - p * ((X.card : ℝ) * (Y.card : ℝ))| ≤
      γ * ((X.card : ℝ) * (Y.card : ℝ))

lemma bipRegular_symm {H : SimpleGraph V} [DecidableRel H.Adj] {A B : Finset V} {p γ : ℝ}
    (h : BipRegular H A B p γ) : BipRegular H B A p γ := by
  intro Y hY X hX hYc hXc
  have := h X hX Y hY hXc hYc
  have hcomm : (H.interedges Y X).card = (H.interedges X Y).card := by
    haveI : Std.Symm H.Adj := ⟨fun _ _ h => h.symm⟩
    exact Rel.card_interedges_comm (r := H.Adj) Y X
  rw [hcomm, mul_comm (Y.card : ℝ) (X.card : ℝ)]
  exact this

lemma card_interedges_eq_sum_deg (H : SimpleGraph V) [DecidableRel H.Adj] (X Y : Finset V) :
    (H.interedges X Y).card = ∑ u ∈ X, (Y.filter (H.Adj u)).card := by
  have hbi : H.interedges X Y =
      X.biUnion (fun u => (Y.filter (H.Adj u)).map ⟨(u, ·), Prod.mk_right_injective u⟩) :=
    Rel.interedges_eq_biUnion H.Adj
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun u _ => Finset.card_map _)
  · intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, _, h2⟩
    exact hne (congrArg Prod.fst h2).symm

/-- Trimmed subsets of an `ε`-uniform pair of Mathlib's `SimpleGraph.IsUniform` satisfy
`BipRegular` with parameter `2 * ε` and density close to the original pair density. -/
lemma bipRegular_of_isUniform {H : SimpleGraph V} [DecidableRel H.Adj]
    {U U' A B : Finset V} {s : ℕ} {γ : ℝ}
    (huni : H.IsUniform γ U U') (hA : A ⊆ U) (hB : B ⊆ U')
    (hAc : A.card = s) (hBc : B.card = s)
    (hUc : U.card ≤ s + 1) (hU'c : U'.card ≤ s + 1)
    (hs : 1 ≤ s) (hγ0 : 0 < γ) (hγ_half : 2 * γ ≤ 1) :
    BipRegular H A B (H.edgeDensity A B : ℝ) (2 * γ) ∧
    |(H.edgeDensity A B : ℝ) - (H.edgeDensity U U' : ℝ)| ≤ γ := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_le : (U.card : ℝ) ≤ 2 * (s : ℝ) := by
    have : U.card ≤ 2 * s := by omega
    exact_mod_cast this
  have hU'_le : (U'.card : ℝ) ≤ 2 * (s : ℝ) := by
    have : U'.card ≤ 2 * s := by omega
    exact_mod_cast this
  have hAB_close : |(H.edgeDensity A B : ℝ) - (H.edgeDensity U U' : ℝ)| < γ := by
    refine huni hA hB ?_ ?_
    · rw [hAc]; nlinarith
    · rw [hBc]; nlinarith
  refine ⟨?_, hAB_close.le⟩
  intro X hX Y hY hXc hYc
  have hXY_close : |(H.edgeDensity X Y : ℝ) - (H.edgeDensity U U' : ℝ)| < γ := by
    refine huni (hX.trans hA) (hY.trans hB) ?_ ?_
    · rw [hAc] at hXc; nlinarith
    · rw [hBc] at hYc; nlinarith
  have hdiff : |(H.edgeDensity X Y : ℝ) - (H.edgeDensity A B : ℝ)| ≤ 2 * γ := by
    have htri := abs_sub_le (H.edgeDensity X Y : ℝ) (H.edgeDensity U U' : ℝ) (H.edgeDensity A B : ℝ)
    rw [abs_sub_comm (H.edgeDensity U U' : ℝ) (H.edgeDensity A B : ℝ)] at htri
    linarith
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by rw [hAc] at hXc; nlinarith
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by rw [hBc] at hYc; nlinarith
  have hXYpos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hXpos hYpos
  have hdens : (H.edgeDensity X Y : ℝ) * ((X.card : ℝ) * (Y.card : ℝ)) =
      ((H.interedges X Y).card : ℝ) := by
    rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
      Rat.cast_natCast]
    field_simp
  have hmul := mul_le_mul_of_nonneg_right hdiff hXYpos.le
  rw [← abs_of_pos hXYpos, ← abs_mul, sub_mul, hdens, abs_of_pos hXYpos] at hmul
  exact hmul

/-- Degree concentration in a `BipRegular` pair onto any large target subset `B' ⊆ B`. -/
lemma bipRegular_bad_deg_subset_le {H : SimpleGraph V} [DecidableRel H.Adj]
    {A B B' : Finset V} {p γ : ℝ}
    (hreg : BipRegular H A B p γ) (hγ0 : 0 < γ) (hApos : 0 < A.card)
    (hB' : B' ⊆ B) (hB'c : γ * (B.card : ℝ) ≤ (B'.card : ℝ)) :
    ((A.filter (fun u => (p + γ) * (B'.card : ℝ) < ((B'.filter (H.Adj u)).card : ℝ))).card : ℝ) <
      γ * (A.card : ℝ) ∧
    ((A.filter (fun u => ((B'.filter (H.Adj u)).card : ℝ) < (p - γ) * (B'.card : ℝ))).card : ℝ) <
      γ * (A.card : ℝ) := by
  have hApos_r : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
  constructor
  · by_contra hge
    push Not at hge
    set X := A.filter (fun u => (p + γ) * (B'.card : ℝ) < ((B'.filter (H.Adj u)).card : ℝ))
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (mul_pos hγ0 hApos_r) hge
    have hX_ne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hX_pos)
    have hbound := (abs_le.mp (hreg X (Finset.filter_subset _ A) B' hB' hge hB'c)).2
    have hsum : (X.card : ℝ) * ((p + γ) * (B'.card : ℝ)) < ((H.interedges X B').card : ℝ) := by
      rw [card_interedges_eq_sum_deg, Nat.cast_sum]
      calc (X.card : ℝ) * ((p + γ) * (B'.card : ℝ))
          = ∑ _u ∈ X, ((p + γ) * (B'.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ u ∈ X, ((B'.filter (H.Adj u)).card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hX_ne (fun u hu => (Finset.mem_filter.mp hu).2)
    linarith
  · by_contra hge
    push Not at hge
    set X := A.filter (fun u => ((B'.filter (H.Adj u)).card : ℝ) < (p - γ) * (B'.card : ℝ))
    have hX_pos : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le (mul_pos hγ0 hApos_r) hge
    have hX_ne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hX_pos)
    have hbound := (abs_le.mp (hreg X (Finset.filter_subset _ A) B' hB' hge hB'c)).1
    have hsum : ((H.interedges X B').card : ℝ) < (X.card : ℝ) * ((p - γ) * (B'.card : ℝ)) := by
      rw [card_interedges_eq_sum_deg, Nat.cast_sum]
      calc ∑ u ∈ X, ((B'.filter (H.Adj u)).card : ℝ)
          < ∑ _u ∈ X, ((p - γ) * (B'.card : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hX_ne (fun u hu => (Finset.mem_filter.mp hu).2)
        _ = (X.card : ℝ) * ((p - γ) * (B'.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith

lemma bipRegular_bad_deg_total_le {H : SimpleGraph V} [DecidableRel H.Adj]
    {A B B' : Finset V} {p γ : ℝ}
    (hreg : BipRegular H A B p γ) (hγ0 : 0 < γ) (hApos : 0 < A.card)
    (hB' : B' ⊆ B) (hB'c : γ * (B.card : ℝ) ≤ (B'.card : ℝ)) :
    ((A.filter (fun u =>
        ¬ ((p - γ) * (B'.card : ℝ) ≤ ((B'.filter (H.Adj u)).card : ℝ) ∧
           ((B'.filter (H.Adj u)).card : ℝ) ≤ (p + γ) * (B'.card : ℝ)))).card : ℝ) ≤
      2 * γ * (A.card : ℝ) := by
  obtain ⟨hhi, hlo⟩ := bipRegular_bad_deg_subset_le hreg hγ0 hApos hB' hB'c
  have hsub : A.filter (fun u =>
      ¬ ((p - γ) * (B'.card : ℝ) ≤ ((B'.filter (H.Adj u)).card : ℝ) ∧
         ((B'.filter (H.Adj u)).card : ℝ) ≤ (p + γ) * (B'.card : ℝ))) ⊆
      A.filter (fun u => (p + γ) * (B'.card : ℝ) < ((B'.filter (H.Adj u)).card : ℝ)) ∪
      A.filter (fun u => ((B'.filter (H.Adj u)).card : ℝ) < (p - γ) * (B'.card : ℝ)) := by
    intro u hu
    obtain ⟨huA, hnot⟩ := Finset.mem_filter.mp hu
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : ((B'.filter (H.Adj u)).card : ℝ) < (p - γ) * (B'.card : ℝ)
    · exact Or.inr ⟨huA, h1⟩
    · refine Or.inl ⟨huA, ?_⟩
      push Not at h1 hnot
      exact hnot h1
  have hnat : (A.filter (fun u =>
      ¬ ((p - γ) * (B'.card : ℝ) ≤ ((B'.filter (H.Adj u)).card : ℝ) ∧
         ((B'.filter (H.Adj u)).card : ℝ) ≤ (p + γ) * (B'.card : ℝ)))).card ≤
      (A.filter (fun u => (p + γ) * (B'.card : ℝ) < ((B'.filter (H.Adj u)).card : ℝ))).card +
      (A.filter (fun u => ((B'.filter (H.Adj u)).card : ℝ) < (p - γ) * (B'.card : ℝ))).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcast : ((A.filter (fun u =>
      ¬ ((p - γ) * (B'.card : ℝ) ≤ ((B'.filter (H.Adj u)).card : ℝ) ∧
         ((B'.filter (H.Adj u)).card : ℝ) ≤ (p + γ) * (B'.card : ℝ)))).card : ℝ) ≤
      ((A.filter (fun u => (p + γ) * (B'.card : ℝ) < ((B'.filter (H.Adj u)).card : ℝ))).card : ℝ) +
      ((A.filter (fun u => ((B'.filter (H.Adj u)).card : ℝ) < (p - γ) * (B'.card : ℝ))).card : ℝ) := by
    exact_mod_cast hnat
  linarith

end BipRegular

/-! ### Part 2: Deterministic Regular Edge-Splitting via Hoeffding -/

section EdgeSplitting

/-- Bipartite subgraph on `(A, B)` given by edges of `H.interedges A B` mapped to `some i`. -/
private def splitSubgraph {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V)
    (ω : {p : V × V // p ∈ H.interedges A B} → Option ι) (i : ι) : SimpleGraph V where
  Adj x y :=
    (∃ h : (x, y) ∈ H.interedges A B, ω ⟨(x, y), h⟩ = some i) ∨
    (∃ h : (y, x) ∈ H.interedges A B, ω ⟨(y, x), h⟩ = some i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact H.loopless.irrefl x (H.mk_mem_interedges_iff.mp h).2.2
    · exact H.loopless.irrefl x (H.mk_mem_interedges_iff.mp h).2.2⟩

set_option maxHeartbeats 800000 in
/-- **Deterministic Regular Edge-Splitting:**
Any `BipRegular` bipartite graph `(H, A, B)` (`|A| = |B| = s`) of density `d > 0` and regularity `γ`
can be partitioned into pairwise edge-disjoint `BipRegular` subgraphs `sub i` of target densities
`w i` (`∑ w i ≤ d`) and regularity `γ' ≥ 2 γ`, provided `s ≥ (48 + 32 |ι|) / γ'^4 + 1`. -/
theorem exists_regular_edge_splitting {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {A B : Finset V} (hAB : Disjoint A B) {s : ℕ}
    (hAc : A.card = s) (hBc : B.card = s) (hs : 1 ≤ s)
    {d γ γ' : ℝ} (hreg : BipRegular H A B d γ)
    (hd : 0 < d) (hγ0 : 0 < γ) (h2γ : 2 * γ ≤ γ') (hγ'1 : γ' ≤ 1)
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i ≤ d)
    (hs_large : (48 + 32 * (Fintype.card ι : ℝ)) / γ' ^ 4 + 1 ≤ (s : ℝ)) :
    ∃ sub : ι → SimpleGraph V,
      (∀ i, sub i ≤ H) ∧
      (∀ i x y, (sub i).Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) ∧
      (∀ i j, i ≠ j → ∀ x y, ¬ ((sub i).Adj x y ∧ (sub j).Adj x y)) ∧
      (∀ i, @BipRegular V (sub i) (Classical.decRel _) A B (w i) γ') := by
  classical
  have hγ'_pos : 0 < γ' := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  let E := {p : V × V // p ∈ H.interedges A B}
  let q : E → Option ι → ℝ := fun _ c =>
    match c with
    | some i => w i / d
    | none => 1 - (∑ i : ι, w i) / d
  have hq0 : ∀ e c, 0 ≤ q e c := by
    intro _ c
    cases c with
    | none =>
      dsimp only [q]
      have hdiv : (∑ i : ι, w i) / d ≤ 1 := (div_le_one hd).mpr hw_sum
      linarith
    | some i => exact div_nonneg (hw0 i) hd.le
  have hq1 : ∀ e, ∑ c : Option ι, q e c = 1 := by
    intro e
    rw [Fintype.sum_option]
    dsimp only [q]
    rw [← Finset.sum_div]
    ring
  -- Bad event: some `(i, X, Y)` fails `BipRegular` on `(A, B)`.
  let pairs := (Finset.univ : Finset ι) ×ˢ (A.powerset ×ˢ B.powerset)
  let badPair (t : ι × (Finset V × Finset V)) (ω : E → Option ι) : Prop :=
    let i := t.1; let X := t.2.1; let Y := t.2.2
    γ' * (s : ℝ) ≤ (X.card : ℝ) ∧ γ' * (s : ℝ) ≤ (Y.card : ℝ) ∧
    γ' * ((X.card : ℝ) * (Y.card : ℝ)) <
      |((@SimpleGraph.interedges V (splitSubgraph H A B ω i) (Classical.decRel _) X Y).card : ℝ) -
        w i * ((X.card : ℝ) * (Y.card : ℝ))|
  -- Helper: interedges count of `splitSubgraph` on `X ⊆ A, Y ⊆ B` equals categorical indicator sum.
  have hcount_eq : ∀ (ω : E → Option ι) (i : ι) (X Y : Finset V), X ⊆ A → Y ⊆ B →
      ((@SimpleGraph.interedges V (splitSubgraph H A B ω i) (Classical.decRel _) X Y).card : ℝ) =
        ∑ e ∈ Finset.univ.filter (fun e : E => e.1.1 ∈ X ∧ e.1.2 ∈ Y),
          if ω e = some i then (1 : ℝ) else 0 := by
    intro ω i X Y hX hY
    let SXY : Finset E := Finset.univ.filter (fun e : E => e.1.1 ∈ X ∧ e.1.2 ∈ Y)
    have hnat : (@SimpleGraph.interedges V (splitSubgraph H A B ω i) (Classical.decRel _) X Y).card =
        (SXY.filter (fun e => ω e = some i)).card := by
      refine Finset.card_bij (fun p hp =>
        ⟨p, SimpleGraph.interedges_mono H hX hY (by
          letI : DecidableRel (splitSubgraph H A B ω i).Adj := Classical.decRel _
          obtain ⟨hpX, hpY, hadj⟩ := (splitSubgraph H A B ω i).mem_interedges_iff.mp hp
          refine H.mem_interedges_iff.mpr ⟨hpX, hpY, ?_⟩
          rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact (H.mk_mem_interedges_iff.mp h1).2.2
          · exact (H.mk_mem_interedges_iff.mp h2).2.2.symm)⟩) ?_ ?_ ?_
      · intro p hp
        letI : DecidableRel (splitSubgraph H A B ω i).Adj := Classical.decRel _
        obtain ⟨hpX, hpY, hadj⟩ := (splitSubgraph H A B ω i).mem_interedges_iff.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpX, hpY⟩, ?_⟩
        rcases hadj with ⟨h1, hω⟩ | ⟨h2, _⟩
        · exact hω
        · exfalso
          have hp2A : p.2 ∈ A := (H.mk_mem_interedges_iff.mp h2).1
          exact Finset.disjoint_left.mp hAB hp2A (hY hpY)
      · intro p₁ _ p₂ _ h
        exact congrArg Subtype.val h
      · intro e he
        obtain ⟨heS, hω⟩ := Finset.mem_filter.mp he
        obtain ⟨_, heX, heY⟩ := Finset.mem_filter.mp heS
        refine ⟨e.1, ?_, Subtype.ext rfl⟩
        letI : DecidableRel (splitSubgraph H A B ω i).Adj := Classical.decRel _
        exact (splitSubgraph H A B ω i).mem_interedges_iff.mpr ⟨heX, heY, Or.inl ⟨e.2, hω⟩⟩
    rw [hnat]
    simp [SXY]
  -- Bound the probability of each `badPair t`.
  have hbad_single : ∀ t ∈ pairs,
      prodProb q (badPair t) ≤ 2 * Real.exp (- (γ' ^ 4 / 16) * (s : ℝ) ^ 2) := by
    rintro ⟨i, X, Y⟩ ht
    have hX : X ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1
    have hY : Y ⊆ B := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2
    by_cases hsz : γ' * (s : ℝ) ≤ (X.card : ℝ) ∧ γ' * (s : ℝ) ≤ (Y.card : ℝ)
    · obtain ⟨hXc, hYc⟩ := hsz
      let SXY : Finset E := Finset.univ.filter (fun e : E => e.1.1 ∈ X ∧ e.1.2 ∈ Y)
      have hSXY_card : SXY.card = (H.interedges X Y).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          obtain ⟨_, heX, heY⟩ := Finset.mem_filter.mp he
          exact H.mem_interedges_iff.mpr
            ⟨heX, heY, (H.mem_interedges_iff.mp e.2).2.2⟩
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro p hp
          refine ⟨⟨p, SimpleGraph.interedges_mono H hX hY hp⟩, ?_, rfl⟩
          have hp' := H.mem_interedges_iff.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1, hp'.2.1⟩
      -- Regularity of `H` implies `|(w i / d) * |SXY| - w i * |X| |Y|| ≤ (γ' / 2) * |X| |Y|`.
      have hH_reg : |((SXY.card : ℝ)) - d * ((X.card : ℝ) * (Y.card : ℝ))| ≤
          γ * ((X.card : ℝ) * (Y.card : ℝ)) := by
        rw [hSXY_card]
        refine hreg X hX Y hY ?_ ?_
        · rw [hAc]; nlinarith
        · rw [hBc]; nlinarith
      have hwid_le1 : w i / d ≤ 1 :=
        (div_le_one hd).mpr ((Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)).trans hw_sum)
      have hwid_nn : 0 ≤ w i / d := div_nonneg (hw0 i) hd.le
      have hmean_err : |(w i / d) * (SXY.card : ℝ) - w i * ((X.card : ℝ) * (Y.card : ℝ))| ≤
          (γ' / 2) * ((X.card : ℝ) * (Y.card : ℝ)) := by
        have hfac : (w i / d) * (SXY.card : ℝ) - w i * ((X.card : ℝ) * (Y.card : ℝ)) =
            (w i / d) * ((SXY.card : ℝ) - d * ((X.card : ℝ) * (Y.card : ℝ))) := by
          field_simp
        rw [hfac, abs_mul, abs_of_nonneg hwid_nn]
        calc (w i / d) * |(SXY.card : ℝ) - d * ((X.card : ℝ) * (Y.card : ℝ))|
            ≤ 1 * (γ * ((X.card : ℝ) * (Y.card : ℝ))) :=
              mul_le_mul hwid_le1 hH_reg (abs_nonneg _) zero_le_one
          _ ≤ (γ' / 2) * ((X.card : ℝ) * (Y.card : ℝ)) := by
              have : 0 ≤ (X.card : ℝ) * (Y.card : ℝ) := by positivity
              nlinarith
      let thr : ℝ := (γ' / 2) * ((X.card : ℝ) * (Y.card : ℝ))
      have hthr_nn : 0 ≤ thr := by dsimp only [thr]; positivity
      -- If `badPair` holds, then `thr ≤ |count - (w i / d) * |SXY||`.
      have hmono : prodProb q (badPair (i, X, Y)) ≤
          prodProb q (fun ω => thr ≤ |(∑ e ∈ SXY, if ω e = some i then (1 : ℝ) else 0) -
            (w i / d) * (SXY.card : ℝ)|) := by
        refine prodProb_mono hq0 (fun ω hbad => ?_)
        have hlt := hbad.2.2
        rw [hcount_eq ω i X Y hX hY] at hlt
        have htri := abs_sub_le (∑ e ∈ SXY, if ω e = some i then (1 : ℝ) else 0)
          ((w i / d) * (SXY.card : ℝ)) (w i * ((X.card : ℝ) * (Y.card : ℝ)))
        dsimp only [thr]
        linarith
      by_cases hSne : SXY.Nonempty
      · have hhoef := prodProb_catCount_abs_ge_le hq0 hq1 hSne (some i) (p₀ := w i / d)
          (fun _ _ => rfl) hthr_nn
        have hexp_le : -thr ^ 2 / (4 * (SXY.card : ℝ)) ≤ -(γ' ^ 4 / 16) * (s : ℝ) ^ 2 := by
          have hS_pos : (0 : ℝ) < (SXY.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
          have hS_le : (SXY.card : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) := by
            rw [hSXY_card]; exact_mod_cast H.card_interedges_le_mul X Y
          have hXY_ge : γ' ^ 2 * (s : ℝ) ^ 2 ≤ (X.card : ℝ) * (Y.card : ℝ) := by
            have := mul_le_mul hXc hYc (by positivity) (by positivity)
            nlinarith
          have hfrac : (γ' ^ 4 / 16) * (s : ℝ) ^ 2 ≤ thr ^ 2 / (4 * (SXY.card : ℝ)) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (SXY.card : ℝ))]
            dsimp only [thr]
            have h1 : (γ' ^ 4 / 16) * (s : ℝ) ^ 2 * (4 * (SXY.card : ℝ)) ≤
                (γ' ^ 4 / 16) * (s : ℝ) ^ 2 * (4 * ((X.card : ℝ) * (Y.card : ℝ))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h2 : (γ' ^ 4 / 16) * (s : ℝ) ^ 2 * (4 * ((X.card : ℝ) * (Y.card : ℝ))) =
                (γ' ^ 2 / 4) * (γ' ^ 2 * (s : ℝ) ^ 2) * ((X.card : ℝ) * (Y.card : ℝ)) := by ring
            have h3 : (γ' ^ 2 / 4) * (γ' ^ 2 * (s : ℝ) ^ 2) * ((X.card : ℝ) * (Y.card : ℝ)) ≤
                (γ' ^ 2 / 4) * ((X.card : ℝ) * (Y.card : ℝ)) * ((X.card : ℝ) * (Y.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXY_ge (by positivity)) (by positivity)
            have h4 : (γ' ^ 2 / 4) * ((X.card : ℝ) * (Y.card : ℝ)) * ((X.card : ℝ) * (Y.card : ℝ)) =
                ((γ' / 2) * ((X.card : ℝ) * (Y.card : ℝ))) ^ 2 := by ring
            linarith
          rw [neg_div]
          linarith
        calc prodProb q (badPair (i, X, Y))
            ≤ 2 * Real.exp (-thr ^ 2 / (4 * (SXY.card : ℝ))) := hmono.trans hhoef
          _ ≤ 2 * Real.exp (-(γ' ^ 4 / 16) * (s : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        have hzero : prodProb q (fun ω => thr ≤ |(∑ e ∈ SXY, if ω e = some i then (1 : ℝ) else 0) -
            (w i / d) * (SXY.card : ℝ)|) = 0 := by
          unfold prodProb prodExpect
          refine Finset.sum_eq_zero (fun ω _ => ?_)
          have hthr_pos : 0 < thr := by
            dsimp only [thr]
            have hXp : (0 : ℝ) < (X.card : ℝ) := by nlinarith
            have hYp : (0 : ℝ) < (Y.card : ℝ) := by nlinarith
            positivity
          simp [hSne, not_le.mpr hthr_pos]
        calc prodProb q (badPair (i, X, Y)) ≤ 0 := hmono.trans_eq hzero
          _ ≤ 2 * Real.exp (-(γ' ^ 4 / 16) * (s : ℝ) ^ 2) := by positivity
    · have hzero : prodProb q (badPair (i, X, Y)) = 0 := by
        unfold prodProb prodExpect
        refine Finset.sum_eq_zero (fun ω _ => ?_)
        have hnot : ¬ badPair (i, X, Y) ω := fun hb => hsz ⟨hb.1, hb.2.1⟩
        simp [hnot]
      rw [hzero]; positivity
  -- Union bound over `pairs`: total failure probability `< 1`.
  have hprob_lt1 : prodProb q (fun ω => ∃ t ∈ pairs, badPair t ω) < 1 := by
    have hsum_le : prodProb q (fun ω => ∃ t ∈ pairs, badPair t ω) ≤
        (pairs.card : ℝ) * (2 * Real.exp (-(γ' ^ 4 / 16) * (s : ℝ) ^ 2)) := by
      calc prodProb q (fun ω => ∃ t ∈ pairs, badPair t ω)
          ≤ ∑ t ∈ pairs, prodProb q (badPair t) := prodProb_exists_le_sum hq0 pairs badPair
        _ ≤ ∑ _t ∈ pairs, (2 * Real.exp (-(γ' ^ 4 / 16) * (s : ℝ) ^ 2)) :=
            Finset.sum_le_sum hbad_single
        _ = (pairs.card : ℝ) * (2 * Real.exp (-(γ' ^ 4 / 16) * (s : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hpairs_card : (pairs.card : ℝ) = (Fintype.card ι : ℝ) * (2 : ℝ) ^ (2 * s) := by
      have hc : pairs.card = Fintype.card ι * 2 ^ (2 * s) := by
        dsimp only [pairs]
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_powerset,
          Finset.card_powerset, hAc, hBc, ← pow_add, show s + s = 2 * s by omega]
      rw [hc]; push_cast; rfl
    have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hpow2 : (2 : ℝ) ^ (2 * s) ≤ Real.exp (2 * (s : ℝ)) := by
      have h1 : (2 : ℝ) ^ (2 * s) ≤ (Real.exp 1) ^ (2 * s) :=
        pow_le_pow_left₀ (by norm_num) h2_le_exp (2 * s)
      have h2 : (Real.exp (1 : ℝ)) ^ (2 * s) = Real.exp (((2 * s : ℕ) : ℝ) * (1 : ℝ)) :=
        (Real.exp_natCast_mul (2 * s) (1 : ℝ)).symm
      have h3 : ((2 * s : ℕ) : ℝ) * (1 : ℝ) = 2 * (s : ℝ) := by push_cast; ring
      rw [h2, h3] at h1
      exact h1
    have hprod_bound : (pairs.card : ℝ) * (2 * Real.exp (-(γ' ^ 4 / 16) * (s : ℝ) ^ 2)) ≤
        2 * (Fintype.card ι : ℝ) * Real.exp (2 * (s : ℝ) - (γ' ^ 4 / 16) * (s : ℝ) ^ 2) := by
      rw [hpairs_card]
      calc (Fintype.card ι : ℝ) * (2 : ℝ) ^ (2 * s) * (2 * Real.exp (-(γ' ^ 4 / 16) * (s : ℝ) ^ 2))
          ≤ (Fintype.card ι : ℝ) * Real.exp (2 * (s : ℝ)) *
              (2 * Real.exp (-(γ' ^ 4 / 16) * (s : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hpow2 (Nat.cast_nonneg _)
        _ = 2 * (Fintype.card ι : ℝ) *
              (Real.exp (2 * (s : ℝ)) * Real.exp (-(γ' ^ 4 / 16) * (s : ℝ) ^ 2)) := by ring
        _ = 2 * (Fintype.card ι : ℝ) * Real.exp (2 * (s : ℝ) - (γ' ^ 4 / 16) * (s : ℝ) ^ 2) := by
            rw [← Real.exp_add]; congr 2; ring
    have hexp_gap : 2 * (Fintype.card ι : ℝ) + 1 ≤ (γ' ^ 4 / 16) * (s : ℝ) ^ 2 - 2 * (s : ℝ) := by
      have h1 : 48 + 32 * (Fintype.card ι : ℝ) ≤ γ' ^ 4 * (s : ℝ) := by
        have h' : (48 + 32 * (Fintype.card ι : ℝ)) / γ' ^ 4 ≤ (s : ℝ) := by linarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < γ' ^ 4)] at h'
        linarith
      have h2 : 2 * (Fintype.card ι : ℝ) + 1 ≤ (γ' ^ 4 / 16) * (s : ℝ) - 2 := by linarith
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      nlinarith
    have hfinal : 2 * (Fintype.card ι : ℝ) *
        Real.exp (2 * (s : ℝ) - (γ' ^ 4 / 16) * (s : ℝ) ^ 2) < 1 := by
      have hexp_gt : 2 * (Fintype.card ι : ℝ) + 1 <
          Real.exp ((γ' ^ 4 / 16) * (s : ℝ) ^ 2 - 2 * (s : ℝ)) := by
        have h1 := Real.add_one_le_exp ((γ' ^ 4 / 16) * (s : ℝ) ^ 2 - 2 * (s : ℝ))
        linarith
      have hneg_eq : Real.exp (2 * (s : ℝ) - (γ' ^ 4 / 16) * (s : ℝ) ^ 2) =
          (Real.exp ((γ' ^ 4 / 16) * (s : ℝ) ^ 2 - 2 * (s : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg_eq, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      linarith
    linarith
  obtain ⟨ω, hω⟩ := exists_not_of_prodProb_lt_one hq0 hq1 _ hprob_lt1
  push Not at hω
  refine ⟨fun i => splitSubgraph H A B ω i, ?_, ?_, ?_, ?_⟩
  · intro i x y hxy
    rcases hxy with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact (H.mk_mem_interedges_iff.mp h1).2.2
    · exact (H.mk_mem_interedges_iff.mp h2).2.2.symm
  · intro i x y hxy
    rcases hxy with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl ⟨(H.mk_mem_interedges_iff.mp h1).1,
        (H.mk_mem_interedges_iff.mp h1).2.1⟩
    · exact Or.inr ⟨(H.mk_mem_interedges_iff.mp h2).2.1,
        (H.mk_mem_interedges_iff.mp h2).1⟩
  · intro i j hij x y ⟨h1, h2⟩
    rcases h1 with ⟨ha1, hω1⟩ | ⟨hb1, hω1⟩ <;> rcases h2 with ⟨ha2, hω2⟩ | ⟨hb2, hω2⟩
    · have : (some i : Option ι) = some j := hω1.symm.trans hω2
      exact hij (Option.some.inj this)
    · exact Finset.disjoint_left.mp hAB (H.mk_mem_interedges_iff.mp ha1).1
        (H.mk_mem_interedges_iff.mp hb2).2.1
    · exact Finset.disjoint_left.mp hAB (H.mk_mem_interedges_iff.mp ha2).1
        (H.mk_mem_interedges_iff.mp hb1).2.1
    · have : (some i : Option ι) = some j := hω1.symm.trans hω2
      exact hij (Option.some.inj this)
  · intro i X hX Y hY hXc hYc
    have ht : (i, X, Y) ∈ pairs := Finset.mem_product.mpr
      ⟨Finset.mem_univ i, Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hX, Finset.mem_powerset.mpr hY⟩⟩
    have hnb := hω (i, X, Y) ht
    dsimp only [badPair] at hnb
    rw [hAc] at hXc; rw [hBc] at hYc
    by_contra hgt
    push Not at hgt
    exact hnb ⟨hXc, hYc, hgt⟩

end EdgeSplitting

/-! ### Part 3: Regular 3-Partite Triangle Packing and 4-Partite `K_4` Packing -/

section MultipartiteRegularPacking

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two finsets of size `≥ 2` with the same `cliqueEdgeFinset` are equal. -/
lemma cliqueEdgeFinset_inj_of_card_ge_two {C₁ C₂ : Finset V}
    (h1 : 2 ≤ C₁.card) (h2 : 2 ≤ C₂.card)
    (heq : cliqueEdgeFinset C₁ = cliqueEdgeFinset C₂) : C₁ = C₂ := by
  ext x
  constructor
  · intro hx
    have her : 0 < (C₁.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp her
    obtain ⟨hyx, hyC₁⟩ := Finset.mem_erase.mp hy
    have he : s(x, y) ∈ cliqueEdgeFinset C₁ :=
      mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hyx.symm, hx, hyC₁⟩)
    rw [heq] at he
    exact (edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp he)).2.1
  · intro hx
    have her : 0 < (C₂.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp her
    obtain ⟨hyx, hyC₂⟩ := Finset.mem_erase.mp hy
    have he : s(x, y) ∈ cliqueEdgeFinset C₂ :=
      mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hyx.symm, hx, hyC₂⟩)
    rw [← heq] at he
    exact (edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp he)).2.1

/-- Uniqueness of endpoints when matching an edge across pairwise disjoint vertex parts. -/
lemma sym2_eq_disjoint_parts {r : ℕ} {W : Fin r → Finset V}
    (hW : ∀ i j : Fin r, i ≠ j → Disjoint (W i) (W j))
    {i j i' j' : Fin r} {x y a b : V}
    (hx : x ∈ W i) (hy : y ∈ W j) (ha : a ∈ W i') (hb : b ∈ W j')
    (heq : s(x, y) = s(a, b)) :
    (i = i' ∧ j = j' ∧ x = a ∧ y = b) ∨ (i = j' ∧ j = i' ∧ x = b ∧ y = a) := by
  have hpart : ∀ {u : V} {p q : Fin r}, u ∈ W p → u ∈ W q → p = q := by
    intro u p q hp hq
    by_contra hne
    exact Finset.disjoint_left.mp (hW p q hne) hp hq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hpart hx ha, hpart hy hb, rfl, rfl⟩
  · exact Or.inr ⟨hpart hx hb, hpart hy ha, rfl, rfl⟩

/-- Unique third index in `Fin 3` different from `i` and `j`. -/
private def other3 (i j : Fin 3) : Fin 3 :=
  if 0 ≠ i ∧ 0 ≠ j then 0 else if 1 ≠ i ∧ 1 ≠ j then 1 else 2

private lemma other3_spec (i j : Fin 3) (hij : i ≠ j) :
    other3 i j ≠ i ∧ other3 i j ≠ j ∧ ∀ k : Fin 3, k = i ∨ k = j ∨ k = other3 i j := by
  revert i j hij; decide

private lemma other3_comm (i j : Fin 3) (hij : i ≠ j) : other3 j i = other3 i j := by
  revert i j hij; decide

private lemma fin3_ne_cases (i j : Fin 3) (hij : i ≠ j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  revert i j hij; decide

/-- First remaining index in `Fin 4` different from `i` and `j`. -/
private def other4a (i j : Fin 4) : Fin 4 :=
  if 0 ≠ i ∧ 0 ≠ j then 0 else if 1 ≠ i ∧ 1 ≠ j then 1 else 2

/-- Second remaining index in `Fin 4` different from `i`, `j`, and `other4a i j`. -/
private def other4b (i j : Fin 4) : Fin 4 :=
  if 3 ≠ i ∧ 3 ≠ j then 3 else if 2 ≠ i ∧ 2 ≠ j then 2 else 1

private lemma other4_spec (i j : Fin 4) (hij : i ≠ j) :
    other4a i j ≠ i ∧ other4a i j ≠ j ∧
    other4b i j ≠ i ∧ other4b i j ≠ j ∧
    other4a i j ≠ other4b i j ∧
    ∀ k : Fin 4, k = i ∨ k = j ∨ k = other4a i j ∨ k = other4b i j := by
  revert i j hij; decide

private lemma fin4_ne_cases (i j : Fin 4) (hij : i ≠ j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
  revert i j hij; decide

/-- Explicit regularity threshold for `regular_tri_packing` uniform over all densities `p ∈ [τ, 1]`. -/
noncomputable def triRegEps (τ ε₀ : ℝ) : ℝ :=
  min (min (τ ^ 2 / 40) (τ / 20)) (min (ε₀ * τ ^ 2 / 200) (1 / 20))

lemma triRegEps_pos {τ ε₀ : ℝ} (hτ0 : 0 < τ) (hε₀ : 0 < ε₀) : 0 < triRegEps τ ε₀ := by
  unfold triRegEps; exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))

/-- Explicit regularity threshold for `regular_k4_packing` uniform over all densities `p ∈ [τ, 1]`. -/
noncomputable def k4RegEps (τ ε₀ : ℝ) : ℝ :=
  min (min (τ ^ 5 / 200) (τ ^ 2 / 40)) (min (ε₀ * τ ^ 5 / 1000) (1 / 40))

lemma k4RegEps_pos {τ ε₀ : ℝ} (hτ0 : 0 < τ) (hε₀ : 0 < ε₀) : 0 < k4RegEps τ ε₀ := by
  unfold k4RegEps; exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))

set_option maxHeartbeats 1200000 in
/-- **Near-Full Regular 3-Partite Triangle Packing (Uniform in `p ∈ [τ, 1]`):**
For every `τ > 0` and `ε₀ > 0`, there exists `S₀ : ℕ` such that any 3-partite graph `H` on three
pairwise disjoint `s`-sets (`s ≥ S₀`) whose pairs are `BipRegular` with density `p ∈ [τ, 1]` and
regularity `γ ∈ (0, triRegEps τ ε₀]` admits a family `𝒯 ⊆ triFinset H` of pairwise edge-disjoint
triangles with `(p - ε₀) * s^2 ≤ 𝒯.card`. -/
theorem regular_tri_packing {τ ε₀ : ℝ} (hτ0 : 0 < τ) (hε₀ : 0 < ε₀) :
    ∃ S₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (H : SimpleGraph V) [DecidableRel H.Adj]
      {s : ℕ} (W : Fin 3 → Finset V),
      S₀ ≤ s →
      (∀ i j : Fin 3, i ≠ j → Disjoint (W i) (W j)) →
      (∀ i : Fin 3, (W i).card = s) →
      ∀ {p γ : ℝ}, τ ≤ p → p ≤ 1 → 0 < γ → γ ≤ triRegEps τ ε₀ →
      (∀ i j : Fin 3, i ≠ j → BipRegular H (W i) (W j) p γ) →
      ∃ 𝒯 : Finset (Finset V),
        𝒯 ⊆ triFinset H ∧
        (∀ T₁ ∈ 𝒯, ∀ T₂ ∈ 𝒯, T₁ ≠ T₂ → Disjoint (cliqueEdgeFinset T₁) (cliqueEdgeFinset T₂)) ∧
        (p - ε₀) * (s : ℝ) ^ 2 ≤ (𝒯.card : ℝ) := by
  let δ : ℝ := min (ε₀ / 16) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨ρ, hρ0, hpip⟩ := pippenger_matching (k₀ := 3) (by omega) hδ0
  let S₀ : ℕ := max 2 (max (Nat.ceil (4 / (ρ * τ ^ 2)) + 1) (Nat.ceil (32 / (ε₀ * τ ^ 2)) + 1))
  refine ⟨S₀, ?_⟩
  intro V _ _ H _ s W hs_ge hW_disj hW_card p γ hτp hp1 hγ0 hγ_le hreg
  classical
  have hp0 : 0 < p := lt_of_lt_of_le hτ0 hτp
  have hτ2_le_p2 : τ ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hτ0.le hτp 2
  have hs_pos : 0 < s := by omega
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hγ_p2 : γ ≤ p ^ 2 / 40 := by
    have h1 : γ ≤ τ ^ 2 / 40 := hγ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hγ_p : γ ≤ p / 20 := by
    have h1 : γ ≤ τ / 20 := hγ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hγ_eps : γ ≤ ε₀ * p ^ 2 / 200 := by
    have h1 : γ ≤ ε₀ * τ ^ 2 / 200 := hγ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ε₀ * τ ^ 2 / 200 ≤ ε₀ * p ^ 2 / 200 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ2_le_p2 hε₀.le) (by norm_num)
    exact h1.trans h2
  have hγ_20 : γ ≤ 1 / 20 := hγ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ_le1 : γ ≤ 1 := by linarith
  -- Step 1: Good vertices `GV i ⊆ W i`.
  let GV (i : Fin 3) : Finset V :=
    (W i).filter (fun u => ∀ j : Fin 3, j ≠ i →
      (p - γ) * (s : ℝ) ≤ (((W j).filter (H.Adj u)).card : ℝ) ∧
      (((W j).filter (H.Adj u)).card : ℝ) ≤ (p + γ) * (s : ℝ))
  have hGV_sub : ∀ i, GV i ⊆ W i := fun i => Finset.filter_subset _ _
  have hbadV_card : ∀ i : Fin 3, (((W i) \ GV i).card : ℝ) ≤ 4 * γ * (s : ℝ) := by
    intro i
    let badj (j : Fin 3) : Finset V :=
      (W i).filter (fun u => ¬ ((p - γ) * (s : ℝ) ≤ (((W j).filter (H.Adj u)).card : ℝ) ∧
        (((W j).filter (H.Adj u)).card : ℝ) ≤ (p + γ) * (s : ℝ)))
    have hsub : (W i) \ GV i ⊆ (Finset.univ.erase i).biUnion badj := by
      intro u hu
      obtain ⟨huW, hnot⟩ := Finset.mem_sdiff.mp hu
      have hnot' : ¬ ∀ j : Fin 3, j ≠ i →
          (p - γ) * (s : ℝ) ≤ (((W j).filter (H.Adj u)).card : ℝ) ∧
          (((W j).filter (H.Adj u)).card : ℝ) ≤ (p + γ) * (s : ℝ) :=
        fun hall => hnot (Finset.mem_filter.mpr ⟨huW, hall⟩)
      push Not at hnot'
      obtain ⟨j, hji, hbad⟩ := hnot'
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        Finset.mem_filter.mpr ⟨huW, fun h => not_lt.mpr h.2 (hbad h.1)⟩⟩
    have hcard_nat : ((W i) \ GV i).card ≤ ∑ j ∈ Finset.univ.erase i, (badj j).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcard_r : (((W i) \ GV i).card : ℝ) ≤ ∑ j ∈ Finset.univ.erase i, ((badj j).card : ℝ) := by
      exact_mod_cast hcard_nat
    have heach : ∀ j ∈ Finset.univ.erase i, ((badj j).card : ℝ) ≤ 2 * γ * (s : ℝ) := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hbd := bipRegular_bad_deg_total_le (hreg i j hji.symm) hγ0
        (by rw [hW_card i]; exact hs_pos) (Finset.Subset.refl (W j))
        (by rw [hW_card j]; nlinarith)
      rw [hW_card i, hW_card j] at hbd
      exact hbd
    calc (((W i) \ GV i).card : ℝ)
        ≤ ∑ _j ∈ Finset.univ.erase i, (2 * γ * (s : ℝ)) :=
          hcard_r.trans (Finset.sum_le_sum heach)
      _ = 4 * γ * (s : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          norm_num; ring
  -- Step 2: Good edges `Ue : Finset (Sym2 V)`.
  let isGoodOrdered (i j : Fin 3) (u v : V) : Prop :=
    i ≠ j ∧ u ∈ GV i ∧ v ∈ GV j ∧ H.Adj u v ∧
    (p ^ 2 - 3 * γ) * (s : ℝ) ≤ (((W (other3 i j)).filter (fun w => H.Adj u w ∧ H.Adj v w)).card : ℝ) ∧
    (((W (other3 i j)).filter (fun w => H.Adj u w ∧ H.Adj v w)).card : ℝ) ≤ (p ^ 2 + 3 * γ) * (s : ℝ)
  have hgoodOrd_symm : ∀ {i j u v}, isGoodOrdered i j u v → isGoodOrdered j i v u := by
    intro i j u v ⟨hij, hu, hv, hadj, hlo, hhi⟩
    have ho : other3 j i = other3 i j := other3_comm i j hij
    have hset : (W (other3 j i)).filter (fun w => H.Adj v w ∧ H.Adj u w) =
        (W (other3 i j)).filter (fun w => H.Adj u w ∧ H.Adj v w) := by
      rw [ho]; ext w; simp only [Finset.mem_filter]; tauto
    refine ⟨hij.symm, hv, hu, hadj.symm, ?_, ?_⟩ <;> rw [hset] <;> assumption
  let pairEdges (i j : Fin 3) : Finset (Sym2 V) :=
    ((W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2)).image (fun uv => s(uv.1, uv.2))
  let Ue : Finset (Sym2 V) :=
    pairEdges 0 1 ∪ pairEdges 1 2 ∪ pairEdges 0 2
  have hmem_Ue_iff : ∀ {i j : Fin 3} {u v : V}, i ≠ j → u ∈ W i → v ∈ W j →
      (s(u, v) ∈ Ue ↔ isGoodOrdered i j u v) := by
    intro i j u v hij hu hv
    have hmem_pe : ∀ (a b : Fin 3), a ≠ b →
        (s(u, v) ∈ pairEdges a b ↔ (i = a ∧ j = b ∧ isGoodOrdered i j u v) ∨
          (i = b ∧ j = a ∧ isGoodOrdered i j u v)) := by
      intro a b hab
      simp only [pairEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨x, y, ⟨⟨hx, hy⟩, hgood⟩, heq⟩
        rcases sym2_eq_disjoint_parts hW_disj hx hy hu hv heq with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, hgood⟩
        · exact Or.inr ⟨rfl, rfl, hgoodOrd_symm hgood⟩
      · rintro (⟨rfl, rfl, hgood⟩ | ⟨rfl, rfl, hgood⟩)
        · exact ⟨u, v, ⟨⟨hu, hv⟩, hgood⟩, rfl⟩
        · exact ⟨v, u, ⟨⟨hv, hu⟩, hgoodOrd_symm hgood⟩, Sym2.eq_swap⟩
    simp only [Ue, Finset.mem_union, hmem_pe 0 1 (by decide), hmem_pe 1 2 (by decide),
      hmem_pe 0 2 (by decide)]
    rcases fin3_ne_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp
  -- Bad-edge degree per good vertex `u ∈ GV i` to another part `W j`: `< 6 * γ * s`.
  have hbad_edge_deg : ∀ (i j : Fin 3), i ≠ j → ∀ u ∈ GV i,
      ((((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue)).card : ℝ)) ≤ 6 * γ * (s : ℝ) := by
    intro i j hij u hu
    let k := other3 i j
    obtain ⟨hki, hkj, _⟩ := other3_spec i j hij
    have huW : u ∈ W i := hGV_sub i hu
    have hu_deg_k := (Finset.mem_filter.mp hu).2 k hki
    let Bk : Finset V := (W k).filter (H.Adj u)
    have hBk_sub : Bk ⊆ W k := Finset.filter_subset _ _
    have hBk_card_lo : (p - γ) * (s : ℝ) ≤ (Bk.card : ℝ) := hu_deg_k.1
    have hBk_card_hi : (Bk.card : ℝ) ≤ (p + γ) * (s : ℝ) := hu_deg_k.2
    have hBk_ge_γ : γ * ((W k).card : ℝ) ≤ (Bk.card : ℝ) := by
      rw [hW_card k]; nlinarith
    have hbd_Bk := bipRegular_bad_deg_total_le (hreg j k hkj.symm) hγ0
      (by rw [hW_card j]; exact hs_pos) hBk_sub hBk_ge_γ
    rw [hW_card j] at hbd_Bk
    let bad1 := (W j) \ GV j
    let bad2 := (W j).filter (fun v => ¬ ((p - γ) * (Bk.card : ℝ) ≤ (((Bk).filter (H.Adj v)).card : ℝ) ∧
        (((Bk).filter (H.Adj v)).card : ℝ) ≤ (p + γ) * (Bk.card : ℝ)))
    have hsub : (W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue) ⊆ bad1 ∪ bad2 := by
      intro v hv
      obtain ⟨hvW, hadj, hnotUe⟩ := Finset.mem_filter.mp hv
      rw [Finset.mem_union]
      by_cases hvG : v ∈ GV j
      · right
        refine Finset.mem_filter.mpr ⟨hvW, fun hgood_v => hnotUe ?_⟩
        rw [hmem_Ue_iff hij huW hvW]
        have hcommon_eq : (W k).filter (fun w => H.Adj u w ∧ H.Adj v w) = Bk.filter (H.Adj v) := by
          ext w; simp only [Bk, Finset.mem_filter]; tauto
        refine ⟨hij, hu, hvG, hadj, ?_, ?_⟩
        · change (p ^ 2 - 3 * γ) * (s : ℝ) ≤ (((W k).filter (fun w => H.Adj u w ∧ H.Adj v w)).card : ℝ)
          rw [hcommon_eq]
          have h1 : (p - γ) * ((p - γ) * (s : ℝ)) ≤ (p - γ) * (Bk.card : ℝ) :=
            mul_le_mul_of_nonneg_left hBk_card_lo (by linarith)
          have h2 : (p ^ 2 - 3 * γ) * (s : ℝ) ≤ (p - γ) * ((p - γ) * (s : ℝ)) := by
            have : (p - γ) * (p - γ) - (p ^ 2 - 3 * γ) = γ * (3 - 2 * p + γ) := by ring
            nlinarith
          linarith [hgood_v.1]
        · change (((W k).filter (fun w => H.Adj u w ∧ H.Adj v w)).card : ℝ) ≤ (p ^ 2 + 3 * γ) * (s : ℝ)
          rw [hcommon_eq]
          have h1 : (p + γ) * (Bk.card : ℝ) ≤ (p + γ) * ((p + γ) * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left hBk_card_hi (by linarith)
          have h2 : (p + γ) * ((p + γ) * (s : ℝ)) ≤ (p ^ 2 + 3 * γ) * (s : ℝ) := by
            have : (p ^ 2 + 3 * γ) - (p + γ) * (p + γ) = γ * (3 - 2 * p - γ) := by ring
            nlinarith
          linarith [hgood_v.2]
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hvW, hvG⟩)
    have hnat : ((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue)).card ≤ bad1.card + bad2.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcast : (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue)).card : ℝ) ≤
        (bad1.card : ℝ) + (bad2.card : ℝ) := by exact_mod_cast hnat
    linarith [hbadV_card j, hbd_Bk]
  -- Cardinality bounds on `Ue`: `3 * (p - 11 * γ) * s^2 ≤ |Ue| ≤ 3 * (p + γ) * s^2`.
  have hpe_card : ∀ (i j : Fin 3), i ≠ j →
      (p - 11 * γ) * (s : ℝ) ^ 2 ≤ ((pairEdges i j).card : ℝ) ∧
      ((pairEdges i j).card : ℝ) ≤ (p + γ) * (s : ℝ) ^ 2 := by
    intro i j hij
    have hinj : Set.InjOn (fun uv : V × V => s(uv.1, uv.2))
        (((W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2)) : Set (V × V)) := by
      rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have h1' := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
      have h2' := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
      rcases sym2_eq_disjoint_parts hW_disj h1'.1 h1'.2 h2'.1 h2'.2 heq with
        ⟨_, _, rfl, rfl⟩ | ⟨hji, _, _, _⟩
      · rfl
      · exact (hij hji).elim
    have hcard_eq : (pairEdges i j).card =
        ((W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2)).card :=
      Finset.card_image_of_injOn hinj
    constructor
    · have hge_sum : ∑ u ∈ GV i, (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card) ≤
          ((W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2)).card := by
        let big := (GV i).biUnion (fun u =>
          ((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).map ⟨(u, ·), Prod.mk_right_injective u⟩)
        have hsub : big ⊆ (W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2) := by
          intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨u, huG, hp'⟩
          rcases Finset.mem_map.mp hp' with ⟨v, hv, rfl⟩
          obtain ⟨hvW, _, hvUe⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hGV_sub i huG, hvW⟩,
            (hmem_Ue_iff hij (hGV_sub i huG) hvW).mp hvUe⟩
        calc ∑ u ∈ GV i, (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card)
            = big.card := by
              rw [Finset.card_biUnion]
              · refine Finset.sum_congr rfl (fun u _ => (Finset.card_map _).symm)
              · intro u₁ _ u₂ _ hne
                rw [Function.onFun, Finset.disjoint_left]
                intro p hp₁ hp₂
                rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
                rcases Finset.mem_map.mp hp₂ with ⟨_, _, h2⟩
                exact hne (congrArg Prod.fst h2).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hterm : ∀ u ∈ GV i, (p - 7 * γ) * (s : ℝ) ≤
          (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card : ℝ) := by
        intro u huG
        have hdeg_lo := ((Finset.mem_filter.mp huG).2 j hij.symm).1
        have hsplit : ((W j).filter (H.Adj u)).card =
            ((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card +
            ((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          · rw [Finset.disjoint_left]; intro v h1 h2
            exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
        have hsplit_r : (((W j).filter (H.Adj u)).card : ℝ) =
            (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card : ℝ) +
            (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue)).card : ℝ) := by exact_mod_cast hsplit
        linarith [hbad_edge_deg i j hij u huG]
      have hGV_lo : (1 - 4 * γ) * (s : ℝ) ≤ ((GV i).card : ℝ) := by
        have hsum : (GV i).card + ((W i) \ GV i).card = s := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (hGV_sub i), hW_card i]
        have hsum_r : ((GV i).card : ℝ) + (((W i) \ GV i).card : ℝ) = (s : ℝ) := by exact_mod_cast hsum
        linarith [hbadV_card i]
      have hge_r : (∑ u ∈ GV i, (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card : ℝ)) ≤
          ((pairEdges i j).card : ℝ) := by
        rw [hcard_eq]; exact_mod_cast hge_sum
      have hsum_ge : ((GV i).card : ℝ) * ((p - 7 * γ) * (s : ℝ)) ≤
          ∑ u ∈ GV i, (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card : ℝ) := by
        calc ((GV i).card : ℝ) * ((p - 7 * γ) * (s : ℝ))
            = ∑ _u ∈ GV i, ((p - 7 * γ) * (s : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum hterm
      have hmul : (p - 11 * γ) * (s : ℝ) ^ 2 ≤ ((1 - 4 * γ) * (s : ℝ)) * ((p - 7 * γ) * (s : ℝ)) := by
        have h1 : (p - 11 * γ) ≤ (1 - 4 * γ) * (p - 7 * γ) := by
          have : (1 - 4 * γ) * (p - 7 * γ) - (p - 11 * γ) = 4 * γ * (1 - p + 7 * γ) := by ring
          nlinarith
        nlinarith [sq_nonneg (s : ℝ)]
      have hmul2 : ((1 - 4 * γ) * (s : ℝ)) * ((p - 7 * γ) * (s : ℝ)) ≤
          ((GV i).card : ℝ) * ((p - 7 * γ) * (s : ℝ)) :=
        mul_le_mul_of_nonneg_right hGV_lo (by nlinarith)
      linarith
    · rw [hcard_eq]
      have hsub : (W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2) ⊆ H.interedges (W i) (W j) := by
        intro uv huv
        obtain ⟨hprod, hgood⟩ := Finset.mem_filter.mp huv
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp hprod
        exact H.mem_interedges_iff.mpr ⟨hu, hv, hgood.2.2.2.1⟩
      have hle_inter : (((W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2)).card : ℝ) ≤
          ((H.interedges (W i) (W j)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have hbd := (abs_le.mp (hreg i j hij (W i) (Finset.Subset.refl _) (W j) (Finset.Subset.refl _)
        (by rw [hW_card i]; nlinarith) (by rw [hW_card j]; nlinarith))).2
      rw [hW_card i, hW_card j] at hbd
      nlinarith
  have hpe_disj : ∀ (a b c d : Fin 3), a < b → c < d → (a, b) ≠ (c, d) →
      Disjoint (pairEdges a b) (pairEdges c d) := by
    intro a b c d hab hcd hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨⟨u₁, v₁⟩, h1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨⟨u₂, v₂⟩, h2, heq⟩
    have h1' := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
    have h2' := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
    rcases sym2_eq_disjoint_parts hW_disj h1'.1 h1'.2 h2'.1 h2'.2 heq.symm with
      ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
    · exact hne rfl
    · exact absurd hcd (not_lt.mpr hab.le)
  have hUe_card_eq : Ue.card = (pairEdges 0 1).card + (pairEdges 1 2).card + (pairEdges 0 2).card := by
    have hd1 : Disjoint (pairEdges 0 1) (pairEdges 1 2) := hpe_disj 0 1 1 2 (by decide) (by decide) (by decide)
    have hd2 : Disjoint (pairEdges 0 1 ∪ pairEdges 1 2) (pairEdges 0 2) :=
      Finset.disjoint_union_left.mpr ⟨hpe_disj 0 1 0 2 (by decide) (by decide) (by decide),
        hpe_disj 1 2 0 2 (by decide) (by decide) (by decide)⟩
    dsimp only [Ue]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hUe_bounds : 3 * (p - 11 * γ) * (s : ℝ) ^ 2 ≤ (Ue.card : ℝ) ∧
      (Ue.card : ℝ) ≤ 3 * (p + γ) * (s : ℝ) ^ 2 := by
    have h01 := hpe_card 0 1 (by decide)
    have h12 := hpe_card 1 2 (by decide)
    have h02 := hpe_card 0 2 (by decide)
    have hcast : (Ue.card : ℝ) = ((pairEdges 0 1).card : ℝ) + ((pairEdges 1 2).card : ℝ) +
        ((pairEdges 0 2).card : ℝ) := by exact_mod_cast hUe_card_eq
    constructor <;> linarith
  -- Step 3: Build the 3-uniform hypergraph `ℋ` on `U := {e : Sym2 V // e ∈ Ue}`.
  let U := {e : Sym2 V // e ∈ Ue}
  let goodTris : Finset (Finset V) :=
    ((W 0 ×ˢ (W 1 ×ˢ W 2)).filter (fun t =>
      s(t.1, t.2.1) ∈ Ue ∧ s(t.2.1, t.2.2) ∈ Ue ∧ s(t.1, t.2.2) ∈ Ue)).image
      (fun t => {t.1, t.2.1, t.2.2})
  have hgoodTris_spec : ∀ T ∈ goodTris,
      T ∈ triFinset H ∧ cliqueEdgeFinset T ⊆ Ue ∧
      ∃ v₀ ∈ W 0, ∃ v₁ ∈ W 1, ∃ v₂ ∈ W 2, T = {v₀, v₁, v₂} := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨⟨v₀, v₁, v₂⟩, hfilt, rfl⟩
    obtain ⟨hprod, h01, h12, h02⟩ := Finset.mem_filter.mp hfilt
    obtain ⟨hv0, hv12⟩ := Finset.mem_product.mp hprod
    obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv12
    have hne01 : v₀ ≠ v₁ := fun heq => Finset.disjoint_left.mp (hW_disj 0 1 (by decide)) hv0 (heq ▸ hv1)
    have hne12 : v₁ ≠ v₂ := fun heq => Finset.disjoint_left.mp (hW_disj 1 2 (by decide)) hv1 (heq ▸ hv2)
    have hne02 : v₀ ≠ v₂ := fun heq => Finset.disjoint_left.mp (hW_disj 0 2 (by decide)) hv0 (heq ▸ hv2)
    have hadj01 : H.Adj v₀ v₁ := ((hmem_Ue_iff (by decide) hv0 hv1).mp h01).2.2.2.1
    have hadj12 : H.Adj v₁ v₂ := ((hmem_Ue_iff (by decide) hv1 hv2).mp h12).2.2.2.1
    have hadj02 : H.Adj v₀ v₂ := ((hmem_Ue_iff (by decide) hv0 hv2).mp h02).2.2.2.1
    have hcard : ({v₀, v₁, v₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne12]
      · simp [hne01, hne02]
    have hclq : H.IsClique ({v₀, v₁, v₂} : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hadj01
      · exact hadj02
      · exact hadj01.symm
      · exact (hxy rfl).elim
      · exact hadj12
      · exact hadj02.symm
      · exact hadj12.symm
      · exact (hxy rfl).elim
    refine ⟨mem_triFinset.mpr ⟨by simpa using hclq, hcard⟩, ?_, v₀, hv0, v₁, hv1, v₂, hv2, rfl⟩
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hxy, hx, hy⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp he)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact h01
      · exact h02
      · rwa [Sym2.eq_swap]
      · exact (hxy rfl).elim
      · exact h12
      · rwa [Sym2.eq_swap]
      · rwa [Sym2.eq_swap]
      · exact (hxy rfl).elim
  let triHE (T : Finset V) : Finset U := Finset.univ.filter (fun e : U => e.1 ∈ cliqueEdgeFinset T)
  have htriHE_card : ∀ T ∈ goodTris, (triHE T).card = 3 := by
    intro T hT
    obtain ⟨hTtri, hsub, _⟩ := hgoodTris_spec T hT
    have hcard3 : (cliqueEdgeFinset T).card = 3 := by
      rw [cliqueEdgeFinset_card, (mem_triFinset.mp hTtri).2]; decide
    have hbij : (triHE T).card = (cliqueEdgeFinset T).card := by
      refine Finset.card_bij (fun e _ => e.1) (fun e he => (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, hsub he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
    rw [hbij, hcard3]
  have htriHE_inj : Set.InjOn triHE (goodTris : Set (Finset V)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    obtain ⟨h1, hsub1, _⟩ := hgoodTris_spec T₁ hT₁
    obtain ⟨h2, hsub2, _⟩ := hgoodTris_spec T₂ hT₂
    refine cliqueEdgeFinset_inj_of_card_ge_two (by rw [(mem_triFinset.mp h1).2]; omega)
      (by rw [(mem_triFinset.mp h2).2]; omega) ?_
    ext e
    constructor
    · intro he
      have hmem : (⟨e, hsub1 he⟩ : U) ∈ triHE T₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · intro he
      have hmem : (⟨e, hsub2 he⟩ : U) ∈ triHE T₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
  let ℋ : Finset (Finset U) := goodTris.image triHE
  have hℋ_unif : ∀ he ∈ ℋ, he.card = 3 := by
    intro he hhe
    rcases Finset.mem_image.mp hhe with ⟨T, hT, rfl⟩
    exact htriHE_card T hT
  let vertIn3 (T : Finset V) (hT : T ∈ goodTris) (a : Fin 3) : V :=
    let hsp := (hgoodTris_spec T hT).2.2
    match a with
    | 0 => hsp.choose
    | 1 => hsp.choose_spec.2.choose
    | 2 => hsp.choose_spec.2.choose_spec.2.choose
  have hvertIn3_spec : ∀ (T : Finset V) (hT : T ∈ goodTris) (a : Fin 3),
      vertIn3 T hT a ∈ W a ∧ vertIn3 T hT a ∈ T := by
    intro T hT a
    have hsp := (hgoodTris_spec T hT).2.2
    rcases hsp.choose_spec with ⟨h0, h12⟩
    rcases h12.choose_spec with ⟨h1, h2_⟩
    rcases h2_.choose_spec with ⟨h2, hTe⟩
    fin_cases a
    · exact ⟨h0, @Eq.subst (Finset V) (fun S => vertIn3 T hT 0 ∈ S) _ T hTe.symm (by dsimp only [vertIn3]; simp)⟩
    · exact ⟨h1, @Eq.subst (Finset V) (fun S => vertIn3 T hT 1 ∈ S) _ T hTe.symm (by dsimp only [vertIn3]; simp)⟩
    · exact ⟨h2, @Eq.subst (Finset V) (fun S => vertIn3 T hT 2 ∈ S) _ T hTe.symm (by dsimp only [vertIn3]; simp)⟩
  -- Degree bounds for `ℋ`: `(p^2 - 15 * γ) * s ≤ hDeg ℋ e ≤ (p^2 + 3 * γ) * s`.
  have hℋ_deg : ∀ e : U,
      (p ^ 2 - 15 * γ) * (s : ℝ) ≤ (hDeg ℋ e : ℝ) ∧
      (hDeg ℋ e : ℝ) ≤ (p ^ 2 + 3 * γ) * (s : ℝ) := by
    intro e
    -- Recover the parts `i ≠ j` and vertices `u ∈ GV i, v ∈ GV j` of `e.1`.
    have hex_uv : ∃ (i j : Fin 3) (u v : V), isGoodOrdered i j u v ∧ e.1 = s(u, v) := by
      have heU := e.2
      simp only [Ue, Finset.mem_union] at heU
      rcases heU with (h | h) | h
      · rcases Finset.mem_image.mp h with ⟨⟨u, v⟩, hf, heq⟩
        exact ⟨0, 1, u, v, (Finset.mem_filter.mp hf).2, heq.symm⟩
      · rcases Finset.mem_image.mp h with ⟨⟨u, v⟩, hf, heq⟩
        exact ⟨1, 2, u, v, (Finset.mem_filter.mp hf).2, heq.symm⟩
      · rcases Finset.mem_image.mp h with ⟨⟨u, v⟩, hf, heq⟩
        exact ⟨0, 2, u, v, (Finset.mem_filter.mp hf).2, heq.symm⟩
    obtain ⟨i, j, u, v, hgood, he_eq⟩ := hex_uv
    obtain ⟨hij, huG, hvG, hadj, hlo, hhi⟩ := hgood
    set k := other3 i j
    obtain ⟨hki, hkj, hcov3⟩ := other3_spec i j hij
    have huW : u ∈ W i := hGV_sub i huG
    have hvW : v ∈ W j := hGV_sub j hvG
    -- Bijection between `ℋ.filter (fun he => e ∈ he)` and `{w ∈ W k | s(u, w) ∈ Ue ∧ s(v, w) ∈ Ue}`.
    let goodW : Finset V := (W k).filter (fun w => s(u, w) ∈ Ue ∧ s(v, w) ∈ Ue)
    have hdeg_eq_goodW : hDeg ℋ e = goodW.card := by
      have h1 : hDeg ℋ e = (goodTris.filter (fun T => e.1 ∈ cliqueEdgeFinset T)).card := by
        unfold hDeg
        refine Finset.card_bij (fun he _ => (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1).choose) ?_ ?_ ?_
        · intro he hhe
          obtain ⟨hheℋ, he_in⟩ := Finset.mem_filter.mp hhe
          have hT := (Finset.mem_image.mp hheℋ).choose_spec
          refine Finset.mem_filter.mpr ⟨hT.1, ?_⟩
          rw [← hT.2] at he_in
          exact (Finset.mem_filter.mp he_in).2
        · intro he₁ h1 he₂ h2 hch
          have hs1 := (Finset.mem_image.mp (Finset.mem_filter.mp h1).1).choose_spec.2
          have hs2 := (Finset.mem_image.mp (Finset.mem_filter.mp h2).1).choose_spec.2
          rw [← hs1, ← hs2, hch]
        · intro T hT
          obtain ⟨hTg, heT⟩ := Finset.mem_filter.mp hT
          refine ⟨triHE T, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hTg,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heT⟩⟩, ?_⟩
          have hsp := (Finset.mem_image.mp (Finset.mem_image_of_mem triHE hTg)).choose_spec
          exact htriHE_inj hsp.1 hTg hsp.2
      rw [h1]
      refine Finset.card_bij (fun T hT => vertIn3 T (Finset.mem_filter.mp hT).1 k) ?_ ?_ ?_
      · intro T hT
        obtain ⟨hTg, heT⟩ := Finset.mem_filter.mp hT
        have hsubUe := (hgoodTris_spec T hTg).2.1
        have hw_mem := hvertIn3_spec T hTg k
        rw [he_eq] at heT
        obtain ⟨_, huT, hvT⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heT)
        have huw : u ≠ vertIn3 T hTg k := fun h => Finset.disjoint_left.mp (hW_disj i k hki.symm) huW (h ▸ hw_mem.1)
        have hvw : v ≠ vertIn3 T hTg k := fun h => Finset.disjoint_left.mp (hW_disj j k hkj.symm) hvW (h ▸ hw_mem.1)
        refine Finset.mem_filter.mpr ⟨hw_mem.1,
          hsubUe (mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨huw, huT, hw_mem.2⟩)),
          hsubUe (mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hvw, hvT, hw_mem.2⟩))⟩
      · intro T₁ hT₁ T₂ hT₂ hw_eq
        have hT_eq_uvw : ∀ (T : Finset V) (hT : T ∈ goodTris.filter (fun T => e.1 ∈ cliqueEdgeFinset T)),
            T = {u, v, vertIn3 T (Finset.mem_filter.mp hT).1 k} := by
          intro T hT
          obtain ⟨hTg, heT⟩ := Finset.mem_filter.mp hT
          set w := vertIn3 T hTg k
          have hw_mem := hvertIn3_spec T hTg k
          have hwT : w ∈ T := hw_mem.2
          rw [he_eq] at heT
          obtain ⟨huv, huT, hvT⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heT)
          have huw : u ≠ w := fun h => Finset.disjoint_left.mp (hW_disj i k hki.symm) huW (h ▸ hw_mem.1)
          have hvw : v ≠ w := fun h => Finset.disjoint_left.mp (hW_disj j k hkj.symm) hvW (h ▸ hw_mem.1)
          have hsub : ({u, v, w} : Finset V) ⊆ T := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact huT
            · exact hvT
            · exact hwT
          have hc1 : ({u, v, w} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hvw]
            · simp [huv, huw]
          have hc2 : T.card = 3 := (mem_triFinset.mp (hgoodTris_spec T hTg).1).2
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        rw [hT_eq_uvw T₁ hT₁, hT_eq_uvw T₂ hT₂, hw_eq]
      · intro w hw
        obtain ⟨hwW, huwUe, hvwUe⟩ := Finset.mem_filter.mp hw
        have huvUe : s(u, v) ∈ Ue := he_eq ▸ e.2
        have hT_mem : ({u, v, w} : Finset V) ∈ goodTris := by
          let pick (a : Fin 3) : V := if a = i then u else if a = j then v else w
          have hp_i : pick i = u := by simp [pick]
          have hp_j : pick j = v := by simp [pick, hij.symm]
          have hp_k : pick k = w := by dsimp only [pick]; rw [ite_eq_right hki, ite_eq_right hkj]
          have hpick_W : ∀ a : Fin 3, pick a ∈ W a := by
            intro a
            rcases hcov3 a with ha | ha | ha
            · rw [ha, hp_i]; exact huW
            · rw [ha, hp_j]; exact hvW
            · rw [ha, hp_k]; exact hwW
          have hpick_edge : ∀ a b : Fin 3, a ≠ b → s(pick a, pick b) ∈ Ue := by
            intro a b hab
            rcases hcov3 a with ha | ha | ha <;> rcases hcov3 b with hb | hb | hb
            · exact (hab (ha.trans hb.symm)).elim
            · rw [ha, hb, hp_i, hp_j]; exact huvUe
            · rw [ha, hb, hp_i, hp_k]; exact huwUe
            · rw [ha, hb, hp_j, hp_i, Sym2.eq_swap]; exact huvUe
            · exact (hab (ha.trans hb.symm)).elim
            · rw [ha, hb, hp_j, hp_k]; exact hvwUe
            · rw [ha, hb, hp_k, hp_i, Sym2.eq_swap]; exact huwUe
            · rw [ha, hb, hp_k, hp_j, Sym2.eq_swap]; exact hvwUe
            · exact (hab (ha.trans hb.symm)).elim
          have hpick_in : ∀ a : Fin 3, pick a ∈ ({pick 0, pick 1, pick 2} : Finset V) :=
            fun a => by fin_cases a <;> simp
          have hset_eq : ({pick 0, pick 1, pick 2} : Finset V) = {u, v, w} := by
            ext x
            constructor
            · intro hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with rfl | rfl | rfl <;> dsimp only [pick] <;> split_ifs <;> tauto
            · intro hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · rw [← hp_i]; exact hpick_in i
              · rw [← hp_j]; exact hpick_in j
              · rw [← hp_k]; exact hpick_in k
          refine Finset.mem_image.mpr ⟨(pick 0, pick 1, pick 2),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpick_W 0,
              Finset.mem_product.mpr ⟨hpick_W 1, hpick_W 2⟩⟩,
              hpick_edge 0 1 (by decide), hpick_edge 1 2 (by decide), hpick_edge 0 2 (by decide)⟩,
            hset_eq⟩
        have huv : u ≠ v := fun h => Finset.disjoint_left.mp (hW_disj i j hij) huW (h ▸ hvW)
        have hT_filt : ({u, v, w} : Finset V) ∈ goodTris.filter (fun T => e.1 ∈ cliqueEdgeFinset T) :=
          Finset.mem_filter.mpr ⟨hT_mem, by
            rw [he_eq]; exact mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨huv, by simp, by simp⟩)⟩
        refine ⟨{u, v, w}, hT_filt, ?_⟩
        have hw'_mem := hvertIn3_spec {u, v, w} hT_mem k
        have hmem_or := hw'_mem.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_or
        rcases hmem_or with h | h | h
        · exact (Finset.disjoint_left.mp (hW_disj i k hki.symm) huW (h ▸ hw'_mem.1)).elim
        · exact (Finset.disjoint_left.mp (hW_disj j k hkj.symm) hvW (h ▸ hw'_mem.1)).elim
        · exact h
    rw [hdeg_eq_goodW]
    let commW := (W k).filter (fun w => H.Adj u w ∧ H.Adj v w)
    have hgoodW_sub : goodW ⊆ commW := by
      intro w hw
      obtain ⟨hwW, huw, hvw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hwW,
        ((hmem_Ue_iff hki.symm huW hwW).mp huw).2.2.2.1,
        ((hmem_Ue_iff hkj.symm hvW hwW).mp hvw).2.2.2.1⟩
    constructor
    · have hsdiff_sub : commW \ goodW ⊆
          (W k).filter (fun w => H.Adj u w ∧ s(u, w) ∉ Ue) ∪
          (W k).filter (fun w => H.Adj v w ∧ s(v, w) ∉ Ue) := by
        intro w hw
        obtain ⟨hwc, hng⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨hwW, hau, hav⟩ := Finset.mem_filter.mp hwc
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases h1 : s(u, w) ∈ Ue
        · exact Or.inr ⟨hwW, hav, fun h2 => hng (Finset.mem_filter.mpr ⟨hwW, h1, h2⟩)⟩
        · exact Or.inl ⟨hwW, hau, h1⟩
      have hcard_sd : (commW \ goodW).card ≤
          ((W k).filter (fun w => H.Adj u w ∧ s(u, w) ∉ Ue)).card +
          ((W k).filter (fun w => H.Adj v w ∧ s(v, w) ∉ Ue)).card :=
        (Finset.card_le_card hsdiff_sub).trans (Finset.card_union_le _ _)
      have hsum : goodW.card + (commW \ goodW).card = commW.card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hgoodW_sub]
      have hsum_r : (goodW.card : ℝ) + ((commW \ goodW).card : ℝ) = (commW.card : ℝ) := by exact_mod_cast hsum
      have hsd_r : ((commW \ goodW).card : ℝ) ≤
          (((W k).filter (fun w => H.Adj u w ∧ s(u, w) ∉ Ue)).card : ℝ) +
          (((W k).filter (fun w => H.Adj v w ∧ s(v, w) ∉ Ue)).card : ℝ) := by exact_mod_cast hcard_sd
      linarith [hbad_edge_deg i k hki.symm u huG, hbad_edge_deg j k hkj.symm v hvG]
    · have hle : (goodW.card : ℝ) ≤ (commW.card : ℝ) := by exact_mod_cast Finset.card_le_card hgoodW_sub
      exact hle.trans hhi
  -- Codegree bound for `ℋ`: `Δ₂ = 1` (two distinct edges determine at most 1 triangle).
  have hℋ_codeg : ∀ e₁ e₂ : U, e₁ ≠ e₂ → hCodeg ℋ e₁ e₂ ≤ 1 := by
    intro e₁ e₂ hne
    unfold hCodeg
    refine Finset.card_le_one.mpr ?_
    intro he₁ h1 he₂ h2
    obtain ⟨hhe₁, he₁_1, he₂_1⟩ := Finset.mem_filter.mp h1
    obtain ⟨hhe₂, he₁_2, he₂_2⟩ := Finset.mem_filter.mp h2
    rcases Finset.mem_image.mp hhe₁ with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hhe₂ with ⟨T₂, hT₂, rfl⟩
    -- Both `T₁` and `T₂` are 3-sets containing both distinct edges `e₁.1` and `e₂.1`, so `T₁ = T₂`!
    have h1a : e₁.1 ∈ cliqueEdgeFinset T₁ := (Finset.mem_filter.mp he₁_1).2
    have h1b : e₂.1 ∈ cliqueEdgeFinset T₁ := (Finset.mem_filter.mp he₂_1).2
    have h2a : e₁.1 ∈ cliqueEdgeFinset T₂ := (Finset.mem_filter.mp he₁_2).2
    have h2b : e₂.1 ∈ cliqueEdgeFinset T₂ := (Finset.mem_filter.mp he₂_2).2
    have hT_eq : T₁ = T₂ := by
      rcases e₁ with ⟨e₁v, _⟩; rcases e₂ with ⟨e₂v, _⟩
      have hne_v : e₁v ≠ e₂v := fun h => hne (Subtype.ext h)
      induction e₁v using Sym2.ind with
      | _ a b =>
        induction e₂v using Sym2.ind with
        | _ c d =>
          obtain ⟨hab, ha1, hb1⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp h1a)
          obtain ⟨hcd, hc1, hd1⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp h1b)
          obtain ⟨_, ha2, hb2⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp h2a)
          obtain ⟨_, hc2, hd2⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp h2b)
          -- At least one of `c, d` is not in `{a, b}` (else `s(a, b) = s(c, d)`).
          have h3rd : ∃ z : V, z ≠ a ∧ z ≠ b ∧ z ∈ T₁ ∧ z ∈ T₂ := by
            by_cases hc : c = a ∨ c = b
            · by_cases hd : d = a ∨ d = b
              · exfalso; apply hne_v
                rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
                · exact (hcd rfl).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hcd rfl).elim
              · push Not at hd; exact ⟨d, hd.1, hd.2, hd1, hd2⟩
            · push Not at hc; exact ⟨c, hc.1, hc.2, hc1, hc2⟩
          obtain ⟨z, hza, hzb, hz1, hz2⟩ := h3rd
          have hsub1 : ({a, b, z} : Finset V) ⊆ T₁ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hsub2 : ({a, b, z} : Finset V) ⊆ T₂ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hc3 : ({a, b, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hzb.symm]
            · simp [hab, hza.symm]
          have hT1c : T₁.card = 3 := (mem_triFinset.mp (hgoodTris_spec T₁ hT₁).1).2
          have hT2c : T₂.card = 3 := (mem_triFinset.mp (hgoodTris_spec T₂ hT₂).1).2
          have eq1 : ({a, b, z} : Finset V) = T₁ := Finset.eq_of_subset_of_card_le hsub1 (by omega)
          have eq2 : ({a, b, z} : Finset V) = T₂ := Finset.eq_of_subset_of_card_le hsub2 (by omega)
          exact eq1.symm.trans eq2
    rw [hT_eq]
  -- Step 4: Apply `pippenger_matching` to `ℋ`!
  let D : ℕ := Nat.ceil ((p ^ 2 + 3 * γ) * (s : ℝ))
  have hD_ge : (p ^ 2 + 3 * γ) * (s : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (by positivity) hD_ge
  have hD_pos : 1 ≤ D := by have : 0 < D := Nat.cast_pos.mp hD_pos_r; omega
  have hD_le : (D : ℝ) ≤ (p ^ 2 + 3 * γ) * (s : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hD_deg : ∀ e : U, hDeg ℋ e ≤ D := by
    intro e
    have h := (hℋ_deg e).2.trans hD_ge
    exact_mod_cast h
  have hρ_sat : ((1 : ℝ) + 1) / (D : ℝ) ≤ ρ := by
    have hs_rho : 4 / (ρ * τ ^ 2) ≤ (s : ℝ) := by
      have h1 : Nat.ceil (4 / (ρ * τ ^ 2)) ≤ s := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h4 : 4 ≤ ρ * (τ ^ 2 * (s : ℝ)) := by
      rw [div_le_iff₀ (by positivity)] at hs_rho; nlinarith
    have hp2s_le_D : τ ^ 2 * (s : ℝ) ≤ (D : ℝ) := by
      have : τ ^ 2 * (s : ℝ) ≤ p ^ 2 * (s : ℝ) := mul_le_mul_of_nonneg_right hτ2_le_p2 hs_pos_r.le
      nlinarith
    rw [div_le_iff₀ hD_pos_r]
    nlinarith
  obtain ⟨M, hM, hM_card⟩ := hpip ℋ D 1 hℋ_unif hD_pos hD_deg hℋ_codeg hρ_sat
  -- Pull back matching `M ⊆ ℋ` to `𝒯 ⊆ goodTris ⊆ triFinset H`.
  let 𝒯 : Finset (Finset V) := goodTris.filter (fun T => triHE T ∈ M)
  have h𝒯_card : 𝒯.card = M.card := by
    refine Finset.card_bij (fun T _ => triHE T) (fun T hT => (Finset.mem_filter.mp hT).2)
      (fun T₁ hT₁ T₂ hT₂ heq => htriHE_inj (Finset.mem_filter.mp hT₁).1 (Finset.mem_filter.mp hT₂).1 heq)
      (fun he hhe => ?_)
    rcases Finset.mem_image.mp (hM.1 hhe) with ⟨T, hT, rfl⟩
    exact ⟨T, Finset.mem_filter.mpr ⟨hT, hhe⟩, rfl⟩
  refine ⟨𝒯, fun T hT => (hgoodTris_spec T (Finset.mem_filter.mp hT).1).1, ?_, ?_⟩
  · intro T₁ hT₁ T₂ hT₂ hne
    have hT₁g := (Finset.mem_filter.mp hT₁).1
    have hT₂g := (Finset.mem_filter.mp hT₂).1
    have hne_he : triHE T₁ ≠ triHE T₂ := fun h => hne (htriHE_inj hT₁g hT₂g h)
    have hdisj := hM.2 (triHE T₁) (Finset.mem_filter.mp hT₁).2 (triHE T₂) (Finset.mem_filter.mp hT₂).2 hne_he
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have heUe : e ∈ Ue := (hgoodTris_spec T₁ hT₁g).2.1 he₁
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨e, heUe⟩ : U), he₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨e, heUe⟩ : U), he₂⟩)
  · -- Numeric lower bound `(p - ε₀) * s^2 ≤ 𝒯.card`.
    rw [h𝒯_card]
    -- Double-count `3 * |ℋ| = ∑ e : U, hDeg ℋ e ≥ |U| * (p^2 - 15 * γ) * s`.
    have hdouble : 3 * ℋ.card = ∑ e : U, hDeg ℋ e := by
      have h1 : ∑ he ∈ ℋ, he.card = ∑ e : U, hDeg ℋ e := by
        simp only [hDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun he _ => ?_)
        rw [← Finset.sum_filter]
        have hset : (Finset.univ : Finset U).filter (fun e => e ∈ he) = he := by
          ext e; simp
        rw [hset]
      rw [← h1]
      calc 3 * ℋ.card = ∑ _he ∈ ℋ, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ he ∈ ℋ, he.card := Finset.sum_congr rfl (fun he hhe => (hℋ_unif he hhe).symm)
    have hℋ_ge : (Fintype.card U : ℝ) * ((p ^ 2 - 15 * γ) * (s : ℝ)) ≤ 3 * (ℋ.card : ℝ) := by
      have hcast : 3 * (ℋ.card : ℝ) = ∑ e : U, (hDeg ℋ e : ℝ) := by exact_mod_cast hdouble
      rw [hcast]
      calc (Fintype.card U : ℝ) * ((p ^ 2 - 15 * γ) * (s : ℝ))
          = ∑ _e : U, ((p ^ 2 - 15 * γ) * (s : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ e : U, (hDeg ℋ e : ℝ) := Finset.sum_le_sum (fun e _ => (hℋ_deg e).1)
    have hU_card_eq : (Fintype.card U : ℝ) = (Ue.card : ℝ) := by
      exact_mod_cast Fintype.card_coe Ue
    -- Lower bound `(p^2 - 15 * γ) * s / D ≥ 1 - ε₀ / 4`.
    have hratio : 1 - ε₀ / 4 ≤ ((p ^ 2 - 15 * γ) * (s : ℝ)) / (D : ℝ) := by
      rw [le_div_iff₀ hD_pos_r]
      have hs_eps : 32 / (ε₀ * τ ^ 2) ≤ (s : ℝ) := by
        have h1 : Nat.ceil (32 / (ε₀ * τ ^ 2)) ≤ s := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have h1_le : 1 ≤ (ε₀ / 8) * p ^ 2 * (s : ℝ) := by
        rw [div_le_iff₀ (by positivity)] at hs_eps
        have : (ε₀ / 8) * τ ^ 2 * (s : ℝ) ≤ (ε₀ / 8) * p ^ 2 * (s : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ2_le_p2 (by positivity)) hs_pos_r.le
        nlinarith
      have hγ_term : 18 * γ ≤ (ε₀ / 8) * p ^ 2 := by linarith
      have hmul_γ : 18 * γ * (s : ℝ) ≤ (ε₀ / 8) * p ^ 2 * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hγ_term hs_pos_r.le
      by_cases hε4 : ε₀ ≤ 4
      · have hD_ub : (1 - ε₀ / 4) * (D : ℝ) ≤ (1 - ε₀ / 4) * ((p ^ 2 + 3 * γ) * (s : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hD_le (by linarith)
        have h1 : (1 - ε₀ / 4) * ((p ^ 2 + 3 * γ) * (s : ℝ) + 1) ≤
            (p ^ 2 + 3 * γ) * (s : ℝ) + 1 - (ε₀ / 4) * p ^ 2 * (s : ℝ) := by nlinarith
        linarith
      · have hneg : (1 - ε₀ / 4) * (D : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hD_pos_r.le
        have hpos : 0 ≤ (p ^ 2 - 15 * γ) * (s : ℝ) := by nlinarith
        linarith
    have hHD_ge : (p - 11 * γ) * (1 - ε₀ / 4) * (s : ℝ) ^ 2 ≤ (ℋ.card : ℝ) / (D : ℝ) := by
      have h1 : ((Ue.card : ℝ) / 3) * (((p ^ 2 - 15 * γ) * (s : ℝ)) / (D : ℝ)) ≤
          (ℋ.card : ℝ) / (D : ℝ) := by
        rw [div_mul_div_comm]
        have heq : (ℋ.card : ℝ) / (D : ℝ) = (3 * (ℋ.card : ℝ)) / (3 * (D : ℝ)) := by field_simp
        rw [heq, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 3 * (D : ℝ)), ← hU_card_eq]
        exact hℋ_ge
      by_cases hε4 : ε₀ ≤ 4
      · have hU3 : (p - 11 * γ) * (s : ℝ) ^ 2 ≤ (Ue.card : ℝ) / 3 := by linarith [hUe_bounds.1]
        have h2 : (p - 11 * γ) * (s : ℝ) ^ 2 * (1 - ε₀ / 4) ≤
            ((Ue.card : ℝ) / 3) * (((p ^ 2 - 15 * γ) * (s : ℝ)) / (D : ℝ)) :=
          mul_le_mul hU3 hratio (by linarith) (by positivity)
        linarith
      · have hneg : (p - 11 * γ) * (1 - ε₀ / 4) * (s : ℝ) ^ 2 ≤ 0 := by
          have : 0 ≤ (p - 11 * γ) * (s : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hpos : 0 ≤ (ℋ.card : ℝ) / (D : ℝ) := by positivity
        linarith
    have hδ_U : δ * (Fintype.card U : ℝ) ≤ (ε₀ / 4) * (s : ℝ) ^ 2 := by
      rw [hU_card_eq]
      have hδ16 : δ ≤ ε₀ / 16 := min_le_left _ _
      have hUe_le4 : (Ue.card : ℝ) ≤ 4 * (s : ℝ) ^ 2 := by nlinarith [hUe_bounds.2]
      calc δ * (Ue.card : ℝ) ≤ (ε₀ / 16) * (4 * (s : ℝ) ^ 2) :=
            mul_le_mul hδ16 hUe_le4 (Nat.cast_nonneg _) (by positivity)
        _ = (ε₀ / 4) * (s : ℝ) ^ 2 := by ring
    have hδ_le_eps : δ ≤ ε₀ / 16 := min_le_left _ _
    have h1md : 0 ≤ 1 - δ := by linarith [min_le_right (ε₀ / 16) (1 / 4 : ℝ)]
    have hstep : (1 - δ) * ((p - 11 * γ) * (1 - ε₀ / 4) * (s : ℝ) ^ 2) - (ε₀ / 4) * (s : ℝ) ^ 2 ≤
        (M.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hHD_ge h1md
      linarith
    -- Check `(p - ε₀) ≤ (1 - δ) * (p - 11 * γ) * (1 - ε₀ / 4) - ε₀ / 4`.
    by_cases hε_big : p ≤ ε₀
    · have hle0 : (p - ε₀) * (s : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      exact hle0.trans (Nat.cast_nonneg M.card)
    · push Not at hε_big
      have hε1 : ε₀ ≤ 1 := by linarith
      have h11γ : 11 * γ ≤ ε₀ / 8 := by
        have hp2_le1 : p ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hfinal_coeff : p - ε₀ ≤ (1 - δ) * ((p - 11 * γ) * (1 - ε₀ / 4)) - ε₀ / 4 := by
        have h1 : p - ε₀ / 8 ≤ p - 11 * γ := by linarith
        have h2 : (p - ε₀ / 8) * (1 - ε₀ / 4) ≤ (p - 11 * γ) * (1 - ε₀ / 4) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
        have h3 : (p - ε₀ / 8) * (1 - ε₀ / 4) ≥ p - 3 * ε₀ / 8 := by nlinarith
        have h4 : (1 - δ) * (p - 3 * ε₀ / 8) ≤ (1 - δ) * ((p - 11 * γ) * (1 - ε₀ / 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) h1md
        have h5 : (1 - ε₀ / 16) * (p - 3 * ε₀ / 8) ≤ (1 - δ) * (p - 3 * ε₀ / 8) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        nlinarith
      have hmul_s2 := mul_le_mul_of_nonneg_right hfinal_coeff (sq_nonneg (s : ℝ))
      linarith

set_option maxHeartbeats 1500000 in
/-- **Near-Full Regular 4-Partite `K_4` Packing (Uniform in `p ∈ [τ, 1]`):**
For every `τ > 0` and `ε₀ > 0`, there exists `S₀ : ℕ` such that any 4-partite graph `H` on four
pairwise disjoint `s`-sets (`s ≥ S₀`) whose pairs are `BipRegular` with density `p ∈ [τ, 1]` and
regularity `γ ∈ (0, k4RegEps τ ε₀]` admits a family `𝒬 ⊆ k4Finset H` of pairwise edge-disjoint
`K_4`s with `(p - ε₀) * s^2 ≤ 𝒬.card`. -/
theorem regular_k4_packing {τ ε₀ : ℝ} (hτ0 : 0 < τ) (hε₀ : 0 < ε₀) :
    ∃ S₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (H : SimpleGraph V) [DecidableRel H.Adj]
      {s : ℕ} (W : Fin 4 → Finset V),
      S₀ ≤ s →
      (∀ i j : Fin 4, i ≠ j → Disjoint (W i) (W j)) →
      (∀ i : Fin 4, (W i).card = s) →
      ∀ {p γ : ℝ}, τ ≤ p → p ≤ 1 → 0 < γ → γ ≤ k4RegEps τ ε₀ →
      (∀ i j : Fin 4, i ≠ j → BipRegular H (W i) (W j) p γ) →
      ∃ 𝒬 : Finset (Finset V),
        𝒬 ⊆ k4Finset H ∧
        (∀ K₁ ∈ 𝒬, ∀ K₂ ∈ 𝒬, K₁ ≠ K₂ → Disjoint (cliqueEdgeFinset K₁) (cliqueEdgeFinset K₂)) ∧
        (p - ε₀) * (s : ℝ) ^ 2 ≤ (𝒬.card : ℝ) := by
  let δ : ℝ := min (ε₀ / 32) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨ρ, hρ0, hpip⟩ := pippenger_matching (k₀ := 6) (by omega) hδ0
  let S₀ : ℕ := max 2 (max (Nat.ceil (4 / (ρ * τ ^ 5)) + 1) (Nat.ceil (32 / (ε₀ * τ ^ 5)) + 1))
  refine ⟨S₀, ?_⟩
  intro V _ _ H _ s W hs_ge hW_disj hW_card p γ hτp hp1 hγ0 hγ_le hreg
  classical
  have hp0 : 0 < p := lt_of_lt_of_le hτ0 hτp
  have hτ2_le_p2 : τ ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hτ0.le hτp 2
  have hτ5_le_p5 : τ ^ 5 ≤ p ^ 5 := pow_le_pow_left₀ hτ0.le hτp 5
  have hs_pos : 0 < s := by omega
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hγ_p5 : γ ≤ p ^ 5 / 200 := by
    have h1 : γ ≤ τ ^ 5 / 200 := hγ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hγ_p2 : γ ≤ p ^ 2 / 40 := by
    have h1 : γ ≤ τ ^ 2 / 40 := hγ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hγ_eps : γ ≤ ε₀ * p ^ 5 / 1000 := by
    have h1 : γ ≤ ε₀ * τ ^ 5 / 1000 := hγ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ε₀ * τ ^ 5 / 1000 ≤ ε₀ * p ^ 5 / 1000 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ5_le_p5 hε₀.le) (by norm_num)
    exact h1.trans h2
  have hγ_40 : γ ≤ 1 / 40 := hγ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ_p : γ ≤ p / 40 := by nlinarith [sq_nonneg p]
  have hγ_le1 : γ ≤ 1 := by linarith
  -- Step 1: Good vertices `GV i ⊆ W i`.
  let GV (i : Fin 4) : Finset V :=
    (W i).filter (fun u => ∀ j : Fin 4, j ≠ i →
      (p - γ) * (s : ℝ) ≤ (((W j).filter (H.Adj u)).card : ℝ) ∧
      (((W j).filter (H.Adj u)).card : ℝ) ≤ (p + γ) * (s : ℝ))
  have hGV_sub : ∀ i, GV i ⊆ W i := fun i => Finset.filter_subset _ _
  have hbadV_card : ∀ i : Fin 4, (((W i) \ GV i).card : ℝ) ≤ 6 * γ * (s : ℝ) := by
    intro i
    let badj (j : Fin 4) : Finset V :=
      (W i).filter (fun u => ¬ ((p - γ) * (s : ℝ) ≤ (((W j).filter (H.Adj u)).card : ℝ) ∧
        (((W j).filter (H.Adj u)).card : ℝ) ≤ (p + γ) * (s : ℝ)))
    have hsub : (W i) \ GV i ⊆ (Finset.univ.erase i).biUnion badj := by
      intro u hu
      obtain ⟨huW, hnot⟩ := Finset.mem_sdiff.mp hu
      have hnot' : ¬ ∀ j : Fin 4, j ≠ i →
          (p - γ) * (s : ℝ) ≤ (((W j).filter (H.Adj u)).card : ℝ) ∧
          (((W j).filter (H.Adj u)).card : ℝ) ≤ (p + γ) * (s : ℝ) :=
        fun hall => hnot (Finset.mem_filter.mpr ⟨huW, hall⟩)
      push Not at hnot'
      obtain ⟨j, hji, hbad⟩ := hnot'
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        Finset.mem_filter.mpr ⟨huW, fun h => not_lt.mpr h.2 (hbad h.1)⟩⟩
    have hcard_r : (((W i) \ GV i).card : ℝ) ≤ ∑ j ∈ Finset.univ.erase i, ((badj j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have heach : ∀ j ∈ Finset.univ.erase i, ((badj j).card : ℝ) ≤ 2 * γ * (s : ℝ) := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hbd := bipRegular_bad_deg_total_le (hreg i j hji.symm) hγ0
        (by rw [hW_card i]; exact hs_pos) (Finset.Subset.refl (W j))
        (by rw [hW_card j]; nlinarith)
      rw [hW_card i, hW_card j] at hbd
      exact hbd
    calc (((W i) \ GV i).card : ℝ)
        ≤ ∑ _j ∈ Finset.univ.erase i, (2 * γ * (s : ℝ)) :=
          hcard_r.trans (Finset.sum_le_sum heach)
      _ = 6 * γ * (s : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          norm_num; ring
  -- Step 2: Good edges `Ue : Finset (Sym2 V)`.
  let isGoodOrdered (i j : Fin 4) (u v : V) : Prop :=
    i ≠ j ∧ u ∈ GV i ∧ v ∈ GV j ∧ H.Adj u v ∧
    ∀ k : Fin 4, k ≠ i → k ≠ j →
      (p ^ 2 - 3 * γ) * (s : ℝ) ≤ (((W k).filter (fun w => H.Adj u w ∧ H.Adj v w)).card : ℝ) ∧
      (((W k).filter (fun w => H.Adj u w ∧ H.Adj v w)).card : ℝ) ≤ (p ^ 2 + 3 * γ) * (s : ℝ)
  have hgoodOrd_symm : ∀ {i j u v}, isGoodOrdered i j u v → isGoodOrdered j i v u := by
    intro i j u v ⟨hij, hu, hv, hadj, hk⟩
    refine ⟨hij.symm, hv, hu, hadj.symm, fun k hkj hki => ?_⟩
    have hset : (W k).filter (fun w => H.Adj v w ∧ H.Adj u w) =
        (W k).filter (fun w => H.Adj u w ∧ H.Adj v w) := by
      ext w; simp only [Finset.mem_filter]; tauto
    rw [hset]; exact hk k hki hkj
  let pairEdges (i j : Fin 4) : Finset (Sym2 V) :=
    ((W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2)).image (fun uv => s(uv.1, uv.2))
  let Ue : Finset (Sym2 V) :=
    pairEdges 0 1 ∪ pairEdges 0 2 ∪ pairEdges 0 3 ∪ pairEdges 1 2 ∪ pairEdges 1 3 ∪ pairEdges 2 3
  have hmem_Ue_iff : ∀ {i j : Fin 4} {u v : V}, i ≠ j → u ∈ W i → v ∈ W j →
      (s(u, v) ∈ Ue ↔ isGoodOrdered i j u v) := by
    intro i j u v hij hu hv
    have hmem_pe : ∀ (a b : Fin 4), a ≠ b →
        (s(u, v) ∈ pairEdges a b ↔ (i = a ∧ j = b ∧ isGoodOrdered i j u v) ∨
          (i = b ∧ j = a ∧ isGoodOrdered i j u v)) := by
      intro a b hab
      simp only [pairEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨x, y, ⟨⟨hx, hy⟩, hgood⟩, heq⟩
        rcases sym2_eq_disjoint_parts hW_disj hx hy hu hv heq with
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, hgood⟩
        · exact Or.inr ⟨rfl, rfl, hgoodOrd_symm hgood⟩
      · rintro (⟨rfl, rfl, hgood⟩ | ⟨rfl, rfl, hgood⟩)
        · exact ⟨u, v, ⟨⟨hu, hv⟩, hgood⟩, rfl⟩
        · exact ⟨v, u, ⟨⟨hv, hu⟩, hgoodOrd_symm hgood⟩, Sym2.eq_swap⟩
    simp only [Ue, Finset.mem_union, hmem_pe 0 1 (by decide), hmem_pe 0 2 (by decide),
      hmem_pe 0 3 (by decide), hmem_pe 1 2 (by decide), hmem_pe 1 3 (by decide),
      hmem_pe 2 3 (by decide)]
    rcases fin4_ne_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  -- Bad-edge degree per good vertex `u ∈ GV i` to another part `W j`: `≤ 10 * γ * s`.
  have hbad_edge_deg : ∀ (i j : Fin 4), i ≠ j → ∀ u ∈ GV i,
      ((((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue)).card : ℝ)) ≤ 10 * γ * (s : ℝ) := by
    intro i j hij u hu
    let k₁ := other4a i j
    let k₂ := other4b i j
    obtain ⟨hk₁i, hk₁j, hk₂i, hk₂j, _, hcov4⟩ := other4_spec i j hij
    have huW : u ∈ W i := hGV_sub i hu
    have hbad_k : ∀ (k : Fin 4), k ≠ i → k ≠ j →
        let Bk := (W k).filter (H.Adj u)
        (((W j).filter (fun v => ¬ ((p - γ) * (Bk.card : ℝ) ≤ ((Bk.filter (H.Adj v)).card : ℝ) ∧
          ((Bk.filter (H.Adj v)).card : ℝ) ≤ (p + γ) * (Bk.card : ℝ)))).card : ℝ) ≤ 2 * γ * (s : ℝ) := by
      intro k hki hkj Bk
      have hu_deg_k := (Finset.mem_filter.mp hu).2 k hki
      have hBk_ge_γ : γ * ((W k).card : ℝ) ≤ (Bk.card : ℝ) := by rw [hW_card k]; nlinarith
      have hbd := bipRegular_bad_deg_total_le (hreg j k hkj.symm) hγ0
        (by rw [hW_card j]; exact hs_pos) (Finset.filter_subset _ _) hBk_ge_γ
      rw [hW_card j] at hbd
      exact hbd
    let badV := (W j) \ GV j
    let badK (k : Fin 4) := (W j).filter (fun v =>
      let Bk := (W k).filter (H.Adj u)
      ¬ ((p - γ) * (Bk.card : ℝ) ≤ ((Bk.filter (H.Adj v)).card : ℝ) ∧
         ((Bk.filter (H.Adj v)).card : ℝ) ≤ (p + γ) * (Bk.card : ℝ)))
    have hsub : (W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue) ⊆ badV ∪ badK k₁ ∪ badK k₂ := by
      intro v hv
      obtain ⟨hvW, hadj, hnotUe⟩ := Finset.mem_filter.mp hv
      by_cases hvG : v ∈ GV j
      · by_cases h1 : v ∈ badK k₁
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
        · by_cases h2 : v ∈ badK k₂
          · exact Finset.mem_union_right _ h2
          · exfalso; apply hnotUe
            rw [hmem_Ue_iff hij huW hvW]
            refine ⟨hij, hu, hvG, hadj, fun k hki hkj => ?_⟩
            have hnot_badk : v ∉ badK k := by
              rcases hcov4 k with rfl | rfl | rfl | rfl
              · exact (hki rfl).elim
              · exact (hkj rfl).elim
              · exact h1
              · exact h2
            have hgood_v : (p - γ) * (((W k).filter (H.Adj u)).card : ℝ) ≤
                ((((W k).filter (H.Adj u)).filter (H.Adj v)).card : ℝ) ∧
                ((((W k).filter (H.Adj u)).filter (H.Adj v)).card : ℝ) ≤
                (p + γ) * (((W k).filter (H.Adj u)).card : ℝ) := by
              by_contra hn; exact hnot_badk (Finset.mem_filter.mpr ⟨hvW, hn⟩)
            have hu_deg_k := (Finset.mem_filter.mp hu).2 k hki
            have hcommon : (W k).filter (fun w => H.Adj u w ∧ H.Adj v w) =
                ((W k).filter (H.Adj u)).filter (H.Adj v) := by
              ext w; simp only [Finset.mem_filter]; tauto
            rw [hcommon]
            constructor
            · have ha : (p - γ) * ((p - γ) * (s : ℝ)) ≤ (p - γ) * (((W k).filter (H.Adj u)).card : ℝ) :=
                mul_le_mul_of_nonneg_left hu_deg_k.1 (by linarith)
              have hb : (p ^ 2 - 3 * γ) * (s : ℝ) ≤ (p - γ) * ((p - γ) * (s : ℝ)) := by
                have : (p - γ) * (p - γ) - (p ^ 2 - 3 * γ) = γ * (3 - 2 * p + γ) := by ring
                nlinarith
              linarith [hgood_v.1]
            · have ha : (p + γ) * (((W k).filter (H.Adj u)).card : ℝ) ≤ (p + γ) * ((p + γ) * (s : ℝ)) :=
                mul_le_mul_of_nonneg_left hu_deg_k.2 (by linarith)
              have hb : (p + γ) * ((p + γ) * (s : ℝ)) ≤ (p ^ 2 + 3 * γ) * (s : ℝ) := by
                have : (p ^ 2 + 3 * γ) - (p + γ) * (p + γ) = γ * (3 - 2 * p - γ) := by ring
                nlinarith
              linarith [hgood_v.2]
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvW, hvG⟩))
    have hnat : ((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue)).card ≤
        badV.card + (badK k₁).card + (badK k₂).card :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcast : (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue)).card : ℝ) ≤
        (badV.card : ℝ) + ((badK k₁).card : ℝ) + ((badK k₂).card : ℝ) := by exact_mod_cast hnat
    linarith [hbadV_card j, hbad_k k₁ hk₁i hk₁j, hbad_k k₂ hk₂i hk₂j]
  -- Cardinality bounds on `Ue`: `6 * (p - 17 * γ) * s^2 ≤ |Ue| ≤ 6 * (p + γ) * s^2`.
  have hpe_card : ∀ (i j : Fin 4), i ≠ j →
      (p - 17 * γ) * (s : ℝ) ^ 2 ≤ ((pairEdges i j).card : ℝ) ∧
      ((pairEdges i j).card : ℝ) ≤ (p + γ) * (s : ℝ) ^ 2 := by
    intro i j hij
    have hinj : Set.InjOn (fun uv : V × V => s(uv.1, uv.2))
        (((W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2)) : Set (V × V)) := by
      rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      have h1' := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
      have h2' := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
      rcases sym2_eq_disjoint_parts hW_disj h1'.1 h1'.2 h2'.1 h2'.2 heq with
        ⟨_, _, rfl, rfl⟩ | ⟨hji, _, _, _⟩
      · rfl
      · exact (hij hji).elim
    have hcard_eq : (pairEdges i j).card =
        ((W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2)).card :=
      Finset.card_image_of_injOn hinj
    constructor
    · have hge_sum : ∑ u ∈ GV i, (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card) ≤
          ((W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2)).card := by
        let big := (GV i).biUnion (fun u =>
          ((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).map ⟨(u, ·), Prod.mk_right_injective u⟩)
        have hsub : big ⊆ (W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2) := by
          intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨u, huG, hp'⟩
          rcases Finset.mem_map.mp hp' with ⟨v, hv, rfl⟩
          obtain ⟨hvW, _, hvUe⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hGV_sub i huG, hvW⟩,
            (hmem_Ue_iff hij (hGV_sub i huG) hvW).mp hvUe⟩
        calc ∑ u ∈ GV i, (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card)
            = big.card := by
              rw [Finset.card_biUnion]
              · refine Finset.sum_congr rfl (fun u _ => (Finset.card_map _).symm)
              · intro u₁ _ u₂ _ hne
                rw [Function.onFun, Finset.disjoint_left]
                intro p hp₁ hp₂
                rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
                rcases Finset.mem_map.mp hp₂ with ⟨_, _, h2⟩
                exact hne (congrArg Prod.fst h2).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hterm : ∀ u ∈ GV i, (p - 11 * γ) * (s : ℝ) ≤
          (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card : ℝ) := by
        intro u huG
        have hdeg_lo := ((Finset.mem_filter.mp huG).2 j hij.symm).1
        have hsplit : ((W j).filter (H.Adj u)).card =
            ((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card +
            ((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          · rw [Finset.disjoint_left]; intro v h1 h2
            exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
        have hsplit_r : (((W j).filter (H.Adj u)).card : ℝ) =
            (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card : ℝ) +
            (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∉ Ue)).card : ℝ) := by exact_mod_cast hsplit
        linarith [hbad_edge_deg i j hij u huG]
      have hGV_lo : (1 - 6 * γ) * (s : ℝ) ≤ ((GV i).card : ℝ) := by
        have hsum : (GV i).card + ((W i) \ GV i).card = s := by
          rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (hGV_sub i), hW_card i]
        have hsum_r : ((GV i).card : ℝ) + (((W i) \ GV i).card : ℝ) = (s : ℝ) := by exact_mod_cast hsum
        linarith [hbadV_card i]
      have hge_r : (∑ u ∈ GV i, (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card : ℝ)) ≤
          ((pairEdges i j).card : ℝ) := by rw [hcard_eq]; exact_mod_cast hge_sum
      have hsum_ge : ((GV i).card : ℝ) * ((p - 11 * γ) * (s : ℝ)) ≤
          ∑ u ∈ GV i, (((W j).filter (fun v => H.Adj u v ∧ s(u, v) ∈ Ue)).card : ℝ) := by
        calc ((GV i).card : ℝ) * ((p - 11 * γ) * (s : ℝ))
            = ∑ _u ∈ GV i, ((p - 11 * γ) * (s : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum hterm
      have hmul : (p - 17 * γ) * (s : ℝ) ^ 2 ≤ ((1 - 6 * γ) * (s : ℝ)) * ((p - 11 * γ) * (s : ℝ)) := by
        have h1 : (p - 17 * γ) ≤ (1 - 6 * γ) * (p - 11 * γ) := by
          have : (1 - 6 * γ) * (p - 11 * γ) - (p - 17 * γ) = 6 * γ * (1 - p + 11 * γ) := by ring
          nlinarith
        nlinarith [sq_nonneg (s : ℝ)]
      have hmul2 : ((1 - 6 * γ) * (s : ℝ)) * ((p - 11 * γ) * (s : ℝ)) ≤
          ((GV i).card : ℝ) * ((p - 11 * γ) * (s : ℝ)) :=
        mul_le_mul_of_nonneg_right hGV_lo (by nlinarith)
      linarith
    · rw [hcard_eq]
      have hsub : (W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2) ⊆ H.interedges (W i) (W j) := by
        intro uv huv
        obtain ⟨hprod, hgood⟩ := Finset.mem_filter.mp huv
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp hprod
        exact H.mem_interedges_iff.mpr ⟨hu, hv, hgood.2.2.2.1⟩
      have hle_inter : (((W i ×ˢ W j).filter (fun uv => isGoodOrdered i j uv.1 uv.2)).card : ℝ) ≤
          ((H.interedges (W i) (W j)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have hbd := (abs_le.mp (hreg i j hij (W i) (Finset.Subset.refl _) (W j) (Finset.Subset.refl _)
        (by rw [hW_card i]; nlinarith) (by rw [hW_card j]; nlinarith))).2
      rw [hW_card i, hW_card j] at hbd
      nlinarith
  have hpe_disj : ∀ (a b c d : Fin 4), a < b → c < d → (a, b) ≠ (c, d) →
      Disjoint (pairEdges a b) (pairEdges c d) := by
    intro a b c d hab hcd hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨⟨u₁, v₁⟩, h1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨⟨u₂, v₂⟩, h2, heq⟩
    have h1' := Finset.mem_product.mp (Finset.mem_filter.mp h1).1
    have h2' := Finset.mem_product.mp (Finset.mem_filter.mp h2).1
    rcases sym2_eq_disjoint_parts hW_disj h1'.1 h1'.2 h2'.1 h2'.2 heq.symm with
      ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
    · exact hne rfl
    · exact absurd hcd (not_lt.mpr hab.le)
  have hUe_card_eq : Ue.card =
      (pairEdges 0 1).card + (pairEdges 0 2).card + (pairEdges 0 3).card +
      (pairEdges 1 2).card + (pairEdges 1 3).card + (pairEdges 2 3).card := by
    have hd02 : Disjoint (pairEdges 0 1) (pairEdges 0 2) :=
      hpe_disj 0 1 0 2 (by decide) (by decide) (by decide)
    have hd03 : Disjoint (pairEdges 0 1 ∪ pairEdges 0 2) (pairEdges 0 3) :=
      Finset.disjoint_union_left.mpr
        ⟨hpe_disj 0 1 0 3 (by decide) (by decide) (by decide),
         hpe_disj 0 2 0 3 (by decide) (by decide) (by decide)⟩
    have hd12 : Disjoint (pairEdges 0 1 ∪ pairEdges 0 2 ∪ pairEdges 0 3) (pairEdges 1 2) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hpe_disj 0 1 1 2 (by decide) (by decide) (by decide),
         hpe_disj 0 2 1 2 (by decide) (by decide) (by decide)⟩,
        hpe_disj 0 3 1 2 (by decide) (by decide) (by decide)⟩
    have hd13 : Disjoint (pairEdges 0 1 ∪ pairEdges 0 2 ∪ pairEdges 0 3 ∪ pairEdges 1 2) (pairEdges 1 3) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hpe_disj 0 1 1 3 (by decide) (by decide) (by decide),
           hpe_disj 0 2 1 3 (by decide) (by decide) (by decide)⟩,
         hpe_disj 0 3 1 3 (by decide) (by decide) (by decide)⟩,
        hpe_disj 1 2 1 3 (by decide) (by decide) (by decide)⟩
    have hd23 : Disjoint (pairEdges 0 1 ∪ pairEdges 0 2 ∪ pairEdges 0 3 ∪ pairEdges 1 2 ∪ pairEdges 1 3)
        (pairEdges 2 3) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨hpe_disj 0 1 2 3 (by decide) (by decide) (by decide),
           hpe_disj 0 2 2 3 (by decide) (by decide) (by decide)⟩,
          hpe_disj 0 3 2 3 (by decide) (by decide) (by decide)⟩,
         hpe_disj 1 2 2 3 (by decide) (by decide) (by decide)⟩,
        hpe_disj 1 3 2 3 (by decide) (by decide) (by decide)⟩
    dsimp only [Ue]
    rw [Finset.card_union_of_disjoint hd23, Finset.card_union_of_disjoint hd13,
      Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd03,
      Finset.card_union_of_disjoint hd02]
  have hUe_bounds : 6 * (p - 17 * γ) * (s : ℝ) ^ 2 ≤ (Ue.card : ℝ) ∧
      (Ue.card : ℝ) ≤ 6 * (p + γ) * (s : ℝ) ^ 2 := by
    have h01 := hpe_card 0 1 (by decide)
    have h02 := hpe_card 0 2 (by decide)
    have h03 := hpe_card 0 3 (by decide)
    have h12 := hpe_card 1 2 (by decide)
    have h13 := hpe_card 1 3 (by decide)
    have h23 := hpe_card 2 3 (by decide)
    have hcast : (Ue.card : ℝ) = ((pairEdges 0 1).card : ℝ) + ((pairEdges 0 2).card : ℝ) +
        ((pairEdges 0 3).card : ℝ) + ((pairEdges 1 2).card : ℝ) + ((pairEdges 1 3).card : ℝ) +
        ((pairEdges 2 3).card : ℝ) := by exact_mod_cast hUe_card_eq
    constructor <;> linarith
  -- Step 3: Build the 6-uniform hypergraph `ℋ` on `U := {e : Sym2 V // e ∈ Ue}`.
  let U := {e : Sym2 V // e ∈ Ue}
  let goodK4s : Finset (Finset V) :=
    ((W 0 ×ˢ (W 1 ×ˢ (W 2 ×ˢ W 3))).filter (fun t =>
      s(t.1, t.2.1) ∈ Ue ∧ s(t.1, t.2.2.1) ∈ Ue ∧ s(t.1, t.2.2.2) ∈ Ue ∧
      s(t.2.1, t.2.2.1) ∈ Ue ∧ s(t.2.1, t.2.2.2) ∈ Ue ∧ s(t.2.2.1, t.2.2.2) ∈ Ue)).image
      (fun t => {t.1, t.2.1, t.2.2.1, t.2.2.2})
  have hgoodK4s_spec : ∀ K ∈ goodK4s,
      K ∈ k4Finset H ∧ cliqueEdgeFinset K ⊆ Ue ∧
      ∃ v₀ ∈ W 0, ∃ v₁ ∈ W 1, ∃ v₂ ∈ W 2, ∃ v₃ ∈ W 3, K = {v₀, v₁, v₂, v₃} := by
    intro K hK
    rcases Finset.mem_image.mp hK with ⟨⟨v₀, v₁, v₂, v₃⟩, hfilt, rfl⟩
    obtain ⟨hprod, h01, h02, h03, h12, h13, h23⟩ := Finset.mem_filter.mp hfilt
    obtain ⟨hv0, hv123⟩ := Finset.mem_product.mp hprod
    obtain ⟨hv1, hv23⟩ := Finset.mem_product.mp hv123
    obtain ⟨hv2, hv3⟩ := Finset.mem_product.mp hv23
    have hne : ∀ {a b : Fin 4} {x y : V}, a ≠ b → x ∈ W a → y ∈ W b → x ≠ y :=
      fun hab hx hy heq => Finset.disjoint_left.mp (hW_disj _ _ hab) hx (heq ▸ hy)
    have h01n := hne (by decide) hv0 hv1
    have h02n := hne (by decide) hv0 hv2
    have h03n := hne (by decide) hv0 hv3
    have h12n := hne (by decide) hv1 hv2
    have h13n := hne (by decide) hv1 hv3
    have h23n := hne (by decide) hv2 hv3
    have hadj01 := ((hmem_Ue_iff (by decide) hv0 hv1).mp h01).2.2.2.1
    have hadj02 := ((hmem_Ue_iff (by decide) hv0 hv2).mp h02).2.2.2.1
    have hadj03 := ((hmem_Ue_iff (by decide) hv0 hv3).mp h03).2.2.2.1
    have hadj12 := ((hmem_Ue_iff (by decide) hv1 hv2).mp h12).2.2.2.1
    have hadj13 := ((hmem_Ue_iff (by decide) hv1 hv3).mp h13).2.2.2.1
    have hadj23 := ((hmem_Ue_iff (by decide) hv2 hv3).mp h23).2.2.2.1
    have hcard : ({v₀, v₁, v₂, v₃} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [h23n]
      · simp [h12n, h13n]
      · simp [h01n, h02n, h03n]
    have hclq : H.IsClique ({v₀, v₁, v₂, v₃} : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hadj01
      · exact hadj02
      · exact hadj03
      · exact hadj01.symm
      · exact (hxy rfl).elim
      · exact hadj12
      · exact hadj13
      · exact hadj02.symm
      · exact hadj12.symm
      · exact (hxy rfl).elim
      · exact hadj23
      · exact hadj03.symm
      · exact hadj13.symm
      · exact hadj23.symm
      · exact (hxy rfl).elim
    refine ⟨mem_k4Finset.mpr ⟨by simpa using hclq, hcard⟩, ?_, v₀, hv0, v₁, hv1, v₂, hv2, v₃, hv3, rfl⟩
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hxy, hx, hy⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp he)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact h01
      · exact h02
      · exact h03
      · rwa [Sym2.eq_swap]
      · exact (hxy rfl).elim
      · exact h12
      · exact h13
      · rwa [Sym2.eq_swap]
      · rwa [Sym2.eq_swap]
      · exact (hxy rfl).elim
      · exact h23
      · rwa [Sym2.eq_swap]
      · rwa [Sym2.eq_swap]
      · rwa [Sym2.eq_swap]
      · exact (hxy rfl).elim
  let k4HE (K : Finset V) : Finset U := Finset.univ.filter (fun e : U => e.1 ∈ cliqueEdgeFinset K)
  have hk4HE_card : ∀ K ∈ goodK4s, (k4HE K).card = 6 := by
    intro K hK
    obtain ⟨hKk4, hsub, _⟩ := hgoodK4s_spec K hK
    have hcard6 : (cliqueEdgeFinset K).card = 6 := by
      rw [cliqueEdgeFinset_card, (mem_k4Finset.mp hKk4).2]; decide
    have hbij : (k4HE K).card = (cliqueEdgeFinset K).card := by
      refine Finset.card_bij (fun e _ => e.1) (fun e he => (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, hsub he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
    rw [hbij, hcard6]
  have hk4HE_inj : Set.InjOn k4HE (goodK4s : Set (Finset V)) := by
    intro K₁ hK₁ K₂ hK₂ heq
    obtain ⟨h1, hsub1, _⟩ := hgoodK4s_spec K₁ hK₁
    obtain ⟨h2, hsub2, _⟩ := hgoodK4s_spec K₂ hK₂
    refine cliqueEdgeFinset_inj_of_card_ge_two (by rw [(mem_k4Finset.mp h1).2]; omega)
      (by rw [(mem_k4Finset.mp h2).2]; omega) ?_
    ext e
    constructor
    · intro he
      have hmem : (⟨e, hsub1 he⟩ : U) ∈ k4HE K₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [heq] at hmem; exact (Finset.mem_filter.mp hmem).2
    · intro he
      have hmem : (⟨e, hsub2 he⟩ : U) ∈ k4HE K₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [← heq] at hmem; exact (Finset.mem_filter.mp hmem).2
  let ℋ : Finset (Finset U) := goodK4s.image k4HE
  have hℋ_unif : ∀ he ∈ ℋ, he.card = 6 := by
    intro he hhe
    rcases Finset.mem_image.mp hhe with ⟨K, hK, rfl⟩
    exact hk4HE_card K hK
  -- Helper: extract the unique vertex of `K ∈ goodK4s` in part `W a`.
  let vertIn (K : Finset V) (hK : K ∈ goodK4s) (a : Fin 4) : V :=
    let hsp := (hgoodK4s_spec K hK).2.2
    match a with
    | 0 => hsp.choose
    | 1 => hsp.choose_spec.2.choose
    | 2 => hsp.choose_spec.2.choose_spec.2.choose
    | 3 => hsp.choose_spec.2.choose_spec.2.choose_spec.2.choose
  have hvertIn_spec : ∀ (K : Finset V) (hK : K ∈ goodK4s) (a : Fin 4),
      vertIn K hK a ∈ W a ∧ vertIn K hK a ∈ K := by
    intro K hK a
    have hsp := (hgoodK4s_spec K hK).2.2
    rcases hsp.choose_spec with ⟨h0, h123⟩
    rcases h123.choose_spec with ⟨h1, h23⟩
    rcases h23.choose_spec with ⟨h2, h3_⟩
    rcases h3_.choose_spec with ⟨h3, hKe⟩
    fin_cases a
    · exact ⟨h0, @Eq.subst (Finset V) (fun S => vertIn K hK 0 ∈ S) _ K hKe.symm (by dsimp only [vertIn]; simp)⟩
    · exact ⟨h1, @Eq.subst (Finset V) (fun S => vertIn K hK 1 ∈ S) _ K hKe.symm (by dsimp only [vertIn]; simp)⟩
    · exact ⟨h2, @Eq.subst (Finset V) (fun S => vertIn K hK 2 ∈ S) _ K hKe.symm (by dsimp only [vertIn]; simp)⟩
    · exact ⟨h3, @Eq.subst (Finset V) (fun S => vertIn K hK 3 ∈ S) _ K hKe.symm (by dsimp only [vertIn]; simp)⟩
  have hK_eq_vertIn : ∀ (K : Finset V) (hK : K ∈ goodK4s),
      K = {vertIn K hK 0, vertIn K hK 1, vertIn K hK 2, vertIn K hK 3} := by
    intro K hK
    have hsp := (hgoodK4s_spec K hK).2.2
    rcases hsp.choose_spec with ⟨_, h123⟩
    rcases h123.choose_spec with ⟨_, h23⟩
    rcases h23.choose_spec with ⟨_, h3_⟩
    rcases h3_.choose_spec with ⟨_, hKe⟩
    exact hKe
  have hvertIn_unique : ∀ (K : Finset V) (hK : K ∈ goodK4s) (a : Fin 4) (x : V),
      x ∈ W a → x ∈ K → x = vertIn K hK a := by
    intro K hK a x hxW hxK
    rw [hK_eq_vertIn K hK] at hxK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxK
    have hpart : ∀ (b : Fin 4), x = vertIn K hK b → a = b := by
      intro b heq
      by_contra hne
      exact Finset.disjoint_left.mp (hW_disj a b hne) hxW (heq ▸ (hvertIn_spec K hK b).1)
    rcases hxK with h | h | h | h
    · rw [hpart 0 h]; exact h
    · rw [hpart 1 h]; exact h
    · rw [hpart 2 h]; exact h
    · rw [hpart 3 h]; exact h
  -- Degree bounds for `ℋ`: `(p^5 - 70 * γ) * s^2 ≤ hDeg ℋ e ≤ (p^5 + 20 * γ) * s^2`.
  have hℋ_deg : ∀ e : U,
      (p ^ 5 - 70 * γ) * (s : ℝ) ^ 2 ≤ (hDeg ℋ e : ℝ) ∧
      (hDeg ℋ e : ℝ) ≤ (p ^ 5 + 20 * γ) * (s : ℝ) ^ 2 := by
    intro e
    have hex_uv : ∃ (i j : Fin 4) (u v : V), isGoodOrdered i j u v ∧ e.1 = s(u, v) := by
      have heU := e.2
      simp only [Ue, Finset.mem_union] at heU
      rcases heU with ((((h | h) | h) | h) | h) | h
      · rcases Finset.mem_image.mp h with ⟨⟨u, v⟩, hf, heq⟩; exact ⟨0, 1, u, v, (Finset.mem_filter.mp hf).2, heq.symm⟩
      · rcases Finset.mem_image.mp h with ⟨⟨u, v⟩, hf, heq⟩; exact ⟨0, 2, u, v, (Finset.mem_filter.mp hf).2, heq.symm⟩
      · rcases Finset.mem_image.mp h with ⟨⟨u, v⟩, hf, heq⟩; exact ⟨0, 3, u, v, (Finset.mem_filter.mp hf).2, heq.symm⟩
      · rcases Finset.mem_image.mp h with ⟨⟨u, v⟩, hf, heq⟩; exact ⟨1, 2, u, v, (Finset.mem_filter.mp hf).2, heq.symm⟩
      · rcases Finset.mem_image.mp h with ⟨⟨u, v⟩, hf, heq⟩; exact ⟨1, 3, u, v, (Finset.mem_filter.mp hf).2, heq.symm⟩
      · rcases Finset.mem_image.mp h with ⟨⟨u, v⟩, hf, heq⟩; exact ⟨2, 3, u, v, (Finset.mem_filter.mp hf).2, heq.symm⟩
    obtain ⟨i, j, u, v, hgood, he_eq⟩ := hex_uv
    obtain ⟨hij, huG, hvG, hadj, hk_deg⟩ := hgood
    set k₁ := other4a i j
    set k₂ := other4b i j
    obtain ⟨hk₁i, hk₁j, hk₂i, hk₂j, hk₁₂, hcov4⟩ := other4_spec i j hij
    have huW : u ∈ W i := hGV_sub i huG
    have hvW : v ∈ W j := hGV_sub j hvG
    let A := (W k₁).filter (fun w => H.Adj u w ∧ H.Adj v w)
    let B := (W k₂).filter (fun w => H.Adj u w ∧ H.Adj v w)
    have hA_bounds := hk_deg k₁ hk₁i hk₁j
    have hB_bounds := hk_deg k₂ hk₂i hk₂j
    let goodPairs : Finset (V × V) :=
      (W k₁ ×ˢ W k₂).filter (fun p =>
        s(u, p.1) ∈ Ue ∧ s(v, p.1) ∈ Ue ∧ s(u, p.2) ∈ Ue ∧ s(v, p.2) ∈ Ue ∧ s(p.1, p.2) ∈ Ue)
    have hdeg_eq_gp : hDeg ℋ e = goodPairs.card := by
      have h1 : hDeg ℋ e = (goodK4s.filter (fun K => e.1 ∈ cliqueEdgeFinset K)).card := by
        unfold hDeg
        refine Finset.card_bij (fun he _ => (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1).choose) ?_ ?_ ?_
        · intro he hhe
          obtain ⟨hheℋ, he_in⟩ := Finset.mem_filter.mp hhe
          have hK := (Finset.mem_image.mp hheℋ).choose_spec
          refine Finset.mem_filter.mpr ⟨hK.1, ?_⟩
          rw [← hK.2] at he_in; exact (Finset.mem_filter.mp he_in).2
        · intro he₁ h1 he₂ h2 hch
          have hs1 := (Finset.mem_image.mp (Finset.mem_filter.mp h1).1).choose_spec.2
          have hs2 := (Finset.mem_image.mp (Finset.mem_filter.mp h2).1).choose_spec.2
          rw [← hs1, ← hs2, hch]
        · intro K hK
          obtain ⟨hKg, heK⟩ := Finset.mem_filter.mp hK
          refine ⟨k4HE K, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hKg,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heK⟩⟩, ?_⟩
          have hsp := (Finset.mem_image.mp (Finset.mem_image_of_mem k4HE hKg)).choose_spec
          exact hk4HE_inj hsp.1 hKg hsp.2
      rw [h1]
      refine Finset.card_bij (fun K hK =>
        (vertIn K (Finset.mem_filter.mp hK).1 k₁, vertIn K (Finset.mem_filter.mp hK).1 k₂)) ?_ ?_ ?_
      · intro K hK
        obtain ⟨hKg, heK⟩ := Finset.mem_filter.mp hK
        have hsubUe := (hgoodK4s_spec K hKg).2.1
        rw [he_eq] at heK
        obtain ⟨_, huK, hvK⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heK)
        have hw1 := hvertIn_spec K hKg k₁
        have hw2 := hvertIn_spec K hKg k₂
        have hne_fn : ∀ {a b : Fin 4} {x y : V}, a ≠ b → x ∈ W a → y ∈ W b → x ≠ y :=
          fun hab hx hy h => Finset.disjoint_left.mp (hW_disj _ _ hab) hx (h ▸ hy)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw1.1, hw2.1⟩,
          hsubUe (mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hne_fn hk₁i.symm huW hw1.1, huK, hw1.2⟩)),
          hsubUe (mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hne_fn hk₁j.symm hvW hw1.1, hvK, hw1.2⟩)),
          hsubUe (mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hne_fn hk₂i.symm huW hw2.1, huK, hw2.2⟩)),
          hsubUe (mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hne_fn hk₂j.symm hvW hw2.1, hvK, hw2.2⟩)),
          hsubUe (mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hne_fn hk₁₂ hw1.1 hw2.1, hw1.2, hw2.2⟩))⟩
      · intro K₁ hK₁ K₂ hK₂ hpair
        obtain ⟨hK₁g, heK₁⟩ := Finset.mem_filter.mp hK₁
        obtain ⟨hK₂g, heK₂⟩ := Finset.mem_filter.mp hK₂
        rw [he_eq] at heK₁ heK₂
        obtain ⟨_, hu1, hv1⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heK₁)
        obtain ⟨_, hu2, hv2⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heK₂)
        have hv_eq : ∀ a : Fin 4, vertIn K₁ hK₁g a = vertIn K₂ hK₂g a := by
          intro a
          rcases hcov4 a with ha | ha | ha | ha
          · rw [ha, ← hvertIn_unique K₁ hK₁g i u huW hu1, ← hvertIn_unique K₂ hK₂g i u huW hu2]
          · rw [ha, ← hvertIn_unique K₁ hK₁g j v hvW hv1, ← hvertIn_unique K₂ hK₂g j v hvW hv2]
          · rw [ha]; exact congrArg Prod.fst hpair
          · rw [ha]; exact congrArg Prod.snd hpair
        rw [hK_eq_vertIn K₁ hK₁g, hK_eq_vertIn K₂ hK₂g, hv_eq 0, hv_eq 1, hv_eq 2, hv_eq 3]
      · rintro ⟨w₁, w₂⟩ hgp
        obtain ⟨hprod, hu1, hv1, hu2, hv2, h12⟩ := Finset.mem_filter.mp hgp
        obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hprod
        have huvUe : s(u, v) ∈ Ue := he_eq ▸ e.2
        let pick (a : Fin 4) : V :=
          if a = i then u else if a = j then v else if a = k₁ then w₁ else w₂
        have hp_i : pick i = u := by simp [pick]
        have hp_j : pick j = v := by simp [pick, hij.symm]
        have hp_k1 : pick k₁ = w₁ := by dsimp only [pick]; rw [ite_eq_right hk₁i, ite_eq_right hk₁j, ite_eq_left rfl]
        have hp_k2 : pick k₂ = w₂ := by
          dsimp only [pick]; rw [ite_eq_right hk₂i, ite_eq_right hk₂j, ite_eq_right hk₁₂.symm]
        have hpick_W : ∀ a : Fin 4, pick a ∈ W a := by
          intro a
          rcases hcov4 a with ha | ha | ha | ha
          · rw [ha, hp_i]; exact huW
          · rw [ha, hp_j]; exact hvW
          · rw [ha, hp_k1]; exact hw1
          · rw [ha, hp_k2]; exact hw2
        have hpick_edge : ∀ a b : Fin 4, a ≠ b → s(pick a, pick b) ∈ Ue := by
          intro a b hab
          rcases hcov4 a with ha | ha | ha | ha <;> rcases hcov4 b with hb | hb | hb | hb
          · exact (hab (ha.trans hb.symm)).elim
          · rw [ha, hb, hp_i, hp_j]; exact huvUe
          · rw [ha, hb, hp_i, hp_k1]; exact hu1
          · rw [ha, hb, hp_i, hp_k2]; exact hu2
          · rw [ha, hb, hp_j, hp_i, Sym2.eq_swap]; exact huvUe
          · exact (hab (ha.trans hb.symm)).elim
          · rw [ha, hb, hp_j, hp_k1]; exact hv1
          · rw [ha, hb, hp_j, hp_k2]; exact hv2
          · rw [ha, hb, hp_k1, hp_i, Sym2.eq_swap]; exact hu1
          · rw [ha, hb, hp_k1, hp_j, Sym2.eq_swap]; exact hv1
          · exact (hab (ha.trans hb.symm)).elim
          · rw [ha, hb, hp_k1, hp_k2]; exact h12
          · rw [ha, hb, hp_k2, hp_i, Sym2.eq_swap]; exact hu2
          · rw [ha, hb, hp_k2, hp_j, Sym2.eq_swap]; exact hv2
          · rw [ha, hb, hp_k2, hp_k1, Sym2.eq_swap]; exact h12
          · exact (hab (ha.trans hb.symm)).elim
        let K : Finset V := {pick 0, pick 1, pick 2, pick 3}
        have hKg : K ∈ goodK4s :=
          Finset.mem_image.mpr ⟨(pick 0, pick 1, pick 2, pick 3),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpick_W 0, Finset.mem_product.mpr
              ⟨hpick_W 1, Finset.mem_product.mpr ⟨hpick_W 2, hpick_W 3⟩⟩⟩,
              hpick_edge 0 1 (by decide), hpick_edge 0 2 (by decide), hpick_edge 0 3 (by decide),
              hpick_edge 1 2 (by decide), hpick_edge 1 3 (by decide), hpick_edge 2 3 (by decide)⟩, rfl⟩
        have hpick_in_K : ∀ a : Fin 4, pick a ∈ K := fun a => by fin_cases a <;> simp [K]
        have huK : u ∈ K := hp_i ▸ hpick_in_K i
        have hvK : v ∈ K := hp_j ▸ hpick_in_K j
        have hw1K : w₁ ∈ K := hp_k1 ▸ hpick_in_K k₁
        have hw2K : w₂ ∈ K := hp_k2 ▸ hpick_in_K k₂
        have huv : u ≠ v := fun h => Finset.disjoint_left.mp (hW_disj i j hij) huW (h ▸ hvW)
        have hK_filt : K ∈ goodK4s.filter (fun K => e.1 ∈ cliqueEdgeFinset K) :=
          Finset.mem_filter.mpr ⟨hKg, by rw [he_eq]; exact mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨huv, huK, hvK⟩)⟩
        refine ⟨K, hK_filt, Prod.ext (hvertIn_unique K hKg k₁ w₁ hw1 hw1K).symm
          (hvertIn_unique K hKg k₂ w₂ hw2 hw2K).symm⟩
    rw [hdeg_eq_gp]
    -- Apply `BipRegular H (W k₁) (W k₂) p γ` to `(A, B)`.
    have hAB_reg : |((H.interedges A B).card : ℝ) - p * ((A.card : ℝ) * (B.card : ℝ))| ≤
        γ * ((A.card : ℝ) * (B.card : ℝ)) := by
      refine hreg k₁ k₂ hk₁₂ A (Finset.filter_subset _ _) B (Finset.filter_subset _ _) ?_ ?_
      · rw [hW_card k₁]; nlinarith [hA_bounds.1]
      · rw [hW_card k₂]; nlinarith [hB_bounds.1]
    have hAB_hi : ((H.interedges A B).card : ℝ) ≤ (p ^ 5 + 20 * γ) * (s : ℝ) ^ 2 := by
      have h1 := (abs_le.mp hAB_reg).2
      have h2 : (A.card : ℝ) * (B.card : ℝ) ≤ ((p ^ 2 + 3 * γ) * (s : ℝ)) ^ 2 := by
        rw [sq]; exact mul_le_mul hA_bounds.2 hB_bounds.2 (Nat.cast_nonneg _) (by positivity)
      have h3 : (p + γ) * (p ^ 2 + 3 * γ) ^ 2 ≤ p ^ 5 + 20 * γ := by
        have hpoly : p ^ 5 + 20 * γ - (p + γ) * (p ^ 2 + 3 * γ) ^ 2 =
            γ * (20 - 6 * p ^ 3 - p ^ 4 - 9 * p * γ - 6 * p ^ 2 * γ - 9 * γ ^ 2) := by ring
        have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp0.le hp1
        have hp4 : p ^ 4 ≤ 1 := pow_le_one₀ hp0.le hp1
        have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le hp1
        nlinarith
      have h4 : (p + γ) * ((A.card : ℝ) * (B.card : ℝ)) ≤ (p + γ) * ((p ^ 2 + 3 * γ) * (s : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : (p + γ) * ((p ^ 2 + 3 * γ) * (s : ℝ)) ^ 2 = (p + γ) * (p ^ 2 + 3 * γ) ^ 2 * (s : ℝ) ^ 2 := by ring
      nlinarith [sq_nonneg (s : ℝ)]
    have hAB_lo : (p ^ 5 - 20 * γ) * (s : ℝ) ^ 2 ≤ ((H.interedges A B).card : ℝ) := by
      have h1 := (abs_le.mp hAB_reg).1
      have h2 : ((p ^ 2 - 3 * γ) * (s : ℝ)) ^ 2 ≤ (A.card : ℝ) * (B.card : ℝ) := by
        rw [sq]; exact mul_le_mul hA_bounds.1 hB_bounds.1 (by nlinarith) (Nat.cast_nonneg _)
      have h3 : p ^ 5 - 20 * γ ≤ (p - γ) * (p ^ 2 - 3 * γ) ^ 2 := by
        have hpoly : (p - γ) * (p ^ 2 - 3 * γ) ^ 2 - (p ^ 5 - 20 * γ) =
            γ * (20 - 6 * p ^ 3 - p ^ 4 + 9 * p * γ + 6 * p ^ 2 * γ - 9 * γ ^ 2) := by ring
        have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ hp0.le hp1
        have hp4 : p ^ 4 ≤ 1 := pow_le_one₀ hp0.le hp1
        have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le hp1
        nlinarith
      have h4 : (p - γ) * ((p ^ 2 - 3 * γ) * (s : ℝ)) ^ 2 ≤ (p - γ) * ((A.card : ℝ) * (B.card : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have h5 : (p - γ) * ((p ^ 2 - 3 * γ) * (s : ℝ)) ^ 2 = (p - γ) * (p ^ 2 - 3 * γ) ^ 2 * (s : ℝ) ^ 2 := by ring
      nlinarith [sq_nonneg (s : ℝ)]
    have hgp_sub : goodPairs ⊆ H.interedges A B := by
      rintro ⟨w₁, w₂⟩ hp
      obtain ⟨hprod, hu1, hv1, hu2, hv2, h12⟩ := Finset.mem_filter.mp hp
      obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp hprod
      refine H.mem_interedges_iff.mpr ⟨Finset.mem_filter.mpr ⟨hw1,
        ((hmem_Ue_iff hk₁i.symm huW hw1).mp hu1).2.2.2.1,
        ((hmem_Ue_iff hk₁j.symm hvW hw1).mp hv1).2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨hw2,
        ((hmem_Ue_iff hk₂i.symm huW hw2).mp hu2).2.2.2.1,
        ((hmem_Ue_iff hk₂j.symm hvW hw2).mp hv2).2.2.2.1⟩,
        ((hmem_Ue_iff hk₁₂ hw1 hw2).mp h12).2.2.2.1⟩
    constructor
    · -- Bound `|(H.interedges A B) \ goodPairs| ≤ 50 * γ * s^2`.
      let S1 := ((W k₁).filter (fun w => H.Adj u w ∧ s(u, w) ∉ Ue)) ×ˢ W k₂
      let S2 := ((W k₁).filter (fun w => H.Adj v w ∧ s(v, w) ∉ Ue)) ×ˢ W k₂
      let S3 := W k₁ ×ˢ ((W k₂).filter (fun w => H.Adj u w ∧ s(u, w) ∉ Ue))
      let S4 := W k₁ ×ˢ ((W k₂).filter (fun w => H.Adj v w ∧ s(v, w) ∉ Ue))
      let S5 := (GV k₁).biUnion (fun w₁ =>
        ((W k₂).filter (fun w₂ => H.Adj w₁ w₂ ∧ s(w₁, w₂) ∉ Ue)).map ⟨(w₁, ·), Prod.mk_right_injective w₁⟩)
      have hsd_sub : (H.interedges A B) \ goodPairs ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
        rintro ⟨w₁, w₂⟩ hp
        obtain ⟨hinter, hngp⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hw1A, hw2B, hadj12⟩ := H.mem_interedges_iff.mp hinter
        obtain ⟨hw1, hu1, hv1⟩ := Finset.mem_filter.mp hw1A
        obtain ⟨hw2, hu2, hv2⟩ := Finset.mem_filter.mp hw2B
        by_cases e1 : s(u, w₁) ∈ Ue
        · by_cases e2 : s(v, w₁) ∈ Ue
          · by_cases e3 : s(u, w₂) ∈ Ue
            · by_cases e4 : s(v, w₂) ∈ Ue
              · have e5 : s(w₁, w₂) ∉ Ue := fun h5 =>
                  hngp (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw1, hw2⟩, e1, e2, e3, e4, h5⟩)
                have hw1G : w₁ ∈ GV k₁ := ((hmem_Ue_iff hk₁i.symm huW hw1).mp e1).2.2.1
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w₁, hw1G,
                  Finset.mem_map.mpr ⟨w₂, Finset.mem_filter.mpr ⟨hw2, hadj12, e5⟩, rfl⟩⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_product.mpr ⟨hw1, Finset.mem_filter.mpr ⟨hw2, hv2, e4⟩⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_product.mpr ⟨hw1, Finset.mem_filter.mpr ⟨hw2, hu2, e3⟩⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hw1, hv1, e2⟩, hw2⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hw1, hu1, e1⟩, hw2⟩))))
      have hS1 : (S1.card : ℝ) ≤ 10 * γ * (s : ℝ) ^ 2 := by
        dsimp only [S1]; rw [Finset.card_product, Nat.cast_mul, hW_card k₂]
        have := mul_le_mul_of_nonneg_right (hbad_edge_deg i k₁ hk₁i.symm u huG) hs_pos_r.le
        linarith
      have hS2 : (S2.card : ℝ) ≤ 10 * γ * (s : ℝ) ^ 2 := by
        dsimp only [S2]; rw [Finset.card_product, Nat.cast_mul, hW_card k₂]
        have := mul_le_mul_of_nonneg_right (hbad_edge_deg j k₁ hk₁j.symm v hvG) hs_pos_r.le
        linarith
      have hS3 : (S3.card : ℝ) ≤ 10 * γ * (s : ℝ) ^ 2 := by
        dsimp only [S3]; rw [Finset.card_product, Nat.cast_mul, hW_card k₁]
        have := mul_le_mul_of_nonneg_left (hbad_edge_deg i k₂ hk₂i.symm u huG) hs_pos_r.le
        linarith
      have hS4 : (S4.card : ℝ) ≤ 10 * γ * (s : ℝ) ^ 2 := by
        dsimp only [S4]; rw [Finset.card_product, Nat.cast_mul, hW_card k₁]
        have := mul_le_mul_of_nonneg_left (hbad_edge_deg j k₂ hk₂j.symm v hvG) hs_pos_r.le
        linarith
      have hS5 : (S5.card : ℝ) ≤ 10 * γ * (s : ℝ) ^ 2 := by
        have hnat : S5.card ≤ ∑ w₁ ∈ GV k₁, ((W k₂).filter (fun w₂ => H.Adj w₁ w₂ ∧ s(w₁, w₂) ∉ Ue)).card := by
          calc S5.card ≤ ∑ w₁ ∈ GV k₁,
                (((W k₂).filter (fun w₂ => H.Adj w₁ w₂ ∧ s(w₁, w₂) ∉ Ue)).map
                  ⟨(w₁, ·), Prod.mk_right_injective w₁⟩).card := Finset.card_biUnion_le
            _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.card_map _)
        have hcast : (S5.card : ℝ) ≤
            ∑ w₁ ∈ GV k₁, (((W k₂).filter (fun w₂ => H.Adj w₁ w₂ ∧ s(w₁, w₂) ∉ Ue)).card : ℝ) := by
          exact_mod_cast hnat
        calc (S5.card : ℝ) ≤ ∑ _w₁ ∈ GV k₁, (10 * γ * (s : ℝ)) :=
              hcast.trans (Finset.sum_le_sum (fun w₁ hw₁ => hbad_edge_deg k₁ k₂ hk₁₂ w₁ hw₁))
          _ = ((GV k₁).card : ℝ) * (10 * γ * (s : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (s : ℝ) * (10 * γ * (s : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have : (GV k₁).card ≤ s := (Finset.card_le_card (hGV_sub k₁)).trans_eq (hW_card k₁)
              exact_mod_cast this
          _ = 10 * γ * (s : ℝ) ^ 2 := by ring
      have hsd_card : (((H.interedges A B) \ goodPairs).card : ℝ) ≤
          (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) + (S5.card : ℝ) := by
        have hnat : ((H.interedges A B) \ goodPairs).card ≤
            S1.card + S2.card + S3.card + S4.card + S5.card :=
          (Finset.card_le_card hsd_sub).trans
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
                (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
                  (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _))
        exact_mod_cast hnat
      have hsum : goodPairs.card + ((H.interedges A B) \ goodPairs).card = (H.interedges A B).card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hgp_sub]
      have hsum_r : (goodPairs.card : ℝ) + (((H.interedges A B) \ goodPairs).card : ℝ) =
          ((H.interedges A B).card : ℝ) := by exact_mod_cast hsum
      linarith
    · have hle : (goodPairs.card : ℝ) ≤ ((H.interedges A B).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hgp_sub
      exact hle.trans hAB_hi
  -- Codegree bound for `ℋ`: `Δ₂ = s` (two distinct edges fix ≥ 3 vertices in ≥ 3 parts).
  have hℋ_codeg : ∀ e₁ e₂ : U, e₁ ≠ e₂ → hCodeg ℋ e₁ e₂ ≤ s := by
    intro e₁ e₂ hne
    unfold hCodeg
    by_cases hne_set : (ℋ.filter (fun he => e₁ ∈ he ∧ e₂ ∈ he)).Nonempty
    · obtain ⟨he₀, hhe₀⟩ := hne_set
      obtain ⟨hhe₀ℋ, he₁_0, he₂_0⟩ := Finset.mem_filter.mp hhe₀
      rcases Finset.mem_image.mp hhe₀ℋ with ⟨K₀, hK₀, rfl⟩
      -- Any `K ∈ goodK4s` containing `e₁.1` and `e₂.1` contains at least 3 distinct vertices `a, b, c`
      -- from `e₁.1 ∪ e₂.1`, hence 3 fixed parts; only the 4th part `m` can vary (`≤ s` choices)!
      have h1a : e₁.1 ∈ cliqueEdgeFinset K₀ := (Finset.mem_filter.mp he₁_0).2
      have h1b : e₂.1 ∈ cliqueEdgeFinset K₀ := (Finset.mem_filter.mp he₂_0).2
      -- Extract 3 distinct vertices `a, b, c` that belong to EVERY `K` containing `e₁.1` and `e₂.1`.
      have h3v : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          ∀ K : Finset V, e₁.1 ∈ cliqueEdgeFinset K → e₂.1 ∈ cliqueEdgeFinset K →
            a ∈ K ∧ b ∈ K ∧ c ∈ K := by
        rcases e₁ with ⟨e₁v, _⟩; rcases e₂ with ⟨e₂v, _⟩
        have hne_v : e₁v ≠ e₂v := fun h => hne (Subtype.ext h)
        induction e₁v using Sym2.ind with
        | _ a b =>
          induction e₂v using Sym2.ind with
          | _ c d =>
            obtain ⟨hab, _, _⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp h1a)
            obtain ⟨hcd, _, _⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp h1b)
            by_cases hc : c = a ∨ c = b
            · by_cases hd : d = a ∨ d = b
              · exfalso; apply hne_v
                rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
                · exact (hcd rfl).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hcd rfl).elim
              · push Not at hd
                refine ⟨a, b, d, hab, hd.1.symm, hd.2.symm, fun K hK1 hK2 => ?_⟩
                obtain ⟨_, ha, hb⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp hK1)
                obtain ⟨_, _, hdK⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp hK2)
                exact ⟨ha, hb, hdK⟩
            · push Not at hc
              refine ⟨a, b, c, hab, hc.1.symm, hc.2.symm, fun K hK1 hK2 => ?_⟩
              obtain ⟨_, ha, hb⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp hK1)
              obtain ⟨_, hcK, _⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp hK2)
              exact ⟨ha, hb, hcK⟩
      obtain ⟨a, b, c, hab, hac, hbc, hall⟩ := h3v
      obtain ⟨ha0, hb0, hc0⟩ := hall K₀ h1a h1b
      -- Locate the distinct parts `ia, ib, ic` of `a, b, c` in `K₀`.
      have hpart_of : ∀ x ∈ K₀, ∃ i : Fin 4, x ∈ W i := by
        intro x hx
        rw [hK_eq_vertIn K₀ hK₀] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, (hvertIn_spec K₀ hK₀ 0).1⟩
        · exact ⟨1, (hvertIn_spec K₀ hK₀ 1).1⟩
        · exact ⟨2, (hvertIn_spec K₀ hK₀ 2).1⟩
        · exact ⟨3, (hvertIn_spec K₀ hK₀ 3).1⟩
      obtain ⟨ia, hia⟩ := hpart_of a ha0
      obtain ⟨ib, hib⟩ := hpart_of b hb0
      obtain ⟨ic, hic⟩ := hpart_of c hc0
      have hia_ib : ia ≠ ib := fun h => hab ((hvertIn_unique K₀ hK₀ ia a hia ha0).trans
        (h ▸ (hvertIn_unique K₀ hK₀ ib b hib hb0).symm))
      have hia_ic : ia ≠ ic := fun h => hac ((hvertIn_unique K₀ hK₀ ia a hia ha0).trans
        (h ▸ (hvertIn_unique K₀ hK₀ ic c hic hc0).symm))
      have hib_ic : ib ≠ ic := fun h => hbc ((hvertIn_unique K₀ hK₀ ib b hib hb0).trans
        (h ▸ (hvertIn_unique K₀ hK₀ ic c hic hc0).symm))
      -- Find the remaining 4th index `im : Fin 4`.
      have hex_m : ∃ im : Fin 4, ∀ t : Fin 4, t = ia ∨ t = ib ∨ t = ic ∨ t = im := by
        have h3card : ({ia, ib, ic} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hib_ic]
          · simp [hia_ib, hia_ic]
        have hcomp : ((Finset.univ : Finset (Fin 4)) \ {ia, ib, ic}).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h3card]
        obtain ⟨im, him⟩ := Finset.card_eq_one.mp hcomp
        refine ⟨im, fun t => ?_⟩
        by_cases ht : t ∈ ({ia, ib, ic} : Finset (Fin 4))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ht; tauto
        · have hmem : t ∈ (Finset.univ : Finset (Fin 4)) \ {ia, ib, ic} :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩
          rw [him, Finset.mem_singleton] at hmem; tauto
      obtain ⟨im, hcov_m⟩ := hex_m
      -- Inject `ℋ.filter (fun he => e₁ ∈ he ∧ e₂ ∈ he)` into `W im` via `vertIn K hK im`!
      rw [← hW_card im]
      refine Finset.card_le_card_of_injOn
        (fun he => if h : he ∈ ℋ then vertIn (Finset.mem_image.mp h).choose
          (Finset.mem_image.mp h).choose_spec.1 im else a) ?_ ?_
      · intro he hhe
        have hheℋ := (Finset.mem_filter.mp hhe).1
        dsimp only
        rw [dite_eq_left hheℋ]
        exact (hvertIn_spec (Finset.mem_image.mp hheℋ).choose (Finset.mem_image.mp hheℋ).choose_spec.1 im).1
      · intro he₁ h1 he₂ h2 heq
        have h1ℋ := (Finset.mem_filter.mp h1).1
        have h2ℋ := (Finset.mem_filter.mp h2).1
        dsimp only at heq
        rw [dite_eq_left h1ℋ, dite_eq_left h2ℋ] at heq
        set K₁ := (Finset.mem_image.mp h1ℋ).choose
        set K₂ := (Finset.mem_image.mp h2ℋ).choose
        have hK₁g := (Finset.mem_image.mp h1ℋ).choose_spec.1
        have hK₁e := (Finset.mem_image.mp h1ℋ).choose_spec.2
        have hK₂g := (Finset.mem_image.mp h2ℋ).choose_spec.1
        have hK₂e := (Finset.mem_image.mp h2ℋ).choose_spec.2
        have he₁K1 : e₁.1 ∈ cliqueEdgeFinset K₁ := by
          have := (Finset.mem_filter.mp h1).2.1; rw [← hK₁e] at this; exact (Finset.mem_filter.mp this).2
        have he₂K1 : e₂.1 ∈ cliqueEdgeFinset K₁ := by
          have := (Finset.mem_filter.mp h1).2.2; rw [← hK₁e] at this; exact (Finset.mem_filter.mp this).2
        have he₁K2 : e₁.1 ∈ cliqueEdgeFinset K₂ := by
          have := (Finset.mem_filter.mp h2).2.1; rw [← hK₂e] at this; exact (Finset.mem_filter.mp this).2
        have he₂K2 : e₂.1 ∈ cliqueEdgeFinset K₂ := by
          have := (Finset.mem_filter.mp h2).2.2; rw [← hK₂e] at this; exact (Finset.mem_filter.mp this).2
        obtain ⟨ha1, hb1, hc1⟩ := hall K₁ he₁K1 he₂K1
        obtain ⟨ha2, hb2, hc2⟩ := hall K₂ he₁K2 he₂K2
        have hv_eq : ∀ t : Fin 4, vertIn K₁ hK₁g t = vertIn K₂ hK₂g t := by
          intro t
          rcases hcov_m t with ht | ht | ht | ht
          · rw [ht, ← hvertIn_unique K₁ hK₁g ia a hia ha1, ← hvertIn_unique K₂ hK₂g ia a hia ha2]
          · rw [ht, ← hvertIn_unique K₁ hK₁g ib b hib hb1, ← hvertIn_unique K₂ hK₂g ib b hib hb2]
          · rw [ht, ← hvertIn_unique K₁ hK₁g ic c hic hc1, ← hvertIn_unique K₂ hK₂g ic c hic hc2]
          · rw [ht]; exact heq
        have hKeq : K₁ = K₂ := by
          rw [hK_eq_vertIn K₁ hK₁g, hK_eq_vertIn K₂ hK₂g, hv_eq 0, hv_eq 1, hv_eq 2, hv_eq 3]
        rw [← hK₁e, ← hK₂e]
        exact congrArg k4HE hKeq
    · rw [Finset.not_nonempty_iff_eq_empty] at hne_set
      rw [hne_set, Finset.card_empty]; exact Nat.zero_le s
  -- Step 4: Apply `pippenger_matching` (`k₀ = 6`, `Δ₂ = s`)!
  let D : ℕ := Nat.ceil ((p ^ 5 + 20 * γ) * (s : ℝ) ^ 2)
  have hD_ge : (p ^ 5 + 20 * γ) * (s : ℝ) ^ 2 ≤ (D : ℝ) := Nat.le_ceil _
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (by positivity) hD_ge
  have hD_pos : 1 ≤ D := by have : 0 < D := Nat.cast_pos.mp hD_pos_r; omega
  have hD_le : (D : ℝ) ≤ (p ^ 5 + 20 * γ) * (s : ℝ) ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hD_deg : ∀ e : U, hDeg ℋ e ≤ D := by
    intro e
    have h := (hℋ_deg e).2.trans hD_ge
    exact_mod_cast h
  have hρ_sat : ((s : ℝ) + 1) / (D : ℝ) ≤ ρ := by
    have hs_rho : 4 / (ρ * τ ^ 5) ≤ (s : ℝ) := by
      have h1 : Nat.ceil (4 / (ρ * τ ^ 5)) ≤ s := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h4 : 4 ≤ ρ * (τ ^ 5 * (s : ℝ)) := by
      rw [div_le_iff₀ (by positivity)] at hs_rho; nlinarith
    have hs1 : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
      linarith
    have hp5s2_le_D : τ ^ 5 * (s : ℝ) ^ 2 ≤ (D : ℝ) := by
      have : τ ^ 5 * (s : ℝ) ^ 2 ≤ p ^ 5 * (s : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hτ5_le_p5 (sq_nonneg _)
      nlinarith [sq_nonneg (s : ℝ)]
    rw [div_le_iff₀ hD_pos_r]
    have h1 : 2 * (s : ℝ) ≤ ρ * (τ ^ 5 * (s : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_right h4 hs_pos_r.le
      nlinarith
    nlinarith
  obtain ⟨M, hM, hM_card⟩ := hpip ℋ D s hℋ_unif hD_pos hD_deg hℋ_codeg hρ_sat
  -- Pull back matching `M ⊆ ℋ` to `𝒬 ⊆ goodK4s ⊆ k4Finset H`.
  let 𝒬 : Finset (Finset V) := goodK4s.filter (fun K => k4HE K ∈ M)
  have h𝒬_card : 𝒬.card = M.card := by
    refine Finset.card_bij (fun K _ => k4HE K) (fun K hK => (Finset.mem_filter.mp hK).2)
      (fun K₁ hK₁ K₂ hK₂ heq => hk4HE_inj (Finset.mem_filter.mp hK₁).1 (Finset.mem_filter.mp hK₂).1 heq)
      (fun he hhe => ?_)
    rcases Finset.mem_image.mp (hM.1 hhe) with ⟨K, hK, rfl⟩
    exact ⟨K, Finset.mem_filter.mpr ⟨hK, hhe⟩, rfl⟩
  refine ⟨𝒬, fun K hK => (hgoodK4s_spec K (Finset.mem_filter.mp hK).1).1, ?_, ?_⟩
  · intro K₁ hK₁ K₂ hK₂ hne
    have hK₁g := (Finset.mem_filter.mp hK₁).1
    have hK₂g := (Finset.mem_filter.mp hK₂).1
    have hne_he : k4HE K₁ ≠ k4HE K₂ := fun h => hne (hk4HE_inj hK₁g hK₂g h)
    have hdisj := hM.2 (k4HE K₁) (Finset.mem_filter.mp hK₁).2 (k4HE K₂) (Finset.mem_filter.mp hK₂).2 hne_he
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have heUe : e ∈ Ue := (hgoodK4s_spec K₁ hK₁g).2.1 he₁
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨e, heUe⟩ : U), he₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨e, heUe⟩ : U), he₂⟩)
  · rw [h𝒬_card]
    have hdouble : 6 * ℋ.card = ∑ e : U, hDeg ℋ e := by
      have h1 : ∑ he ∈ ℋ, he.card = ∑ e : U, hDeg ℋ e := by
        simp only [hDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun he _ => ?_)
        rw [← Finset.sum_filter]
        have hset : (Finset.univ : Finset U).filter (fun e => e ∈ he) = he := by ext e; simp
        rw [hset]
      rw [← h1]
      calc 6 * ℋ.card = ∑ _he ∈ ℋ, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ he ∈ ℋ, he.card := Finset.sum_congr rfl (fun he hhe => (hℋ_unif he hhe).symm)
    have hℋ_ge : (Fintype.card U : ℝ) * ((p ^ 5 - 70 * γ) * (s : ℝ) ^ 2) ≤ 6 * (ℋ.card : ℝ) := by
      have hcast : 6 * (ℋ.card : ℝ) = ∑ e : U, (hDeg ℋ e : ℝ) := by exact_mod_cast hdouble
      rw [hcast]
      calc (Fintype.card U : ℝ) * ((p ^ 5 - 70 * γ) * (s : ℝ) ^ 2)
          = ∑ _e : U, ((p ^ 5 - 70 * γ) * (s : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ e : U, (hDeg ℋ e : ℝ) := Finset.sum_le_sum (fun e _ => (hℋ_deg e).1)
    have hU_card_eq : (Fintype.card U : ℝ) = (Ue.card : ℝ) := by exact_mod_cast Fintype.card_coe Ue
    have hratio : 1 - ε₀ / 4 ≤ ((p ^ 5 - 70 * γ) * (s : ℝ) ^ 2) / (D : ℝ) := by
      rw [le_div_iff₀ hD_pos_r]
      have hs_eps : 32 / (ε₀ * τ ^ 5) ≤ (s : ℝ) := by
        have h1 : Nat.ceil (32 / (ε₀ * τ ^ 5)) ≤ s := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have h1_le : 1 ≤ (ε₀ / 8) * p ^ 5 * (s : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)] at hs_eps
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        have : (ε₀ / 8) * τ ^ 5 * (s : ℝ) ^ 2 ≤ (ε₀ / 8) * p ^ 5 * (s : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ5_le_p5 (by positivity)) (sq_nonneg _)
        nlinarith
      have hγ_term : 90 * γ ≤ (ε₀ / 8) * p ^ 5 := by linarith
      have hmul_γ : 90 * γ * (s : ℝ) ^ 2 ≤ (ε₀ / 8) * p ^ 5 * (s : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hγ_term (sq_nonneg _)
      by_cases hε4 : ε₀ ≤ 4
      · have hD_ub : (1 - ε₀ / 4) * (D : ℝ) ≤ (1 - ε₀ / 4) * ((p ^ 5 + 20 * γ) * (s : ℝ) ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left hD_le (by linarith)
        have h1 : (1 - ε₀ / 4) * ((p ^ 5 + 20 * γ) * (s : ℝ) ^ 2 + 1) ≤
            (p ^ 5 + 20 * γ) * (s : ℝ) ^ 2 + 1 - (ε₀ / 4) * p ^ 5 * (s : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (s : ℝ)]
        linarith
      · have hneg : (1 - ε₀ / 4) * (D : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hD_pos_r.le
        have hpos : 0 ≤ (p ^ 5 - 70 * γ) * (s : ℝ) ^ 2 := by nlinarith [sq_nonneg (s : ℝ)]
        linarith
    have hHD_ge : (p - 17 * γ) * (1 - ε₀ / 4) * (s : ℝ) ^ 2 ≤ (ℋ.card : ℝ) / (D : ℝ) := by
      have h1 : ((Ue.card : ℝ) / 6) * (((p ^ 5 - 70 * γ) * (s : ℝ) ^ 2) / (D : ℝ)) ≤
          (ℋ.card : ℝ) / (D : ℝ) := by
        rw [div_mul_div_comm]
        have heq : (ℋ.card : ℝ) / (D : ℝ) = (6 * (ℋ.card : ℝ)) / (6 * (D : ℝ)) := by field_simp
        rw [heq, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 6 * (D : ℝ)), ← hU_card_eq]
        exact hℋ_ge
      by_cases hε4 : ε₀ ≤ 4
      · have hU6 : (p - 17 * γ) * (s : ℝ) ^ 2 ≤ (Ue.card : ℝ) / 6 := by linarith [hUe_bounds.1]
        have h2 : (p - 17 * γ) * (s : ℝ) ^ 2 * (1 - ε₀ / 4) ≤
            ((Ue.card : ℝ) / 6) * (((p ^ 5 - 70 * γ) * (s : ℝ) ^ 2) / (D : ℝ)) :=
          mul_le_mul hU6 hratio (by linarith) (by positivity)
        linarith
      · have hneg : (p - 17 * γ) * (1 - ε₀ / 4) * (s : ℝ) ^ 2 ≤ 0 := by
          have : 0 ≤ (p - 17 * γ) * (s : ℝ) ^ 2 := by nlinarith [sq_nonneg (s : ℝ)]
          nlinarith
        exact hneg.trans (by positivity)
    have hδ_U : δ * (Fintype.card U : ℝ) ≤ (ε₀ / 4) * (s : ℝ) ^ 2 := by
      rw [hU_card_eq]
      have hδ32 : δ ≤ ε₀ / 32 := min_le_left _ _
      have hUe_le8 : (Ue.card : ℝ) ≤ 8 * (s : ℝ) ^ 2 := by nlinarith [hUe_bounds.2]
      calc δ * (Ue.card : ℝ) ≤ (ε₀ / 32) * (8 * (s : ℝ) ^ 2) :=
            mul_le_mul hδ32 hUe_le8 (Nat.cast_nonneg _) (by positivity)
        _ = (ε₀ / 4) * (s : ℝ) ^ 2 := by ring
    have hδ_le_eps : δ ≤ ε₀ / 32 := min_le_left _ _
    have h1md : 0 ≤ 1 - δ := by linarith [min_le_right (ε₀ / 32) (1 / 4 : ℝ)]
    have hstep : (1 - δ) * ((p - 17 * γ) * (1 - ε₀ / 4) * (s : ℝ) ^ 2) - (ε₀ / 4) * (s : ℝ) ^ 2 ≤
        (M.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hHD_ge h1md
      linarith
    by_cases hε_big : p ≤ ε₀
    · have hle0 : (p - ε₀) * (s : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      exact hle0.trans (Nat.cast_nonneg M.card)
    · push Not at hε_big
      have hε1 : ε₀ ≤ 1 := by linarith
      have h17γ : 17 * γ ≤ ε₀ / 8 := by
        have hp5_le1 : p ^ 5 ≤ 1 := pow_le_one₀ hp0.le hp1
        nlinarith
      have hfinal_coeff : p - ε₀ ≤ (1 - δ) * ((p - 17 * γ) * (1 - ε₀ / 4)) - ε₀ / 4 := by
        have h1 : p - ε₀ / 8 ≤ p - 17 * γ := by linarith
        have h2 : (p - ε₀ / 8) * (1 - ε₀ / 4) ≤ (p - 17 * γ) * (1 - ε₀ / 4) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
        have h3 : (p - ε₀ / 8) * (1 - ε₀ / 4) ≥ p - 3 * ε₀ / 8 := by nlinarith
        have h4 : (1 - δ) * (p - 3 * ε₀ / 8) ≤ (1 - δ) * ((p - 17 * γ) * (1 - ε₀ / 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) h1md
        have h5 : (1 - ε₀ / 32) * (p - 3 * ε₀ / 8) ≤ (1 - δ) * (p - 3 * ε₀ / 8) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        nlinarith
      have hmul_s2 := mul_le_mul_of_nonneg_right hfinal_coeff (sq_nonneg (s : ℝ))
      linarith

end MultipartiteRegularPacking

end JSP000098
