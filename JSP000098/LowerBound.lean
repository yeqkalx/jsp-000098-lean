import JSP000098.ChordalBasic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Sharp Lower Bound on Complete-Split Graphs

This module proves:
1. Signed-weight lower bound: every clique edge partition `P` of `completeSplitGraph K` satisfies
   `k * ℓ - C(k, 2) ≤ P.card`, where `k = K.card` and `ℓ = |V| - k`.
2. Explicit edge-coloring of `K_k` with at most `k` colors, yielding
   `cpLe (completeSplitGraph K) 3 ≤ k * ℓ - C(k, 2)` whenever `k ≤ ℓ`.
3. Exact maximization over `k = (n + 1) / 3`: for every `n : ℕ`, there is an `n`-vertex chordal
   graph `G` with `cp(G) = ⌊n(n+1)/6⌋ = extremalCp n`, proving the leading constant `1/6` in
   Erdős Problem #81 is best possible.
-/

namespace JSP000098

open SimpleGraph

/-- The finite set of edges (non-diagonal pairs) contained in a vertex finset `C`. -/
def cliqueEdgeFinset {V : Type*} [DecidableEq V] (C : Finset V) : Finset (Sym2 V) :=
  C.offDiag.image (fun p => s(p.1, p.2))

lemma mem_cliqueEdgeFinset {V : Type*} [DecidableEq V] {C : Finset V} {e : Sym2 V} :
    e ∈ cliqueEdgeFinset C ↔ edgeInClique e C := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [cliqueEdgeFinset, Finset.mem_image, edgeInClique_mk]
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      rw [Finset.mem_offDiag] at hab
      have hcases : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by simpa [Sym2.eq_iff] using heq
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab.2.2, hab.1, hab.2.1⟩
      · exact ⟨hab.2.2.symm, hab.2.1, hab.1⟩
    · rintro ⟨huv, hu, hv⟩
      exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩

lemma cliqueEdgeFinset_card {V : Type*} [DecidableEq V] (C : Finset V) :
    (cliqueEdgeFinset C).card = C.card.choose 2 := by
  -- Double count: every element of `cliqueEdgeFinset C` has exactly 2 preimages in `C.offDiag`.
  have h2 : 2 * (cliqueEdgeFinset C).card = C.offDiag.card := by
    have hfib : C.offDiag.card =
        ∑ e ∈ cliqueEdgeFinset C, (C.offDiag.filter (fun p => s(p.1, p.2) = e)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hp
          exact ⟨s(p.1, p.2), Finset.mem_image.mpr ⟨p, hp, rfl⟩, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro e₁ _ e₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact hne (hp₁.2.symm.trans hp₂.2)
    rw [hfib]
    have heach : ∀ e ∈ cliqueEdgeFinset C,
        (C.offDiag.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
      intro e he
      rw [mem_cliqueEdgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [edgeInClique_mk] at he
        have heq : C.offDiag.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨he.2.1, he.2.2, he.1⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨he.2.2, he.2.1, he.1.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [heq, Finset.card_pair]
        intro h; exact he.1 (congrArg Prod.fst h)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.offDiag_card] at h2
  rw [Nat.choose_two_right]
  have hmul : C.card * C.card - C.card = C.card * (C.card - 1) := by
    cases C.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
  omega

/-- Edge-sum identity for any clique edge partition `P` of `G` and any edge weight function `w`. -/
lemma IsCliqueEdgePartition.sum_edge_weights {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset V)}
    (hP : IsCliqueEdgePartition G P) (w : Sym2 V → ℤ) :
    ∑ C ∈ P, ∑ e ∈ cliqueEdgeFinset C, w e = ∑ e ∈ G.edgeFinset, w e := by
  have hbiUnion : P.biUnion cliqueEdgeFinset = G.edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, mem_cliqueEdgeFinset, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨C, hCP, heC⟩
      exact edgeInClique_mem_edgeSet (hP.1 C hCP) heC
    · intro heG
      obtain ⟨C, ⟨hCP, heC⟩, _⟩ := hP.2 e heG
      exact ⟨C, hCP, heC⟩
  have hdisj : (P : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    exact hP.edge_disjoint hC₁ hC₂ hne (mem_cliqueEdgeFinset.mp he₁) (mem_cliqueEdgeFinset.mp he₂)
  rw [← hbiUnion, Finset.sum_biUnion hdisj]

/-- Signed edge weight for `completeSplitGraph K`: `-1` on clique-side edges, `+1` on spokes,
`0` elsewhere. -/
def splitWeight {V : Type*} [DecidableEq V] (K : Finset V) (e : Sym2 V) : ℤ :=
  Sym2.lift ⟨fun u v =>
    if u = v then 0
    else if u ∈ K ∧ v ∈ K then -1
    else if u ∈ K ∨ v ∈ K then 1
    else 0, by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte, and_comm, or_comm]⟩ e

lemma splitWeight_mk {V : Type*} [DecidableEq V] {K : Finset V} {u v : V} (huv : u ≠ v) :
    splitWeight K s(u, v) =
      if u ∈ K ∧ v ∈ K then -1 else if u ∈ K ∨ v ∈ K then 1 else 0 := by
  simp [splitWeight, huv]

/-- Every clique `C` of `completeSplitGraph K` has total `splitWeight` at most `1`. -/
lemma splitWeight_clique_le_one {V : Type*} [DecidableEq V] {K C : Finset V}
    (hC : (completeSplitGraph K).IsClique (C : Set V)) :
    ∑ e ∈ cliqueEdgeFinset C, splitWeight K e ≤ 1 := by
  let CK := C ∩ K
  let CO := C \ K
  -- `CO` has cardinality at most `1` since `Kᶜ` is an independent set in `completeSplitGraph K`.
  have hCO_card : CO.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hxy
    simp only [CO, Finset.mem_sdiff] at hx hy
    have hadj := hC hx.1 hy.1 hxy
    rw [completeSplitGraph_adj] at hadj
    exact hadj.2.elim hx.2 hy.2
  -- Partition `cliqueEdgeFinset C` into internal edges (`cliqueEdgeFinset CK`) and spokes
  -- between `CK` and `CO`.
  have hsub_int : cliqueEdgeFinset CK ⊆ cliqueEdgeFinset C := by
    intro e he
    rw [mem_cliqueEdgeFinset] at he ⊢
    exact ⟨he.1, fun v hv => (Finset.mem_inter.mp (he.2 v hv)).1⟩
  have hint_sum : ∑ e ∈ cliqueEdgeFinset CK, splitWeight K e = -((CK.card.choose 2 : ℕ) : ℤ) := by
    have heach : ∀ e ∈ cliqueEdgeFinset CK, splitWeight K e = -1 := by
      intro e he
      rw [mem_cliqueEdgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [edgeInClique_mk] at he
        rw [splitWeight_mk he.1]
        have huK : u ∈ K := (Finset.mem_inter.mp he.2.1).2
        have hvK : v ∈ K := (Finset.mem_inter.mp he.2.2).2
        simp [huK, hvK]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, cliqueEdgeFinset_card, nsmul_eq_mul]
    ring
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hCO_card with h0 | h1
  · -- Case 1: `CO = ∅`, so `C = CK`.
    have hCeq : C = CK := by
      ext v
      simp only [CK, Finset.mem_inter, iff_self_and]
      intro hvC
      by_contra hvK
      have hvCO : v ∈ CO := Finset.mem_sdiff.mpr ⟨hvC, hvK⟩
      exact Finset.notMem_empty v (Finset.card_eq_zero.mp h0 ▸ hvCO)
    rw [hCeq, hint_sum]
    omega
  · -- Case 2: `CO = {z}` for a unique `z ∈ C \ K`.
    obtain ⟨z, hzCO⟩ := Finset.card_eq_one.mp h1
    have hzC : z ∈ C := (Finset.mem_sdiff.mp (hzCO ▸ Finset.mem_singleton_self z)).1
    have hzK : z ∉ K := (Finset.mem_sdiff.mp (hzCO ▸ Finset.mem_singleton_self z)).2
    let spokes : Finset (Sym2 V) := CK.image (fun x => s(x, z))
    have hdisj : Disjoint (cliqueEdgeFinset CK) spokes := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [mem_cliqueEdgeFinset] at he1
      rcases Finset.mem_image.mp he2 with ⟨x, _, rfl⟩
      have hzCK : z ∈ CK := he1.2 z (by simp)
      exact hzK (Finset.mem_inter.mp hzCK).2
    have hunion : cliqueEdgeFinset C = cliqueEdgeFinset CK ∪ spokes := by
      ext e
      simp only [Finset.mem_union, mem_cliqueEdgeFinset, spokes, Finset.mem_image]
      induction e using Sym2.ind with
      | _ u v =>
        simp only [edgeInClique_mk]
        constructor
        · rintro ⟨huv, huC, hvC⟩
          by_cases huK : u ∈ K
          · by_cases hvK : v ∈ K
            · exact Or.inl ⟨huv, Finset.mem_inter.mpr ⟨huC, huK⟩, Finset.mem_inter.mpr ⟨hvC, hvK⟩⟩
            · have hvz : v = z := Finset.mem_singleton.mp (hzCO ▸ Finset.mem_sdiff.mpr ⟨hvC, hvK⟩)
              rw [hvz]
              exact Or.inr ⟨u, Finset.mem_inter.mpr ⟨huC, huK⟩, rfl⟩
          · have huz : u = z := Finset.mem_singleton.mp (hzCO ▸ Finset.mem_sdiff.mpr ⟨huC, huK⟩)
            rw [huz]
            have hvK : v ∈ K := by
              by_contra hvK
              have hvz : v = z := Finset.mem_singleton.mp (hzCO ▸ Finset.mem_sdiff.mpr ⟨hvC, hvK⟩)
              exact huv (huz.trans hvz.symm)
            exact Or.inr ⟨v, Finset.mem_inter.mpr ⟨hvC, hvK⟩, Sym2.eq_swap⟩
        · rintro (⟨huv, huCK, hvCK⟩ | ⟨x, hxCK, heq⟩)
          · exact ⟨huv, (Finset.mem_inter.mp huCK).1, (Finset.mem_inter.mp hvCK).1⟩
          · have hxC : x ∈ C := (Finset.mem_inter.mp hxCK).1
            have hxK : x ∈ K := (Finset.mem_inter.mp hxCK).2
            have hxz : x ≠ z := fun h => hzK (h ▸ hxK)
            have hcases : (x = u ∧ z = v) ∨ (x = v ∧ z = u) := by simpa [Sym2.eq_iff] using heq
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hxz, hxC, hzC⟩
            · exact ⟨hxz.symm, hzC, hxC⟩
    have hspokes_sum : ∑ e ∈ spokes, splitWeight K e = (CK.card : ℤ) := by
      have heach : ∀ e ∈ spokes, splitWeight K e = 1 := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨x, hxCK, rfl⟩
        have hxK : x ∈ K := (Finset.mem_inter.mp hxCK).2
        have hxz : x ≠ z := fun h => hzK (h ▸ hxK)
        rw [splitWeight_mk hxz]
        simp [hxK, hzK]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_sp : spokes.card = CK.card := by
        rw [Finset.card_image_of_injOn]
        intro x hx y hy heq
        have hxK : x ∈ K := (Finset.mem_inter.mp hx).2
        have hyK : y ∈ K := (Finset.mem_inter.mp hy).2
        have hcases : (x = y ∧ z = z) ∨ (x = z ∧ z = y) := by simpa [Sym2.eq_iff] using heq
        rcases hcases with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (hzK (h ▸ hxK)).elim
      rw [hcard_sp]
    rw [hunion, Finset.sum_union hdisj, hint_sum, hspokes_sum]
    -- Show `r - C(r, 2) ≤ 1` for all `r : ℕ`.
    have hr : ∀ r : ℕ, (r : ℤ) - ((r.choose 2 : ℕ) : ℤ) ≤ 1 := by
      intro r
      have h2 : 2 * r.choose 2 = r * (r - 1) := by
        rw [Nat.choose_two_right]
        have heven : 2 ∣ r * (r - 1) := by
          rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m - 1), by ring⟩
          · exact ⟨(2 * m + 1) * m, by
              have : 2 * m + 1 - 1 = 2 * m := by omega
              rw [this]; ring⟩
        exact Nat.mul_div_cancel' heven
      cases r with
      | zero => simp
      | succ m =>
        have h2z : 2 * (((m + 1).choose 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
          exact_mod_cast h2
        have hsq : 0 ≤ ((m : ℤ) - 1) * (m : ℤ) := by
          cases m with
          | zero => simp
          | succ k => push_cast; nlinarith
        push_cast at h2z ⊢
        nlinarith
    linarith [hr CK.card]

/-- Total `splitWeight` of all edges of `completeSplitGraph K` is `k * ℓ - C(k, 2)`. -/
lemma splitWeight_total {V : Type*} [Fintype V] [DecidableEq V] (K : Finset V) :
    ∑ e ∈ (completeSplitGraph K).edgeFinset, splitWeight K e =
      (K.card : ℤ) * ((Fintype.card V - K.card : ℕ) : ℤ) - ((K.card.choose 2 : ℕ) : ℤ) := by
  let O := Finset.univ \ K
  have hO_card : O.card = Fintype.card V - K.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  let cross : Finset (Sym2 V) := (K ×ˢ O).image (fun p => s(p.1, p.2))
  have hdisj : Disjoint (cliqueEdgeFinset K) cross := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_cliqueEdgeFinset] at he1
    rcases Finset.mem_image.mp he2 with ⟨⟨x, y⟩, hxy, rfl⟩
    have hyO : y ∈ O := (Finset.mem_product.mp hxy).2
    exact (Finset.mem_sdiff.mp hyO).2 (he1.2 y (by simp))
  have hunion : (completeSplitGraph K).edgeFinset = cliqueEdgeFinset K ∪ cross := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union, mem_cliqueEdgeFinset, cross,
      Finset.mem_image, Finset.mem_product]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, completeSplitGraph_adj, edgeInClique_mk]
      constructor
      · rintro ⟨huv, huK | hvK⟩
        · by_cases hvK : v ∈ K
          · exact Or.inl ⟨huv, huK, hvK⟩
          · exact Or.inr ⟨(u, v), ⟨huK, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩⟩, rfl⟩
        · by_cases huK : u ∈ K
          · exact Or.inl ⟨huv, huK, hvK⟩
          · exact Or.inr ⟨(v, u), ⟨hvK, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huK⟩⟩, Sym2.eq_swap⟩
      · rintro (⟨huv, huK, _⟩ | ⟨⟨x, y⟩, ⟨hxK, hyO⟩, heq⟩)
        · exact ⟨huv, Or.inl huK⟩
        · have hyK : y ∉ K := (Finset.mem_sdiff.mp hyO).2
          have hxy : x ≠ y := fun h => hyK (h ▸ hxK)
          have hcases : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by simpa [Sym2.eq_iff] using heq
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hxy, Or.inl hxK⟩
          · exact ⟨hxy.symm, Or.inr hxK⟩
  have hint_sum : ∑ e ∈ cliqueEdgeFinset K, splitWeight K e = -((K.card.choose 2 : ℕ) : ℤ) := by
    have heach : ∀ e ∈ cliqueEdgeFinset K, splitWeight K e = -1 := by
      intro e he
      rw [mem_cliqueEdgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [edgeInClique_mk] at he
        rw [splitWeight_mk he.1]
        simp [he.2.1, he.2.2]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, cliqueEdgeFinset_card, nsmul_eq_mul]
    ring
  have hcross_card : cross.card = K.card * O.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have hy₁ : p₁.2 ∉ K := (Finset.mem_sdiff.mp hp₁.2).2
    have hcases : p₁ = p₂ ∨ p₁ = p₂.swap := by simpa [Sym2.eq_iff] using heq
    rcases hcases with h | h
    · exact h
    · exact (hy₁ (by have := congrArg Prod.snd h; simpa [this] using hp₂.1)).elim
  have hcross_sum : ∑ e ∈ cross, splitWeight K e = (K.card : ℤ) * (O.card : ℤ) := by
    have heach : ∀ e ∈ cross, splitWeight K e = 1 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
      simp only [Finset.mem_product] at hxy
      have hyK : y ∉ K := (Finset.mem_sdiff.mp hxy.2).2
      have hxy_ne : x ≠ y := fun h => hyK (h ▸ hxy.1)
      rw [splitWeight_mk hxy_ne]
      simp [hxy.1, hyK]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, hcross_card, nsmul_eq_mul, mul_one]
    push_cast; rfl
  rw [hunion, Finset.sum_union hdisj, hint_sum, hcross_sum, hO_card]
  ring

/-- Signed-weight lower bound: every clique edge partition `P` of `completeSplitGraph K` satisfies
`k * ℓ - C(k, 2) ≤ P.card`. -/
theorem completeSplitGraph_partition_card_ge {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) {P : Finset (Finset V)}
    (hP : IsCliqueEdgePartition (completeSplitGraph K) P) :
    K.card * (Fintype.card V - K.card) - K.card.choose 2 ≤ P.card := by
  have h1 : ∑ e ∈ (completeSplitGraph K).edgeFinset, splitWeight K e ≤ (P.card : ℤ) := by
    rw [← hP.sum_edge_weights (splitWeight K)]
    calc ∑ C ∈ P, ∑ e ∈ cliqueEdgeFinset C, splitWeight K e
        ≤ ∑ _C ∈ P, (1 : ℤ) := Finset.sum_le_sum (fun C hC => splitWeight_clique_le_one (hP.1 C hC))
      _ = (P.card : ℤ) := by simp
  rw [splitWeight_total] at h1
  omega

theorem completeSplitGraph_cp_ge {V : Type*} [Fintype V] [DecidableEq V] (K : Finset V) :
    K.card * (Fintype.card V - K.card) - K.card.choose 2 ≤ cp (completeSplitGraph K) := by
  obtain ⟨P, hP, hcard⟩ := cp_spec (completeSplitGraph K)
  rw [← hcard]
  exact completeSplitGraph_partition_card_ge K hP

/-! ### Explicit proper edge-coloring of `K_k` with at most `k` colors -/

/-- Explicit proper edge-coloring of `K_k` using colors in `Fin k`:
- for odd `k`: `c(i, j) = (i + j) % k`;
- for even `k ≥ 2`: `c(i, j) = (i + j) % (k - 1)` when `i, j < k - 1`, and
  `c(i, k - 1) = (2 * i) % (k - 1)`. -/
def completeEdgeColor (k : ℕ) (i j : Fin k) : Fin k :=
  if hodd : k % 2 = 1 then
    ⟨(i.val + j.val) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩
  else if hk1 : k ≤ 1 then
    i
  else
    let m := k - 1
    have hm : 0 < m := by omega
    if i.val < m ∧ j.val < m then
      ⟨(i.val + j.val) % m, (Nat.mod_lt _ hm).trans (by omega)⟩
    else if i.val < m then
      ⟨(2 * i.val) % m, (Nat.mod_lt _ hm).trans (by omega)⟩
    else
      ⟨(2 * j.val) % m, (Nat.mod_lt _ hm).trans (by omega)⟩

lemma completeEdgeColor_symm {k : ℕ} (i j : Fin k) :
    completeEdgeColor k i j = completeEdgeColor k j i := by
  unfold completeEdgeColor
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ↓reduceDIte]; ext; simp [Nat.add_comm]
  · by_cases hk1 : k ≤ 1
    · simp only [hodd, hk1, ↓reduceDIte]; exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    · simp only [hodd, hk1, ↓reduceDIte]
      by_cases hi : i.val < k - 1 <;> by_cases hj : j.val < k - 1
      · simp only [hi, hj, and_self, ↓reduceIte]; ext; simp [Nat.add_comm]
      · simp only [hi, hj, and_false, false_and, ↓reduceIte]
      · simp only [hi, hj, and_false, false_and, ↓reduceIte]
      · simp only [hi, hj, and_self, ↓reduceIte]
        have hi' : i.val = k - 1 := by have := i.isLt; omega
        have hj' : j.val = k - 1 := by have := j.isLt; omega
        ext; simp [hi', hj']

lemma completeEdgeColor_inj {k : ℕ} {i j₁ j₂ : Fin k} (hj₁ : i ≠ j₁) (hj₂ : i ≠ j₂)
    (heq : completeEdgeColor k i j₁ = completeEdgeColor k i j₂) : j₁ = j₂ := by
  have hval := congrArg Fin.val heq
  unfold completeEdgeColor at hval
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ↓reduceDIte] at hval
    have h1 := j₁.isLt; have h2 := j₂.isLt
    have hmod_cancel : ∀ a b c n : ℕ, b < n → c < n → (a + b) % n = (a + c) % n → b = c := by
      intro a b c n hb hc h
      have h1' : (a % n + b) % n = (a % n + c) % n := by simpa [Nat.add_mod] using h
      have ha : a % n < n := Nat.mod_lt a (by omega)
      rcases lt_or_ge (a % n + b) n with hlt1 | hge1 <;>
      rcases lt_or_ge (a % n + c) n with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1'; omega
      · rw [Nat.mod_eq_of_lt hlt1] at h1'
        have : (a % n + c) % n = a % n + c - n := by
          rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1'; omega
      · rw [Nat.mod_eq_of_lt hlt2] at h1'
        have : (a % n + b) % n = a % n + b - n := by
          rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1'; omega
      · have hb' : (a % n + b) % n = a % n + b - n := by
          rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
        have hc' : (a % n + c) % n = a % n + c - n := by
          rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
        rw [hb', hc'] at h1'; omega
    exact Fin.ext (hmod_cancel i.val j₁.val j₂.val k h1 h2 hval)
  · by_cases hk1 : k ≤ 1
    · exact Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)
    · simp only [hodd, hk1, ↓reduceDIte] at hval
      let m := k - 1
      have hmod_cancel : ∀ a b c : ℕ, b < m → c < m → (a + b) % m = (a + c) % m → b = c := by
        intro a b c hb hc h
        have h1' : (a % m + b) % m = (a % m + c) % m := by simpa [Nat.add_mod] using h
        have ha : a % m < m := Nat.mod_lt a (by omega)
        rcases lt_or_ge (a % m + b) m with hlt1 | hge1 <;>
        rcases lt_or_ge (a % m + c) m with hlt2 | hge2
        · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1'; omega
        · rw [Nat.mod_eq_of_lt hlt1] at h1'
          have : (a % m + c) % m = a % m + c - m := by
            rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
          rw [this] at h1'; omega
        · rw [Nat.mod_eq_of_lt hlt2] at h1'
          have : (a % m + b) % m = a % m + b - m := by
            rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
          rw [this] at h1'; omega
        · have hb' : (a % m + b) % m = a % m + b - m := by
            rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
          have hc' : (a % m + c) % m = a % m + c - m := by
            rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
          rw [hb', hc'] at h1'; omega
      have h2_cancel : ∀ b c : ℕ, b < m → c < m → (2 * b) % m = (2 * c) % m → b = c := by
        intro b c hb hc h
        rcases lt_or_ge (2 * b) m with hlt1 | hge1 <;>
        rcases lt_or_ge (2 * c) m with hlt2 | hge2
        · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h; omega
        · rw [Nat.mod_eq_of_lt hlt1] at h
          have : (2 * c) % m = 2 * c - m := by
            rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
          rw [this] at h; omega
        · rw [Nat.mod_eq_of_lt hlt2] at h
          have : (2 * b) % m = 2 * b - m := by
            rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
          rw [this] at h; omega
        · have hb' : (2 * b) % m = 2 * b - m := by
            rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
          have hc' : (2 * c) % m = 2 * c - m := by
            rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
          rw [hb', hc'] at h; omega
      by_cases hi : i.val < m
      · by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m
        · simp only [hi, h1, h2, and_self, ↓reduceIte, m] at hval
          exact Fin.ext (hmod_cancel i.val j₁.val j₂.val h1 h2 hval)
        · simp only [hi, h1, h2, and_self, and_false, ↓reduceIte, m] at hval
          have : (i.val + j₁.val) % m = (i.val + i.val) % m := by
            simpa [two_mul] using hval
          exact (hj₁ (Fin.ext (hmod_cancel i.val j₁.val i.val h1 hi this).symm)).elim
        · simp only [hi, h1, h2, and_self, and_false, ↓reduceIte, m] at hval
          have : (i.val + i.val) % m = (i.val + j₂.val) % m := by
            simpa [two_mul] using hval
          exact (hj₂ (Fin.ext (hmod_cancel i.val i.val j₂.val hi h2 this))).elim
        · have hv1 : j₁.val = m := by have := j₁.isLt; omega
          have hv2 : j₂.val = m := by have := j₂.isLt; omega
          exact Fin.ext (hv1.trans hv2.symm)
      · have h1 : j₁.val < m := by
          have := j₁.isLt; have := i.isLt
          by_contra h; exact hj₁ (Fin.ext (by omega))
        have h2 : j₂.val < m := by
          have := j₂.isLt; have := i.isLt
          by_contra h; exact hj₂ (Fin.ext (by omega))
        simp only [hi, false_and, ↓reduceIte, m] at hval
        exact Fin.ext (h2_cancel j₁.val j₂.val h1 h2 hval)

/-! ### General clique packing to bounded clique partition lemma -/

/-- Given any pairwise edge-disjoint family `𝒞` of cliques in `G` of size at most `r` (`r ≥ 2`),
completing `𝒞` with `K₂` parts for all uncovered edges produces an `r`-bounded clique edge
partition of `G` with `P.card + ∑ C ∈ 𝒞, C.card.choose 2 = G.edgeFinset.card + 𝒞.card`. -/
lemma exists_boundedPartition_of_cliquePacking {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (𝒞 : Finset (Finset V))
    (hcliques : ∀ C ∈ 𝒞, G.IsClique (C : Set V))
    (hsize : ∀ C ∈ 𝒞, C.card ≤ r)
    (hdisj : (𝒞 : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset) :
    ∃ P : Finset (Finset V),
      IsBoundedCliqueEdgePartition G r P ∧
      P.card + ∑ C ∈ 𝒞, C.card.choose 2 = G.edgeFinset.card + 𝒞.card := by
  let covered : Finset (Sym2 V) := 𝒞.biUnion cliqueEdgeFinset
  have hcov_sub : covered ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨C, hC, heC⟩
    exact G.mem_edgeFinset.mpr (edgeInClique_mem_edgeSet (hcliques C hC) (mem_cliqueEdgeFinset.mp heC))
  have hcov_card : covered.card = ∑ C ∈ 𝒞, C.card.choose 2 := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl (fun C _ => cliqueEdgeFinset_card C)
  let rem : Finset (Sym2 V) := G.edgeFinset \ covered
  let remParts : Finset (Finset V) := rem.image Sym2.toFinset
  have hrem_disj : Disjoint 𝒞 remParts := by
    rw [Finset.disjoint_left]
    intro C hC hCrem
    rcases Finset.mem_image.mp hCrem with ⟨e, he, rfl⟩
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
    have hdiag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet heG
    have heC : e ∈ cliqueEdgeFinset e.toFinset :=
      mem_cliqueEdgeFinset.mpr ⟨hdiag, fun v hv => Sym2.mem_toFinset.mpr hv⟩
    have heCov : e ∈ covered := Finset.mem_biUnion.mpr ⟨e.toFinset, hC, heC⟩
    exact (Finset.mem_sdiff.mp he).2 heCov
  have hremParts_card : remParts.card = rem.card := by
    rw [Finset.card_image_of_injOn]
    intro e₁ he₁ e₂ he₂ heq
    have h1 : ¬ e₁.IsDiag := G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he₁).1)
    induction e₁ using Sym2.ind with
    | _ u v =>
      induction e₂ using Sym2.ind with
      | _ a b =>
        have huv : u ≠ v := by simpa using h1
        have hu : u = a ∨ u = b := by
          have : u ∈ s(a, b).toFinset := by rw [← heq]; simp
          simpa using this
        have hv : v = a ∨ v = b := by
          have : v ∈ s(a, b).toFinset := by rw [← heq]; simp
          simpa using this
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (huv rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (huv rfl).elim
  refine ⟨𝒞 ∪ remParts, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · exact hcliques K hK
    · rcases Finset.mem_image.mp hK with ⟨e, he, rfl⟩
      have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := heG
        intro a ha b hb hab
        simp only [Finset.mem_coe, Sym2.mem_toFinset, Sym2.mem_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact huv
        · exact huv.symm
        · exact (hab rfl).elim
  · intro e he
    have heF : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr he
    have hdiag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
    by_cases hcov : e ∈ covered
    · rcases Finset.mem_biUnion.mp hcov with ⟨C, hC, heC⟩
      refine ⟨C, ⟨Finset.mem_union_left _ hC, mem_cliqueEdgeFinset.mp heC⟩, ?_⟩
      rintro K ⟨hK, heK⟩
      rcases Finset.mem_union.mp hK with hK | hK
      · by_contra hne
        exact Finset.disjoint_left.mp (hdisj hK hC hne) (mem_cliqueEdgeFinset.mpr heK) heC
      · rcases Finset.mem_image.mp hK with ⟨e', he', rfl⟩
        -- Since `edgeInClique e e'.toFinset` and `¬ e.IsDiag`, we get `e = e'`, contradicting `e' ∉ covered`.
        have hEq : e = e' := by
          induction e using Sym2.ind with
          | _ u v =>
            induction e' using Sym2.ind with
            | _ a b =>
              rw [edgeInClique_mk] at heK
              have hu : u = a ∨ u = b := by simpa [Sym2.mem_toFinset] using heK.2.1
              have hv : v = a ∨ v = b := by simpa [Sym2.mem_toFinset] using heK.2.2
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact (heK.1 rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (heK.1 rfl).elim
        exact ((Finset.mem_sdiff.mp he').2 (hEq ▸ hcov)).elim
    · have herem : e ∈ rem := Finset.mem_sdiff.mpr ⟨heF, hcov⟩
      refine ⟨e.toFinset, ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ herem),
        hdiag, fun v hv => Sym2.mem_toFinset.mpr hv⟩, ?_⟩
      rintro K ⟨hK, heK⟩
      rcases Finset.mem_union.mp hK with hK | hK
      · exact (hcov (Finset.mem_biUnion.mpr ⟨K, hK, mem_cliqueEdgeFinset.mpr heK⟩)).elim
      · rcases Finset.mem_image.mp hK with ⟨e', he', rfl⟩
        have hEq : e = e' := by
          induction e using Sym2.ind with
          | _ u v =>
            induction e' using Sym2.ind with
            | _ a b =>
              rw [edgeInClique_mk] at heK
              have hu : u = a ∨ u = b := by simpa [Sym2.mem_toFinset] using heK.2.1
              have hv : v = a ∨ v = b := by simpa [Sym2.mem_toFinset] using heK.2.2
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact (heK.1 rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (heK.1 rfl).elim
        rw [hEq]
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · exact hsize K hK
    · rcases Finset.mem_image.mp hK with ⟨e, -, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        exact (by simpa [Sym2.toFinset_mk_eq] using Finset.card_le_two (a := u) (b := v) :
          s(u, v).toFinset.card ≤ 2).trans hr
  · rw [Finset.card_union_of_disjoint hrem_disj, hremParts_card,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hcov_sub, ← hcov_card]
    have hle : covered.card ≤ G.edgeFinset.card := Finset.card_le_card hcov_sub
    omega

/-- Special case for a pairwise edge-disjoint collection of triangles (`K₃`):
`cpLe G 3 + 2 * 𝒯.card ≤ G.edgeFinset.card`. -/
lemma cpLe_three_add_two_mul_le_of_triangles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (𝒯 : Finset (Finset V))
    (hcliques : ∀ T ∈ 𝒯, G.IsClique (T : Set V))
    (hcard3 : ∀ T ∈ 𝒯, T.card = 3)
    (hdisj : (𝒯 : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset) :
    cpLe G 3 + 2 * 𝒯.card ≤ G.edgeFinset.card := by
  obtain ⟨P, hP, hEq⟩ := exists_boundedPartition_of_cliquePacking (by omega : 2 ≤ 3) 𝒯
    hcliques (fun T hT => (hcard3 T hT).le) hdisj
  have hsum : ∑ T ∈ 𝒯, T.card.choose 2 = 3 * 𝒯.card := by
    have heach : ∀ T ∈ 𝒯, T.card.choose 2 = 3 := fun T hT => by rw [hcard3 T hT]; decide
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : cpLe G 3 ≤ P.card := cpLe_le_card hP
  omega

/-- Edge count of `completeSplitGraph K`. -/
lemma completeSplitGraph_edgeFinset_card {V : Type*} [Fintype V] [DecidableEq V] (K : Finset V) :
    (completeSplitGraph K).edgeFinset.card =
      K.card.choose 2 + K.card * (Fintype.card V - K.card) := by
  let O := Finset.univ \ K
  have hO_card : O.card = Fintype.card V - K.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  let cross : Finset (Sym2 V) := (K ×ˢ O).image (fun p => s(p.1, p.2))
  have hdisj : Disjoint (cliqueEdgeFinset K) cross := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_cliqueEdgeFinset] at he1
    rcases Finset.mem_image.mp he2 with ⟨⟨x, y⟩, hxy, rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hxy).2).2 (he1.2 y (by simp))
  have hunion : (completeSplitGraph K).edgeFinset = cliqueEdgeFinset K ∪ cross := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union, mem_cliqueEdgeFinset, cross,
      Finset.mem_image, Finset.mem_product]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, completeSplitGraph_adj, edgeInClique_mk]
      constructor
      · rintro ⟨huv, huK | hvK⟩
        · by_cases hvK : v ∈ K
          · exact Or.inl ⟨huv, huK, hvK⟩
          · exact Or.inr ⟨(u, v), ⟨huK, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩⟩, rfl⟩
        · by_cases huK : u ∈ K
          · exact Or.inl ⟨huv, huK, hvK⟩
          · exact Or.inr ⟨(v, u), ⟨hvK, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huK⟩⟩, Sym2.eq_swap⟩
      · rintro (⟨huv, huK, _⟩ | ⟨⟨x, y⟩, ⟨hxK, hyO⟩, heq⟩)
        · exact ⟨huv, Or.inl huK⟩
        · have hyK : y ∉ K := (Finset.mem_sdiff.mp hyO).2
          have hxy : x ≠ y := fun h => hyK (h ▸ hxK)
          have hcases : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by simpa [Sym2.eq_iff] using heq
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hxy, Or.inl hxK⟩
          · exact ⟨hxy.symm, Or.inr hxK⟩
  have hcross_card : cross.card = K.card * O.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have hy₁ : p₁.2 ∉ K := (Finset.mem_sdiff.mp hp₁.2).2
    have hcases : p₁ = p₂ ∨ p₁ = p₂.swap := by simpa [Sym2.eq_iff] using heq
    rcases hcases with h | h
    · exact h
    · exact (hy₁ (by have := congrArg Prod.snd h; simpa [this] using hp₂.1)).elim
  rw [hunion, Finset.card_union_of_disjoint hdisj, cliqueEdgeFinset_card, hcross_card, hO_card]

/-- Matching upper bound for `completeSplitGraph K` when `k ≤ ℓ`:
`cpLe (completeSplitGraph K) 3 ≤ k * ℓ - C(k, 2)`. -/
theorem completeSplitGraph_cpLe_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) (hkl : K.card ≤ Fintype.card V - K.card) :
    cpLe (completeSplitGraph K) 3 ≤ K.card * (Fintype.card V - K.card) - K.card.choose 2 := by
  rcases Nat.eq_zero_or_pos K.card with hk0 | hkpos
  · have hKempty : K = ∅ := Finset.card_eq_zero.mp hk0
    subst hKempty
    have hbot : completeSplitGraph (∅ : Finset V) = ⊥ := by
      ext u v; simp [completeSplitGraph_adj]
    rw [hbot]
    have h0 : cpLe (⊥ : SimpleGraph V) 3 = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine cpLe_le_card (P := ∅) ⟨⟨by simp, fun e he => by
        induction e using Sym2.ind with | _ u v => exact False.elim he⟩, by simp⟩
    simp [h0]
  let k := K.card
  let O := Finset.univ \ K
  have hO_card : O.card = Fintype.card V - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  let eK : K ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe K)
  let eO : O ≃ Fin O.card := Fintype.equivFinOfCardEq (Fintype.card_coe O)
  let host : Fin k → V := fun c => (eO.symm ⟨c.val, c.isLt.trans_le (by omega)⟩).1
  have hhost_mem : ∀ c : Fin k, host c ∈ O := fun c => (eO.symm _).2
  have hhost_notK : ∀ c : Fin k, host c ∉ K := fun c => (Finset.mem_sdiff.mp (hhost_mem c)).2
  have hhost_inj : Function.Injective host := by
    intro c₁ c₂ h
    have hsub : eO.symm ⟨c₁.val, c₁.isLt.trans_le (by omega)⟩ =
        eO.symm ⟨c₂.val, c₂.isLt.trans_le (by omega)⟩ := Subtype.ext h
    have hfin : (⟨c₁.val, c₁.isLt.trans_le (by omega)⟩ : Fin O.card) =
        ⟨c₂.val, c₂.isLt.trans_le (by omega)⟩ := eO.symm.injective hsub
    exact Fin.ext (congrArg (Fin.val : Fin O.card → ℕ) hfin)
  let pairColor (u v : V) : Fin k :=
    if hu : u ∈ K then if hv : v ∈ K then
      completeEdgeColor k (eK ⟨u, hu⟩) (eK ⟨v, hv⟩)
    else ⟨0, hkpos⟩ else ⟨0, hkpos⟩
  have hpc_symm : ∀ u v : V, pairColor u v = pairColor v u := by
    intro u v
    unfold pairColor
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;> simp [hu, hv, completeEdgeColor_symm]
  let edgeTri : Sym2 V → Finset V :=
    Sym2.lift ⟨fun u v => {u, v, host (pairColor u v)}, by
      intro u v
      dsimp only
      rw [hpc_symm u v]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  let 𝒯 : Finset (Finset V) := (cliqueEdgeFinset K).image edgeTri
  have h𝒯_card : 𝒯.card = k.choose 2 := by
    rw [← cliqueEdgeFinset_card K]
    refine Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ heq => ?_)
    rw [Finset.mem_coe, mem_cliqueEdgeFinset] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rw [edgeInClique_mk] at he₁ he₂
        -- Both triangles intersect `K` in exactly `{u₁, v₁}` and `{u₂, v₂}`!
        have hint : ∀ u v : V, u ∈ K → v ∈ K →
            edgeTri s(u, v) ∩ K = {u, v} := by
          intro u v hu hv
          ext z
          simp only [edgeTri, Sym2.lift_mk, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hzK⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hhost_notK _ hzK).elim
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hu⟩
            · exact ⟨Or.inr (Or.inl rfl), hv⟩
        have hpair : ({u₁, v₁} : Finset V) = {u₂, v₂} := by
          rw [← hint u₁ v₁ he₁.2.1 he₁.2.2, ← hint u₂ v₂ he₂.2.1 he₂.2.2, heq]
        have hu₁ : u₁ = u₂ ∨ u₁ = v₂ := by
          have : u₁ ∈ ({u₂, v₂} : Finset V) := by rw [← hpair]; simp
          simpa using this
        have hv₁ : v₁ = u₂ ∨ v₁ = v₂ := by
          have : v₁ ∈ ({u₂, v₂} : Finset V) := by rw [← hpair]; simp
          simpa using this
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact (he₁.1 rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (he₁.1 rfl).elim
  have h𝒯_cliques : ∀ T ∈ 𝒯, (completeSplitGraph K).IsClique (T : Set V) := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨e, he, rfl⟩
    rw [mem_cliqueEdgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeInClique_mk] at he
      intro a ha b hb hab
      simp only [edgeTri, Sym2.lift_mk, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton] at ha hb
      rw [completeSplitGraph_adj]
      refine ⟨hab, ?_⟩
      rcases ha with rfl | rfl | rfl
      · exact Or.inl he.2.1
      · exact Or.inl he.2.2
      · rcases hb with rfl | rfl | rfl
        · exact Or.inr he.2.1
        · exact Or.inr he.2.2
        · exact (hab rfl).elim
  have h𝒯_card3 : ∀ T ∈ 𝒯, T.card = 3 := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨e, he, rfl⟩
    rw [mem_cliqueEdgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeInClique_mk] at he
      have hu_ne_h : u ≠ host (pairColor u v) := fun h => hhost_notK _ (h ▸ he.2.1)
      have hv_ne_h : v ≠ host (pairColor u v) := fun h => hhost_notK _ (h ▸ he.2.2)
      simp only [edgeTri, Sym2.lift_mk]
      rw [Finset.card_insert_of_notMem (by simp [he.1, hu_ne_h]),
        Finset.card_insert_of_notMem (by simp [hv_ne_h]), Finset.card_singleton]
  have h𝒯_disj : (𝒯 : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ed hed₁ hed₂
    rcases Finset.mem_image.mp hT₁ with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hT₂ with ⟨e₂, he₂, rfl⟩
    rw [mem_cliqueEdgeFinset] at he₁ he₂ hed₁ hed₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        induction ed using Sym2.ind with
        | _ a b =>
          rw [edgeInClique_mk] at he₁ he₂ hed₁ hed₂
          simp only [edgeTri, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hed₁ hed₂
          -- Case split: is `s(a, b)` inside `K` or a spoke with one endpoint outside `K`?
          by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
          · -- Both `a, b ∈ K`, so `{a, b} = {u₁, v₁} = {u₂, v₂}`, contradicting `hne`.
            have ha1 : a = u₁ ∨ a = v₁ := by
              rcases hed₁.2.1 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hhost_notK _ haK).elim
            have hb1 : b = u₁ ∨ b = v₁ := by
              rcases hed₁.2.2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hhost_notK _ hbK).elim
            have ha2 : a = u₂ ∨ a = v₂ := by
              rcases hed₂.2.1 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hhost_notK _ haK).elim
            have hb2 : b = u₂ ∨ b = v₂ := by
              rcases hed₂.2.2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hhost_notK _ hbK).elim
            have he1_eq : s(u₁, v₁) = s(a, b) := by
              rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
              · exact (hed₁.1 rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (hed₁.1 rfl).elim
            have he2_eq : s(u₂, v₂) = s(a, b) := by
              rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
              · exact (hed₁.1 rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (hed₁.1 rfl).elim
            exact hne (congrArg edgeTri (he1_eq.trans he2_eq.symm))
          · -- `a ∈ K`, `b ∉ K`: then `b = host (pairColor u₁ v₁) = host (pairColor u₂ v₂)`,
            -- and `a ∈ {u₁, v₁} ∩ {u₂, v₂}`, so by injectivity of `host` and `completeEdgeColor_inj`,
            -- `s(u₁, v₁) = s(u₂, v₂)`!
            have hb1 : b = host (pairColor u₁ v₁) := by
              rcases hed₁.2.2 with rfl | rfl | rfl
              · exact (hbK he₁.2.1).elim
              · exact (hbK he₁.2.2).elim
              · rfl
            have hb2 : b = host (pairColor u₂ v₂) := by
              rcases hed₂.2.2 with rfl | rfl | rfl
              · exact (hbK he₂.2.1).elim
              · exact (hbK he₂.2.2).elim
              · rfl
            have hcol_eq : pairColor u₁ v₁ = pairColor u₂ v₂ := hhost_inj (hb1.symm.trans hb2)
            have ha1 : a = u₁ ∨ a = v₁ := by
              rcases hed₁.2.1 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hhost_notK _ haK).elim
            have ha2 : a = u₂ ∨ a = v₂ := by
              rcases hed₂.2.1 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hhost_notK _ haK).elim
            have heq_edge : s(u₁, v₁) = s(u₂, v₂) := by
              -- Normalize `a` as the first endpoint of both pairs via `hpc_symm`
              have hhelper : ∀ x y₁ y₂ : V, x ∈ K → y₁ ∈ K → y₂ ∈ K → x ≠ y₁ → x ≠ y₂ →
                  pairColor x y₁ = pairColor x y₂ → y₁ = y₂ := by
                intro x y₁ y₂ hx hy₁ hy₂ hne₁ hne₂ hc
                simp only [pairColor, hx, hy₁, hy₂, ↓reduceDIte] at hc
                have := completeEdgeColor_inj
                  (fun h => hne₁ (congrArg Subtype.val (eK.injective h)))
                  (fun h => hne₂ (congrArg Subtype.val (eK.injective h))) hc
                exact congrArg Subtype.val (eK.injective this)
              rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
              · rw [hhelper a v₁ v₂ haK he₁.2.2 he₂.2.2 he₁.1 he₂.1 hcol_eq]
              · rw [hpc_symm u₂ a] at hcol_eq
                rw [hhelper a v₁ u₂ haK he₁.2.2 he₂.2.1 he₁.1 he₂.1.symm hcol_eq, Sym2.eq_swap]
              · rw [hpc_symm u₁ a] at hcol_eq
                rw [hhelper a u₁ v₂ haK he₁.2.1 he₂.2.2 he₁.1.symm he₂.1 hcol_eq, Sym2.eq_swap]
              · rw [hpc_symm u₁ a, hpc_symm u₂ a] at hcol_eq
                rw [hhelper a u₁ u₂ haK he₁.2.1 he₂.2.1 he₁.1.symm he₂.1.symm hcol_eq]
            exact hne (congrArg edgeTri heq_edge)
          · -- `a ∉ K`, `b ∈ K`: symmetric to the previous case.
            have ha1 : a = host (pairColor u₁ v₁) := by
              rcases hed₁.2.1 with rfl | rfl | rfl
              · exact (haK he₁.2.1).elim
              · exact (haK he₁.2.2).elim
              · rfl
            have ha2 : a = host (pairColor u₂ v₂) := by
              rcases hed₂.2.1 with rfl | rfl | rfl
              · exact (haK he₂.2.1).elim
              · exact (haK he₂.2.2).elim
              · rfl
            have hcol_eq : pairColor u₁ v₁ = pairColor u₂ v₂ := hhost_inj (ha1.symm.trans ha2)
            have hb1 : b = u₁ ∨ b = v₁ := by
              rcases hed₁.2.2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hhost_notK _ hbK).elim
            have hb2 : b = u₂ ∨ b = v₂ := by
              rcases hed₂.2.2 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hhost_notK _ hbK).elim
            have heq_edge : s(u₁, v₁) = s(u₂, v₂) := by
              have hhelper : ∀ x y₁ y₂ : V, x ∈ K → y₁ ∈ K → y₂ ∈ K → x ≠ y₁ → x ≠ y₂ →
                  pairColor x y₁ = pairColor x y₂ → y₁ = y₂ := by
                intro x y₁ y₂ hx hy₁ hy₂ hne₁ hne₂ hc
                simp only [pairColor, hx, hy₁, hy₂, ↓reduceDIte] at hc
                have := completeEdgeColor_inj
                  (fun h => hne₁ (congrArg Subtype.val (eK.injective h)))
                  (fun h => hne₂ (congrArg Subtype.val (eK.injective h))) hc
                exact congrArg Subtype.val (eK.injective this)
              rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
              · rw [hhelper b v₁ v₂ hbK he₁.2.2 he₂.2.2 he₁.1 he₂.1 hcol_eq]
              · rw [hpc_symm u₂ b] at hcol_eq
                rw [hhelper b v₁ u₂ hbK he₁.2.2 he₂.2.1 he₁.1 he₂.1.symm hcol_eq, Sym2.eq_swap]
              · rw [hpc_symm u₁ b] at hcol_eq
                rw [hhelper b u₁ v₂ hbK he₁.2.1 he₂.2.2 he₁.1.symm he₂.1 hcol_eq, Sym2.eq_swap]
              · rw [hpc_symm u₁ b, hpc_symm u₂ b] at hcol_eq
                rw [hhelper b u₁ u₂ hbK he₁.2.1 he₂.2.1 he₁.1.symm he₂.1.symm hcol_eq]
            exact hne (congrArg edgeTri heq_edge)
          · -- Neither `a` nor `b` is in `K`: both must equal `host (pairColor u₁ v₁)`, contradicting `a ≠ b`.
            have ha1 : a = host (pairColor u₁ v₁) := by
              rcases hed₁.2.1 with rfl | rfl | rfl
              · exact (haK he₁.2.1).elim
              · exact (haK he₁.2.2).elim
              · rfl
            have hb1 : b = host (pairColor u₁ v₁) := by
              rcases hed₁.2.2 with rfl | rfl | rfl
              · exact (hbK he₁.2.1).elim
              · exact (hbK he₁.2.2).elim
              · rfl
            exact hed₁.1 (ha1.trans hb1.symm)
  have hbound := cpLe_three_add_two_mul_le_of_triangles 𝒯 h𝒯_cliques h𝒯_card3 h𝒯_disj
  rw [h𝒯_card, completeSplitGraph_edgeFinset_card] at hbound
  change cpLe (completeSplitGraph K) 3 + 2 * k.choose 2 ≤ k.choose 2 + k * (Fintype.card V - k) at hbound
  change cpLe (completeSplitGraph K) 3 ≤ k * (Fintype.card V - k) - k.choose 2
  omega

/-- Exact clique partition number of `completeSplitGraph K` when `k ≤ ℓ`. -/
theorem completeSplitGraph_cp_eq {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) (hkl : K.card ≤ Fintype.card V - K.card) :
    cp (completeSplitGraph K) = K.card * (Fintype.card V - K.card) - K.card.choose 2 := by
  apply le_antisymm
  · exact (cp_le_cpLe _ (by omega : 2 ≤ 3)).trans (completeSplitGraph_cpLe_three_le K hkl)
  · exact completeSplitGraph_cp_ge K

/-! ### Exact maximization over `k = (n + 1) / 3` -/

lemma extremal_split_identity (n : ℕ) :
    let k := (n + 1) / 3
    k ≤ n - k ∧ k * (n - k) - k.choose 2 = extremalCp n := by
  dsimp only [extremalCp]
  have hmod : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hr : n % 3 < 3 := Nat.mod_lt n (by decide)
  generalize hq : n / 3 = q at hmod
  have hchoose : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := by
    intro m
    rw [Nat.choose_two_right]
    have heven : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by
          have hsub : 2 * t + 1 - 1 = 2 * t := by omega
          rw [hsub]; ring⟩
    exact Nat.mul_div_cancel' heven
  interval_cases hrem : n % 3
  · -- `n = 3q`, `k = q`, `n - k = 2q`
    have hn : n = 3 * q := by omega
    subst hn
    have hk : (3 * q + 1) / 3 = q := by omega
    rw [hk]
    refine ⟨by omega, ?_⟩
    have hc := hchoose q
    have h1 : 3 * q - q = 2 * q := by omega
    rw [h1]
    have hmul : 3 * q * (3 * q + 1) / 6 = (3 * q * q + q) / 2 := by
      have : 3 * q * (3 * q + 1) = 3 * (3 * q * q + q) := by ring
      rw [this, show (6 : ℕ) = 3 * 2 from rfl, Nat.mul_div_mul_left _ _ (by decide)]
    rw [hmul]
    have h2 : 2 * (q * (2 * q) - q.choose 2) = 3 * q * q + q := by
      cases q with
      | zero => simp
      | succ t =>
        have hct : 2 * (t + 1).choose 2 = (t + 1) * t := hchoose (t + 1)
        have hle : (t + 1).choose 2 ≤ (t + 1) * (2 * (t + 1)) := by nlinarith
        zify [hle]
        linarith [show (2 : ℤ) * ((t + 1).choose 2 : ℤ) = ((t + 1 : ℕ) : ℤ) * (t : ℤ) by exact_mod_cast hct]
    omega
  · -- `n = 3q + 1`, `k = q`, `n - k = 2q + 1`
    have hn : n = 3 * q + 1 := by omega
    subst hn
    have hk : (3 * q + 1 + 1) / 3 = q := by omega
    rw [hk]
    refine ⟨by omega, ?_⟩
    have h1 : 3 * q + 1 - q = 2 * q + 1 := by omega
    rw [h1]
    have h2 : 2 * (q * (2 * q + 1) - q.choose 2) = 3 * q * q + 3 * q := by
      cases q with
      | zero => simp
      | succ t =>
        have hct : 2 * (t + 1).choose 2 = (t + 1) * t := hchoose (t + 1)
        have hle : (t + 1).choose 2 ≤ (t + 1) * (2 * (t + 1) + 1) := by nlinarith
        zify [hle]
        linarith [show (2 : ℤ) * ((t + 1).choose 2 : ℤ) = ((t + 1 : ℕ) : ℤ) * (t : ℤ) by exact_mod_cast hct]
    have h6 : (3 * q + 1) * (3 * q + 1 + 1) = 3 * (3 * q * q + 3 * q) + 2 := by ring
    omega
  · -- `n = 3q + 2`, `k = q + 1`, `n - k = 2q + 1`
    have hn : n = 3 * q + 2 := by omega
    subst hn
    have hk : (3 * q + 2 + 1) / 3 = q + 1 := by omega
    rw [hk]
    refine ⟨by omega, ?_⟩
    have h1 : 3 * q + 2 - (q + 1) = 2 * q + 1 := by omega
    rw [h1]
    have hct : 2 * (q + 1).choose 2 = (q + 1) * q := hchoose (q + 1)
    have hle : (q + 1).choose 2 ≤ (q + 1) * (2 * q + 1) := by nlinarith
    have h2 : 2 * ((q + 1) * (2 * q + 1) - (q + 1).choose 2) = 3 * q * q + 5 * q + 2 := by
      zify [hle]
      linarith [show (2 : ℤ) * ((q + 1).choose 2 : ℤ) = ((q + 1 : ℕ) : ℤ) * (q : ℤ) by exact_mod_cast hct]
    have h6 : (3 * q + 2) * (3 * q + 2 + 1) = 3 * (3 * q * q + 5 * q + 2) := by ring
    omega

/-- Sharp lower bound for all `n : ℕ`: there exists an `n`-vertex chordal graph `G` with
`cp(G) = extremalCp n = ⌊n(n+1)/6⌋`. -/
theorem exists_chordal_cp_eq_extremalCp (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsChordal G ∧ cp G = extremalCp n := by
  let k := (n + 1) / 3
  let K : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hk_le_n : k ≤ n := by omega
  have hK_card : K.card = k := by
    have hbij : K.card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp [K] at hi; exact Finset.mem_range.mpr hi
      · intro i _ j _ h; exact Fin.ext h
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨⟨m, hm.trans_le hk_le_n⟩, by simp [K, hm], rfl⟩
    rw [hbij, Finset.card_range]
  obtain ⟨hkl, heq⟩ := extremal_split_identity n
  refine ⟨completeSplitGraph K, isChordal_completeSplitGraph K, ?_⟩
  rw [completeSplitGraph_cp_eq K (by rw [hK_card, Fintype.card_fin]; exact hkl),
    hK_card, Fintype.card_fin, heq]

/-- Matching asymptotic lower bound in the Erdős #81 form: for every `n : ℕ`, there is an
`n`-vertex chordal graph requiring at least `⌊n(n+1)/6⌋` (hence `≥ n^2 / 6 - 1/3`) cliques in
every clique edge partition. -/
theorem erdos_81_lower (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), IsChordal G ∧
      ∀ P : Finset (Finset (Fin n)), IsCliqueEdgePartition G P →
        (extremalCp n : ℝ) ≤ (P.card : ℝ) ∧
        (n : ℝ) ^ 2 / 6 - 1 / 3 ≤ (P.card : ℝ) := by
  obtain ⟨G, hchord, hcp⟩ := exists_chordal_cp_eq_extremalCp n
  refine ⟨G, hchord, fun P hP => ?_⟩
  have hle : extremalCp n ≤ P.card := hcp ▸ cp_le_card hP
  have hleR : (extremalCp n : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.mpr hle
  refine ⟨hleR, ?_⟩
  -- `n * (n + 1) / 6 ≥ (n^2 + n - 5) / 6`, and in fact `n * (n + 1) % 6 ∈ {0, 2}`,
  -- so `6 * extremalCp n + 2 ≥ n * (n + 1) ≥ n^2`!
  have hmod2 : n * (n + 1) % 6 ≤ 2 := by
    have hmulmod : n * (n + 1) % 6 = ((n % 6) * ((n % 6) + 1)) % 6 := by
      conv_lhs => rw [Nat.mul_mod, Nat.add_mod n 1 6]
      conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, Nat.add_mod (n % 6) 1 6, Nat.mod_mod]
    rw [hmulmod]
    have hr : n % 6 < 6 := Nat.mod_lt n (by decide)
    generalize n % 6 = r at hr
    interval_cases r <;> decide
  have h6 : n * n ≤ 6 * extremalCp n + 2 := by
    dsimp only [extremalCp]
    have hdiv := Nat.div_add_mod (n * (n + 1)) 6
    nlinarith
  have h6R : (n : ℝ) ^ 2 ≤ 6 * (extremalCp n : ℝ) + 2 := by
    have h6' : ((n * n : ℕ) : ℝ) ≤ ((6 * extremalCp n + 2 : ℕ) : ℝ) := Nat.cast_le.mpr h6
    push_cast at h6'
    nlinarith
  linarith

end JSP000098
