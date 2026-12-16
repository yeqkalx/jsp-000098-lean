import JSP000098.LocalStability
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed `{K_3, K_4}` Packing LP, Strong Duality, Copy-Path Symmetrization, and Global Stability

This file develops the fractional mixed `{K_3, K_4}` packing relaxation `W4Frac G`, its integral
counterpart `W4 G`, the dual cover problem `W4Dual G`, and the excess functional
`Phi G = e(G) - W4Frac G`.

## Main results
- `cpLe_four_add_W4`: exact integral identity `cpLe G 4 + W4 G = G.edgeFinset.card`.
- `W4Frac_eq_W4Dual` + `W4Frac_attained` + `W4Dual_attained`: unconditional strong LP duality and
  attainment via Hahn–Banach separation (`geometric_hahn_banach_compact_closed`) and compactness.
- `W4_le_W4Frac`, `Phi_le_cpLe_three`: links between integral and fractional quantities.
- `copy_inequality`: `Phi (copyVertex G u v) + Phi (copyVertex G v u) ≥ 2 * Phi G`.
- `fine_monotone_symmetrization`: every chordal graph admits a single-vertex copy path to a
  complete-split graph along which `Phi` is nondecreasing and each step edits at most `n - 2` edges.
- `completeSplitGraph_Phi_le`: sharp upper bound on `Phi (completeSplitGraph K)` via three explicit
  closed-form primal fractional packings.
- `terminal_stability` and `global_stability`: for chordal graphs of order `n ≥ 10^{32}` with
  `Phi G ≥ n^2/6 - 10^{-30} n^2`, `distSp G < ρ n^2 / 2`.
-/

namespace JSP000098

open SimpleGraph Finset

/-! ### Part 1: Integral `{K_3, K_4}` Packing and `cpLe G 4 + W4 G = e(G)` -/

section IntegralPacking

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All triangles (`K_3` cliques) in `G`. -/
def triFinset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter (fun T => G.IsClique (T : Set V) ∧ T.card = 3)

/-- All `K_4` cliques in `G`. -/
def k4Finset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter (fun K => G.IsClique (K : Set V) ∧ K.card = 4)

lemma mem_triFinset {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V} :
    T ∈ triFinset G ↔ G.IsClique (T : Set V) ∧ T.card = 3 := by
  simp [triFinset]

lemma mem_k4Finset {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V} :
    K ∈ k4Finset G ↔ G.IsClique (K : Set V) ∧ K.card = 4 := by
  simp [k4Finset]

lemma cliqueEdgeFinset_subset_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Finset V} (hK : G.IsClique (K : Set V)) :
    cliqueEdgeFinset K ⊆ G.edgeFinset := by
  intro e he
  rw [mem_cliqueEdgeFinset] at he
  exact G.mem_edgeFinset.mpr (edgeInClique_mem_edgeSet hK he)

/-- An edge-disjoint packing of triangles `𝒯` and `K_4` cliques `𝒦` in `G`. -/
def IsMixedPacking (G : SimpleGraph V) [DecidableRel G.Adj]
    (𝒯 𝒦 : Finset (Finset V)) : Prop :=
  (∀ T ∈ 𝒯, T ∈ triFinset G) ∧
  (∀ K ∈ 𝒦, K ∈ k4Finset G) ∧
  (𝒯 : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset ∧
  (𝒦 : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset ∧
  (∀ T ∈ 𝒯, ∀ K ∈ 𝒦, Disjoint (cliqueEdgeFinset T) (cliqueEdgeFinset K))

lemma IsMixedPacking.edge_count_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {𝒯 𝒦 : Finset (Finset V)} (h : IsMixedPacking G 𝒯 𝒦) :
    3 * 𝒯.card + 6 * 𝒦.card ≤ G.edgeFinset.card := by
  have hdisj_sets : Disjoint 𝒯 𝒦 := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    have h3 := (mem_triFinset.mp (h.1 C h1)).2
    have h4 := (mem_k4Finset.mp (h.2.1 C h2)).2
    omega
  let 𝒬 := 𝒯 ∪ 𝒦
  have hpw : (𝒬 : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_union.mp hC₁ with h1 | h1 <;> rcases Finset.mem_union.mp hC₂ with h2 | h2
    · exact h.2.2.1 h1 h2 hne
    · exact h.2.2.2.2 C₁ h1 C₂ h2
    · exact (h.2.2.2.2 C₂ h2 C₁ h1).symm
    · exact h.2.2.2.1 h1 h2 hne
  have hsub : 𝒬.biUnion cliqueEdgeFinset ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨C, hC, heC⟩
    rcases Finset.mem_union.mp hC with h1 | h2
    · exact cliqueEdgeFinset_subset_edgeFinset (mem_triFinset.mp (h.1 C h1)).1 heC
    · exact cliqueEdgeFinset_subset_edgeFinset (mem_k4Finset.mp (h.2.1 C h2)).1 heC
  have hcard : (𝒬.biUnion cliqueEdgeFinset).card = 3 * 𝒯.card + 6 * 𝒦.card := by
    rw [Finset.card_biUnion hpw, Finset.sum_union hdisj_sets]
    have hT : ∑ T ∈ 𝒯, (cliqueEdgeFinset T).card = 3 * 𝒯.card := by
      have : ∀ T ∈ 𝒯, (cliqueEdgeFinset T).card = 3 := by
        intro T hT; rw [cliqueEdgeFinset_card, (mem_triFinset.mp (h.1 T hT)).2]; decide
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hK : ∑ K ∈ 𝒦, (cliqueEdgeFinset K).card = 6 * 𝒦.card := by
      have : ∀ K ∈ 𝒦, (cliqueEdgeFinset K).card = 6 := by
        intro K hK; rw [cliqueEdgeFinset_card, (mem_k4Finset.mp (h.2.1 K hK)).2]; decide
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hT, hK]
  have hle := Finset.card_le_card hsub
  omega

/-- Maximum integral `{K_3, K_4}` packing gain `W_4(G)`. -/
noncomputable def W4 (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sSup { g : ℕ | ∃ 𝒯 𝒦 : Finset (Finset V), IsMixedPacking G 𝒯 𝒦 ∧ g = 2 * 𝒯.card + 5 * 𝒦.card }

lemma W4_bddAbove (G : SimpleGraph V) [DecidableRel G.Adj] :
    BddAbove { g : ℕ | ∃ 𝒯 𝒦 : Finset (Finset V), IsMixedPacking G 𝒯 𝒦 ∧ g = 2 * 𝒯.card + 5 * 𝒦.card } := by
  refine ⟨G.edgeFinset.card, ?_⟩
  rintro g ⟨𝒯, 𝒦, hpack, rfl⟩
  have := hpack.edge_count_le
  omega

lemma W4_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] :
    { g : ℕ | ∃ 𝒯 𝒦 : Finset (Finset V), IsMixedPacking G 𝒯 𝒦 ∧ g = 2 * 𝒯.card + 5 * 𝒦.card }.Nonempty :=
  ⟨0, ∅, ∅, ⟨by simp, by simp, by simp, by simp, by simp⟩, by simp⟩

lemma le_W4 {G : SimpleGraph V} [DecidableRel G.Adj] {𝒯 𝒦 : Finset (Finset V)}
    (h : IsMixedPacking G 𝒯 𝒦) :
    2 * 𝒯.card + 5 * 𝒦.card ≤ W4 G :=
  le_csSup (W4_bddAbove G) ⟨𝒯, 𝒦, h, rfl⟩

lemma exists_W4_maximizer (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ 𝒯 𝒦 : Finset (Finset V), IsMixedPacking G 𝒯 𝒦 ∧ 2 * 𝒯.card + 5 * 𝒦.card = W4 G := by
  have hmem := Nat.sSup_mem (W4_nonempty G) (W4_bddAbove G)
  rcases hmem with ⟨𝒯, 𝒦, hpack, heq⟩
  exact ⟨𝒯, 𝒦, hpack, heq.symm⟩

/-- **Exact Integral Identity (`eq:cp4-identity`):**
`cpLe G 4 + W4 G = G.edgeFinset.card`. -/
theorem cpLe_four_add_W4 (G : SimpleGraph V) [DecidableRel G.Adj] :
    cpLe G 4 + W4 G = G.edgeFinset.card := by
  classical
  apply le_antisymm
  · obtain ⟨𝒯, 𝒦, hpack, hW⟩ := exists_W4_maximizer G
    have hdisj_sets : Disjoint 𝒯 𝒦 := by
      rw [Finset.disjoint_left]; intro C h1 h2
      have h3 := (mem_triFinset.mp (hpack.1 C h1)).2
      have h4 := (mem_k4Finset.mp (hpack.2.1 C h2)).2
      omega
    let 𝒬 := 𝒯 ∪ 𝒦
    have hcl : ∀ C ∈ 𝒬, G.IsClique (C : Set V) := by
      intro C hC
      rcases Finset.mem_union.mp hC with h1 | h2
      · exact (mem_triFinset.mp (hpack.1 C h1)).1
      · exact (mem_k4Finset.mp (hpack.2.1 C h2)).1
    have hge2 : ∀ C ∈ 𝒬, 2 ≤ C.card := by
      intro C hC
      rcases Finset.mem_union.mp hC with h1 | h2
      · have := (mem_triFinset.mp (hpack.1 C h1)).2; omega
      · have := (mem_k4Finset.mp (hpack.2.1 C h2)).2; omega
    have hle4 : ∀ C ∈ 𝒬, C.card ≤ 4 := by
      intro C hC
      rcases Finset.mem_union.mp hC with h1 | h2
      · have := (mem_triFinset.mp (hpack.1 C h1)).2; omega
      · have := (mem_k4Finset.mp (hpack.2.1 C h2)).2; omega
    have hpw : (𝒬 : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_union.mp hC₁ with h1 | h1 <;> rcases Finset.mem_union.mp hC₂ with h2 | h2
      · exact hpack.2.2.1 h1 h2 hne
      · exact hpack.2.2.2.2 C₁ h1 C₂ h2
      · exact (hpack.2.2.2.2 C₂ h2 C₁ h1).symm
      · exact hpack.2.2.2.1 h1 h2 hne
    obtain ⟨P, hP, hPeq⟩ := exists_boundedPartition_of_cliquePacking (by omega : 2 ≤ 4)
      𝒬 hcl hle4 hpw
    have hsum : ∑ K ∈ 𝒬, K.card.choose 2 = 3 * 𝒯.card + 6 * 𝒦.card := by
      rw [Finset.sum_union hdisj_sets]
      have hT : ∑ T ∈ 𝒯, T.card.choose 2 = 3 * 𝒯.card := by
        have : ∀ T ∈ 𝒯, T.card.choose 2 = 3 := by
          intro T hT; rw [(mem_triFinset.mp (hpack.1 T hT)).2]; decide
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
      have hK : ∑ K ∈ 𝒦, K.card.choose 2 = 6 * 𝒦.card := by
        have : ∀ K ∈ 𝒦, K.card.choose 2 = 6 := by
          intro K hK; rw [(mem_k4Finset.mp (hpack.2.1 K hK)).2]; decide
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hT, hK]
    have h𝒬card : 𝒬.card = 𝒯.card + 𝒦.card := Finset.card_union_of_disjoint hdisj_sets
    have hcp_le := cpLe_le_card hP
    omega
  · obtain ⟨P, hP, hPcard⟩ := cpLe_spec G (by omega : 2 ≤ 4)
    let P3 := P.filter (fun K => K.card = 3)
    let P4 := P.filter (fun K => K.card = 4)
    have hpack : IsMixedPacking G P3 P4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro T hT
        obtain ⟨hTP, hT3⟩ := Finset.mem_filter.mp hT
        exact mem_triFinset.mpr ⟨hP.1.1 T hTP, hT3⟩
      · intro K hK
        obtain ⟨hKP, hK4⟩ := Finset.mem_filter.mp hK
        exact mem_k4Finset.mpr ⟨hP.1.1 K hKP, hK4⟩
      · intro T₁ h1 T₂ h2 hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he1 he2
        rw [mem_cliqueEdgeFinset] at he1 he2
        exact hP.1.edge_disjoint (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne he1 he2
      · intro K₁ h1 K₂ h2 hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he1 he2
        rw [mem_cliqueEdgeFinset] at he1 he2
        exact hP.1.edge_disjoint (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne he1 he2
      · intro T hT K hK
        rw [Finset.disjoint_left]
        intro e he1 he2
        rw [mem_cliqueEdgeFinset] at he1 he2
        have hne : T ≠ K := by
          intro heq
          have h3 := (Finset.mem_filter.mp hT).2
          have h4 := (Finset.mem_filter.mp hK).2
          rw [heq] at h3; omega
        exact hP.1.edge_disjoint (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hK).1 hne he1 he2
    have hedge_sum : G.edgeFinset.card = ∑ K ∈ P, K.card.choose 2 := by
      have hpw : (P : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset := by
        intro K₁ h1 K₂ h2 hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he1 he2
        rw [mem_cliqueEdgeFinset] at he1 he2
        exact hP.1.edge_disjoint h1 h2 hne he1 he2
      have hunion : P.biUnion cliqueEdgeFinset = G.edgeFinset := by
        ext e
        simp only [Finset.mem_biUnion, mem_cliqueEdgeFinset, G.mem_edgeFinset]
        constructor
        · rintro ⟨K, hKP, heK⟩
          exact edgeInClique_mem_edgeSet (hP.1.1 K hKP) heK
        · intro heG
          obtain ⟨K, ⟨hKP, heK⟩, _⟩ := hP.1.2 e heG
          exact ⟨K, hKP, heK⟩
      rw [← hunion, Finset.card_biUnion hpw]
      exact Finset.sum_congr rfl (fun K _ => cliqueEdgeFinset_card K)
    have hpoint : ∀ K ∈ P, K.card.choose 2 ≤
        1 + (if K.card = 3 then 2 else 0) + (if K.card = 4 then 5 else 0) := by
      intro K hKP
      have hle4 := hP.2 K hKP
      interval_cases K.card <;> decide
    have hsum_le : ∑ K ∈ P, K.card.choose 2 ≤ P.card + 2 * P3.card + 5 * P4.card := by
      calc ∑ K ∈ P, K.card.choose 2
          ≤ ∑ K ∈ P, (1 + (if K.card = 3 then 2 else 0) + (if K.card = 4 then 5 else 0)) :=
            Finset.sum_le_sum hpoint
        _ = (∑ _K ∈ P, 1) + (∑ K ∈ P, if K.card = 3 then 2 else 0) +
            (∑ K ∈ P, if K.card = 4 then 5 else 0) := by
            simp only [Finset.sum_add_distrib]
        _ = P.card + 2 * P3.card + 5 * P4.card := by
            have h1 : ∑ _K ∈ P, 1 = P.card := by simp
            have h2 : ∑ K ∈ P, (if K.card = 3 then 2 else 0) = 2 * P3.card := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            have h3 : ∑ K ∈ P, (if K.card = 4 then 5 else 0) = 5 * P4.card := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            rw [h1, h2, h3]
    have hW_ge := le_W4 hpack
    omega

end IntegralPacking

/-! ### Part 2: Fractional Primal & Dual LPs, Strong Duality, and Attainment -/

section FractionalLP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Primal feasibility for fractional `{K_3, K_4}` packing. -/
def IsPrimalFeas (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Finset V → ℝ) (z : Finset V → ℝ) : Prop :=
  (∀ T, 0 ≤ x T) ∧
  (∀ T, T ∉ triFinset G → x T = 0) ∧
  (∀ K, 0 ≤ z K) ∧
  (∀ K, K ∉ k4Finset G → z K = 0) ∧
  (∀ e ∈ G.edgeFinset,
    (∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), x T) +
    (∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), z K) ≤ 1)

/-- Primal objective `2 ∑ x_T + 5 ∑ z_K`. -/
noncomputable def primalObj (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Finset V → ℝ) (z : Finset V → ℝ) : ℝ :=
  2 * (∑ T ∈ triFinset G, x T) + 5 * (∑ K ∈ k4Finset G, z K)

/-- Dual feasibility for fractional `{K_3, K_4}` cover. -/
def IsDualFeas (G : SimpleGraph V) [DecidableRel G.Adj] (y : Sym2 V → ℝ) : Prop :=
  (∀ e, 0 ≤ y e) ∧
  (∀ T ∈ triFinset G, 2 ≤ ∑ e ∈ cliqueEdgeFinset T, y e) ∧
  (∀ K ∈ k4Finset G, 5 ≤ ∑ e ∈ cliqueEdgeFinset K, y e)

/-- Dual objective `∑_{e ∈ E(G)} y_e`. -/
noncomputable def dualObj (G : SimpleGraph V) [DecidableRel G.Adj] (y : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, y e

/-- **Weak LP Duality:** `primalObj x z ≤ dualObj y` for any feasible primal `(x, z)` and dual `y`. -/
lemma weak_duality {G : SimpleGraph V} [DecidableRel G.Adj]
    {x z : Finset V → ℝ} (hp : IsPrimalFeas G x z)
    {y : Sym2 V → ℝ} (hd : IsDualFeas G y) :
    primalObj G x z ≤ dualObj G y := by
  unfold primalObj dualObj
  have h1 : 2 * (∑ T ∈ triFinset G, x T) ≤
      ∑ T ∈ triFinset G, ∑ e ∈ cliqueEdgeFinset T, y e * x T := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun T hT => ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hd.2.1 T hT) (hp.1 T)
  have h2 : 5 * (∑ K ∈ k4Finset G, z K) ≤
      ∑ K ∈ k4Finset G, ∑ e ∈ cliqueEdgeFinset K, y e * z K := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun K hK => ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hd.2.2 K hK) (hp.2.2.1 K)
  have hswapT : ∑ T ∈ triFinset G, ∑ e ∈ cliqueEdgeFinset T, y e * x T =
      ∑ e ∈ G.edgeFinset, y e * (∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), x T) := by
    have hsub : ∀ T ∈ triFinset G,
        ∑ e ∈ cliqueEdgeFinset T, y e * x T =
        ∑ e ∈ G.edgeFinset, if e ∈ cliqueEdgeFinset T then y e * x T else 0 := by
      intro T hT
      rw [← Finset.sum_filter]
      congr 1; ext e
      simp only [Finset.mem_filter]
      exact ⟨fun he => ⟨cliqueEdgeFinset_subset_edgeFinset (mem_triFinset.mp hT).1 he, he⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_filter]
  have hswapK : ∑ K ∈ k4Finset G, ∑ e ∈ cliqueEdgeFinset K, y e * z K =
      ∑ e ∈ G.edgeFinset, y e * (∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), z K) := by
    have hsub : ∀ K ∈ k4Finset G,
        ∑ e ∈ cliqueEdgeFinset K, y e * z K =
        ∑ e ∈ G.edgeFinset, if e ∈ cliqueEdgeFinset K then y e * z K else 0 := by
      intro K hK
      rw [← Finset.sum_filter]
      congr 1; ext e
      simp only [Finset.mem_filter]
      exact ⟨fun he => ⟨cliqueEdgeFinset_subset_edgeFinset (mem_k4Finset.mp hK).1 he, he⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_filter]
  have hcomb :
      (∑ e ∈ G.edgeFinset, y e * (∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), x T)) +
      (∑ e ∈ G.edgeFinset, y e * (∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), z K)) ≤
      ∑ e ∈ G.edgeFinset, y e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun e he => ?_)
    rw [← mul_add]
    calc y e * ((∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), x T) +
          (∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), z K))
        ≤ y e * 1 := mul_le_mul_of_nonneg_left (hp.2.2.2.2 e he) (hd.1 e)
      _ = y e := mul_one _
  linarith

/-- Fractional mixed `{K_3, K_4}` packing number `W_4^*(G)` (primal supremum). -/
noncomputable def W4Frac (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup { v : ℝ | ∃ x z : Finset V → ℝ, IsPrimalFeas G x z ∧ v = primalObj G x z }

/-- Fractional mixed `{K_3, K_4}` cover number (dual infimum). -/
noncomputable def W4Dual (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sInf { v : ℝ | ∃ y : Sym2 V → ℝ, IsDualFeas G y ∧ v = dualObj G y }

/-- The fractional excess functional `Φ(G) = e(G) - W_4^*(G)`. -/
noncomputable def Phi (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (G.edgeFinset.card : ℝ) - W4Frac G

lemma Phi_congr {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂)
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] :
    @Phi V _ _ G₁ d₁ = @Phi V _ _ G₂ d₂ := by
  subst h; congr 1

lemma distSp_congr {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂)
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] :
    @distSp V _ _ G₁ d₁ = @distSp V _ _ G₂ d₂ := by
  subst h; congr 1

lemma editDist_congr {G₁ G₂ H₁ H₂ : SimpleGraph V} (h1 : G₁ = G₂) (h2 : H₁ = H₂)
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj]
    [e₁ : DecidableRel H₁.Adj] [e₂ : DecidableRel H₂.Adj] :
    @editDist V _ _ G₁ H₁ d₁ e₁ = @editDist V _ _ G₂ H₂ d₂ e₂ := by
  subst h1; subst h2; congr 1

lemma dualFeas_const_five (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsDualFeas G (fun _ => (5 : ℝ)) := by
  refine ⟨fun _ => by norm_num, ?_, ?_⟩
  · intro T hT
    rw [Finset.sum_const, cliqueEdgeFinset_card, (mem_triFinset.mp hT).2, nsmul_eq_mul]
    have : Nat.choose 3 2 = 3 := by decide
    rw [this]; norm_num
  · intro K hK
    rw [Finset.sum_const, cliqueEdgeFinset_card, (mem_k4Finset.mp hK).2, nsmul_eq_mul]
    have : Nat.choose 4 2 = 6 := by decide
    rw [this]; norm_num

lemma primalFeas_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsPrimalFeas G (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ _ => by simp⟩

lemma W4Frac_bddAbove (G : SimpleGraph V) [DecidableRel G.Adj] :
    BddAbove { v : ℝ | ∃ x z : Finset V → ℝ, IsPrimalFeas G x z ∧ v = primalObj G x z } := by
  refine ⟨dualObj G (fun _ => 5), ?_⟩
  rintro v ⟨x, z, hp, rfl⟩
  exact weak_duality hp (dualFeas_const_five G)

lemma W4Dual_bddBelow (G : SimpleGraph V) [DecidableRel G.Adj] :
    BddBelow { v : ℝ | ∃ y : Sym2 V → ℝ, IsDualFeas G y ∧ v = dualObj G y } := by
  refine ⟨0, ?_⟩
  rintro v ⟨y, hd, rfl⟩
  exact Finset.sum_nonneg (fun e _ => hd.1 e)

lemma primalObj_le_W4Frac {G : SimpleGraph V} [DecidableRel G.Adj]
    {x z : Finset V → ℝ} (hp : IsPrimalFeas G x z) :
    primalObj G x z ≤ W4Frac G :=
  le_csSup (W4Frac_bddAbove G) ⟨x, z, hp, rfl⟩

lemma W4Frac_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ W4Frac G := by
  have h := primalObj_le_W4Frac (primalFeas_zero G)
  simpa [primalObj] using h

lemma W4Dual_le_dualObj {G : SimpleGraph V} [DecidableRel G.Adj]
    {y : Sym2 V → ℝ} (hd : IsDualFeas G y) :
    W4Dual G ≤ dualObj G y :=
  csInf_le (W4Dual_bddBelow G) ⟨y, hd, rfl⟩

lemma W4Frac_le_W4Dual (G : SimpleGraph V) [DecidableRel G.Adj] : W4Frac G ≤ W4Dual G := by
  have hneP : { v : ℝ | ∃ x z : Finset V → ℝ, IsPrimalFeas G x z ∧ v = primalObj G x z }.Nonempty :=
    ⟨0, fun _ => 0, fun _ => 0, primalFeas_zero G, by simp [primalObj]⟩
  have hneD : { v : ℝ | ∃ y : Sym2 V → ℝ, IsDualFeas G y ∧ v = dualObj G y }.Nonempty :=
    ⟨dualObj G (fun _ => 5), fun _ => 5, dualFeas_const_five G, rfl⟩
  apply csSup_le hneP
  rintro v ⟨x, z, hp, rfl⟩
  apply le_csInf hneD
  rintro w ⟨y, hd, rfl⟩
  exact weak_duality hp hd

lemma W4Frac_le_dualObj {G : SimpleGraph V} [DecidableRel G.Adj]
    {y : Sym2 V → ℝ} (hd : IsDualFeas G y) :
    W4Frac G ≤ dualObj G y :=
  (W4Frac_le_W4Dual G).trans (W4Dual_le_dualObj hd)

/-- Every triangle or `K_4` contains at least one edge in `G.edgeFinset`. -/
lemma exists_edge_of_tri {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset V}
    (hT : T ∈ triFinset G) : ∃ e ∈ G.edgeFinset, e ∈ cliqueEdgeFinset T := by
  have hpos : 0 < (cliqueEdgeFinset T).card := by
    rw [cliqueEdgeFinset_card, (mem_triFinset.mp hT).2]; decide
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact ⟨e, cliqueEdgeFinset_subset_edgeFinset (mem_triFinset.mp hT).1 he, he⟩

lemma exists_edge_of_k4 {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V}
    (hK : K ∈ k4Finset G) : ∃ e ∈ G.edgeFinset, e ∈ cliqueEdgeFinset K := by
  have hpos : 0 < (cliqueEdgeFinset K).card := by
    rw [cliqueEdgeFinset_card, (mem_k4Finset.mp hK).2]; decide
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact ⟨e, cliqueEdgeFinset_subset_edgeFinset (mem_k4Finset.mp hK).1 he, he⟩

/-- **Primal Attainment:** the supremum `W4Frac G` is attained by a feasible primal `(x, z)`. -/
theorem W4Frac_attained (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ x z : Finset V → ℝ, IsPrimalFeas G x z ∧ primalObj G x z = W4Frac G := by
  let S : Set ((Finset V → ℝ) × (Finset V → ℝ)) := { p | IsPrimalFeas G p.1 p.2 }
  let box : Set ((Finset V → ℝ) × (Finset V → ℝ)) :=
    (Set.univ.pi (fun _ : Finset V => Set.Icc (0 : ℝ) 1)) ×ˢ
    (Set.univ.pi (fun _ : Finset V => Set.Icc (0 : ℝ) 1))
  have hbox_comp : IsCompact box :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).prod (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hS_sub : S ⊆ box := by
    rintro ⟨x, z⟩ hp
    refine ⟨fun T _ => ⟨hp.1 T, ?_⟩, fun K _ => ⟨hp.2.2.1 K, ?_⟩⟩
    · by_cases hT : T ∈ triFinset G
      · obtain ⟨e, heG, heT⟩ := exists_edge_of_tri hT
        have hsum := hp.2.2.2.2 e heG
        have hTle : x T ≤ ∑ T' ∈ (triFinset G).filter (fun T' => e ∈ cliqueEdgeFinset T'), x T' :=
          Finset.single_le_sum (fun T' _ => hp.1 T') (Finset.mem_filter.mpr ⟨hT, heT⟩)
        have hKnn : 0 ≤ ∑ K' ∈ (k4Finset G).filter (fun K' => e ∈ cliqueEdgeFinset K'), z K' :=
          Finset.sum_nonneg (fun K' _ => hp.2.2.1 K')
        linarith
      · rw [hp.2.1 T hT]; norm_num
    · by_cases hK : K ∈ k4Finset G
      · obtain ⟨e, heG, heK⟩ := exists_edge_of_k4 hK
        have hsum := hp.2.2.2.2 e heG
        have hKle : z K ≤ ∑ K' ∈ (k4Finset G).filter (fun K' => e ∈ cliqueEdgeFinset K'), z K' :=
          Finset.single_le_sum (fun K' _ => hp.2.2.1 K') (Finset.mem_filter.mpr ⟨hK, heK⟩)
        have hTnn : 0 ≤ ∑ T' ∈ (triFinset G).filter (fun T' => e ∈ cliqueEdgeFinset T'), x T' :=
          Finset.sum_nonneg (fun T' _ => hp.1 T')
        linarith
      · rw [hp.2.2.2.1 K hK]; norm_num
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { p : (Finset V → ℝ) × (Finset V → ℝ) | ∀ T, 0 ≤ p.1 T } := by
      rw [show { p : (Finset V → ℝ) × (Finset V → ℝ) | ∀ T, 0 ≤ p.1 T } =
          ⋂ T, { p | 0 ≤ p.1 T } by ext; simp]
      exact isClosed_iInter (fun T => isClosed_le continuous_const ((continuous_apply T).comp continuous_fst))
    have h2 : IsClosed { p : (Finset V → ℝ) × (Finset V → ℝ) | ∀ T, T ∉ triFinset G → p.1 T = 0 } := by
      rw [show { p : (Finset V → ℝ) × (Finset V → ℝ) | ∀ T, T ∉ triFinset G → p.1 T = 0 } =
          ⋂ T, ⋂ _ : T ∉ triFinset G, { p | p.1 T = 0 } by ext; simp]
      exact isClosed_iInter (fun T => isClosed_iInter (fun _ =>
        isClosed_eq ((continuous_apply T).comp continuous_fst) continuous_const))
    have h3 : IsClosed { p : (Finset V → ℝ) × (Finset V → ℝ) | ∀ K, 0 ≤ p.2 K } := by
      rw [show { p : (Finset V → ℝ) × (Finset V → ℝ) | ∀ K, 0 ≤ p.2 K } =
          ⋂ K, { p | 0 ≤ p.2 K } by ext; simp]
      exact isClosed_iInter (fun K => isClosed_le continuous_const ((continuous_apply K).comp continuous_snd))
    have h4 : IsClosed { p : (Finset V → ℝ) × (Finset V → ℝ) | ∀ K, K ∉ k4Finset G → p.2 K = 0 } := by
      rw [show { p : (Finset V → ℝ) × (Finset V → ℝ) | ∀ K, K ∉ k4Finset G → p.2 K = 0 } =
          ⋂ K, ⋂ _ : K ∉ k4Finset G, { p | p.2 K = 0 } by ext; simp]
      exact isClosed_iInter (fun K => isClosed_iInter (fun _ =>
        isClosed_eq ((continuous_apply K).comp continuous_snd) continuous_const))
    have h5 : IsClosed { p : (Finset V → ℝ) × (Finset V → ℝ) | ∀ e ∈ G.edgeFinset,
        (∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), p.1 T) +
        (∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), p.2 K) ≤ 1 } := by
      rw [show { p : (Finset V → ℝ) × (Finset V → ℝ) | ∀ e ∈ G.edgeFinset,
          (∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), p.1 T) +
          (∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), p.2 K) ≤ 1 } =
          ⋂ e, ⋂ _ : e ∈ G.edgeFinset, { p |
            (∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), p.1 T) +
            (∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), p.2 K) ≤ 1 } by ext; simp]
      refine isClosed_iInter (fun e => isClosed_iInter (fun _ => isClosed_le ?_ continuous_const))
      exact (continuous_finsetSum _ (fun T _ => (continuous_apply T).comp continuous_fst)).add
        (continuous_finsetSum _ (fun K _ => (continuous_apply K).comp continuous_snd))
    have hEq : S = { p | ∀ T, 0 ≤ p.1 T } ∩
        ({ p | ∀ T, T ∉ triFinset G → p.1 T = 0 } ∩
        ({ p | ∀ K, 0 ≤ p.2 K } ∩
        ({ p | ∀ K, K ∉ k4Finset G → p.2 K = 0 } ∩
        { p | ∀ e ∈ G.edgeFinset,
          (∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), p.1 T) +
          (∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), p.2 K) ≤ 1 }))) := by
      ext p; simp [S, IsPrimalFeas]
    rw [hEq]
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hS_comp : IsCompact S := hbox_comp.of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := ⟨(fun _ => 0, fun _ => 0), primalFeas_zero G⟩
  have hcont : Continuous (fun p : (Finset V → ℝ) × (Finset V → ℝ) => primalObj G p.1 p.2) := by
    unfold primalObj
    exact (continuous_const.mul (continuous_finsetSum _ (fun T _ => (continuous_apply T).comp continuous_fst))).add
      (continuous_const.mul (continuous_finsetSum _ (fun K _ => (continuous_apply K).comp continuous_snd)))
  obtain ⟨⟨x, z⟩, hxzS, hxzmax⟩ := hS_comp.exists_isMaxOn hS_ne hcont.continuousOn
  refine ⟨x, z, hxzS, le_antisymm (primalObj_le_W4Frac hxzS) ?_⟩
  have hneP : { v : ℝ | ∃ x z : Finset V → ℝ, IsPrimalFeas G x z ∧ v = primalObj G x z }.Nonempty :=
    ⟨0, fun _ => 0, fun _ => 0, primalFeas_zero G, by simp [primalObj]⟩
  apply csSup_le hneP
  rintro v ⟨x', z', hp', rfl⟩
  exact hxzmax (show (x', z') ∈ S from hp')

/-- **Dual Attainment:** the infimum `W4Dual G` is attained by a feasible dual `y`. -/
theorem W4Dual_attained (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ y : Sym2 V → ℝ, IsDualFeas G y ∧ dualObj G y = W4Dual G := by
  let S : Set (Sym2 V → ℝ) := { y | IsDualFeas G y ∧ ∀ e, y e ≤ 5 }
  let box : Set (Sym2 V → ℝ) := Set.univ.pi (fun _ : Sym2 V => Set.Icc (0 : ℝ) 5)
  have hbox_comp : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hS_sub : S ⊆ box := fun y hy e _ => ⟨hy.1.1 e, hy.2 e⟩
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { y : Sym2 V → ℝ | ∀ e, 0 ≤ y e } := by
      rw [show { y : Sym2 V → ℝ | ∀ e, 0 ≤ y e } = ⋂ e, { y | 0 ≤ y e } by ext; simp]
      exact isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))
    have h2 : IsClosed { y : Sym2 V → ℝ | ∀ T ∈ triFinset G, 2 ≤ ∑ e ∈ cliqueEdgeFinset T, y e } := by
      rw [show { y : Sym2 V → ℝ | ∀ T ∈ triFinset G, 2 ≤ ∑ e ∈ cliqueEdgeFinset T, y e } =
          ⋂ T, ⋂ _ : T ∈ triFinset G, { y | 2 ≤ ∑ e ∈ cliqueEdgeFinset T, y e } by ext; simp]
      exact isClosed_iInter (fun T => isClosed_iInter (fun _ =>
        isClosed_le continuous_const (continuous_finsetSum _ (fun e _ => continuous_apply e))))
    have h3 : IsClosed { y : Sym2 V → ℝ | ∀ K ∈ k4Finset G, 5 ≤ ∑ e ∈ cliqueEdgeFinset K, y e } := by
      rw [show { y : Sym2 V → ℝ | ∀ K ∈ k4Finset G, 5 ≤ ∑ e ∈ cliqueEdgeFinset K, y e } =
          ⋂ K, ⋂ _ : K ∈ k4Finset G, { y | 5 ≤ ∑ e ∈ cliqueEdgeFinset K, y e } by ext; simp]
      exact isClosed_iInter (fun K => isClosed_iInter (fun _ =>
        isClosed_le continuous_const (continuous_finsetSum _ (fun e _ => continuous_apply e))))
    have h4 : IsClosed { y : Sym2 V → ℝ | ∀ e, y e ≤ 5 } := by
      rw [show { y : Sym2 V → ℝ | ∀ e, y e ≤ 5 } = ⋂ e, { y | y e ≤ 5 } by ext; simp]
      exact isClosed_iInter (fun e => isClosed_le (continuous_apply e) continuous_const)
    have hEq : S = ({ y | ∀ e, 0 ≤ y e } ∩
        ({ y | ∀ T ∈ triFinset G, 2 ≤ ∑ e ∈ cliqueEdgeFinset T, y e } ∩
        { y | ∀ K ∈ k4Finset G, 5 ≤ ∑ e ∈ cliqueEdgeFinset K, y e })) ∩
        { y | ∀ e, y e ≤ 5 } := by
      ext y; simp [S, IsDualFeas]
    rw [hEq]
    exact (h1.inter (h2.inter h3)).inter h4
  have hS_comp : IsCompact S := hbox_comp.of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := ⟨fun _ => 5, dualFeas_const_five G, fun _ => le_rfl⟩
  have hcont : Continuous (dualObj G) :=
    continuous_finsetSum _ (fun e _ => continuous_apply e)
  obtain ⟨y, hyS, hymin⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
  refine ⟨y, hyS.1, le_antisymm ?_ (W4Dual_le_dualObj hyS.1)⟩
  have hneD : { v : ℝ | ∃ y : Sym2 V → ℝ, IsDualFeas G y ∧ v = dualObj G y }.Nonempty :=
    ⟨dualObj G (fun _ => 5), fun _ => 5, dualFeas_const_five G, rfl⟩
  apply le_csInf hneD
  rintro w ⟨y', hy', rfl⟩
  let yc : Sym2 V → ℝ := fun e => min (y' e) 5
  have hyc_S : yc ∈ S := by
    refine ⟨⟨fun e => le_min (hy'.1 e) (by norm_num), ?_, ?_⟩, fun e => min_le_right _ _⟩
    · intro T hT
      by_cases hex : ∃ e ∈ cliqueEdgeFinset T, 5 ≤ y' e
      · rcases hex with ⟨e₀, he₀, h5⟩
        have hle : yc e₀ ≤ ∑ e ∈ cliqueEdgeFinset T, yc e :=
          Finset.single_le_sum (fun e _ => le_min (hy'.1 e) (by norm_num)) he₀
        have heq : yc e₀ = 5 := min_eq_right h5
        linarith
      · push Not at hex
        have hcongr : ∑ e ∈ cliqueEdgeFinset T, yc e = ∑ e ∈ cliqueEdgeFinset T, y' e :=
          Finset.sum_congr rfl (fun e he => min_eq_left (le_of_lt (hex e he)))
        rw [hcongr]; exact hy'.2.1 T hT
    · intro K hK
      by_cases hex : ∃ e ∈ cliqueEdgeFinset K, 5 ≤ y' e
      · rcases hex with ⟨e₀, he₀, h5⟩
        have hle : yc e₀ ≤ ∑ e ∈ cliqueEdgeFinset K, yc e :=
          Finset.single_le_sum (fun e _ => le_min (hy'.1 e) (by norm_num)) he₀
        have heq : yc e₀ = 5 := min_eq_right h5
        linarith
      · push Not at hex
        have hcongr : ∑ e ∈ cliqueEdgeFinset K, yc e = ∑ e ∈ cliqueEdgeFinset K, y' e :=
          Finset.sum_congr rfl (fun e he => min_eq_left (le_of_lt (hex e he)))
        rw [hcongr]; exact hy'.2.2 K hK
  calc dualObj G y ≤ dualObj G yc := hymin hyc_S
    _ ≤ dualObj G y' := Finset.sum_le_sum (fun e _ => min_le_left _ _)

/-- **Strong LP Duality (`W4Frac G = W4Dual G`):**
Proved completely unconditionally via `geometric_hahn_banach_compact_closed` separating the
singleton `{(W4Frac G + ε, 1)}` from the closed convex epigraph of primal packings. -/
theorem W4Frac_eq_W4Dual (G : SimpleGraph V) [DecidableRel G.Adj] :
    W4Frac G = W4Dual G := by
  apply le_antisymm (W4Frac_le_W4Dual G)
  suffices hε : ∀ ε : ℝ, 0 < ε → W4Dual G ≤ W4Frac G + ε by
    by_contra hlt
    push Not at hlt
    have := hε ((W4Dual G - W4Frac G) / 2) (by linarith)
    linarith
  intro ε hε
  let E := { e : Sym2 V // e ∈ G.edgeFinset }
  let load (x z : Finset V → ℝ) (e : E) : ℝ :=
    (∑ T ∈ (triFinset G).filter (fun T => e.1 ∈ cliqueEdgeFinset T), x T) +
    (∑ K ∈ (k4Finset G).filter (fun K => e.1 ∈ cliqueEdgeFinset K), z K)
  let Tset : Set (ℝ × (E → ℝ)) :=
    { vu | ∃ x z : Finset V → ℝ,
      (∀ T, 0 ≤ x T) ∧ (∀ T, T ∉ triFinset G → x T = 0) ∧
      (∀ K, 0 ≤ z K) ∧ (∀ K, K ∉ k4Finset G → z K = 0) ∧
      vu.1 ≤ primalObj G x z ∧ ∀ e : E, load x z e ≤ vu.2 e }
  have hT_conv : Convex ℝ Tset := by
    rintro ⟨v₁, u₁⟩ ⟨x₁, z₁, hx₁, hx₁0, hz₁, hz₁0, hv₁, hu₁⟩
           ⟨v₂, u₂⟩ ⟨x₂, z₂, hx₂, hx₂0, hz₂, hz₂0, hv₂, hu₂⟩ a b ha hb hab
    refine ⟨fun T => a * x₁ T + b * x₂ T, fun K => a * z₁ K + b * z₂ K, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro T; exact add_nonneg (mul_nonneg ha (hx₁ T)) (mul_nonneg hb (hx₂ T))
    · intro T hT; dsimp only; rw [hx₁0 T hT, hx₂0 T hT]; ring
    · intro K; exact add_nonneg (mul_nonneg ha (hz₁ K)) (mul_nonneg hb (hz₂ K))
    · intro K hK; dsimp only; rw [hz₁0 K hK, hz₂0 K hK]; ring
    · change a * v₁ + b * v₂ ≤ primalObj G (fun T => a * x₁ T + b * x₂ T) (fun K => a * z₁ K + b * z₂ K)
      have hlin : primalObj G (fun T => a * x₁ T + b * x₂ T) (fun K => a * z₁ K + b * z₂ K) =
          a * primalObj G x₁ z₁ + b * primalObj G x₂ z₂ := by
        unfold primalObj
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left hv₁ ha) (mul_le_mul_of_nonneg_left hv₂ hb)
    · intro e
      change load (fun T => a * x₁ T + b * x₂ T) (fun K => a * z₁ K + b * z₂ K) e ≤ a * u₁ e + b * u₂ e
      have hlin : load (fun T => a * x₁ T + b * x₂ T) (fun K => a * z₁ K + b * z₂ K) e =
          a * load x₁ z₁ e + b * load x₂ z₂ e := by
        unfold load
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left (hu₁ e) ha) (mul_le_mul_of_nonneg_left (hu₂ e) hb)
  have hT_closed : IsClosed Tset := by
    rw [← isSeqClosed_iff_isClosed]
    intro s vu hs htend
    have htend1 : Filter.Tendsto (fun n => (s n).1) Filter.atTop (nhds vu.1) :=
      (continuous_fst.tendsto vu).comp htend
    have htend2 : ∀ e : E, Filter.Tendsto (fun n => (s n).2 e) Filter.atTop (nhds (vu.2 e)) :=
      fun e => ((continuous_apply e).comp continuous_snd).tendsto vu |>.comp htend
    have hexB : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ e : E, (s n).2 e ≤ B := by
      have hbd_each : ∀ e : E, ∃ B_e : ℝ, ∀ n : ℕ, (s n).2 e ≤ B_e := by
        intro e
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (htend2 e)) 1 one_pos
        let prefixMax := (Finset.range (N + 1)).sup'
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun n => (s n).2 e)
        refine ⟨max prefixMax (vu.2 e + 1), fun n => ?_⟩
        by_cases hn : n ≤ N
        · exact le_trans (Finset.le_sup' (f := fun n => (s n).2 e)
            (Finset.mem_range.mpr (by omega))) (le_max_left _ _)
        · have hdist := hN n (by omega)
          rw [Real.dist_eq] at hdist
          have := (abs_lt.mp hdist).2
          exact le_trans (by linarith) (le_max_right _ _)
      choose Bf hBf using hbd_each
      refine ⟨∑ e : E, max 0 (Bf e), Finset.sum_nonneg (fun e _ => le_max_left _ _), fun n e => ?_⟩
      calc (s n).2 e ≤ Bf e := hBf e n
        _ ≤ max 0 (Bf e) := le_max_right _ _
        _ ≤ ∑ e' : E, max 0 (Bf e') :=
            Finset.single_le_sum (fun e' _ => le_max_left _ _) (Finset.mem_univ e)
    obtain ⟨B, hB0, hB⟩ := hexB
    choose xn zn hxn_nn hxn_z hzn_nn hzn_z hvn_le hun_le using hs
    let boxB : Set ((Finset V → ℝ) × (Finset V → ℝ)) :=
      (Set.univ.pi (fun _ : Finset V => Set.Icc (0 : ℝ) B)) ×ˢ
      (Set.univ.pi (fun _ : Finset V => Set.Icc (0 : ℝ) B))
    have hboxB_comp : IsCompact boxB :=
      (isCompact_univ_pi (fun _ => isCompact_Icc)).prod (isCompact_univ_pi (fun _ => isCompact_Icc))
    have hmem_box : ∀ n : ℕ, (xn n, zn n) ∈ boxB := by
      intro n
      refine ⟨fun T _ => ⟨hxn_nn n T, ?_⟩, fun K _ => ⟨hzn_nn n K, ?_⟩⟩
      · by_cases hT : T ∈ triFinset G
        · obtain ⟨e, heG, heT⟩ := exists_edge_of_tri hT
          have h1 : xn n T ≤ ∑ T' ∈ (triFinset G).filter (fun T' => e ∈ cliqueEdgeFinset T'), xn n T' :=
            Finset.single_le_sum (fun T' _ => hxn_nn n T') (Finset.mem_filter.mpr ⟨hT, heT⟩)
          have h2 : 0 ≤ ∑ K' ∈ (k4Finset G).filter (fun K' => e ∈ cliqueEdgeFinset K'), zn n K' :=
            Finset.sum_nonneg (fun K' _ => hzn_nn n K')
          have h3 := hun_le n ⟨e, heG⟩
          have h4 := hB n ⟨e, heG⟩
          dsimp only [load] at h3
          linarith
        · change xn n T ≤ B; rw [hxn_z n T hT]; exact hB0
      · by_cases hK : K ∈ k4Finset G
        · obtain ⟨e, heG, heK⟩ := exists_edge_of_k4 hK
          have h1 : zn n K ≤ ∑ K' ∈ (k4Finset G).filter (fun K' => e ∈ cliqueEdgeFinset K'), zn n K' :=
            Finset.single_le_sum (fun K' _ => hzn_nn n K') (Finset.mem_filter.mpr ⟨hK, heK⟩)
          have h2 : 0 ≤ ∑ T' ∈ (triFinset G).filter (fun T' => e ∈ cliqueEdgeFinset T'), xn n T' :=
            Finset.sum_nonneg (fun T' _ => hxn_nn n T')
          have h3 := hun_le n ⟨e, heG⟩
          have h4 := hB n ⟨e, heG⟩
          dsimp only [load] at h3
          linarith
        · change zn n K ≤ B; rw [hzn_z n K hK]; exact hB0
    obtain ⟨⟨x, z⟩, hxz_box, φ, hφ_mono, hφ_tend⟩ := hboxB_comp.tendsto_subseq hmem_box
    have hx_tend : ∀ T, Filter.Tendsto (fun k => xn (φ k) T) Filter.atTop (nhds (x T)) :=
      fun T => ((continuous_apply T).comp continuous_fst).tendsto (x, z) |>.comp hφ_tend
    have hz_tend : ∀ K, Filter.Tendsto (fun k => zn (φ k) K) Filter.atTop (nhds (z K)) :=
      fun K => ((continuous_apply K).comp continuous_snd).tendsto (x, z) |>.comp hφ_tend
    refine ⟨x, z, fun T => (hxz_box.1 T trivial).1, ?_, fun K => (hxz_box.2 K trivial).1, ?_, ?_, ?_⟩
    · intro T hT
      have h0 : Filter.Tendsto (fun k => xn (φ k) T) Filter.atTop (nhds 0) := by
        simp only [hxn_z _ T hT]; exact tendsto_const_nhds
      exact tendsto_nhds_unique (hx_tend T) h0
    · intro K hK
      have h0 : Filter.Tendsto (fun k => zn (φ k) K) Filter.atTop (nhds 0) := by
        simp only [hzn_z _ K hK]; exact tendsto_const_nhds
      exact tendsto_nhds_unique (hz_tend K) h0
    · have hobj_tend : Filter.Tendsto (fun k => primalObj G (xn (φ k)) (zn (φ k)))
          Filter.atTop (nhds (primalObj G x z)) := by
        unfold primalObj
        exact (tendsto_const_nhds.mul (tendsto_finsetSum _ (fun T _ => hx_tend T))).add
          (tendsto_const_nhds.mul (tendsto_finsetSum _ (fun K _ => hz_tend K)))
      exact le_of_tendsto_of_tendsto (htend1.comp hφ_mono.tendsto_atTop) hobj_tend
        (Filter.Eventually.of_forall (fun k => hvn_le (φ k)))
    · intro e
      have hload_tend : Filter.Tendsto (fun k => load (xn (φ k)) (zn (φ k)) e)
          Filter.atTop (nhds (load x z e)) := by
        unfold load
        exact (tendsto_finsetSum _ (fun T _ => hx_tend T)).add
          (tendsto_finsetSum _ (fun K _ => hz_tend K))
      exact le_of_tendsto_of_tendsto hload_tend ((htend2 e).comp hφ_mono.tendsto_atTop)
        (Filter.Eventually.of_forall (fun k => hun_le (φ k) e))
  let target : ℝ × (E → ℝ) := (W4Frac G + ε, fun _ => 1)
  have hdisj : Disjoint ({target} : Set (ℝ × (E → ℝ))) Tset := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨x, z, hx, hx0, hz, hz0, hobj, hload⟩
    have hfeas : IsPrimalFeas G x z :=
      ⟨hx, hx0, hz, hz0, fun e he => hload ⟨e, he⟩⟩
    have hle := primalObj_le_W4Frac hfeas
    dsimp only [target] at hobj
    linarith
  obtain ⟨f, c₁, c₂, hS_lt, hc₁₂, hT_gt⟩ :=
    geometric_hahn_banach_compact_closed (convex_singleton target) isCompact_singleton
      hT_conv hT_closed hdisj
  let α : ℝ := - f (1, 0)
  let yE : E → ℝ := fun e => f (0, Pi.single e 1)
  have hf_eval : ∀ (v : ℝ) (u : E → ℝ), f (v, u) = - α * v + ∑ e : E, yE e * u e := by
    intro v u
    have hdecomp : (v, u) = v • ((1 : ℝ), (0 : E → ℝ)) + ∑ e : E, u e • ((0 : ℝ), Pi.single e (1 : ℝ)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · funext e'
        simp only [Prod.snd_add, Prod.snd_smul, Prod.snd_sum, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_zero, zero_add, Finset.sum_apply, smul_eq_mul]
        rw [Finset.sum_eq_single e']
        · simp
        · intro b _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact (h (Finset.mem_univ e')).elim
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    simp only [α, yE]
    ring_nf
    congr 1
    exact Finset.sum_congr rfl (fun e _ => mul_comm _ _)
  have h0_mem : ((0 : ℝ), (0 : E → ℝ)) ∈ Tset :=
    ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun _ => le_rfl, fun _ _ => rfl,
      by simp [primalObj], fun _ => by simp [load]⟩
  have hc2_neg : c₂ < 0 := by
    have h := hT_gt _ h0_mem
    rw [hf_eval] at h
    simpa using h
  have htarget_lt : - α * (W4Frac G + ε) + ∑ e : E, yE e < 0 := by
    have h1 := hS_lt target (Set.mem_singleton target)
    have h2 : f target = - α * (W4Frac G + ε) + ∑ e : E, yE e := by
      dsimp only [target]
      rw [hf_eval]
      simp
    linarith
  -- Helper: if `∀ r ≥ 0, c₂ < r * w`, then `0 ≤ w`.
  have hray_nonneg : ∀ w : ℝ, (∀ r : ℝ, 0 ≤ r → c₂ < r * w) → 0 ≤ w := by
    intro w hw
    by_contra hlt
    push Not at hlt
    have hr : 0 ≤ (|c₂| + 1) / (-w) := div_nonneg (by positivity) (by linarith)
    have h := hw _ hr
    have hmul : (|c₂| + 1) / (-w) * w = -(|c₂| + 1) := by
      have hw0 : w ≠ 0 := by linarith
      field_simp [hw0]
    rw [hmul] at h
    have habs : -|c₂| ≤ c₂ := neg_abs_le c₂
    linarith
  have hα_nonneg : 0 ≤ α := by
    apply hray_nonneg
    intro r hr
    have hmem : (-r, (0 : E → ℝ)) ∈ Tset :=
      ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun _ => le_rfl, fun _ _ => rfl,
        by simp [primalObj]; linarith, fun _ => by simp [load]⟩
    have h := hT_gt _ hmem
    rw [hf_eval] at h
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
    linarith
  have hyE_nonneg : ∀ e : E, 0 ≤ yE e := by
    intro e
    apply hray_nonneg
    intro r hr
    have hmem : ((0 : ℝ), r • Pi.single e (1 : ℝ)) ∈ Tset :=
      ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun _ => le_rfl, fun _ _ => rfl,
        by simp [primalObj], fun e' => by
          simp only [load, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply]
          split_ifs <;> linarith⟩
    have h := hT_gt _ hmem
    rw [hf_eval] at h
    simp only [mul_zero, zero_add, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h
    have hsum : ∑ e' : E, yE e' * (r * if e' = e then 1 else 0) = r * yE e := by
      rw [Finset.sum_eq_single e]
      · simp [mul_comm]
      · intro e' _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ e)).elim
    linarith
  have hα_pos : 0 < α := by
    by_contra hle
    have hα0 : α = 0 := le_antisymm (not_lt.mp hle) hα_nonneg
    rw [hα0] at htarget_lt
    have hsum_nn : 0 ≤ ∑ e : E, yE e := Finset.sum_nonneg (fun e _ => hyE_nonneg e)
    linarith
  -- Construct feasible dual `y` by dividing `yE` by `α > 0`.
  let y : Sym2 V → ℝ := fun e => if he : e ∈ G.edgeFinset then yE ⟨e, he⟩ / α else 0
  have hy_feas : IsDualFeas G y := by
    refine ⟨fun e => ?_, ?_, ?_⟩
    · dsimp only [y]
      split_ifs with he
      · exact div_nonneg (hyE_nonneg ⟨e, he⟩) (le_of_lt hα_pos)
      · exact le_rfl
    · intro T₀ hT₀
      have hnonneg : 0 ≤ - 2 * α + ∑ e ∈ cliqueEdgeFinset T₀, y e * α := by
        apply hray_nonneg
        intro r hr
        let xr : Finset V → ℝ := fun T => if T = T₀ then r else 0
        let ur : E → ℝ := fun e => if e.1 ∈ cliqueEdgeFinset T₀ then r else 0
        have hmem : (2 * r, ur) ∈ Tset := by
          refine ⟨xr, fun _ => 0, fun T => by dsimp [xr]; split_ifs <;> linarith,
            fun T hT => by
              dsimp only [xr]
              by_cases heq : T = T₀
              · exact (hT (heq ▸ hT₀)).elim
              · simp [heq],
            fun _ => le_rfl, fun _ _ => rfl, ?_, ?_⟩
          · dsimp only [primalObj, xr]
            simp only [Finset.sum_const_zero, mul_zero, add_zero]
            rw [Finset.sum_ite_eq' (triFinset G) T₀ (fun _ => r), if_pos hT₀]
          · intro e
            dsimp only [load, xr, ur]
            simp only [Finset.sum_const_zero, add_zero]
            by_cases heT : e.1 ∈ cliqueEdgeFinset T₀
            · rw [if_pos heT, Finset.sum_ite_eq', if_pos (Finset.mem_filter.mpr ⟨hT₀, heT⟩)]
            · rw [if_neg heT, Finset.sum_ite_eq', if_neg (by simp [heT])]
        have h := hT_gt _ hmem
        rw [hf_eval] at h
        have hsum_eq : ∑ e : E, yE e * ur e = r * ∑ e ∈ cliqueEdgeFinset T₀, y e * α := by
          have hsub : cliqueEdgeFinset T₀ ⊆ G.edgeFinset :=
            cliqueEdgeFinset_subset_edgeFinset (mem_triFinset.mp hT₀).1
          calc ∑ e : E, yE e * ur e
              = ∑ e : E, if e.1 ∈ cliqueEdgeFinset T₀ then yE e * r else 0 := by
                refine Finset.sum_congr rfl (fun e _ => ?_)
                dsimp only [ur]; split_ifs <;> ring
            _ = ∑ e ∈ (Finset.univ : Finset E).filter (fun e => e.1 ∈ cliqueEdgeFinset T₀), yE e * r := by
                rw [← Finset.sum_filter]
            _ = r * ∑ e ∈ (Finset.univ : Finset E).filter (fun e => e.1 ∈ cliqueEdgeFinset T₀), yE e := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun e _ => mul_comm _ _)
            _ = r * ∑ e ∈ cliqueEdgeFinset T₀, y e * α := by
                congr 1
                refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
                · intro e he; exact (Finset.mem_filter.mp he).2
                · intro e₁ _ e₂ _ h; exact Subtype.ext h
                · intro e he; exact ⟨⟨e, hsub he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
                · intro e _
                  dsimp only [y]
                  rw [dif_pos e.2, div_mul_cancel₀ _ (ne_of_gt hα_pos)]
        rw [hsum_eq] at h
        linarith
      have hfactor : ∑ e ∈ cliqueEdgeFinset T₀, y e * α = (∑ e ∈ cliqueEdgeFinset T₀, y e) * α := by
        rw [Finset.sum_mul]
      rw [hfactor] at hnonneg
      nlinarith
    · intro K₀ hK₀
      have hnonneg : 0 ≤ - 5 * α + ∑ e ∈ cliqueEdgeFinset K₀, y e * α := by
        apply hray_nonneg
        intro r hr
        let zr : Finset V → ℝ := fun K => if K = K₀ then r else 0
        let ur : E → ℝ := fun e => if e.1 ∈ cliqueEdgeFinset K₀ then r else 0
        have hmem : (5 * r, ur) ∈ Tset := by
          refine ⟨fun _ => 0, zr, fun _ => le_rfl, fun _ _ => rfl,
            fun K => by dsimp [zr]; split_ifs <;> linarith,
            fun K hK => by
              dsimp only [zr]
              by_cases heq : K = K₀
              · exact (hK (heq ▸ hK₀)).elim
              · simp [heq],
            ?_, ?_⟩
          · dsimp only [primalObj, zr]
            simp only [Finset.sum_const_zero, mul_zero, zero_add]
            rw [Finset.sum_ite_eq' (k4Finset G) K₀ (fun _ => r), if_pos hK₀]
          · intro e
            dsimp only [load, zr, ur]
            simp only [Finset.sum_const_zero, zero_add]
            by_cases heK : e.1 ∈ cliqueEdgeFinset K₀
            · rw [if_pos heK, Finset.sum_ite_eq', if_pos (Finset.mem_filter.mpr ⟨hK₀, heK⟩)]
            · rw [if_neg heK, Finset.sum_ite_eq', if_neg (by simp [heK])]
        have h := hT_gt _ hmem
        rw [hf_eval] at h
        have hsum_eq : ∑ e : E, yE e * ur e = r * ∑ e ∈ cliqueEdgeFinset K₀, y e * α := by
          have hsub : cliqueEdgeFinset K₀ ⊆ G.edgeFinset :=
            cliqueEdgeFinset_subset_edgeFinset (mem_k4Finset.mp hK₀).1
          calc ∑ e : E, yE e * ur e
              = ∑ e : E, if e.1 ∈ cliqueEdgeFinset K₀ then yE e * r else 0 := by
                refine Finset.sum_congr rfl (fun e _ => ?_)
                dsimp only [ur]; split_ifs <;> ring
            _ = ∑ e ∈ (Finset.univ : Finset E).filter (fun e => e.1 ∈ cliqueEdgeFinset K₀), yE e * r := by
                rw [← Finset.sum_filter]
            _ = r * ∑ e ∈ (Finset.univ : Finset E).filter (fun e => e.1 ∈ cliqueEdgeFinset K₀), yE e := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun e _ => mul_comm _ _)
            _ = r * ∑ e ∈ cliqueEdgeFinset K₀, y e * α := by
                congr 1
                refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
                · intro e he; exact (Finset.mem_filter.mp he).2
                · intro e₁ _ e₂ _ h; exact Subtype.ext h
                · intro e he; exact ⟨⟨e, hsub he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
                · intro e _
                  dsimp only [y]
                  rw [dif_pos e.2, div_mul_cancel₀ _ (ne_of_gt hα_pos)]
        rw [hsum_eq] at h
        linarith
      have hfactor : ∑ e ∈ cliqueEdgeFinset K₀, y e * α = (∑ e ∈ cliqueEdgeFinset K₀, y e) * α := by
        rw [Finset.sum_mul]
      rw [hfactor] at hnonneg
      nlinarith
  have hobj_eq : dualObj G y = (∑ e : E, yE e) / α := by
    unfold dualObj
    rw [Finset.sum_div]
    symm
    refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
    · intro e _; exact e.2
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he; exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
    · intro e _; dsimp only [y]; rw [dif_pos e.2]
  have hobj_lt : dualObj G y < W4Frac G + ε := by
    rw [hobj_eq, div_lt_iff₀ hα_pos]
    linarith
  exact le_trans (W4Dual_le_dualObj hy_feas) (le_of_lt hobj_lt)

/-- Integral packing gain is at most the fractional optimum: `(W4 G : ℝ) ≤ W4Frac G`. -/
lemma W4_le_W4Frac (G : SimpleGraph V) [DecidableRel G.Adj] :
    (W4 G : ℝ) ≤ W4Frac G := by
  obtain ⟨𝒯, 𝒦, hpack, hW⟩ := exists_W4_maximizer G
  let x : Finset V → ℝ := fun T => if T ∈ 𝒯 then 1 else 0
  let z : Finset V → ℝ := fun K => if K ∈ 𝒦 then 1 else 0
  have hfeas : IsPrimalFeas G x z := by
    refine ⟨fun T => by dsimp [x]; split_ifs <;> norm_num,
      fun T hT => by dsimp [x]; rw [if_neg (fun h => hT (hpack.1 T h))],
      fun K => by dsimp [z]; split_ifs <;> norm_num,
      fun K hK => by dsimp [z]; rw [if_neg (fun h => hK (hpack.2.1 K h))],
      fun e _ => ?_⟩
    let sT := (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T) ∩ 𝒯
    let sK := (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K) ∩ 𝒦
    have hsumT : ∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), x T = (sT.card : ℝ) := by
      dsimp only [x]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hEq : ((triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T)).filter (fun T => T ∈ 𝒯) = sT := by
        ext T; simp [sT]
      rw [hEq]
    have hsumK : ∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), z K = (sK.card : ℝ) := by
      dsimp only [z]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hEq : ((k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K)).filter (fun K => K ∈ 𝒦) = sK := by
        ext K; simp [sK]
      rw [hEq]
    rw [hsumT, hsumK]
    have hnat : sT.card + sK.card ≤ 1 := by
      by_contra hgt
      by_cases hT2 : 2 ≤ sT.card
      · obtain ⟨T₁, h1, T₂, h2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < sT.card)
        have h1' := Finset.mem_inter.mp h1
        have h2' := Finset.mem_inter.mp h2
        exact Finset.disjoint_left.mp (hpack.2.2.1 h1'.2 h2'.2 hne)
          (Finset.mem_filter.mp h1'.1).2 (Finset.mem_filter.mp h2'.1).2
      · by_cases hK2 : 2 ≤ sK.card
        · obtain ⟨K₁, h1, K₂, h2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < sK.card)
          have h1' := Finset.mem_inter.mp h1
          have h2' := Finset.mem_inter.mp h2
          exact Finset.disjoint_left.mp (hpack.2.2.2.1 h1'.2 h2'.2 hne)
            (Finset.mem_filter.mp h1'.1).2 (Finset.mem_filter.mp h2'.1).2
        · obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < sT.card)
          obtain ⟨K, hK⟩ := Finset.card_pos.mp (by omega : 0 < sK.card)
          have hT' := Finset.mem_inter.mp hT
          have hK' := Finset.mem_inter.mp hK
          exact Finset.disjoint_left.mp (hpack.2.2.2.2 T hT'.2 K hK'.2)
            (Finset.mem_filter.mp hT'.1).2 (Finset.mem_filter.mp hK'.1).2
    exact_mod_cast hnat
  have hobj : primalObj G x z = (W4 G : ℝ) := by
    unfold primalObj
    have h1 : ∑ T ∈ triFinset G, x T = (𝒯.card : ℝ) := by
      dsimp only [x]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hEq : (triFinset G).filter (fun T => T ∈ 𝒯) = 𝒯 := by
        ext T; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact hpack.1 T
      rw [hEq]
    have h2 : ∑ K ∈ k4Finset G, z K = (𝒦.card : ℝ) := by
      dsimp only [z]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hEq : (k4Finset G).filter (fun K => K ∈ 𝒦) = 𝒦 := by
        ext K; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact hpack.2.1 K
      rw [hEq]
    rw [h1, h2, ← hW]
    push_cast; ring
  rw [← hobj]
  exact primalObj_le_W4Frac hfeas

/-- **`eq:Phi-cp3`:** `Phi G ≤ cpLe G 3`. -/
lemma Phi_le_cpLe_three (G : SimpleGraph V) [DecidableRel G.Adj] :
    Phi G ≤ (cpLe G 3 : ℝ) := by
  have h1 : cpLe G 4 ≤ cpLe G 3 := cpLe_mono G (by omega) (by omega)
  have h2 := cpLe_four_add_W4 G
  have h3 := W4_le_W4Frac G
  unfold Phi
  have h1R : (cpLe G 4 : ℝ) ≤ (cpLe G 3 : ℝ) := by exact_mod_cast h1
  have h2R : (cpLe G 4 : ℝ) + (W4 G : ℝ) = (G.edgeFinset.card : ℝ) := by exact_mod_cast h2
  linarith

end FractionalLP

/-! ### Part 3: Copy Inequality and Fine Monotone Symmetrization -/

section CopySymmetrization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge count identity for a single-vertex copy between nonadjacent vertices `u ≠ v`:
`e(G_{u→v}) + d_G(u) = e(G) + d_G(v)`. -/
lemma edgeFinset_card_copyVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (copyVertex G u v).edgeFinset.card + G.degree u = G.edgeFinset.card + G.degree v := by
  classical
  let G' := copyVertex G u v
  have hsplitG : G.edgeFinset.card =
      (G.edgeFinset.filter (fun e => u ∉ e)).card + G.degree u := by
    have hd : Disjoint (G.edgeFinset.filter (fun e => u ∉ e))
        (G.edgeFinset.filter (fun e => u ∈ e)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hu : (G.edgeFinset.filter (fun e => u ∉ e)) ∪
        (G.edgeFinset.filter (fun e => u ∈ e)) = G.edgeFinset := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hinc : (G.edgeFinset.filter (fun e => u ∈ e)).card = G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij (fun w _ => s(u, w)) ?_ ?_ ?_
      · intro w hw; exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr ((G.mem_neighborFinset u w).mp hw), by simp⟩
      · intro w₁ _ w₂ _ h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · intro e he
        obtain ⟨heG, huin⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
          simp only [Sym2.mem_iff] at huin
          rcases huin with h | h
          · rw [← h] at hadj ⊢; exact ⟨b, (G.mem_neighborFinset u b).mpr hadj, rfl⟩
          · rw [← h] at hadj ⊢; exact ⟨a, (G.mem_neighborFinset u a).mpr hadj.symm, Sym2.eq_swap⟩
    conv_lhs => rw [← hu]
    rw [Finset.card_union_of_disjoint hd, hinc]
  have hsplitG' : G'.edgeFinset.card =
      (G'.edgeFinset.filter (fun e => u ∉ e)).card + G'.degree u := by
    have hd : Disjoint (G'.edgeFinset.filter (fun e => u ∉ e))
        (G'.edgeFinset.filter (fun e => u ∈ e)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hu : (G'.edgeFinset.filter (fun e => u ∉ e)) ∪
        (G'.edgeFinset.filter (fun e => u ∈ e)) = G'.edgeFinset := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hinc : (G'.edgeFinset.filter (fun e => u ∈ e)).card = G'.degree u := by
      rw [← G'.card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij (fun w _ => s(u, w)) ?_ ?_ ?_
      · intro w hw; exact Finset.mem_filter.mpr ⟨G'.mem_edgeFinset.mpr ((G'.mem_neighborFinset u w).mp hw), by simp⟩
      · intro w₁ _ w₂ _ h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · intro e he
        obtain ⟨heG, huin⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G'.Adj a b := G'.mem_edgeFinset.mp heG
          simp only [Sym2.mem_iff] at huin
          rcases huin with h | h
          · rw [← h] at hadj ⊢; exact ⟨b, (G'.mem_neighborFinset u b).mpr hadj, rfl⟩
          · rw [← h] at hadj ⊢; exact ⟨a, (G'.mem_neighborFinset u a).mpr hadj.symm, Sym2.eq_swap⟩
    conv_lhs => rw [← hu]
    rw [Finset.card_union_of_disjoint hd, hinc]
  have hsame_not_u : G'.edgeFinset.filter (fun e => u ∉ e) = G.edgeFinset.filter (fun e => u ∉ e) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, G'.mem_edgeFinset, G.mem_edgeFinset, Sym2.mem_iff, not_or]
      constructor
      · rintro ⟨hadj, hau, hbu⟩
        have ha : a ≠ u := Ne.symm hau
        have hb : b ≠ u := Ne.symm hbu
        exact ⟨by simpa [G', copyVertex, rewireVertex, ha, hb] using hadj, hau, hbu⟩
      · rintro ⟨hadj, hau, hbu⟩
        have ha : a ≠ u := Ne.symm hau
        have hb : b ≠ u := Ne.symm hbu
        exact ⟨by simpa [G', copyVertex, rewireVertex, ha, hb] using hadj, hau, hbu⟩
  have hdeg_u : G'.degree u = G.degree v := by
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w
    rw [G'.mem_neighborFinset, G.mem_neighborFinset]
    by_cases hwu : w = u
    · subst hwu
      simp [G', copyVertex, rewireVertex, show ¬ G.Adj v w from fun h => hnadj h.symm]
    · simp [G', copyVertex, rewireVertex, hwu, SimpleGraph.mem_neighborSet]
  change G'.edgeFinset.card + G.degree u = G.edgeFinset.card + G.degree v
  rw [hsplitG, hsplitG', hsame_not_u, hdeg_u]
  omega

/-- **Copy Inequality (`lem:copy-inequality`):**
For any graph `G` and nonadjacent vertices `u ≠ v`,
`Phi (copyVertex G u v) + Phi (copyVertex G v u) ≥ 2 * Phi G`. -/
theorem copy_inequality (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    2 * Phi G ≤ Phi (copyVertex G u v) + Phi (copyVertex G v u) := by
  classical
  -- Take an optimal dual cover `y` of `G` (attaining `W4Dual G = W4Frac G`).
  obtain ⟨y, hy_feas, hy_eq⟩ := W4Dual_attained G
  rw [← W4Frac_eq_W4Dual G] at hy_eq
  -- Helper: pullback cover for `copyVertex G a b` whenever `a ≠ b` and `¬ G.Adj a b`.
  have hpull : ∀ a b : V, a ≠ b → ¬ G.Adj a b →
      W4Frac (copyVertex G a b) ≤
        W4Frac G - (∑ w ∈ G.neighborFinset a, y s(a, w)) + (∑ w ∈ G.neighborFinset b, y s(b, w)) := by
    intro a b hab hnab
    let G' := copyVertex G a b
    let subst_ab : V → V := fun w => if w = a then b else w
    let y' : Sym2 V → ℝ := fun e => y (e.map subst_ab)
    have hy'_feas : IsDualFeas G' y' := by
      refine ⟨fun e => hy_feas.1 _, ?_, ?_⟩
      · intro T hT
        obtain ⟨hTcl, hTcard⟩ := mem_triFinset.mp hT
        by_cases haT : a ∈ T
        · have hbnotT : b ∉ T := fun hbT => by
            have := hTcl haT hbT hab
            simp [G', copyVertex, rewireVertex, hab] at this
          let T' := T.image subst_ab
          have hinj : Set.InjOn subst_ab (T : Set V) := by
            intro x hx y_ hy_ heq
            dsimp only [subst_ab] at heq
            split_ifs at heq with h1 h2
            · exact h1.trans h2.symm
            · exact (hbnotT (heq ▸ hy_)).elim
            · exact (hbnotT (heq.symm ▸ hx)).elim
            · exact heq
          have hT'card : T'.card = 3 := by
            rw [Finset.card_image_of_injOn hinj, hTcard]
          have hT'cl : G.IsClique (T' : Set V) := by
            intro x hx z hz hxz
            rw [Finset.mem_coe, Finset.mem_image] at hx hz
            rcases hx with ⟨x₀, hx₀, rfl⟩
            rcases hz with ⟨z₀, hz₀, rfl⟩
            have hne₀ : x₀ ≠ z₀ := fun h => hxz (by rw [h])
            have hadj' : G'.Adj x₀ z₀ := hTcl hx₀ hz₀ hne₀
            dsimp only [subst_ab]
            by_cases h1 : x₀ = a <;> by_cases h2 : z₀ = a
            · exact (hne₀ (h1.trans h2.symm)).elim
            · simp only [h1, h2, ↓reduceIte]
              rw [h1] at hadj'
              simp only [G', copyVertex, rewireVertex, h2, ne_eq, not_true_eq_false,
                not_false_eq_true, true_and, and_true, false_and, or_false,
                SimpleGraph.mem_neighborSet] at hadj'
              exact hadj'
            · simp only [h1, h2, ↓reduceIte]
              rw [h2] at hadj'
              have hadj'' := hadj'.symm
              simp only [G', copyVertex, rewireVertex, h1, ne_eq, not_true_eq_false,
                not_false_eq_true, true_and, and_true, false_and, or_false,
                SimpleGraph.mem_neighborSet] at hadj''
              exact hadj''.symm
            · simp only [h1, h2, ↓reduceIte]
              simpa [G', copyVertex, rewireVertex, h1, h2] using hadj'
          have hsum_eq : ∑ e ∈ cliqueEdgeFinset T, y' e = ∑ e ∈ cliqueEdgeFinset T', y e := by
            refine Finset.sum_bij (fun e _ => e.map subst_ab) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro e he
              rw [mem_cliqueEdgeFinset] at he ⊢
              induction e using Sym2.ind with
              | _ x z =>
                rw [edgeInClique_mk] at he
                change edgeInClique s(subst_ab x, subst_ab z) T'
                rw [edgeInClique_mk]
                exact ⟨fun h => he.1 (hinj he.2.1 he.2.2 h),
                  Finset.mem_image_of_mem _ he.2.1, Finset.mem_image_of_mem _ he.2.2⟩
            · intro e₁ h₁ e₂ h₂ heq
              rw [mem_cliqueEdgeFinset] at h₁ h₂
              induction e₁ using Sym2.ind with
              | _ x₁ z₁ =>
                induction e₂ using Sym2.ind with
                | _ x₂ z₂ =>
                  rw [edgeInClique_mk] at h₁ h₂
                  change s(subst_ab x₁, subst_ab z₁) = s(subst_ab x₂, subst_ab z₂) at heq
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [hinj h₁.2.1 h₂.2.1 h1, hinj h₁.2.2 h₂.2.2 h2]
                  · rw [hinj h₁.2.1 h₂.2.2 h1, hinj h₁.2.2 h₂.2.1 h2]; exact Sym2.eq_swap
            · intro e he
              rw [mem_cliqueEdgeFinset] at he
              induction e using Sym2.ind with
              | _ x z =>
                rw [edgeInClique_mk] at he
                rcases Finset.mem_image.mp he.2.1 with ⟨x₀, hx₀, rfl⟩
                rcases Finset.mem_image.mp he.2.2 with ⟨z₀, hz₀, rfl⟩
                have hne₀ : x₀ ≠ z₀ := fun h => he.1 (by rw [h])
                exact ⟨s(x₀, z₀), mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hne₀, hx₀, hz₀⟩), rfl⟩
          rw [hsum_eq]
          exact hy_feas.2.1 T' (mem_triFinset.mpr ⟨hT'cl, hT'card⟩)
        · have hTclG : G.IsClique (T : Set V) := by
            intro x hx z hz hxz
            have hxa : x ≠ a := fun h => haT (h ▸ hx)
            have hza : z ≠ a := fun h => haT (h ▸ hz)
            simpa [G', copyVertex, rewireVertex, hxa, hza] using hTcl hx hz hxz
          have hsum_eq : ∑ e ∈ cliqueEdgeFinset T, y' e = ∑ e ∈ cliqueEdgeFinset T, y e := by
            refine Finset.sum_congr rfl (fun e he => ?_)
            rw [mem_cliqueEdgeFinset] at he
            induction e using Sym2.ind with
            | _ x z =>
              rw [edgeInClique_mk] at he
              have hxa : x ≠ a := fun h => haT (h ▸ he.2.1)
              have hza : z ≠ a := fun h => haT (h ▸ he.2.2)
              dsimp only [y']
              change y s(subst_ab x, subst_ab z) = y s(x, z)
              simp [subst_ab, hxa, hza]
          rw [hsum_eq]
          exact hy_feas.2.1 T (mem_triFinset.mpr ⟨hTclG, hTcard⟩)
      · intro K hK
        obtain ⟨hKcl, hKcard⟩ := mem_k4Finset.mp hK
        by_cases haK : a ∈ K
        · have hbnotK : b ∉ K := fun hbK => by
            have := hKcl haK hbK hab
            simp [G', copyVertex, rewireVertex, hab] at this
          let K' := K.image subst_ab
          have hinj : Set.InjOn subst_ab (K : Set V) := by
            intro x hx y_ hy_ heq
            dsimp only [subst_ab] at heq
            split_ifs at heq with h1 h2
            · exact h1.trans h2.symm
            · exact (hbnotK (heq ▸ hy_)).elim
            · exact (hbnotK (heq.symm ▸ hx)).elim
            · exact heq
          have hK'card : K'.card = 4 := by
            rw [Finset.card_image_of_injOn hinj, hKcard]
          have hK'cl : G.IsClique (K' : Set V) := by
            intro x hx z hz hxz
            rw [Finset.mem_coe, Finset.mem_image] at hx hz
            rcases hx with ⟨x₀, hx₀, rfl⟩
            rcases hz with ⟨z₀, hz₀, rfl⟩
            have hne₀ : x₀ ≠ z₀ := fun h => hxz (by rw [h])
            have hadj' : G'.Adj x₀ z₀ := hKcl hx₀ hz₀ hne₀
            dsimp only [subst_ab]
            by_cases h1 : x₀ = a <;> by_cases h2 : z₀ = a
            · exact (hne₀ (h1.trans h2.symm)).elim
            · simp only [h1, h2, ↓reduceIte]
              rw [h1] at hadj'
              simp only [G', copyVertex, rewireVertex, h2, ne_eq, not_true_eq_false,
                not_false_eq_true, true_and, and_true, false_and, or_false,
                SimpleGraph.mem_neighborSet] at hadj'
              exact hadj'
            · simp only [h1, h2, ↓reduceIte]
              rw [h2] at hadj'
              have hadj'' := hadj'.symm
              simp only [G', copyVertex, rewireVertex, h1, ne_eq, not_true_eq_false,
                not_false_eq_true, true_and, and_true, false_and, or_false,
                SimpleGraph.mem_neighborSet] at hadj''
              exact hadj''.symm
            · simp only [h1, h2, ↓reduceIte]
              simpa [G', copyVertex, rewireVertex, h1, h2] using hadj'
          have hsum_eq : ∑ e ∈ cliqueEdgeFinset K, y' e = ∑ e ∈ cliqueEdgeFinset K', y e := by
            refine Finset.sum_bij (fun e _ => e.map subst_ab) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro e he
              rw [mem_cliqueEdgeFinset] at he ⊢
              induction e using Sym2.ind with
              | _ x z =>
                rw [edgeInClique_mk] at he
                change edgeInClique s(subst_ab x, subst_ab z) K'
                rw [edgeInClique_mk]
                exact ⟨fun h => he.1 (hinj he.2.1 he.2.2 h),
                  Finset.mem_image_of_mem _ he.2.1, Finset.mem_image_of_mem _ he.2.2⟩
            · intro e₁ h₁ e₂ h₂ heq
              rw [mem_cliqueEdgeFinset] at h₁ h₂
              induction e₁ using Sym2.ind with
              | _ x₁ z₁ =>
                induction e₂ using Sym2.ind with
                | _ x₂ z₂ =>
                  rw [edgeInClique_mk] at h₁ h₂
                  change s(subst_ab x₁, subst_ab z₁) = s(subst_ab x₂, subst_ab z₂) at heq
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [hinj h₁.2.1 h₂.2.1 h1, hinj h₁.2.2 h₂.2.2 h2]
                  · rw [hinj h₁.2.1 h₂.2.2 h1, hinj h₁.2.2 h₂.2.1 h2]; exact Sym2.eq_swap
            · intro e he
              rw [mem_cliqueEdgeFinset] at he
              induction e using Sym2.ind with
              | _ x z =>
                rw [edgeInClique_mk] at he
                rcases Finset.mem_image.mp he.2.1 with ⟨x₀, hx₀, rfl⟩
                rcases Finset.mem_image.mp he.2.2 with ⟨z₀, hz₀, rfl⟩
                have hne₀ : x₀ ≠ z₀ := fun h => he.1 (by rw [h])
                exact ⟨s(x₀, z₀), mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hne₀, hx₀, hz₀⟩), rfl⟩
          rw [hsum_eq]
          exact hy_feas.2.2 K' (mem_k4Finset.mpr ⟨hK'cl, hK'card⟩)
        · have hKclG : G.IsClique (K : Set V) := by
            intro x hx z hz hxz
            have hxa : x ≠ a := fun h => haK (h ▸ hx)
            have hza : z ≠ a := fun h => haK (h ▸ hz)
            simpa [G', copyVertex, rewireVertex, hxa, hza] using hKcl hx hz hxz
          have hsum_eq : ∑ e ∈ cliqueEdgeFinset K, y' e = ∑ e ∈ cliqueEdgeFinset K, y e := by
            refine Finset.sum_congr rfl (fun e he => ?_)
            rw [mem_cliqueEdgeFinset] at he
            induction e using Sym2.ind with
            | _ x z =>
              rw [edgeInClique_mk] at he
              have hxa : x ≠ a := fun h => haK (h ▸ he.2.1)
              have hza : z ≠ a := fun h => haK (h ▸ he.2.2)
              dsimp only [y']
              change y s(subst_ab x, subst_ab z) = y s(x, z)
              simp [subst_ab, hxa, hza]
          rw [hsum_eq]
          exact hy_feas.2.2 K (mem_k4Finset.mpr ⟨hKclG, hKcard⟩)
    -- Compute `dualObj G' y' = dualObj G y - s_a + s_b`.
    have hobj_G : dualObj G y =
        (∑ e ∈ G.edgeFinset.filter (fun e => a ∉ e), y e) +
        (∑ w ∈ G.neighborFinset a, y s(a, w)) := by
      unfold dualObj
      rw [← Finset.sum_filter_add_sum_filter_not G.edgeFinset (fun e => a ∉ e)]
      congr 1
      symm
      refine Finset.sum_bij (fun w _ => s(a, w)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro w hw; exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr ((G.mem_neighborFinset a w).mp hw), by simp⟩
      · intro w₁ _ w₂ _ h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · intro e he
        obtain ⟨heG, hain⟩ := Finset.mem_filter.mp he
        push Not at hain
        induction e using Sym2.ind with
        | _ x z =>
          have hadj : G.Adj x z := G.mem_edgeFinset.mp heG
          simp only [Sym2.mem_iff] at hain
          rcases hain with h | h
          · rw [← h] at hadj ⊢; exact ⟨z, (G.mem_neighborFinset a z).mpr hadj, rfl⟩
          · rw [← h] at hadj ⊢; exact ⟨x, (G.mem_neighborFinset a x).mpr hadj.symm, Sym2.eq_swap⟩
    have hobj_G' : dualObj G' y' =
        (∑ e ∈ G.edgeFinset.filter (fun e => a ∉ e), y e) +
        (∑ w ∈ G.neighborFinset b, y s(b, w)) := by
      unfold dualObj
      rw [← Finset.sum_filter_add_sum_filter_not G'.edgeFinset (fun e => a ∉ e)]
      have hsame : G'.edgeFinset.filter (fun e => a ∉ e) = G.edgeFinset.filter (fun e => a ∉ e) := by
        ext e
        induction e using Sym2.ind with
        | _ x z =>
          simp only [Finset.mem_filter, G'.mem_edgeFinset, G.mem_edgeFinset, Sym2.mem_iff, not_or]
          constructor
          · rintro ⟨hadj, hax, haz⟩
            exact ⟨by simpa [G', copyVertex, rewireVertex, Ne.symm hax, Ne.symm haz] using hadj, hax, haz⟩
          · rintro ⟨hadj, hax, haz⟩
            exact ⟨by simpa [G', copyVertex, rewireVertex, Ne.symm hax, Ne.symm haz] using hadj, hax, haz⟩
      have hpart1 : ∑ e ∈ G'.edgeFinset.filter (fun e => a ∉ e), y' e =
          ∑ e ∈ G.edgeFinset.filter (fun e => a ∉ e), y e := by
        rw [hsame]
        refine Finset.sum_congr rfl (fun e he => ?_)
        have ha_not : a ∉ e := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ x z =>
          simp only [Sym2.mem_iff, not_or] at ha_not
          dsimp only [y']
          change y s(subst_ab x, subst_ab z) = y s(x, z)
          simp [subst_ab, Ne.symm ha_not.1, Ne.symm ha_not.2]
      have hpart2 : ∑ e ∈ G'.edgeFinset.filter (fun e => ¬ a ∉ e), y' e =
          ∑ w ∈ G.neighborFinset b, y s(b, w) := by
        symm
        refine Finset.sum_bij (fun w _ => s(a, w)) ?_ ?_ ?_ ?_
        · intro w hw
          have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp hw
          have hwa : w ≠ a := fun h => hnab (h ▸ hbw).symm
          have hadj' : G'.Adj a w := by
            simpa [G', copyVertex, rewireVertex, hwa, SimpleGraph.mem_neighborSet] using hbw
          exact Finset.mem_filter.mpr ⟨G'.mem_edgeFinset.mpr hadj', by simp⟩
        · intro w₁ _ w₂ _ h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · intro e he
          obtain ⟨heG', hain⟩ := Finset.mem_filter.mp he
          push Not at hain
          induction e using Sym2.ind with
          | _ x z =>
            have hadj' : G'.Adj x z := G'.mem_edgeFinset.mp heG'
            simp only [Sym2.mem_iff] at hain
            rcases hain with h | h
            · rw [← h] at hadj' ⊢
              have hza : z ≠ a := hadj'.ne.symm
              have hbz : G.Adj b z := by
                simpa [G', copyVertex, rewireVertex, hza, SimpleGraph.mem_neighborSet] using hadj'
              exact ⟨z, (G.mem_neighborFinset b z).mpr hbz, rfl⟩
            · rw [← h] at hadj' ⊢
              have hxa : x ≠ a := hadj'.ne
              have hbx : G.Adj b x := by
                simpa [G', copyVertex, rewireVertex, hxa, SimpleGraph.mem_neighborSet] using hadj'.symm
              exact ⟨x, (G.mem_neighborFinset b x).mpr hbx, Sym2.eq_swap⟩
        · intro w hw
          have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp hw
          have hwa : w ≠ a := fun h => hnab (h ▸ hbw).symm
          dsimp only [y']
          change y s(b, w) = y s(subst_ab a, subst_ab w)
          simp [subst_ab, hwa]
      rw [hpart1, hpart2]
    have hle := W4Frac_le_dualObj hy'_feas
    linarith
  have h1 := hpull u v huv hnadj
  have h2 := hpull v u huv.symm (fun h => hnadj h.symm)
  have he1 := edgeFinset_card_copyVertex G huv hnadj
  have he2 := edgeFinset_card_copyVertex G huv.symm (fun h => hnadj h.symm)
  have he_sum : ((copyVertex G u v).edgeFinset.card : ℝ) + ((copyVertex G v u).edgeFinset.card : ℝ) =
      2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast (show (copyVertex G u v).edgeFinset.card + (copyVertex G v u).edgeFinset.card =
      2 * G.edgeFinset.card by omega)
  unfold Phi
  linarith

/-- Number of distinct open neighborhoods (i.e. false-twin classes) in `G`. -/
def numTwinClasses (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.image (fun v : V => G.neighborFinset v)).card

/-- Discrete convexity helper: given `f : Fin (r + 1) → ℝ` with `f (j-1) + f (j+1) ≥ 2 f j`
for all `0 < j < r` and an interior index `0 < a < r`, either the steps going right from `a`
to `r` are all nondecreasing, or the steps going left from `a` to `0` are all nondecreasing. -/
lemma discrete_convex_monotone_dir {r a : ℕ} (ha0 : 0 < a) (har : a < r)
    (f : ℕ → ℝ) (hconv : ∀ j : ℕ, 0 < j → j < r → 2 * f j ≤ f (j - 1) + f (j + 1)) :
    (∀ j : ℕ, a ≤ j → j < r → f j ≤ f (j + 1)) ∨
    (∀ j : ℕ, 0 < j → j ≤ a → f j ≤ f (j - 1)) := by
  by_cases hright : f a ≤ f (a + 1)
  · left
    intro j haj hjr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le haj
    induction d with
    | zero => simpa using hright
    | succ d ih =>
      have hprev : f (a + d) ≤ f (a + d + 1) := ih (by omega) (by omega)
      have hc := hconv (a + d + 1) (by omega) (by omega)
      have hsub : a + d + 1 - 1 = a + d := by omega
      have hadd : a + (d + 1) = a + d + 1 := by omega
      rw [hsub] at hc
      rw [hadd]
      linarith
  · right
    have hleft : f a ≤ f (a - 1) := by
      have hc := hconv a ha0 har
      linarith
    intro j hj0 hja
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hja
    have hj_eq : j = a - d := by omega
    subst hj_eq
    induction d with
    | zero => simpa using hleft
    | succ d ih =>
      have hprev : f (a - d) ≤ f (a - d - 1) := ih (by omega) (by omega) (by omega)
      have hc := hconv (a - (d + 1)) (by omega) (by omega)
      have hplus : a - (d + 1) + 1 = a - d := by omega
      have hprev' : a - d - 1 = a - (d + 1) := by omega
      rw [hplus] at hc
      rw [hprev'] at hprev
      linarith

/-- Auxiliary graph used in `fine_monotone_symmetrization`: keeps `H` outside `U`, makes `U`
independent, and connects vertices in `S ⊆ U` to `N_H(u)` and vertices in `U \ S` to `N_H(v)`. -/
private def twinMergeGraph {V : Type*} (H : SimpleGraph V) (u v : V) (U S : Finset V) :
    SimpleGraph V where
  Adj x y :=
    (x ∉ U ∧ y ∉ U ∧ H.Adj x y) ∨
    (x ∈ U ∧ y ∉ U ∧ ((x ∈ S ∧ y ∈ H.neighborSet u) ∨ (x ∉ S ∧ y ∈ H.neighborSet v))) ∨
    (y ∈ U ∧ x ∉ U ∧ ((y ∈ S ∧ x ∈ H.neighborSet u) ∨ (y ∉ S ∧ x ∈ H.neighborSet v)))
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, _, h⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact H.loopless.irrefl x h
    · exact h2 h1
    · exact h2 h1⟩

set_option maxHeartbeats 800000 in
/-- **Fine Monotone Symmetrization (`prop:fine-symmetrization`):**
Every chordal graph `G` on `V` admits a finite sequence of chordal graphs starting at `G` and
ending at some `completeSplitGraph K`, along which `Phi` is nondecreasing and every consecutive
step has `editDist ≤ |V| - 2`. -/
theorem fine_monotone_symmetrization (G : SimpleGraph V) (hG : IsChordal G) :
    ∃ (L : ℕ) (seq : Fin (L + 1) → SimpleGraph V),
      seq 0 = G ∧
      (∃ K : Finset V, seq ⟨L, Nat.lt_succ_self L⟩ = completeSplitGraph K) ∧
      (∀ i : Fin (L + 1), IsChordal (seq i)) ∧
      (∀ (i : ℕ) (hi : i < L),
        @Phi V _ _ (seq ⟨i, by omega⟩) (Classical.decRel _) ≤
        @Phi V _ _ (seq ⟨i + 1, by omega⟩) (Classical.decRel _) ∧
        @editDist V _ _ (seq ⟨i, by omega⟩) (seq ⟨i + 1, by omega⟩)
          (Classical.decRel _) (Classical.decRel _) ≤ Fintype.card V - 2) := by
  classical
  suffices hind : ∀ k : ℕ, ∀ H : SimpleGraph V, IsChordal H →
      @numTwinClasses V _ _ H (Classical.decRel _) = k →
      ∃ (L : ℕ) (seq : Fin (L + 1) → SimpleGraph V),
        seq 0 = H ∧
        (∃ K : Finset V, seq ⟨L, Nat.lt_succ_self L⟩ = completeSplitGraph K) ∧
        (∀ i : Fin (L + 1), IsChordal (seq i)) ∧
        (∀ (i : ℕ) (hi : i < L),
          @Phi V _ _ (seq ⟨i, by omega⟩) (Classical.decRel _) ≤
          @Phi V _ _ (seq ⟨i + 1, by omega⟩) (Classical.decRel _) ∧
          @editDist V _ _ (seq ⟨i, by omega⟩) (seq ⟨i + 1, by omega⟩)
            (Classical.decRel _) (Classical.decRel _) ≤ Fintype.card V - 2) by
    exact hind _ G hG rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H hH hk
    letI : DecidableRel H.Adj := Classical.decRel H.Adj
    by_cases hterm : ∀ u v : V, u ≠ v → ¬ H.Adj u v → IsSimplicial H u → IsSimplicial H v →
        H.neighborSet u = H.neighborSet v
    · obtain ⟨K, hHK⟩ := hH.isCompleteSplit_of_simplicial_eq_neighbor hterm
      refine ⟨0, fun _ => H, rfl, ⟨K, hHK⟩, fun _ => hH, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    · push Not at hterm
      obtain ⟨u, v, huv, hnadj, hu_simp, hv_simp, hN_ne⟩ := hterm
      -- False-twin classes `A₁` of `u` and `A₂` of `v`.
      let A₁ : Finset V := Finset.univ.filter (fun w => H.neighborSet w = H.neighborSet u)
      let A₂ : Finset V := Finset.univ.filter (fun w => H.neighborSet w = H.neighborSet v)
      have huA₁ : u ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hvA₂ : v ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hA_disj : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact hN_ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      let U : Finset V := A₁ ∪ A₂
      let a₁ := A₁.card
      let a₂ := A₂.card
      let r := a₁ + a₂
      have ha₁_pos : 0 < a₁ := Finset.card_pos.mpr ⟨u, huA₁⟩
      have ha₂_pos : 0 < a₂ := Finset.card_pos.mpr ⟨v, hvA₂⟩
      have hU_card : U.card = r := Finset.card_union_of_disjoint hA_disj
      -- No edges inside `U` (and `U` is disjoint from `N_H(u)` and `N_H(v)`).
      have hU_indep : ∀ x ∈ U, ∀ y ∈ U, ¬ H.Adj x y := by
        intro x hx y hy hadj
        rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
        · have hxN := (Finset.mem_filter.mp hx1).2
          have hyN := (Finset.mem_filter.mp hy1).2
          have h1 : y ∈ H.neighborSet u := hxN ▸ hadj
          have h2 : u ∈ H.neighborSet y := h1.symm
          rw [hyN] at h2
          exact H.loopless.irrefl u h2
        · have hxN := (Finset.mem_filter.mp hx1).2
          have hyN := (Finset.mem_filter.mp hy2).2
          have h1 : y ∈ H.neighborSet u := hxN ▸ hadj
          have h2 : u ∈ H.neighborSet y := h1.symm
          rw [hyN] at h2
          exact hnadj h2.symm
        · have hxN := (Finset.mem_filter.mp hx2).2
          have hyN := (Finset.mem_filter.mp hy1).2
          have h1 : y ∈ H.neighborSet v := hxN ▸ hadj
          have h2 : v ∈ H.neighborSet y := h1.symm
          rw [hyN] at h2
          exact hnadj h2
        · have hxN := (Finset.mem_filter.mp hx2).2
          have hyN := (Finset.mem_filter.mp hy2).2
          have h1 : y ∈ H.neighborSet v := hxN ▸ hadj
          have h2 : v ∈ H.neighborSet y := h1.symm
          rw [hyN] at h2
          exact H.loopless.irrefl v h2
      have hNu_disj_U : ∀ x ∈ U, x ∉ H.neighborSet u := fun x hx hadj => hU_indep u (Finset.mem_union_left _ huA₁) x hx hadj
      have hNv_disj_U : ∀ x ∈ U, x ∉ H.neighborSet v := fun x hx hadj => hU_indep v (Finset.mem_union_right _ hvA₂) x hx hadj
      -- Order `U` as `eU : Fin r ≃ U` with `0..a₁-1` in `A₁` and `a₁..r-1` in `A₂`.
      let e1 : Fin a₁ ≃ {w : V // w ∈ A₁} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe A₁)).symm
      let e2 : Fin a₂ ≃ {w : V // w ∈ A₂} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe A₂)).symm
      let idxVert (i : Fin r) : V :=
        if h : i.1 < a₁ then (e1 ⟨i.1, h⟩).1 else (e2 ⟨i.1 - a₁, by omega⟩).1
      have hidx_mem : ∀ i : Fin r, idxVert i ∈ U := by
        intro i; dsimp only [idxVert]; split_ifs with h
        · exact Finset.mem_union_left _ (e1 ⟨i.1, h⟩).2
        · exact Finset.mem_union_right _ (e2 ⟨i.1 - a₁, by omega⟩).2
      have hidx_A₁ : ∀ i : Fin r, idxVert i ∈ A₁ ↔ i.1 < a₁ := by
        intro i; dsimp only [idxVert]; split_ifs with h
        · exact ⟨fun _ => h, fun _ => (e1 ⟨i.1, h⟩).2⟩
        · exact ⟨fun h1 => (Finset.disjoint_left.mp hA_disj h1 (e2 ⟨i.1 - a₁, by omega⟩).2).elim,
            fun hlt => (h hlt).elim⟩
      have hidx_inj : Function.Injective idxVert := by
        intro i j hij
        dsimp only [idxVert] at hij
        by_cases h1 : i.1 < a₁ <;> by_cases h2 : j.1 < a₁
        · simp only [h1, h2, ↓reduceDIte] at hij
          have := e1.injective (Subtype.ext hij)
          exact Fin.ext (congrArg (Fin.val : Fin a₁ → ℕ) this)
        · simp only [h1, h2, ↓reduceDIte] at hij
          exact (Finset.disjoint_left.mp hA_disj (e1 ⟨i.1, h1⟩).2 (hij ▸ (e2 ⟨j.1 - a₁, by omega⟩).2)).elim
        · simp only [h1, h2, ↓reduceDIte] at hij
          exact (Finset.disjoint_left.mp hA_disj (hij.symm ▸ (e1 ⟨j.1, h2⟩).2) (e2 ⟨i.1 - a₁, by omega⟩).2).elim
        · simp only [h1, h2, ↓reduceDIte] at hij
          have := e2.injective (Subtype.ext hij)
          have hv : i.1 - a₁ = j.1 - a₁ := congrArg (Fin.val : Fin a₂ → ℕ) this
          exact Fin.ext (by omega)
      have hidx_surj : ∀ w ∈ U, ∃ i : Fin r, idxVert i = w := by
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · let i1 := e1.symm ⟨w, h1⟩
          refine ⟨⟨i1.1, by omega⟩, ?_⟩
          dsimp only [idxVert]
          simp [i1, i1.2]
        · let i2 := e2.symm ⟨w, h2⟩
          refine ⟨⟨a₁ + i2.1, by omega⟩, ?_⟩
          dsimp only [idxVert]
          have hnot : ¬ (a₁ + i2.1 < a₁) := by omega
          have hsub : a₁ + i2.1 - a₁ = i2.1 := by omega
          simp [i2, hnot, hsub]
      -- Define `Hj j` (`0 ≤ j ≤ r`): first `j` vertices of `U` get `N_H(u)`, remaining get `N_H(v)`.
      let side1 (j : ℕ) : Finset V :=
        (Finset.univ.filter (fun i : Fin r => i.1 < j)).image idxVert
      let Hj (j : ℕ) : SimpleGraph V := twinMergeGraph H u v U (side1 j)
      have hH_eq : Hj a₁ = H := by
        ext x y
        dsimp only [Hj, twinMergeGraph]
        have hside_a₁ : ∀ w ∈ U, w ∈ side1 a₁ ↔ w ∈ A₁ := by
          intro w hw
          obtain ⟨i, rfl⟩ := hidx_surj w hw
          rw [hidx_A₁]
          simp only [side1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i', hi', heq⟩; rw [← hidx_inj heq]; exact hi'
          · intro hlt; exact ⟨i, hlt, rfl⟩
        by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
        · simp [hx, hy, hU_indep x hx y hy]
        · simp only [hx, hy, not_true_eq_false, false_and, not_false_eq_true, true_and, false_or, or_false]
          rw [hside_a₁ x hx]
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · simp only [hx1, true_and, not_true_eq_false, false_and, or_false]
            have hxN := (Finset.mem_filter.mp hx1).2
            change y ∈ H.neighborSet u ↔ y ∈ H.neighborSet x
            rw [hxN]
          · have hxnot1 : x ∉ A₁ := fun h => Finset.disjoint_left.mp hA_disj h hx2
            simp only [hxnot1, false_and, not_false_eq_true, true_and, false_or]
            have hxN := (Finset.mem_filter.mp hx2).2
            change y ∈ H.neighborSet v ↔ y ∈ H.neighborSet x
            rw [hxN]
        · simp only [hx, hy, not_true_eq_false, false_and, not_false_eq_true, true_and, false_or]
          rw [hside_a₁ y hy]
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · simp only [hy1, true_and, not_true_eq_false, false_and, or_false]
            have hyN := (Finset.mem_filter.mp hy1).2
            change x ∈ H.neighborSet u ↔ H.Adj x y
            rw [← hyN, SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm]
          · have hynot1 : y ∉ A₁ := fun h => Finset.disjoint_left.mp hA_disj h hy2
            simp only [hynot1, false_and, not_false_eq_true, true_and, false_or]
            have hyN := (Finset.mem_filter.mp hy2).2
            change x ∈ H.neighborSet v ↔ H.Adj x y
            rw [← hyN, SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm]
        · simp [hx, hy]
      -- Exact copyVertex relations for `0 < j < r` and at endpoints!
      have hstep_right : ∀ (j : ℕ) (hj0 : 0 < j) (hjr : j < r),
          copyVertex (Hj j) (idxVert ⟨j, hjr⟩) (idxVert ⟨j - 1, by omega⟩) = Hj (j + 1) := by
        intro j hj0 hjr
        set y₀ := idxVert ⟨j, hjr⟩
        set x₀ := idxVert ⟨j - 1, by omega⟩
        have hy₀U : y₀ ∈ U := hidx_mem ⟨j, hjr⟩
        have hx₀U : x₀ ∈ U := hidx_mem ⟨j - 1, by omega⟩
        have hx₀_in : x₀ ∈ side1 j := Finset.mem_image.mpr
          ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
        have hside_succ : ∀ w : V, w ∈ side1 (j + 1) ↔ w ∈ side1 j ∨ w = y₀ := by
          intro w
          simp only [side1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            by_cases hlt : i.1 < j
            · exact Or.inl ⟨i, hlt, rfl⟩
            · have hi_eq : i = ⟨j, hjr⟩ := Fin.ext (by dsimp only; omega)
              exact Or.inr (by rw [hi_eq])
          · rintro (⟨i, hi, rfl⟩ | rfl)
            · exact ⟨i, by omega, rfl⟩
            · exact ⟨⟨j, hjr⟩, by dsimp only; omega, rfl⟩
        have hy₀_in1 : y₀ ∈ side1 (j + 1) := (hside_succ y₀).mpr (Or.inr rfl)
        ext a b
        by_cases hay : a = y₀
        · rw [hay]
          by_cases hby : b = y₀
          · rw [hby]; simp
          · simp only [copyVertex, rewireVertex, hby, ne_eq, not_true_eq_false, not_false_eq_true,
              true_and, and_true, false_and, or_false, false_or, SimpleGraph.mem_neighborSet]
            dsimp only [Hj, twinMergeGraph]
            simp [hx₀U, hy₀U, hx₀_in, hy₀_in1]
        · by_cases hby : b = y₀
          · rw [hby]
            simp only [copyVertex, rewireVertex, hay, ne_eq, not_true_eq_false, not_false_eq_true,
              true_and, and_true, false_and, or_false, false_or, SimpleGraph.mem_neighborSet]
            dsimp only [Hj, twinMergeGraph]
            simp [hx₀U, hy₀U, hx₀_in, hy₀_in1]
          · simp only [copyVertex, rewireVertex, hay, hby, ne_eq, not_false_eq_true, true_and,
              false_and, or_false]
            dsimp only [Hj, twinMergeGraph]
            rw [hside_succ a, hside_succ b]
            simp [hay, hby]
      have hstep_left : ∀ (j : ℕ) (hj0 : 0 < j) (hjr : j < r),
          copyVertex (Hj j) (idxVert ⟨j - 1, by omega⟩) (idxVert ⟨j, hjr⟩) = Hj (j - 1) := by
        intro j hj0 hjr
        set x₀ := idxVert ⟨j - 1, by omega⟩
        set y₀ := idxVert ⟨j, hjr⟩
        have hx₀U : x₀ ∈ U := hidx_mem ⟨j - 1, by omega⟩
        have hy₀U : y₀ ∈ U := hidx_mem ⟨j, hjr⟩
        have hy₀_not : y₀ ∉ side1 j := by
          intro h; rcases Finset.mem_image.mp h with ⟨i', hi', heq⟩
          have h1 := congrArg Fin.val (hidx_inj heq); dsimp only at h1
          have h2 := (Finset.mem_filter.mp hi').2; omega
        have hx₀_not_prev : x₀ ∉ side1 (j - 1) := by
          intro h; rcases Finset.mem_image.mp h with ⟨i', hi', heq⟩
          have h1 := congrArg Fin.val (hidx_inj heq); dsimp only at h1
          have h2 := (Finset.mem_filter.mp hi').2; omega
        have hside_pred : ∀ w : V, w ∈ side1 j ↔ w ∈ side1 (j - 1) ∨ w = x₀ := by
          intro w
          simp only [side1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            by_cases hlt : i.1 < j - 1
            · exact Or.inl ⟨i, hlt, rfl⟩
            · have hi_eq : i = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              exact Or.inr (by rw [hi_eq])
          · rintro (⟨i, hi, rfl⟩ | rfl)
            · exact ⟨i, by omega, rfl⟩
            · exact ⟨⟨j - 1, by omega⟩, by dsimp only; omega, rfl⟩
        ext a b
        by_cases hax : a = x₀
        · rw [hax]
          by_cases hbx : b = x₀
          · rw [hbx]; simp
          · simp only [copyVertex, rewireVertex, hbx, ne_eq, not_true_eq_false, not_false_eq_true,
              true_and, and_true, false_and, or_false, false_or, SimpleGraph.mem_neighborSet]
            dsimp only [Hj, twinMergeGraph]
            simp [hx₀U, hy₀U, hy₀_not, hx₀_not_prev]
        · by_cases hbx : b = x₀
          · rw [hbx]
            simp only [copyVertex, rewireVertex, hax, ne_eq, not_true_eq_false, not_false_eq_true,
              true_and, and_true, false_and, or_false, false_or, SimpleGraph.mem_neighborSet]
            dsimp only [Hj, twinMergeGraph]
            simp [hx₀U, hy₀U, hy₀_not, hx₀_not_prev]
          · simp only [copyVertex, rewireVertex, hax, hbx, ne_eq, not_false_eq_true, true_and,
              false_and, or_false]
            dsimp only [Hj, twinMergeGraph]
            rw [hside_pred a, hside_pred b]
            simp [hax, hbx]
      -- All `Hj j` (`0 ≤ j ≤ r`) are chordal (starting from `Hj a₁ = H` and going both ways!).
      have hHj_nonadj : ∀ j : ℕ, ∀ x ∈ U, ∀ y ∈ U, ¬ (Hj j).Adj x y := by
        intro j x hx y hy hadj
        dsimp only [Hj, twinMergeGraph] at hadj
        rcases hadj with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
        · exact h1 hx
        · exact h2 hy
        · exact h2 hx
      have hHj_simp : ∀ j : ℕ, ∀ x ∈ U, IsSimplicial (Hj j) x := by
        intro j x hx y hy z hz hyz
        dsimp only [Hj, twinMergeGraph, SimpleGraph.mem_neighborSet] at hy hz ⊢
        have hyU : y ∉ U := by
          rcases hy with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · exact (h hx).elim
          · exact h
          · exact (h hx).elim
        have hzU : z ∉ U := by
          rcases hz with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · exact (h hx).elim
          · exact h
          · exact (h hx).elim
        refine Or.inl ⟨hyU, hzU, ?_⟩
        by_cases hxs : x ∈ side1 j
        · have hyN : y ∈ H.neighborSet u := by
            rcases hy with ⟨h, _, _⟩ | ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩
            · exact (h hx).elim
            · exact h
            · exact (h hxs).elim
            · exact (h hx).elim
          have hzN : z ∈ H.neighborSet u := by
            rcases hz with ⟨h, _, _⟩ | ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩
            · exact (h hx).elim
            · exact h
            · exact (h hxs).elim
            · exact (h hx).elim
          exact hu_simp hyN hzN hyz
        · have hyN : y ∈ H.neighborSet v := by
            rcases hy with ⟨h, _, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, h, _⟩
            · exact (h hx).elim
            · exact (hxs h).elim
            · exact h
            · exact (h hx).elim
          have hzN : z ∈ H.neighborSet v := by
            rcases hz with ⟨h, _, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨_, h, _⟩
            · exact (h hx).elim
            · exact (hxs h).elim
            · exact h
            · exact (h hx).elim
          exact hv_simp hyN hzN hyz
      have hHj_chordal_ge : ∀ d : ℕ, a₁ + d ≤ r → IsChordal (Hj (a₁ + d)) := by
        intro d
        induction d with
        | zero => intro _; simpa [hH_eq] using hH
        | succ d ihd =>
          intro hle
          have hch := ihd (by omega)
          have hadd : a₁ + (d + 1) = a₁ + d + 1 := by omega
          rw [hadd, ← hstep_right (a₁ + d) (by omega) (by omega)]
          have hna := hHj_nonadj (a₁ + d) _ (hidx_mem ⟨a₁ + d, by omega⟩) _ (hidx_mem ⟨a₁ + d - 1, by omega⟩)
          have hsp := hHj_simp (a₁ + d) _ (hidx_mem ⟨a₁ + d - 1, by omega⟩)
          exact hch.copyVertex hna hsp
      have hHj_chordal_le : ∀ d : ℕ, d ≤ a₁ → IsChordal (Hj (a₁ - d)) := by
        intro d
        induction d with
        | zero => intro _; simpa [hH_eq] using hH
        | succ d ihd =>
          intro hle
          have hch := ihd (by omega)
          have hsub_eq : a₁ - (d + 1) = (a₁ - d) - 1 := by omega
          have hlt_r : a₁ - d < r := by dsimp [r]; omega
          rw [hsub_eq, ← hstep_left (a₁ - d) (by omega) hlt_r]
          have hna := hHj_nonadj (a₁ - d) _ (hidx_mem ⟨a₁ - d - 1, by omega⟩) _ (hidx_mem ⟨a₁ - d, hlt_r⟩)
          have hsp := hHj_simp (a₁ - d) _ (hidx_mem ⟨a₁ - d, hlt_r⟩)
          exact hch.copyVertex hna hsp
      have hHj_chordal : ∀ j : ℕ, j ≤ r → IsChordal (Hj j) := by
        intro j hj
        by_cases hge : a₁ ≤ j
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
          exact hHj_chordal_ge d hj
        · have hj_eq : j = a₁ - (a₁ - j) := by omega
          rw [hj_eq]
          exact hHj_chordal_le (a₁ - j) (by omega)
      -- Discrete convexity of `j ↦ Phi (Hj j)` on `0 ≤ j ≤ r`.
      let fPhi (j : ℕ) : ℝ := @Phi V _ _ (Hj j) (Classical.decRel _)
      have hconv : ∀ j : ℕ, 0 < j → j < r → 2 * fPhi j ≤ fPhi (j - 1) + fPhi (j + 1) := by
        intro j hj0 hjr
        letI : DecidableRel (Hj j).Adj := Classical.decRel _
        have hne : idxVert ⟨j, hjr⟩ ≠ idxVert ⟨j - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (hidx_inj h); dsimp only at this; omega
        have hna := hHj_nonadj j _ (hidx_mem ⟨j, hjr⟩) _ (hidx_mem ⟨j - 1, by omega⟩)
        have hci := copy_inequality (Hj j) hne hna
        -- Match `DecidableRel` instances by `Phi_congr`.
        have h1 : @Phi V _ _ (copyVertex (Hj j) (idxVert ⟨j, hjr⟩) (idxVert ⟨j - 1, by omega⟩)) _ =
            fPhi (j + 1) := by
          dsimp only [fPhi]; exact Phi_congr (hstep_right j hj0 hjr)
        have h2 : @Phi V _ _ (copyVertex (Hj j) (idxVert ⟨j - 1, by omega⟩) (idxVert ⟨j, hjr⟩)) _ =
            fPhi (j - 1) := by
          dsimp only [fPhi]; exact Phi_congr (hstep_left j hj0 hjr)
        rw [h1, h2] at hci
        dsimp only [fPhi]
        linarith
      -- Helper: merging `U` to `N_H(u)` (`Hj r`) or `N_H(v)` (`Hj 0`) strictly decreases `numTwinClasses`.
      have htwin_dec : ∀ (jEnd : ℕ), (jEnd = r ∨ jEnd = 0) →
          @numTwinClasses V _ _ (Hj jEnd) (Classical.decRel _) < k := by
        intro jEnd hjEnd
        letI : DecidableRel (Hj jEnd).Adj := Classical.decRel _
        -- Key: `H.neighborFinset w₁ = H.neighborFinset w₂ → (Hj jEnd).neighborFinset w₁ = (Hj jEnd).neighborFinset w₂`.
        have hpres : ∀ w₁ w₂ : V, H.neighborFinset w₁ = H.neighborFinset w₂ →
            (Hj jEnd).neighborFinset w₁ = (Hj jEnd).neighborFinset w₂ := by
          intro w₁ w₂ hw
          have hw_set : H.neighborSet w₁ = H.neighborSet w₂ := by
            ext z; have := Finset.ext_iff.mp hw z; simpa using this
          have hside_const : ∀ x ∈ U, (jEnd = r → x ∈ side1 jEnd) ∧ (jEnd = 0 → x ∉ side1 jEnd) := by
            intro x hx
            obtain ⟨i, rfl⟩ := hidx_surj x hx
            constructor
            · rintro rfl; exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩
            · rintro rfl h; rcases Finset.mem_image.mp h with ⟨i', hi', _⟩
              exact Nat.not_lt_zero i'.1 (Finset.mem_filter.mp hi').2
          have hU_iff : w₁ ∈ U ↔ w₂ ∈ U := by
            simp only [U, Finset.mem_union, A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and, hw_set]
          ext z
          rw [(Hj jEnd).mem_neighborFinset, (Hj jEnd).mem_neighborFinset]
          by_cases hwU : w₁ ∈ U
          · have hw₂U : w₂ ∈ U := hU_iff.mp hwU
            rcases hjEnd with rfl | rfl
            · have h1 := (hside_const w₁ hwU).1 rfl
              have h2 := (hside_const w₂ hw₂U).1 rfl
              simp [Hj, twinMergeGraph, hwU, hw₂U, h1, h2]
            · have h1 := (hside_const w₁ hwU).2 rfl
              have h2 := (hside_const w₂ hw₂U).2 rfl
              simp [Hj, twinMergeGraph, hwU, hw₂U, h1, h2]
          · have hw₂U : w₂ ∉ U := fun h => hwU (hU_iff.mpr h)
            by_cases hzU : z ∈ U
            · rcases hjEnd with rfl | rfl
              · have hz1 := (hside_const z hzU).1 rfl
                have h1 : H.Adj u w₁ ↔ H.Adj u w₂ := by
                  rw [H.adj_comm u w₁, H.adj_comm u w₂]
                  change u ∈ H.neighborSet w₁ ↔ u ∈ H.neighborSet w₂
                  rw [hw_set]
                simp [Hj, twinMergeGraph, hwU, hw₂U, hzU, hz1, h1]
              · have hz0 := (hside_const z hzU).2 rfl
                have h1 : H.Adj v w₁ ↔ H.Adj v w₂ := by
                  rw [H.adj_comm v w₁, H.adj_comm v w₂]
                  change v ∈ H.neighborSet w₁ ↔ v ∈ H.neighborSet w₂
                  rw [hw_set]
                simp [Hj, twinMergeGraph, hwU, hw₂U, hzU, hz0, h1]
            · have h1 : H.Adj w₁ z ↔ H.Adj w₂ z := by
                change z ∈ H.neighborSet w₁ ↔ z ∈ H.neighborSet w₂; rw [hw_set]
              simp [Hj, twinMergeGraph, hwU, hw₂U, hzU, h1]
        -- `u` and `v` have distinct neighborhoods in `H`, but the SAME neighborhood in `Hj jEnd`!
        have huv_H : H.neighborFinset u ≠ H.neighborFinset v := by
          intro heq; apply hN_ne; ext z
          have := Finset.ext_iff.mp heq z; simpa using this
        have huv_end : (Hj jEnd).neighborFinset u = (Hj jEnd).neighborFinset v := by
          have huU : u ∈ U := Finset.mem_union_left _ huA₁
          have hvU : v ∈ U := Finset.mem_union_right _ hvA₂
          obtain ⟨iu, hiu⟩ := hidx_surj u huU
          obtain ⟨iv, hiv⟩ := hidx_surj v hvU
          ext z
          rw [(Hj jEnd).mem_neighborFinset, (Hj jEnd).mem_neighborFinset]
          rcases hjEnd with rfl | rfl
          · have hu1 : u ∈ side1 r := Finset.mem_image.mpr ⟨iu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, iu.2⟩, hiu⟩
            have hv1 : v ∈ side1 r := Finset.mem_image.mpr ⟨iv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, iv.2⟩, hiv⟩
            simp [Hj, twinMergeGraph, huU, hvU, hu1, hv1]
          · have hu0 : u ∉ side1 0 := by
              intro h; rcases Finset.mem_image.mp h with ⟨i', hi', _⟩
              exact Nat.not_lt_zero i'.1 (Finset.mem_filter.mp hi').2
            have hv0 : v ∉ side1 0 := by
              intro h; rcases Finset.mem_image.mp h with ⟨i', hi', _⟩
              exact Nat.not_lt_zero i'.1 (Finset.mem_filter.mp hi').2
            simp [Hj, twinMergeGraph, huU, hvU, hu0, hv0]
        -- Surjection from `(Finset.univ.image H.neighborFinset).erase (H.neighborFinset v)` onto
        -- `Finset.univ.image (Hj jEnd).neighborFinset`!
        let S_H := Finset.univ.image (fun w : V => H.neighborFinset w)
        let S_end := Finset.univ.image (fun w : V => (Hj jEnd).neighborFinset w)
        let fMap : Finset V → Finset V := fun N =>
          if h : ∃ w : V, H.neighborFinset w = N then (Hj jEnd).neighborFinset h.choose else ∅
        have hsurj : S_end ⊆ (S_H.erase (H.neighborFinset v)).image fMap := by
          intro N' hN'
          rcases Finset.mem_image.mp hN' with ⟨w, _, rfl⟩
          by_cases hwv : H.neighborFinset w = H.neighborFinset v
          · refine Finset.mem_image.mpr ⟨H.neighborFinset u,
              Finset.mem_erase.mpr ⟨huv_H, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩, ?_⟩
            have hex : ∃ w' : V, H.neighborFinset w' = H.neighborFinset u := ⟨u, rfl⟩
            dsimp only [fMap]; rw [dif_pos hex]
            exact (hpres hex.choose u hex.choose_spec).trans (huv_end.trans (hpres v w hwv.symm))
          · refine Finset.mem_image.mpr ⟨H.neighborFinset w,
              Finset.mem_erase.mpr ⟨hwv, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩, ?_⟩
            have hex : ∃ w' : V, H.neighborFinset w' = H.neighborFinset w := ⟨w, rfl⟩
            dsimp only [fMap]; rw [dif_pos hex]
            exact hpres hex.choose w hex.choose_spec
        have hmem_v : H.neighborFinset v ∈ S_H := Finset.mem_image_of_mem _ (Finset.mem_univ v)
        have hcard_lt : S_end.card < S_H.card := by
          calc S_end.card ≤ ((S_H.erase (H.neighborFinset v)).image fMap).card := Finset.card_le_card hsurj
            _ ≤ (S_H.erase (H.neighborFinset v)).card := Finset.card_image_le
            _ < S_H.card := Finset.card_erase_lt_of_mem hmem_v
        change S_end.card < k
        rw [← hk]; exact hcard_lt
      -- Pick monotone direction via `discrete_convex_monotone_dir` and concatenate with IH!
      rcases discrete_convex_monotone_dir ha₁_pos (by omega : a₁ < r) fPhi hconv with hright | hleft
      · -- Walk `a₁ → a₁ + 1 → ... → r` (length `a₂`), then apply IH to `Hj r`.
        obtain ⟨L₂, seq₂, hseq₂0, hseq₂_end, hseq₂_ch, hseq₂_step⟩ :=
          ih _ (htwin_dec r (Or.inl rfl)) (Hj r) (hHj_chordal r le_rfl) rfl
        refine ⟨a₂ + L₂, fun i => if h : i.1 ≤ a₂ then Hj (a₁ + i.1) else seq₂ ⟨i.1 - a₂, by omega⟩,
          ?_, ?_, ?_, ?_⟩
        · simp [hH_eq]
        · rcases hseq₂_end with ⟨K, hK⟩
          refine ⟨K, ?_⟩
          by_cases hL₂ : L₂ = 0
          · subst hL₂
            simp only [add_zero, le_refl, ↓reduceDIte]
            have hr_eq : a₁ + a₂ = r := rfl
            rw [hr_eq, ← hseq₂0]; exact hK
          · simp only [show ¬ (a₂ + L₂ ≤ a₂) by omega, ↓reduceDIte]
            have hidx_eq : (⟨a₂ + L₂ - a₂, by omega⟩ : Fin (L₂ + 1)) = ⟨L₂, Nat.lt_succ_self L₂⟩ :=
              Fin.ext (Nat.add_sub_cancel_left a₂ L₂)
            rw [hidx_eq]; exact hK
        · intro i
          dsimp only
          split_ifs with h
          · exact hHj_chordal (a₁ + i.1) (by dsimp [r]; omega)
          · exact hseq₂_ch ⟨i.1 - a₂, by omega⟩
        · intro i hi
          by_cases h1 : i + 1 ≤ a₂
          · have h0 : i ≤ a₂ := by omega
            simp only [h0, h1, ↓reduceDIte]
            have hphi := hright (a₁ + i) (by omega) (by dsimp [r]; omega)
            dsimp only [fPhi] at hphi
            have hadd : a₁ + (i + 1) = a₁ + i + 1 := by omega
            refine ⟨by rw [hadd]; exact hphi, ?_⟩
            have hstep_eq : copyVertex (Hj (a₁ + i)) (idxVert ⟨a₁ + i, by dsimp [r]; omega⟩)
                (idxVert ⟨a₁ + i - 1, by dsimp [r]; omega⟩) = Hj (a₁ + (i + 1)) := by
              rw [hadd]; exact hstep_right (a₁ + i) (by omega) (by dsimp [r]; omega)
            have hne : idxVert ⟨a₁ + i, by dsimp [r]; omega⟩ ≠
                idxVert ⟨a₁ + i - 1, by dsimp [r]; omega⟩ := fun h => by
              have := congrArg Fin.val (hidx_inj h); dsimp only at this; omega
            have hna := hHj_nonadj (a₁ + i) _ (hidx_mem ⟨a₁ + i, by dsimp [r]; omega⟩)
              _ (hidx_mem ⟨a₁ + i - 1, by dsimp [r]; omega⟩)
            letI : DecidableRel (Hj (a₁ + i)).Adj := Classical.decRel _
            rw [editDist_congr rfl hstep_eq.symm]
            exact editDist_copyVertex_le (Hj (a₁ + i)) hne hna
          · by_cases h0 : i ≤ a₂
            · have hi_eq : i = a₂ := by omega
              subst hi_eq
              simp only [le_refl, ↓reduceDIte, show ¬ (a₂ + 1 ≤ a₂) by omega]
              have h0_eq : Hj (a₁ + a₂) = seq₂ 0 := hseq₂0.symm
              have h1_idx : (⟨a₂ + 1 - a₂, by omega⟩ : Fin (L₂ + 1)) = ⟨1, by omega⟩ :=
                Fin.ext (Nat.add_sub_cancel_left a₂ 1)
              have hst := hseq₂_step 0 (by omega)
              rw [Phi_congr h0_eq, editDist_congr h0_eq (congrArg seq₂ h1_idx),
                Phi_congr (congrArg seq₂ h1_idx)]
              exact hst
            · simp only [h0, h1, ↓reduceDIte]
              have h1_idx : (⟨i + 1 - a₂, by omega⟩ : Fin (L₂ + 1)) = ⟨(i - a₂) + 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have hst := hseq₂_step (i - a₂) (by omega)
              rw [Phi_congr (congrArg seq₂ h1_idx), editDist_congr rfl (congrArg seq₂ h1_idx)]
              exact hst
      · -- Walk `a₁ → a₁ - 1 → ... → 0` (length `a₁`), then apply IH to `Hj 0`.
        obtain ⟨L₂, seq₂, hseq₂0, hseq₂_end, hseq₂_ch, hseq₂_step⟩ :=
          ih _ (htwin_dec 0 (Or.inr rfl)) (Hj 0) (hHj_chordal 0 (Nat.zero_le _)) rfl
        refine ⟨a₁ + L₂, fun i => if h : i.1 ≤ a₁ then Hj (a₁ - i.1) else seq₂ ⟨i.1 - a₁, by omega⟩,
          ?_, ?_, ?_, ?_⟩
        · simp [hH_eq]
        · rcases hseq₂_end with ⟨K, hK⟩
          refine ⟨K, ?_⟩
          by_cases hL₂ : L₂ = 0
          · subst hL₂
            simp only [add_zero, le_refl, ↓reduceDIte, Nat.sub_self]
            rw [← hseq₂0]; exact hK
          · simp only [show ¬ (a₁ + L₂ ≤ a₁) by omega, ↓reduceDIte]
            have hidx_eq : (⟨a₁ + L₂ - a₁, by omega⟩ : Fin (L₂ + 1)) = ⟨L₂, Nat.lt_succ_self L₂⟩ :=
              Fin.ext (Nat.add_sub_cancel_left a₁ L₂)
            rw [hidx_eq]; exact hK
        · intro i
          dsimp only
          split_ifs with h
          · exact hHj_chordal (a₁ - i.1) (by dsimp [r]; omega)
          · exact hseq₂_ch ⟨i.1 - a₁, by omega⟩
        · intro i hi
          by_cases h1 : i + 1 ≤ a₁
          · have h0 : i ≤ a₁ := by omega
            simp only [h0, h1, ↓reduceDIte]
            have hsub : a₁ - (i + 1) = (a₁ - i) - 1 := by omega
            have hphi := hleft (a₁ - i) (by omega) (by omega)
            dsimp only [fPhi] at hphi
            refine ⟨by rw [hsub]; exact hphi, ?_⟩
            have hstep_eq : copyVertex (Hj (a₁ - i)) (idxVert ⟨a₁ - i - 1, by dsimp [r]; omega⟩)
                (idxVert ⟨a₁ - i, by dsimp [r]; omega⟩) = Hj (a₁ - (i + 1)) := by
              rw [hsub]; exact hstep_left (a₁ - i) (by omega) (by dsimp [r]; omega)
            have hne : idxVert ⟨a₁ - i - 1, by dsimp [r]; omega⟩ ≠
                idxVert ⟨a₁ - i, by dsimp [r]; omega⟩ := fun h => by
              have := congrArg Fin.val (hidx_inj h); dsimp only at this; omega
            have hna := hHj_nonadj (a₁ - i) _ (hidx_mem ⟨a₁ - i - 1, by dsimp [r]; omega⟩)
              _ (hidx_mem ⟨a₁ - i, by dsimp [r]; omega⟩)
            letI : DecidableRel (Hj (a₁ - i)).Adj := Classical.decRel _
            rw [editDist_congr rfl hstep_eq.symm]
            exact editDist_copyVertex_le (Hj (a₁ - i)) hne hna
          · by_cases h0 : i ≤ a₁
            · have hi_eq : i = a₁ := by omega
              subst hi_eq
              simp only [le_refl, ↓reduceDIte, Nat.sub_self, show ¬ (a₁ + 1 ≤ a₁) by omega]
              have h0_eq : Hj 0 = seq₂ 0 := hseq₂0.symm
              have h1_idx : (⟨a₁ + 1 - a₁, by omega⟩ : Fin (L₂ + 1)) = ⟨1, by omega⟩ :=
                Fin.ext (Nat.add_sub_cancel_left a₁ 1)
              have hst := hseq₂_step 0 (by omega)
              rw [Phi_congr h0_eq, editDist_congr h0_eq (congrArg seq₂ h1_idx),
                Phi_congr (congrArg seq₂ h1_idx)]
              exact hst
            · simp only [h0, h1, ↓reduceDIte]
              have h1_idx : (⟨i + 1 - a₁, by omega⟩ : Fin (L₂ + 1)) = ⟨(i - a₁) + 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have hst := hseq₂_step (i - a₁) (by omega)
              rw [Phi_congr (congrArg seq₂ h1_idx), editDist_congr rfl (congrArg seq₂ h1_idx)]
              exact hst

end CopySymmetrization

/-! ### Part 4: Complete-Split Primal Bounds, Terminal Stability, and Global Stability -/

section GlobalStability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The near-extremal slack `η = 10^{-30}`. -/
noncomputable def eta : ℝ := 1 / (10 : ℝ) ^ 30

/-- Explicit primal upper bound on `Phi (completeSplitGraph K)` when `k = K.card ≥ 4`:
`Phi (S_{k,ℓ}) ≤ max (kℓ - C(k,2)) (max ((2kℓ - C(k,2))/3) ((kℓ + C(k,2))/6))`. -/
lemma completeSplitGraph_Phi_le (K : Finset V) (hk4 : 4 ≤ K.card) :
    Phi (completeSplitGraph K) ≤
      max ((K.card * (outVerts K).card : ℝ) - (K.card.choose 2 : ℝ))
        (max ((2 * (K.card * (outVerts K).card : ℝ) - (K.card.choose 2 : ℝ)) / 3)
             (((K.card * (outVerts K).card : ℝ) + (K.card.choose 2 : ℝ)) / 6)) := by
  classical
  let S := completeSplitGraph K
  let O := outVerts K
  let k := K.card
  let ℓ := O.card
  have hedge_card : S.edgeFinset.card = k.choose 2 + k * ℓ := by
    dsimp only [S, k, ℓ, O]
    rw [completeSplitGraph_edgeFinset_card K, card_outVerts]
  -- Define spoke-triangles, spoke-`K_4`s, and root-`K_4`s in `S`.
  let Tsp := (triFinset S).filter (fun T => (T ∩ K).card = 2)
  let Ksp := (k4Finset S).filter (fun Q => (Q ∩ K).card = 3)
  let Krt := (k4Finset S).filter (fun Q => Q ⊆ K)
  have hKsp_disj_Krt : Disjoint Ksp Krt := by
    rw [Finset.disjoint_left]; intro Q h1 h2
    have h4 := (mem_k4Finset.mp (Finset.mem_filter.mp h2).1).2
    have hsub := (Finset.mem_filter.mp h2).2
    have h3 := (Finset.mem_filter.mp h1).2
    rw [Finset.inter_eq_left.mpr hsub] at h3; omega
  -- Helper: any clique `C` in `S` has at most 1 vertex outside `K` (since `O` is independent).
  have hclique_out_le_one : ∀ C : Finset V, S.IsClique (C : Set V) → (C \ K).card ≤ 1 := by
    intro C hC
    by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (C \ K).card)
    have hadj := hC (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab
    rcases hadj.2 with h | h
    · exact (Finset.mem_sdiff.mp ha).2 h
    · exact (Finset.mem_sdiff.mp hb).2 h
  -- Incidence counts for a `K`-edge `s(a, b)` (`a, b ∈ K, a ≠ b`).
  have hKedge_Tsp : ∀ a b : V, a ∈ K → b ∈ K → a ≠ b →
      (Tsp.filter (fun T => s(a, b) ∈ cliqueEdgeFinset T)).card = ℓ := by
    intro a b haK hbK hab
    refine Finset.card_bij (fun z _ => ({a, b, z} : Finset V)) ?_ ?_ ?_ |>.symm
    · intro z hzO
      have hzK : z ∉ K := mem_outVerts.mp hzO
      have hza : z ≠ a := fun h => hzK (h ▸ haK)
      have hzb : z ≠ b := fun h => hzK (h ▸ hbK)
      have hcl : S.IsClique (({a, b, z} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact ⟨hxy, Or.inl haK⟩
        · exact ⟨hxy, Or.inl haK⟩
        · exact ⟨hxy, Or.inl hbK⟩
        · exact (hxy rfl).elim
        · exact ⟨hxy, Or.inl hbK⟩
        · exact ⟨hxy, Or.inr haK⟩
        · exact ⟨hxy, Or.inr hbK⟩
        · exact (hxy rfl).elim
      have hcard3 : ({a, b, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hzb.symm]
        · simp [hab, hza.symm]
      have hinter : (({a, b, z} : Finset V) ∩ K) = {a, b} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hwK⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hzK hwK).elim
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, haK⟩
          · exact ⟨Or.inr (Or.inl rfl), hbK⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_triFinset.mpr ⟨hcl, hcard3⟩, ?_⟩,
        mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hab, by simp, by simp⟩)⟩
      rw [hinter, Finset.card_pair hab]
    · intro z₁ hz₁ z₂ hz₂ heq
      have hz₁K : z₁ ∉ K := mem_outVerts.mp hz₁
      have hmem : z₁ ∈ ({a, b, z₂} : Finset V) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | h
      · exact (hz₁K haK).elim
      · exact (hz₁K hbK).elim
      · exact h
    · intro T hT
      obtain ⟨hTsp, heT⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTtri, hTK2⟩ := Finset.mem_filter.mp hTsp
      obtain ⟨_, hT3⟩ := mem_triFinset.mp hTtri
      obtain ⟨_, haT, hbT⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heT)
      have hdiff_card : (T \ K).card = 1 := by
        have := Finset.card_sdiff_add_card_inter T K; omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hz_mem : z ∈ T \ K := hz_eq ▸ Finset.mem_singleton_self z
      obtain ⟨hzT, hzK⟩ := Finset.mem_sdiff.mp hz_mem
      refine ⟨z, mem_outVerts.mpr hzK, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · have hza : z ≠ a := fun h => hzK (h ▸ haK)
        have hzb : z ≠ b := fun h => hzK (h ▸ hbK)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hT3]
        · simp [hzb.symm]
        · simp [hab, hza.symm]
  have hKedge_Ksp : ∀ a b : V, a ∈ K → b ∈ K → a ≠ b →
      (Ksp.filter (fun Q => s(a, b) ∈ cliqueEdgeFinset Q)).card = (k - 2) * ℓ := by
    intro a b haK hbK hab
    let K' := (K.erase a).erase b
    have hK'card : K'.card = k - 2 := by
      have hb_in : b ∈ K.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbK⟩
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem haK]; omega
    rw [← hK'card, ← Finset.card_product]
    refine Finset.card_bij (fun wz _ => ({a, b, wz.1, wz.2} : Finset V)) ?_ ?_ ?_ |>.symm
    · intro ⟨w, z⟩ hwz
      obtain ⟨hwK', hzO⟩ := Finset.mem_product.mp hwz
      have hwb : w ≠ b := (Finset.mem_erase.mp hwK').1
      have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hwK').2).1
      have hwK : w ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hwK').2).2
      have hzK : z ∉ K := mem_outVerts.mp hzO
      have hza : z ≠ a := fun h => hzK (h ▸ haK)
      have hzb : z ≠ b := fun h => hzK (h ▸ hbK)
      have hzw : z ≠ w := fun h => hzK (h ▸ hwK)
      have hcl : S.IsClique (({a, b, w, z} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact ⟨hxy, Or.inl haK⟩
        · exact ⟨hxy, Or.inl haK⟩
        · exact ⟨hxy, Or.inl haK⟩
        · exact ⟨hxy, Or.inl hbK⟩
        · exact (hxy rfl).elim
        · exact ⟨hxy, Or.inl hbK⟩
        · exact ⟨hxy, Or.inl hbK⟩
        · exact ⟨hxy, Or.inl hwK⟩
        · exact ⟨hxy, Or.inl hwK⟩
        · exact (hxy rfl).elim
        · exact ⟨hxy, Or.inl hwK⟩
        · exact ⟨hxy, Or.inr haK⟩
        · exact ⟨hxy, Or.inr hbK⟩
        · exact ⟨hxy, Or.inr hwK⟩
        · exact (hxy rfl).elim
      have hcard4 : ({a, b, w, z} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hzw.symm]
        · simp [hwb.symm, hzb.symm]
        · simp [hab, hwa.symm, hza.symm]
      have hinter : (({a, b, w, z} : Finset V) ∩ K) = {a, b, w} := by
        ext t; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, htK⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact (hzK htK).elim
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, haK⟩
          · exact ⟨Or.inr (Or.inl rfl), hbK⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hwK⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_k4Finset.mpr ⟨hcl, hcard4⟩, ?_⟩,
        mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hab, by simp, by simp⟩)⟩
      rw [hinter, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hwb.symm]
      · simp [hab, hwa.symm]
    · intro ⟨w₁, z₁⟩ h₁ ⟨w₂, z₂⟩ h₂ heq
      obtain ⟨hw₁K', hz₁O⟩ := Finset.mem_product.mp h₁
      obtain ⟨hw₂K', hz₂O⟩ := Finset.mem_product.mp h₂
      have hw₁b : w₁ ≠ b := (Finset.mem_erase.mp hw₁K').1
      have hw₁a : w₁ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁K').2).1
      have hw₁K : w₁ ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁K').2).2
      have hw₂K : w₂ ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₂K').2).2
      have hz₁K : z₁ ∉ K := mem_outVerts.mp hz₁O
      have hz₂K : z₂ ∉ K := mem_outVerts.mp hz₂O
      have hz_eq : z₁ = z₂ := by
        have hmem : z₁ ∈ ({a, b, w₂, z₂} : Finset V) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | h
        · exact (hz₁K haK).elim
        · exact (hz₁K hbK).elim
        · exact (hz₁K hw₂K).elim
        · exact h
      have hw_eq : w₁ = w₂ := by
        have hmem : w₁ ∈ ({a, b, w₂, z₂} : Finset V) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · exact (hw₁a h).elim
        · exact (hw₁b h).elim
        · exact h
        · exact (hz₂K (h ▸ hw₁K)).elim
      exact Prod.ext hw_eq hz_eq
    · intro Q hQ
      obtain ⟨hQsp, heQ⟩ := Finset.mem_filter.mp hQ
      obtain ⟨hQk4, hQK3⟩ := Finset.mem_filter.mp hQsp
      obtain ⟨_, hQ4⟩ := mem_k4Finset.mp hQk4
      obtain ⟨_, haQ, hbQ⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heQ)
      have hdiff_card : (Q \ K).card = 1 := by
        have := Finset.card_sdiff_add_card_inter Q K; omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hz_mem : z ∈ Q \ K := hz_eq ▸ Finset.mem_singleton_self z
      obtain ⟨hzQ, hzK⟩ := Finset.mem_sdiff.mp hz_mem
      have hrem_card : (((Q ∩ K).erase a).erase b).card = 1 := by
        have haI : a ∈ Q ∩ K := Finset.mem_inter.mpr ⟨haQ, haK⟩
        have hbI : b ∈ (Q ∩ K).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_inter.mpr ⟨hbQ, hbK⟩⟩
        rw [Finset.card_erase_of_mem hbI, Finset.card_erase_of_mem haI]; omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem_card
      have hw_mem : w ∈ ((Q ∩ K).erase a).erase b := hw_eq ▸ Finset.mem_singleton_self w
      have hwb : w ≠ b := (Finset.mem_erase.mp hw_mem).1
      have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
      obtain ⟨hwQ, hwK⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).2
      refine ⟨(w, z), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa, hwK⟩⟩,
        mem_outVerts.mpr hzK⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      · have hza : z ≠ a := fun h => hzK (h ▸ haK)
        have hzb : z ≠ b := fun h => hzK (h ▸ hbK)
        have hzw : z ≠ w := fun h => hzK (h ▸ hwK)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton, hQ4]
        · simp [hzw.symm]
        · simp [hwb.symm, hzb.symm]
        · simp [hab, hwa.symm, hza.symm]
  have hKedge_Krt : ∀ a b : V, a ∈ K → b ∈ K → a ≠ b →
      (Krt.filter (fun Q => s(a, b) ∈ cliqueEdgeFinset Q)).card = (k - 2).choose 2 := by
    intro a b haK hbK hab
    let K' := (K.erase a).erase b
    have hK'card : K'.card = k - 2 := by
      have hb_in : b ∈ K.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbK⟩
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem haK]; omega
    rw [← hK'card, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun P _ => insert a (insert b P)) ?_ ?_ ?_ |>.symm
    · intro P hP
      obtain ⟨hPK', hP2⟩ := Finset.mem_powersetCard.mp hP
      have haP : a ∉ P := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hPK' h)).2).1 rfl
      have hbP : b ∉ P := fun h => (Finset.mem_erase.mp (hPK' h)).1 rfl
      have hsub : insert a (insert b P) ⊆ K := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact haK
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hbK
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hPK' hx)).2).2
      have hcl : S.IsClique ((insert a (insert b P) : Finset V) : Set V) := by
        intro x hx y hy hxy
        exact ⟨hxy, Or.inl (hsub hx)⟩
      have hcard4 : (insert a (insert b P)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, haP]), Finset.card_insert_of_notMem hbP, hP2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_k4Finset.mpr ⟨hcl, hcard4⟩, hsub⟩,
        mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hab, by simp, by simp⟩)⟩
    · intro P₁ h₁ P₂ h₂ heq
      have h1K' := (Finset.mem_powersetCard.mp h₁).1
      have h2K' := (Finset.mem_powersetCard.mp h₂).1
      ext x
      have hiff : x ∈ insert a (insert b P₁) ↔ x ∈ insert a (insert b P₂) := by rw [heq]
      by_cases hxa : x = a
      · subst hxa
        have h1 : x ∉ P₁ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (h1K' h)).2).1 rfl
        have h2 : x ∉ P₂ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (h2K' h)).2).1 rfl
        simp [h1, h2]
      · by_cases hxb : x = b
        · subst hxb
          have h1 : x ∉ P₁ := fun h => (Finset.mem_erase.mp (h1K' h)).1 rfl
          have h2 : x ∉ P₂ := fun h => (Finset.mem_erase.mp (h2K' h)).1 rfl
          simp [h1, h2]
        · simpa [hxa, hxb] using hiff
    · intro Q hQ
      obtain ⟨hQrt, heQ⟩ := Finset.mem_filter.mp hQ
      obtain ⟨hQk4, hQsub⟩ := Finset.mem_filter.mp hQrt
      obtain ⟨_, hQ4⟩ := mem_k4Finset.mp hQk4
      obtain ⟨_, haQ, hbQ⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heQ)
      let P := (Q.erase a).erase b
      have hPK' : P ⊆ K' := by
        intro x hx
        have hxb := (Finset.mem_erase.mp hx).1
        have hxa := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxQ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hQsub hxQ⟩⟩
      have hP2 : P.card = 2 := by
        have hb' : b ∈ Q.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbQ⟩
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem haQ]; omega
      refine ⟨P, Finset.mem_powersetCard.mpr ⟨hPK', hP2⟩, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase, P]
      constructor
      · rintro (rfl | rfl | ⟨_, _, hxQ⟩) <;> assumption
      · intro hxQ; by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxb : x = b
          · exact Or.inr (Or.inl hxb)
          · exact Or.inr (Or.inr ⟨hxb, hxa, hxQ⟩)
  -- Incidence counts for a spoke `s(a, z)` (`a ∈ K, z ∈ O`).
  have hSpoke_Tsp : ∀ a z : V, a ∈ K → z ∈ O →
      (Tsp.filter (fun T => s(a, z) ∈ cliqueEdgeFinset T)).card = k - 1 := by
    intro a z haK hzO
    have hzK : z ∉ K := mem_outVerts.mp hzO
    have haz : a ≠ z := fun h => hzK (h ▸ haK)
    rw [← Finset.card_erase_of_mem haK]
    refine Finset.card_bij (fun b _ => ({a, b, z} : Finset V)) ?_ ?_ ?_ |>.symm
    · intro b hb
      obtain ⟨hba, hbK⟩ := Finset.mem_erase.mp hb
      have hzb : z ≠ b := fun h => hzK (h ▸ hbK)
      have hcl : S.IsClique (({a, b, z} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact ⟨hxy, Or.inl haK⟩
        · exact ⟨hxy, Or.inl haK⟩
        · exact ⟨hxy, Or.inl hbK⟩
        · exact (hxy rfl).elim
        · exact ⟨hxy, Or.inl hbK⟩
        · exact ⟨hxy, Or.inr haK⟩
        · exact ⟨hxy, Or.inr hbK⟩
        · exact (hxy rfl).elim
      have hcard3 : ({a, b, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hzb.symm]
        · simp [hba.symm, haz]
      have hinter : (({a, b, z} : Finset V) ∩ K) = {a, b} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hwK⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hzK hwK).elim
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, haK⟩
          · exact ⟨Or.inr (Or.inl rfl), hbK⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_triFinset.mpr ⟨hcl, hcard3⟩, ?_⟩,
        mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨haz, by simp, by simp⟩)⟩
      rw [hinter, Finset.card_pair hba.symm]
    · intro b₁ hb₁ b₂ hb₂ heq
      obtain ⟨hb₁a, hb₁K⟩ := Finset.mem_erase.mp hb₁
      have hmem : b₁ ∈ ({a, b₂, z} : Finset V) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact (hb₁a h).elim
      · exact h
      · exact (hzK (h ▸ hb₁K)).elim
    · intro T hT
      obtain ⟨hTsp, heT⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTtri, hTK2⟩ := Finset.mem_filter.mp hTsp
      obtain ⟨_, hT3⟩ := mem_triFinset.mp hTtri
      obtain ⟨_, haT, hzT⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heT)
      have hrem : ((T ∩ K).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨haT, haK⟩), hTK2]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hrem
      have hb_mem : b ∈ (T ∩ K).erase a := hb_eq ▸ Finset.mem_singleton_self b
      obtain ⟨hba, hbI⟩ := Finset.mem_erase.mp hb_mem
      obtain ⟨hbT, hbK⟩ := Finset.mem_inter.mp hbI
      refine ⟨b, Finset.mem_erase.mpr ⟨hba, hbK⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · have hzb : z ≠ b := fun h => hzK (h ▸ hbK)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hT3]
        · simp [hzb.symm]
        · simp [hba.symm, haz]
  have hSpoke_Ksp : ∀ a z : V, a ∈ K → z ∈ O →
      (Ksp.filter (fun Q => s(a, z) ∈ cliqueEdgeFinset Q)).card = (k - 1).choose 2 := by
    intro a z haK hzO
    have hzK : z ∉ K := mem_outVerts.mp hzO
    have haz : a ≠ z := fun h => hzK (h ▸ haK)
    rw [← Finset.card_erase_of_mem haK, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun P _ => insert a (insert z P)) ?_ ?_ ?_ |>.symm
    · intro P hP
      obtain ⟨hPK, hP2⟩ := Finset.mem_powersetCard.mp hP
      have haP : a ∉ P := fun h => (Finset.mem_erase.mp (hPK h)).1 rfl
      have hzP : z ∉ P := fun h => hzK (Finset.mem_erase.mp (hPK h)).2
      have hcl : S.IsClique ((insert a (insert z P) : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | rfl | hx
        · exact ⟨hxy, Or.inl haK⟩
        · rcases hy with rfl | rfl | hy
          · exact ⟨hxy, Or.inr haK⟩
          · exact (hxy rfl).elim
          · exact ⟨hxy, Or.inr (Finset.mem_erase.mp (hPK hy)).2⟩
        · exact ⟨hxy, Or.inl (Finset.mem_erase.mp (hPK hx)).2⟩
      have hcard4 : (insert a (insert z P)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [haz, haP]), Finset.card_insert_of_notMem hzP, hP2]
      have hinter : (insert a (insert z P)) ∩ K = insert a P := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | rfl | hw, hwK⟩
          · exact Or.inl rfl
          · exact (hzK hwK).elim
          · exact Or.inr hw
        · rintro (rfl | hw)
          · exact ⟨Or.inl rfl, haK⟩
          · exact ⟨Or.inr (Or.inr hw), (Finset.mem_erase.mp (hPK hw)).2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_k4Finset.mpr ⟨hcl, hcard4⟩, ?_⟩,
        mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨haz, by simp, by simp⟩)⟩
      rw [hinter, Finset.card_insert_of_notMem haP, hP2]
    · intro P₁ h₁ P₂ h₂ heq
      have h1K := (Finset.mem_powersetCard.mp h₁).1
      have h2K := (Finset.mem_powersetCard.mp h₂).1
      ext x
      have hiff : x ∈ insert a (insert z P₁) ↔ x ∈ insert a (insert z P₂) := by rw [heq]
      by_cases hxa : x = a
      · subst hxa
        have h1 : x ∉ P₁ := fun h => (Finset.mem_erase.mp (h1K h)).1 rfl
        have h2 : x ∉ P₂ := fun h => (Finset.mem_erase.mp (h2K h)).1 rfl
        simp [h1, h2]
      · by_cases hxz : x = z
        · subst hxz
          have h1 : x ∉ P₁ := fun h => hzK (Finset.mem_erase.mp (h1K h)).2
          have h2 : x ∉ P₂ := fun h => hzK (Finset.mem_erase.mp (h2K h)).2
          simp [h1, h2]
        · simpa [hxa, hxz] using hiff
    · intro Q hQ
      obtain ⟨hQsp, heQ⟩ := Finset.mem_filter.mp hQ
      obtain ⟨hQk4, hQK3⟩ := Finset.mem_filter.mp hQsp
      obtain ⟨_, hQ4⟩ := mem_k4Finset.mp hQk4
      obtain ⟨_, haQ, hzQ⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heQ)
      let P := (Q ∩ K).erase a
      have hPK : P ⊆ K.erase a := fun x hx =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2⟩
      have hP2 : P.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨haQ, haK⟩), hQK3]
      refine ⟨P, Finset.mem_powersetCard.mpr ⟨hPK, hP2⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact haQ
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hzQ
          · exact (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).1
      · have haP : a ∉ P := Finset.notMem_erase a _
        have hzP : z ∉ P := fun h => hzK (Finset.mem_erase.mp (hPK h)).2
        rw [Finset.card_insert_of_notMem (by simp [haz, haP]), Finset.card_insert_of_notMem hzP, hP2, hQ4]
  have hSpoke_Krt : ∀ a z : V, a ∈ K → z ∈ O →
      (Krt.filter (fun Q => s(a, z) ∈ cliqueEdgeFinset Q)).card = 0 := by
    intro a z _ hzO
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro Q hQ heQ
    have hsub := (Finset.mem_filter.mp hQ).2
    have hzQ := (edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heQ)).2.2
    exact (mem_outVerts.mp hzO) (hsub hzQ)
  -- Double-count cardinalities of `Tsp`, `Ksp`, `Krt` via `cliqueEdgeFinset K`!
  have hTsp_card : Tsp.card = k.choose 2 * ℓ := by
    have h1 : ∑ e ∈ cliqueEdgeFinset K, (Tsp.filter (fun T => e ∈ cliqueEdgeFinset T)).card =
        k.choose 2 * ℓ := by
      have heach : ∀ e ∈ cliqueEdgeFinset K,
          (Tsp.filter (fun T => e ∈ cliqueEdgeFinset T)).card = ℓ := by
        intro e he
        rw [mem_cliqueEdgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨hab, haK, hbK⟩ := edgeInClique_mk.mp he
          exact hKedge_Tsp a b haK hbK hab
      rw [Finset.sum_congr rfl heach, Finset.sum_const, cliqueEdgeFinset_card, smul_eq_mul]
    have h2 : ∑ e ∈ cliqueEdgeFinset K, (Tsp.filter (fun T => e ∈ cliqueEdgeFinset T)).card =
        ∑ T ∈ Tsp, ((cliqueEdgeFinset K).filter (fun e => e ∈ cliqueEdgeFinset T)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have h3 : ∀ T ∈ Tsp, ((cliqueEdgeFinset K).filter (fun e => e ∈ cliqueEdgeFinset T)).card = 1 := by
      intro T hT
      have hEq : (cliqueEdgeFinset K).filter (fun e => e ∈ cliqueEdgeFinset T) =
          cliqueEdgeFinset (T ∩ K) := by
        ext e; simp only [Finset.mem_filter, mem_cliqueEdgeFinset]
        induction e using Sym2.ind with
        | _ a b => simp only [edgeInClique_mk, Finset.mem_inter]; tauto
      rw [hEq, cliqueEdgeFinset_card, (Finset.mem_filter.mp hT).2]; decide
    rw [h2, Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1
  have hKsp_card : 3 * Ksp.card = k.choose 2 * ((k - 2) * ℓ) := by
    have h1 : ∑ e ∈ cliqueEdgeFinset K, (Ksp.filter (fun Q => e ∈ cliqueEdgeFinset Q)).card =
        k.choose 2 * ((k - 2) * ℓ) := by
      have heach : ∀ e ∈ cliqueEdgeFinset K,
          (Ksp.filter (fun Q => e ∈ cliqueEdgeFinset Q)).card = (k - 2) * ℓ := by
        intro e he
        rw [mem_cliqueEdgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨hab, haK, hbK⟩ := edgeInClique_mk.mp he
          exact hKedge_Ksp a b haK hbK hab
      rw [Finset.sum_congr rfl heach, Finset.sum_const, cliqueEdgeFinset_card, smul_eq_mul]
    have h2 : ∑ e ∈ cliqueEdgeFinset K, (Ksp.filter (fun Q => e ∈ cliqueEdgeFinset Q)).card =
        ∑ Q ∈ Ksp, ((cliqueEdgeFinset K).filter (fun e => e ∈ cliqueEdgeFinset Q)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have h3 : ∀ Q ∈ Ksp, ((cliqueEdgeFinset K).filter (fun e => e ∈ cliqueEdgeFinset Q)).card = 3 := by
      intro Q hQ
      have hEq : (cliqueEdgeFinset K).filter (fun e => e ∈ cliqueEdgeFinset Q) =
          cliqueEdgeFinset (Q ∩ K) := by
        ext e; simp only [Finset.mem_filter, mem_cliqueEdgeFinset]
        induction e using Sym2.ind with
        | _ a b => simp only [edgeInClique_mk, Finset.mem_inter]; tauto
      rw [hEq, cliqueEdgeFinset_card, (Finset.mem_filter.mp hQ).2]; decide
    rw [h2, Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have hKrt_card : 6 * Krt.card = k.choose 2 * (k - 2).choose 2 := by
    have h1 : ∑ e ∈ cliqueEdgeFinset K, (Krt.filter (fun Q => e ∈ cliqueEdgeFinset Q)).card =
        k.choose 2 * (k - 2).choose 2 := by
      have heach : ∀ e ∈ cliqueEdgeFinset K,
          (Krt.filter (fun Q => e ∈ cliqueEdgeFinset Q)).card = (k - 2).choose 2 := by
        intro e he
        rw [mem_cliqueEdgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨hab, haK, hbK⟩ := edgeInClique_mk.mp he
          exact hKedge_Krt a b haK hbK hab
      rw [Finset.sum_congr rfl heach, Finset.sum_const, cliqueEdgeFinset_card, smul_eq_mul]
    have h2 : ∑ e ∈ cliqueEdgeFinset K, (Krt.filter (fun Q => e ∈ cliqueEdgeFinset Q)).card =
        ∑ Q ∈ Krt, ((cliqueEdgeFinset K).filter (fun e => e ∈ cliqueEdgeFinset Q)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have h3 : ∀ Q ∈ Krt, ((cliqueEdgeFinset K).filter (fun e => e ∈ cliqueEdgeFinset Q)).card = 6 := by
      intro Q hQ
      have hEq : (cliqueEdgeFinset K).filter (fun e => e ∈ cliqueEdgeFinset Q) = cliqueEdgeFinset Q := by
        ext e; simp only [Finset.mem_filter, mem_cliqueEdgeFinset, and_iff_right_iff_imp]
        induction e using Sym2.ind with
        | _ a b =>
          intro h; obtain ⟨hab, haQ, hbQ⟩ := edgeInClique_mk.mp h
          have hsub := (Finset.mem_filter.mp hQ).2
          exact edgeInClique_mk.mpr ⟨hab, hsub haQ, hsub hbQ⟩
      rw [hEq, cliqueEdgeFinset_card, (mem_k4Finset.mp (Finset.mem_filter.mp hQ).1).2]; decide
    rw [h2, Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    exact h1
  -- Master helper: given nonnegative weights `(xsp, zsp, zrt)` satisfying the `K`-edge and spoke
  -- load bounds, bound `W4Frac S` from below!
  have hprimal_template : ∀ xsp zsp zrt : ℝ,
      0 ≤ xsp → 0 ≤ zsp → 0 ≤ zrt →
      (ℓ : ℝ) * xsp + ((k - 2 : ℕ) : ℝ) * (ℓ : ℝ) * zsp + ((k - 2).choose 2 : ℝ) * zrt ≤ 1 →
      ((k - 1 : ℕ) : ℝ) * xsp + ((k - 1).choose 2 : ℝ) * zsp ≤ 1 →
      2 * (Tsp.card : ℝ) * xsp + 5 * ((Ksp.card : ℝ) * zsp + (Krt.card : ℝ) * zrt) ≤ W4Frac S := by
    intro xsp zsp zrt hx0 hzs0 hzr0 hKload hSload
    let x : Finset V → ℝ := fun T => if T ∈ Tsp then xsp else 0
    let z : Finset V → ℝ := fun Q => if Q ∈ Ksp then zsp else if Q ∈ Krt then zrt else 0
    have hfeas : IsPrimalFeas S x z := by
      refine ⟨fun T => by dsimp [x]; split_ifs <;> linarith,
        fun T hT => by dsimp [x]; rw [if_neg (fun h => hT (Finset.mem_filter.mp h).1)],
        fun Q => by dsimp [z]; split_ifs <;> linarith,
        fun Q hQ => by
          dsimp [z]
          rw [if_neg (fun h => hQ (Finset.mem_filter.mp h).1),
              if_neg (fun h => hQ (Finset.mem_filter.mp h).1)],
        fun e he => ?_⟩
      have hTsum : ∑ T ∈ (triFinset S).filter (fun T => e ∈ cliqueEdgeFinset T), x T =
          ((Tsp.filter (fun T => e ∈ cliqueEdgeFinset T)).card : ℝ) * xsp := by
        dsimp only [x]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hEq : ((triFinset S).filter (fun T => e ∈ cliqueEdgeFinset T)).filter (fun T => T ∈ Tsp) =
            Tsp.filter (fun T => e ∈ cliqueEdgeFinset T) := by
          ext T; simp only [Finset.mem_filter, Tsp]; tauto
        rw [hEq]
      have hKsum : ∑ Q ∈ (k4Finset S).filter (fun Q => e ∈ cliqueEdgeFinset Q), z Q =
          ((Ksp.filter (fun Q => e ∈ cliqueEdgeFinset Q)).card : ℝ) * zsp +
          ((Krt.filter (fun Q => e ∈ cliqueEdgeFinset Q)).card : ℝ) * zrt := by
        have hsplit : ∀ Q, z Q = (if Q ∈ Ksp then zsp else 0) + (if Q ∈ Krt then zrt else 0) := by
          intro Q; dsimp only [z]
          by_cases h1 : Q ∈ Ksp
          · have h2 : Q ∉ Krt := Finset.disjoint_left.mp hKsp_disj_Krt h1
            simp [h1, h2]
          · simp [h1]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hEq1 : ((k4Finset S).filter (fun Q => e ∈ cliqueEdgeFinset Q)).filter (fun Q => Q ∈ Ksp) =
            Ksp.filter (fun Q => e ∈ cliqueEdgeFinset Q) := by
          ext Q; simp only [Finset.mem_filter, Ksp]; tauto
        have hEq2 : ((k4Finset S).filter (fun Q => e ∈ cliqueEdgeFinset Q)).filter (fun Q => Q ∈ Krt) =
            Krt.filter (fun Q => e ∈ cliqueEdgeFinset Q) := by
          ext Q; simp only [Finset.mem_filter, Krt]; tauto
        rw [hEq1, hEq2]
      rw [hTsum, hKsum]
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hab, hor⟩ := S.mem_edgeFinset.mp he
        by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
        · rw [hKedge_Tsp a b haK hbK hab, hKedge_Ksp a b haK hbK hab, hKedge_Krt a b haK hbK hab]
          push_cast; linarith
        · have hbO : b ∈ O := mem_outVerts.mpr hbK
          rw [hSpoke_Tsp a b haK hbO, hSpoke_Ksp a b haK hbO, hSpoke_Krt a b haK hbO]
          push_cast; linarith
        · have haO : a ∈ O := mem_outVerts.mpr haK
          rw [Sym2.eq_swap, hSpoke_Tsp b a hbK haO, hSpoke_Ksp b a hbK haO, hSpoke_Krt b a hbK haO]
          push_cast; linarith
        · rcases hor with h | h
          · exact (haK h).elim
          · exact (hbK h).elim
    have hobj : primalObj S x z =
        2 * (Tsp.card : ℝ) * xsp + 5 * ((Ksp.card : ℝ) * zsp + (Krt.card : ℝ) * zrt) := by
      unfold primalObj
      have h1 : ∑ T ∈ triFinset S, x T = (Tsp.card : ℝ) * xsp := by
        dsimp only [x]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hEq : (triFinset S).filter (fun T => T ∈ Tsp) = Tsp := by
          ext T; simp only [Finset.mem_filter, Tsp]; tauto
        rw [hEq]
      have h2 : ∑ Q ∈ k4Finset S, z Q = (Ksp.card : ℝ) * zsp + (Krt.card : ℝ) * zrt := by
        have hsplit : ∀ Q, z Q = (if Q ∈ Ksp then zsp else 0) + (if Q ∈ Krt then zrt else 0) := by
          intro Q; dsimp only [z]
          by_cases h1 : Q ∈ Ksp
          · have h2 : Q ∉ Krt := Finset.disjoint_left.mp hKsp_disj_Krt h1
            simp [h1, h2]
          · simp [h1]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hEq1 : (k4Finset S).filter (fun Q => Q ∈ Ksp) = Ksp := by
          ext Q; simp only [Finset.mem_filter, Ksp]; tauto
        have hEq2 : (k4Finset S).filter (fun Q => Q ∈ Krt) = Krt := by
          ext Q; simp only [Finset.mem_filter, Krt]; tauto
        rw [hEq1, hEq2]
      rw [h1, h2]; ring
    rw [← hobj]
    exact primalObj_le_W4Frac hfeas
  -- Cast basic identities to `ℝ`.
  have hk_ge4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
  have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hk_ch2 : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hnat : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact even_iff_two_dvd.mp (Nat.even_mul_pred_self k)
    have hR : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hk1_cast] at hR; linarith
  have hk1_ch2 : ((k - 1).choose 2 : ℝ) = ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 := by
    have hnat : 2 * (k - 1).choose 2 = (k - 1) * (k - 2) := by
      have hsub : k - 1 - 1 = k - 2 := by omega
      rw [Nat.choose_two_right, ← hsub, Nat.mul_div_cancel']
      exact even_iff_two_dvd.mp (Nat.even_mul_pred_self (k - 1))
    have hR : (2 : ℝ) * ((k - 1).choose 2 : ℝ) = ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hk1_cast, hk2_cast] at hR; linarith
  have hk2_ch2 : ((k - 2).choose 2 : ℝ) = ((k : ℝ) - 2) * ((k : ℝ) - 3) / 2 := by
    have hnat : 2 * (k - 2).choose 2 = (k - 2) * (k - 3) := by
      have hsub : k - 2 - 1 = k - 3 := by omega
      rw [Nat.choose_two_right, ← hsub, Nat.mul_div_cancel']
      exact even_iff_two_dvd.mp (Nat.even_mul_pred_self (k - 2))
    have hR : (2 : ℝ) * ((k - 2).choose 2 : ℝ) = ((k - 2 : ℕ) : ℝ) * ((k - 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hk2_cast, Nat.cast_sub (by omega : 3 ≤ k)] at hR; push_cast at hR; linarith
  have hTspR : (Tsp.card : ℝ) = (k.choose 2 : ℝ) * (ℓ : ℝ) := by exact_mod_cast hTsp_card
  have hKspR : 3 * (Ksp.card : ℝ) = (k.choose 2 : ℝ) * (((k - 2 : ℕ) : ℝ) * (ℓ : ℝ)) := by exact_mod_cast hKsp_card
  have hKrtR : 6 * (Krt.card : ℝ) = (k.choose 2 : ℝ) * ((k - 2).choose 2 : ℝ) := by exact_mod_cast hKrt_card
  have hedgeR : (S.edgeFinset.card : ℝ) = (k.choose 2 : ℝ) + (k : ℝ) * (ℓ : ℝ) := by exact_mod_cast hedge_card
  -- Split into the 3 exact regimes!
  by_cases hreg1 : k - 1 ≤ ℓ
  · -- Regime 1 (`ℓ ≥ k - 1`): pure spoke-triangles `xsp = 1 / ℓ`.
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hreg1R : (k : ℝ) - 1 ≤ (ℓ : ℝ) := by
      rw [← hk1_cast]; exact_mod_cast hreg1
    have hW := hprimal_template (1 / (ℓ : ℝ)) 0 0 (by positivity) le_rfl le_rfl
      (by field_simp [ne_of_gt hℓ_pos]; linarith)
      (by rw [hk1_cast]; field_simp [ne_of_gt hℓ_pos]; linarith)
    have hval : 2 * (Tsp.card : ℝ) * (1 / (ℓ : ℝ)) + 5 * ((Ksp.card : ℝ) * 0 + (Krt.card : ℝ) * 0) =
        2 * (k.choose 2 : ℝ) := by
      rw [hTspR]; field_simp [ne_of_gt hℓ_pos]; ring
    rw [hval] at hW
    have hPhi : Phi S ≤ (k : ℝ) * (ℓ : ℝ) - (k.choose 2 : ℝ) := by
      unfold Phi; linarith
    exact le_trans hPhi (le_max_left _ _)
  · by_cases hreg2 : k - 1 ≤ 2 * ℓ
    · -- Regime 2 (`(k - 1) / 2 ≤ ℓ < k - 1`): spoke-triangles + spoke-`K_4`s!
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
      have hreg2_lo : (k : ℝ) - 1 ≤ 2 * (ℓ : ℝ) := by
        have : ((k - 1 : ℕ) : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast hreg2
        rw [hk1_cast, Nat.cast_mul, Nat.cast_ofNat] at this; exact this
      have hreg2_hi : (ℓ : ℝ) ≤ (k : ℝ) - 1 := by
        have : ℓ ≤ k - 1 := by omega
        rw [← hk1_cast]; exact_mod_cast this
      let xsp : ℝ := (2 * (ℓ : ℝ) - ((k : ℝ) - 1)) / (((k : ℝ) - 1) * (ℓ : ℝ))
      let zsp : ℝ := 2 * (((k : ℝ) - 1) - (ℓ : ℝ)) / (((k : ℝ) - 1) * ((k : ℝ) - 2) * (ℓ : ℝ))
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
      have hk2_ne : (k : ℝ) - 2 ≠ 0 := by linarith
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓ_pos
      have hxsp_nn : 0 ≤ xsp := div_nonneg (by linarith) (by nlinarith)
      have hzsp_nn : 0 ≤ zsp := div_nonneg (by linarith) (by nlinarith)
      have hKl : (ℓ : ℝ) * xsp + ((k - 2 : ℕ) : ℝ) * (ℓ : ℝ) * zsp + ((k - 2).choose 2 : ℝ) * 0 ≤ 1 := by
        rw [hk2_cast]; dsimp only [xsp, zsp]
        have heq : (ℓ : ℝ) * ((2 * (ℓ : ℝ) - ((k : ℝ) - 1)) / (((k : ℝ) - 1) * (ℓ : ℝ))) +
            ((k : ℝ) - 2) * (ℓ : ℝ) * (2 * (((k : ℝ) - 1) - (ℓ : ℝ)) / (((k : ℝ) - 1) * ((k : ℝ) - 2) * (ℓ : ℝ))) +
            ((k - 2).choose 2 : ℝ) * 0 = 1 := by
          field_simp [hk1_ne, hk2_ne, hℓ_ne]; ring
        linarith
      have hSl : ((k - 1 : ℕ) : ℝ) * xsp + ((k - 1).choose 2 : ℝ) * zsp ≤ 1 := by
        rw [hk1_cast, hk1_ch2]; dsimp only [xsp, zsp]
        have heq : ((k : ℝ) - 1) * ((2 * (ℓ : ℝ) - ((k : ℝ) - 1)) / (((k : ℝ) - 1) * (ℓ : ℝ))) +
            ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 *
              (2 * (((k : ℝ) - 1) - (ℓ : ℝ)) / (((k : ℝ) - 1) * ((k : ℝ) - 2) * (ℓ : ℝ))) = 1 := by
          field_simp [hk1_ne, hk2_ne, hℓ_ne]; ring
        linarith
      have hW := hprimal_template xsp zsp 0 hxsp_nn hzsp_nn le_rfl hKl hSl
      have hval : 2 * (Tsp.card : ℝ) * xsp + 5 * ((Ksp.card : ℝ) * zsp + (Krt.card : ℝ) * 0) =
          ((k : ℝ) * (ℓ : ℝ) + 4 * (k.choose 2 : ℝ)) / 3 := by
        have hKsp_eq : (Ksp.card : ℝ) = (k.choose 2 : ℝ) * (((k : ℝ) - 2) * (ℓ : ℝ)) / 3 := by
          rw [hk2_cast] at hKspR; linarith
        rw [hTspR, hKsp_eq, hk_ch2]
        dsimp only [xsp, zsp]
        field_simp [hk1_ne, hk2_ne, hℓ_ne]
        ring
      rw [hval] at hW
      have hPhi : Phi S ≤ (2 * ((k : ℝ) * (ℓ : ℝ)) - (k.choose 2 : ℝ)) / 3 := by
        unfold Phi; linarith
      exact le_trans hPhi (le_trans (le_max_left _ _) (le_max_right _ _))
    · -- Regime 3 (`2 * ℓ < k - 1`, including `ℓ = 0`): spoke-`K_4`s + root-`K_4`s!
      have hreg3 : 2 * (ℓ : ℝ) ≤ (k : ℝ) - 1 := by
        have : 2 * ℓ ≤ k - 1 := by omega
        have hR : ((2 * ℓ : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [hk1_cast, Nat.cast_mul, Nat.cast_ofNat] at hR; exact hR
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
      have hk2_ne : (k : ℝ) - 2 ≠ 0 := by linarith
      have hk3_ne : (k : ℝ) - 3 ≠ 0 := by linarith
      have hk1ch_pos : (0 : ℝ) < ((k - 1).choose 2 : ℝ) := by rw [hk1_ch2]; nlinarith
      have hk2ch_pos : (0 : ℝ) < ((k - 2).choose 2 : ℝ) := by rw [hk2_ch2]; nlinarith
      let zsp : ℝ := 1 / ((k - 1).choose 2 : ℝ)
      let zrt : ℝ := (1 - 2 * (ℓ : ℝ) / ((k : ℝ) - 1)) / ((k - 2).choose 2 : ℝ)
      have hzsp_nn : 0 ≤ zsp := div_nonneg (by norm_num) (le_of_lt hk1ch_pos)
      have hzrt_nn : 0 ≤ zrt := by
        apply div_nonneg _ (le_of_lt hk2ch_pos)
        have : 2 * (ℓ : ℝ) / ((k : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr hreg3
        linarith
      have hKl : (ℓ : ℝ) * 0 + ((k - 2 : ℕ) : ℝ) * (ℓ : ℝ) * zsp + ((k - 2).choose 2 : ℝ) * zrt ≤ 1 := by
        rw [hk2_cast]; dsimp only [zsp, zrt]
        rw [hk1_ch2, hk2_ch2]
        have heq : (ℓ : ℝ) * 0 + ((k : ℝ) - 2) * (ℓ : ℝ) * (1 / (((k : ℝ) - 1) * ((k : ℝ) - 2) / 2)) +
            ((k : ℝ) - 2) * ((k : ℝ) - 3) / 2 *
              ((1 - 2 * (ℓ : ℝ) / ((k : ℝ) - 1)) / (((k : ℝ) - 2) * ((k : ℝ) - 3) / 2)) = 1 := by
          field_simp [hk1_ne, hk2_ne, hk3_ne]; ring
        linarith
      have hSl : ((k - 1 : ℕ) : ℝ) * 0 + ((k - 1).choose 2 : ℝ) * zsp ≤ 1 := by
        dsimp only [zsp]; field_simp [ne_of_gt hk1ch_pos]; linarith
      have hW := hprimal_template 0 zsp zrt le_rfl hzsp_nn hzrt_nn hKl hSl
      have hval : 2 * (Tsp.card : ℝ) * 0 + 5 * ((Ksp.card : ℝ) * zsp + (Krt.card : ℝ) * zrt) =
          5 * ((k : ℝ) * (ℓ : ℝ) + (k.choose 2 : ℝ)) / 6 := by
        have hKsp_eq : (Ksp.card : ℝ) = (k.choose 2 : ℝ) * (((k : ℝ) - 2) * (ℓ : ℝ)) / 3 := by
          rw [hk2_cast] at hKspR; linarith
        have hKrt_eq : (Krt.card : ℝ) = (k.choose 2 : ℝ) * ((k - 2).choose 2 : ℝ) / 6 := by
          linarith
        rw [hKsp_eq, hKrt_eq, hk_ch2]
        dsimp only [zsp, zrt]
        rw [hk1_ch2, hk2_ch2]
        field_simp [hk1_ne, hk2_ne, hk3_ne]
        ring
      rw [hval] at hW
      have hPhi : Phi S ≤ ((k : ℝ) * (ℓ : ℝ) + (k.choose 2 : ℝ)) / 6 := by
        unfold Phi; linarith
      exact le_trans hPhi (le_trans (le_max_right _ _) (le_max_right _ _))

/-- **Terminal Stability (`lem:terminal-stability`):**
If `n ≥ 100` and a complete-split graph `S = completeSplitGraph K` satisfies
`Phi S ≥ n^2/6 - η n^2`, then setting `𝒟 = Q n - Phi S`, we have `0 ≤ 𝒟` and
`distSp S ≤ n * √(2 * 𝒟 / 3) + n`. -/
lemma terminal_stability (K : Finset V) (hn : 100 ≤ Fintype.card V)
    (hPhi : (Fintype.card V : ℝ) ^ 2 / 6 - eta * (Fintype.card V : ℝ) ^ 2 ≤ Phi (completeSplitGraph K)) :
    0 ≤ Q (Fintype.card V) - Phi (completeSplitGraph K) ∧
    (distSp (completeSplitGraph K) : ℝ) ≤
      (Fintype.card V : ℝ) * Real.sqrt (2 * (Q (Fintype.card V) - Phi (completeSplitGraph K)) / 3) +
      (Fintype.card V : ℝ) := by
  classical
  let n := Fintype.card V
  let k := K.card
  let ℓ := (outVerts K).card
  have hk_le_n : k ≤ n := Finset.card_le_univ K
  have hℓ_eq : ℓ = n - k := card_outVerts K
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hPhi_gt : (n : ℝ) ^ 2 / 6 - (n : ℝ) ^ 2 / 40 < Phi (completeSplitGraph K) := by
    unfold eta at hPhi; nlinarith
  -- Rule out `k ≤ 3`: then `Phi S ≤ e(S) ≤ 3n < n^2/6 - n^2/40`.
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have hk3 : k ≤ 3 := by omega
    have hedge : (completeSplitGraph K).edgeFinset.card ≤ 3 * n := by
      rw [completeSplitGraph_edgeFinset_card]
      have hch : k.choose 2 ≤ 3 * k := by interval_cases k <;> decide
      have : k * (n - k) ≤ 3 * (n - k) := Nat.mul_le_mul_right _ hk3
      change k.choose 2 + k * (n - k) ≤ 3 * n
      omega
    have hPhi_le_e : Phi (completeSplitGraph K) ≤ ((completeSplitGraph K).edgeFinset.card : ℝ) := by
      unfold Phi; linarith [W4Frac_nonneg (completeSplitGraph K)]
    have hedgeR : ((completeSplitGraph K).edgeFinset.card : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hedge
    nlinarith
  -- Apply `completeSplitGraph_Phi_le` and rule out branches 2 and 3.
  have hmax := completeSplitGraph_Phi_le K hk4
  have hℓR : (ℓ : ℝ) = (n : ℝ) - (k : ℝ) := by rw [hℓ_eq, Nat.cast_sub hk_le_n]
  have hk_ch2 : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hnat : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact even_iff_two_dvd.mp (Nat.even_mul_pred_self k)
    have hR : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hR; linarith
  have hbr2 : (2 * ((k : ℝ) * (ℓ : ℝ)) - (k.choose 2 : ℝ)) / 3 ≤ (n : ℝ) ^ 2 / 6 - (n : ℝ) ^ 2 / 40 := by
    rw [hℓR, hk_ch2]
    have hsq : 0 ≤ (5 * (k : ℝ) - 2 * (n : ℝ) - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hbr3 : ((k : ℝ) * (ℓ : ℝ) + (k.choose 2 : ℝ)) / 6 ≤ (n : ℝ) ^ 2 / 6 - (n : ℝ) ^ 2 / 40 := by
    rw [hℓR, hk_ch2]
    have hsq : 0 ≤ ((n : ℝ) - (k : ℝ)) ^ 2 := sq_nonneg _
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
      linarith
    nlinarith
  -- Therefore branch 1 MUST hold: `Phi S ≤ kℓ - C(k, 2)`.
  have hbr1 : Phi (completeSplitGraph K) ≤ (k : ℝ) * (ℓ : ℝ) - (k.choose 2 : ℝ) := by
    have h23 : max ((2 * ((k : ℝ) * (ℓ : ℝ)) - (k.choose 2 : ℝ)) / 3)
        (((k : ℝ) * (ℓ : ℝ) + (k.choose 2 : ℝ)) / 6) ≤ (n : ℝ) ^ 2 / 6 - (n : ℝ) ^ 2 / 40 :=
      max_le hbr2 hbr3
    rcases le_max_iff.mp hmax with h | h
    · exact h
    · linarith
  let 𝒟 := Q n - Phi (completeSplitGraph K)
  have hsq := Q_sub_split_eq hk_le_n
  have hmul : ((k * (n - k) : ℕ) : ℝ) = (k : ℝ) * (ℓ : ℝ) := by rw [hℓ_eq, Nat.cast_mul]
  have h𝒟_ge : (6 * (k : ℝ) - 2 * (n : ℝ) - 1) ^ 2 / 24 ≤ 𝒟 := by
    dsimp only [𝒟]; linarith
  have h𝒟_nn : 0 ≤ 𝒟 := le_trans (by positivity) h𝒟_ge
  have hk_dev : |(k : ℝ) - (2 * (n : ℝ) + 1) / 6| ≤ Real.sqrt (2 * 𝒟 / 3) := by
    have hsq_le : ((k : ℝ) - (2 * (n : ℝ) + 1) / 6) ^ 2 ≤ 2 * 𝒟 / 3 := by nlinarith
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs] at this
  have hdist_nat : distSp (completeSplitGraph K) ≤ Int.natAbs ((k : ℤ) - ((n / 3 : ℕ) : ℤ)) * n := by
    by_cases hle : n / 3 ≤ k
    · obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq (s := K) hle
      have h1 := distSp_le (completeSplitGraph K) A₀ hA₀card
      have h2 := editDist_completeSplitGraph_of_subset hA₀sub
      rw [editDist_comm] at h2
      have habs : Int.natAbs ((k : ℤ) - ((n / 3 : ℕ) : ℤ)) = k - n / 3 := by omega
      rw [habs, hA₀card] at *
      exact h1.trans h2
    · have hlt : k ≤ n / 3 := by omega
      have hrem : n / 3 - k ≤ (outVerts K).card := by
        rw [card_outVerts]; have := Nat.div_le_self n 3; omega
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrem
      let A₀ := K ∪ B
      have hdisj : Disjoint K B := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (mem_outVerts.mp (hBsub hx2)) hx1
      have hA₀card : A₀.card = n / 3 := by rw [Finset.card_union_of_disjoint hdisj, hBcard]; omega
      have h1 := distSp_le (completeSplitGraph K) A₀ hA₀card
      have h2 := editDist_completeSplitGraph_of_subset (Finset.subset_union_left : K ⊆ A₀)
      have habs : Int.natAbs ((k : ℤ) - ((n / 3 : ℕ) : ℤ)) = n / 3 - k := by omega
      rw [habs, hA₀card] at *
      exact h1.trans h2
  have habs_eq : (Int.natAbs ((k : ℤ) - ((n / 3 : ℕ) : ℤ)) : ℝ) = |(k : ℝ) - ((n / 3 : ℕ) : ℝ)| := by
    by_cases hle : n / 3 ≤ k
    · have hnat : Int.natAbs ((k : ℤ) - ((n / 3 : ℕ) : ℤ)) = k - n / 3 := by omega
      rw [hnat, Nat.cast_sub hle, abs_of_nonneg]
      have : ((n / 3 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
      linarith
    · have hlt : k ≤ n / 3 := by omega
      have hnat : Int.natAbs ((k : ℤ) - ((n / 3 : ℕ) : ℤ)) = n / 3 - k := by omega
      rw [hnat, Nat.cast_sub hlt, abs_of_nonpos]
      · ring
      · have : (k : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith
  have hdist_R : (distSp (completeSplitGraph K) : ℝ) ≤ |(k : ℝ) - ((n / 3 : ℕ) : ℝ)| * (n : ℝ) := by
    have h1 : (distSp (completeSplitGraph K) : ℝ) ≤
        (Int.natAbs ((k : ℤ) - ((n / 3 : ℕ) : ℤ)) : ℝ) * (n : ℝ) := by exact_mod_cast hdist_nat
    rwa [habs_eq] at h1
  have hfloor_gap : |(2 * (n : ℝ) + 1) / 6 - ((n / 3 : ℕ) : ℝ)| ≤ 1 := by
    have hlo : (n : ℝ) / 3 - 2 / 3 ≤ ((n / 3 : ℕ) : ℝ) := by
      have : n ≤ 3 * (n / 3) + 2 := by omega
      have hR : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast this
      linarith
    have hhi : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by
      have : 3 * (n / 3) ≤ n := by omega
      have hR : 3 * ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htri : |(k : ℝ) - ((n / 3 : ℕ) : ℝ)| ≤ Real.sqrt (2 * 𝒟 / 3) + 1 := by
    have h := abs_add_le ((k : ℝ) - (2 * (n : ℝ) + 1) / 6)
      ((2 * (n : ℝ) + 1) / 6 - ((n / 3 : ℕ) : ℝ))
    have heq : ((k : ℝ) - (2 * (n : ℝ) + 1) / 6) +
        ((2 * (n : ℝ) + 1) / 6 - ((n / 3 : ℕ) : ℝ)) = (k : ℝ) - ((n / 3 : ℕ) : ℝ) := by ring
    rw [heq] at h; linarith
  refine ⟨h𝒟_nn, ?_⟩
  nlinarith

/-- **Global Fixed-Neighbourhood Stability (`thm:global-stability`):**
Every chordal graph `G` of order `n ≥ 10^{32}` satisfying `Phi G ≥ n^2/6 - η n^2` satisfies
`distSp G < ρ n^2 / 2`. -/
theorem global_stability {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsChordal G) (hn : 10 ^ 32 ≤ Fintype.card V)
    (hPhi : (Fintype.card V : ℝ) ^ 2 / 6 - eta * (Fintype.card V : ℝ) ^ 2 ≤ Phi G) :
    (distSp G : ℝ) < rho * (Fintype.card V : ℝ) ^ 2 / 2 := by
  classical
  let n := Fintype.card V
  have hnR : ((10 : ℝ) ^ 32) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨L, seq, hseq0, ⟨K, hseqL⟩, hseq_ch, hseq_step⟩ := fine_monotone_symmetrization G hG
  -- `Phi` is nondecreasing along `seq`.
  have hPhi_mono : ∀ i : Fin (L + 1),
      (n : ℝ) ^ 2 / 6 - eta * (n : ℝ) ^ 2 ≤ @Phi V _ _ (seq i) (Classical.decRel _) := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      have h0 : @Phi V _ _ (seq ⟨0, hi⟩) (Classical.decRel _) = Phi G := by
        have heq : seq ⟨0, hi⟩ = G := hseq0
        generalize_proofs; subst heq; congr 1
      rw [h0]; exact hPhi
    | succ i ih =>
      have hprev := ih (by omega)
      have hst := (hseq_step i (by omega)).1
      linarith
  -- Every graph on the path has deficit `Q n - Phi ≤ 2 * eta * n^2`.
  have hdef_le : ∀ i : Fin (L + 1),
      Q n - @Phi V _ _ (seq i) (Classical.decRel _) ≤ 2 * eta * (n : ℝ) ^ 2 := by
    intro i
    have hi := hPhi_mono i
    unfold Q eta at hi ⊢
    nlinarith
  -- Endpoint `seq L = completeSplitGraph K` has `distSp < rho * n^2 / 4 < rho * n^2 / 2`.
  have hend_dist : (@distSp V _ _ (seq ⟨L, Nat.lt_succ_self L⟩) (Classical.decRel _) : ℝ) <
      rho * (n : ℝ) ^ 2 / 2 := by
    have hPhiL : (n : ℝ) ^ 2 / 6 - eta * (n : ℝ) ^ 2 ≤ Phi (completeSplitGraph K) := by
      have h := hPhi_mono ⟨L, Nat.lt_succ_self L⟩
      rwa [Phi_congr hseqL] at h
    have hts := (terminal_stability K (by omega : 100 ≤ Fintype.card V) hPhiL).2
    have hdefL : Q n - Phi (completeSplitGraph K) ≤ 2 * eta * (n : ℝ) ^ 2 := by
      have h := hdef_le ⟨L, Nat.lt_succ_self L⟩
      rwa [Phi_congr hseqL] at h
    have hsqrt : Real.sqrt (2 * (Q n - Phi (completeSplitGraph K)) / 3) ≤
        2 / (10 : ℝ) ^ 15 * (n : ℝ) := by
      calc Real.sqrt (2 * (Q n - Phi (completeSplitGraph K)) / 3)
          ≤ Real.sqrt ((2 / (10 : ℝ) ^ 15 * (n : ℝ)) ^ 2) := by
            apply Real.sqrt_le_sqrt
            unfold eta at hdefL
            nlinarith
        _ = 2 / (10 : ℝ) ^ 15 * (n : ℝ) := Real.sqrt_sq (by positivity)
    have hlt : (distSp (completeSplitGraph K) : ℝ) < rho * (n : ℝ) ^ 2 / 2 := by
      unfold rho
      nlinarith
    have hcast : (@distSp V _ _ (seq ⟨L, Nat.lt_succ_self L⟩) (Classical.decRel _) : ℝ) =
        (distSp (completeSplitGraph K) : ℝ) := congrArg Nat.cast (distSp_congr hseqL)
    rw [hcast]; exact hlt
  -- First-entry contradiction!
  by_contra hge0
  push Not at hge0
  have hex : ∃ i : ℕ, ∃ hi : i ≤ L,
      (@distSp V _ _ (seq ⟨i, by omega⟩) (Classical.decRel _) : ℝ) < rho * (n : ℝ) ^ 2 / 2 :=
    ⟨L, le_rfl, hend_dist⟩
  let i₀ := Nat.find hex
  have hi₀_spec := Nat.find_spec hex
  rcases hi₀_spec with ⟨hi₀_le, hi₀_lt⟩
  let idx₀ : Fin (L + 1) := ⟨i₀, Nat.lt_succ_of_le hi₀_le⟩
  have hi₀_pos : 0 < i₀ := by
    by_contra h0
    have hi₀0 : i₀ = 0 := by omega
    have hseq_i₀ : seq idx₀ = G := by
      have : idx₀ = 0 := Fin.ext hi₀0
      rw [this]; exact hseq0
    have hsame : (@distSp V _ _ (seq idx₀) (Classical.decRel _) : ℝ) = (distSp G : ℝ) :=
      congrArg Nat.cast (distSp_congr hseq_i₀)
    have hi₀_lt' : (@distSp V _ _ (seq idx₀) (Classical.decRel _) : ℝ) < rho * (n : ℝ) ^ 2 / 2 := hi₀_lt
    rw [hsame] at hi₀_lt'
    linarith
  let idxPrev : Fin (L + 1) := ⟨i₀ - 1, by omega⟩
  have hprev_ge : rho * (n : ℝ) ^ 2 / 2 ≤
      (@distSp V _ _ (seq idxPrev) (Classical.decRel _) : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (by omega : i₀ - 1 < i₀) ⟨by omega, hlt⟩
  -- Step bound: `distSp (seq idxPrev) ≤ distSp (seq idx₀) + editDist ≤ distSp (seq idx₀) + n`.
  have hstep_dist : (@distSp V _ _ (seq idxPrev) (Classical.decRel _) : ℝ) ≤
      (@distSp V _ _ (seq idx₀) (Classical.decRel _) : ℝ) + (n : ℝ) := by
    let Gprev := seq idxPrev
    let Gcurr := seq idx₀
    letI : DecidableRel Gprev.Adj := Classical.decRel _
    letI : DecidableRel Gcurr.Adj := Classical.decRel _
    obtain ⟨A₀, hA₀card, hA₀eq⟩ := exists_distSp_minimizer Gcurr
    have hed := (hseq_step (i₀ - 1) (by omega)).2
    have hidx : (⟨i₀ - 1 + 1, by omega⟩ : Fin (L + 1)) = idx₀ := Fin.ext (by dsimp [idx₀]; omega)
    rw [hidx] at hed
    have htri := editDist_triangle Gprev Gcurr (completeSplitGraph A₀)
    have hle := distSp_le Gprev A₀ hA₀card
    have hnat : distSp Gprev ≤ distSp Gcurr + n := by
      have hed' : editDist Gprev Gcurr ≤ n - 2 := hed
      rw [hA₀eq] at htri; omega
    exact_mod_cast hnat
  have hlower : rho * (n : ℝ) ^ 2 / 2 - (n : ℝ) ≤
      (@distSp V _ _ (seq idx₀) (Classical.decRel _) : ℝ) := by linarith
  -- Apply `local_stability` to `seq idx₀` (which lies inside `rho * n^2`)!
  let Gcurr := seq idx₀
  letI : DecidableRel Gcurr.Adj := Classical.decRel _
  have hdist_in : (distSp Gcurr : ℝ) ≤ rho * (n : ℝ) ^ 2 := by
    have hr_pos : 0 < rho := by unfold rho; positivity
    have hlt : (distSp Gcurr : ℝ) < rho * (n : ℝ) ^ 2 / 2 := hi₀_lt
    nlinarith
  have hloc := (local_stability (hseq_ch idx₀) (by omega : 1000 ≤ Fintype.card V) hdist_in).2
    (Phi Gcurr) (Phi_le_cpLe_three Gcurr)
  have hdef_i₀ : Q n - Phi Gcurr ≤ 2 * eta * (n : ℝ) ^ 2 := hdef_le idx₀
  have hsqrt_i₀ : Real.sqrt (2 * (Q n - Phi Gcurr) / 3) ≤ 2 / (10 : ℝ) ^ 15 * (n : ℝ) := by
    calc Real.sqrt (2 * (Q n - Phi Gcurr) / 3)
        ≤ Real.sqrt ((2 / (10 : ℝ) ^ 15 * (n : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt
          unfold eta at hdef_i₀
          nlinarith
      _ = 2 / (10 : ℝ) ^ 15 * (n : ℝ) := Real.sqrt_sq (by positivity)
  have hupper : (distSp Gcurr : ℝ) < rho * (n : ℝ) ^ 2 / 4 := by
    have h2 := hloc.2
    unfold eta at hdef_i₀
    unfold rho
    nlinarith
  have hgap : rho * (n : ℝ) ^ 2 / 4 < rho * (n : ℝ) ^ 2 / 2 - (n : ℝ) := by
    unfold rho; nlinarith
  have hlower' : rho * (n : ℝ) ^ 2 / 2 - (n : ℝ) ≤ (distSp Gcurr : ℝ) := hlower
  linarith

end GlobalStability

end JSP000098
