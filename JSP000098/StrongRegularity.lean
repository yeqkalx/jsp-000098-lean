import JSP000098.HypergraphMatching
import JSP000098.MixedPacking
import Mathlib.Combinatorics.SimpleGraph.Regularity.Increment
import Mathlib.Data.Nat.ModEq

/-!
# Strong Regularity, Edge-Deletion Stability, Variance Bound, and Orthogonal Latin Squares

This module provides the remaining deterministic infrastructure for the unconditional `{K_3, K_4}`
packing transfer theorem:

1. **`W4Frac_sub_le_five_mul_edge_diff`**: deleting edges from `G` reduces `W4Frac G` by at most
   `5` per deleted edge.
2. **`exists_l0_four_pow_ge`**: elementary bound `100 ≤ 4 ^ k * (c / k ^ 12) ^ 5` for all `k ≥ l₀`.
3. **`strong_regularity`**: unconditional Two-Level / Strong Regularity Lemma proved directly from
   Mathlib's public `SzemerediRegularity.increment`, `card_chunk`, and `energy_increment`.
4. **`edgeDensity_subset_diff_le`** & **`energy_variance_bound`**: trimming subclusters to exact
   size `s` perturbs densities by at most `3 / s`, and the mean squared deviation of subcluster
   densities from coarse cluster densities is bounded by `Q.energy G - P.energy G + 12 / s`.
5. **`latin_k4_coord_inj`**: for odd `m'`, the `m'^2` quadruples
   `(r, t, (r + t) % m', (r + 2 * t) % m')` on `Fin m' × Fin m'` determine `(r, t)` uniquely from
   any two distinct coordinates (two mutually orthogonal Latin squares).
-/

namespace JSP000098

open SimpleGraph Finpartition SzemerediRegularity

/-! ### Part 1: Edge-Deletion Stability for `W4Frac` -/

section EdgeDeletion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `H ≤ G`, then `W4Frac G - W4Frac H ≤ 5 * |E(G) \ E(H)|`. -/
theorem W4Frac_sub_le_five_mul_edge_diff
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) :
    W4Frac G - W4Frac H ≤ 5 * ((G.edgeFinset \ H.edgeFinset).card : ℝ) := by
  obtain ⟨x, z, hfeasG, hobjG⟩ := W4Frac_attained G
  have htri_sub : triFinset H ⊆ triFinset G := by
    intro T hT
    obtain ⟨hclq, hcard⟩ := mem_triFinset.mp hT
    exact mem_triFinset.mpr ⟨hclq.mono hHG, hcard⟩
  have hk4_sub : k4Finset H ⊆ k4Finset G := by
    intro K hK
    obtain ⟨hclq, hcard⟩ := mem_k4Finset.mp hK
    exact mem_k4Finset.mpr ⟨hclq.mono hHG, hcard⟩
  have hedge_sub : H.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hHG (SimpleGraph.mem_edgeFinset.mp he))
  let x' : Finset V → ℝ := fun T => if T ∈ triFinset H then x T else 0
  let z' : Finset V → ℝ := fun K => if K ∈ k4Finset H then z K else 0
  have hfeasH : IsPrimalFeas H x' z' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro T; dsimp only [x']; split_ifs; exact hfeasG.1 T; exact le_rfl
    · intro T hnot; dsimp only [x']; rw [ite_eq_right hnot]
    · intro K; dsimp only [z']; split_ifs; exact hfeasG.2.2.1 K; exact le_rfl
    · intro K hnot; dsimp only [z']; rw [ite_eq_right hnot]
    · intro e he
      have h1 : ∑ T ∈ (triFinset H).filter (fun T => e ∈ cliqueEdgeFinset T), x' T ≤
          ∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), x T := by
        calc ∑ T ∈ (triFinset H).filter (fun T => e ∈ cliqueEdgeFinset T), x' T
            = ∑ T ∈ (triFinset H).filter (fun T => e ∈ cliqueEdgeFinset T), x T :=
              Finset.sum_congr rfl (fun T hT => by simp [x', (Finset.mem_filter.mp hT).1])
          _ ≤ ∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), x T :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ htri_sub)
                (fun T _ _ => hfeasG.1 T)
      have h2 : ∑ K ∈ (k4Finset H).filter (fun K => e ∈ cliqueEdgeFinset K), z' K ≤
          ∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), z K := by
        calc ∑ K ∈ (k4Finset H).filter (fun K => e ∈ cliqueEdgeFinset K), z' K
            = ∑ K ∈ (k4Finset H).filter (fun K => e ∈ cliqueEdgeFinset K), z K :=
              Finset.sum_congr rfl (fun K hK => by simp [z', (Finset.mem_filter.mp hK).1])
          _ ≤ ∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), z K :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hk4_sub)
                (fun K _ _ => hfeasG.2.2.1 K)
      linarith [hfeasG.2.2.2.2 e (hedge_sub he)]
  have hH_ge : primalObj H x' z' ≤ W4Frac H := primalObj_le_W4Frac hfeasH
  have hclq_has_del : ∀ C : Finset V, G.IsClique (C : Set V) → ¬ H.IsClique (C : Set V) →
      ∃ e ∈ G.edgeFinset \ H.edgeFinset, e ∈ cliqueEdgeFinset C := by
    intro C hGC hnotHC
    unfold SimpleGraph.IsClique Set.Pairwise at hnotHC
    push Not at hnotHC
    obtain ⟨u, hu, v, hv, huv, hnotH⟩ := hnotHC
    have hGuv : G.Adj u v := hGC hu hv huv
    refine ⟨s(u, v), Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hGuv,
      fun h => hnotH (SimpleGraph.mem_edgeFinset.mp h)⟩,
      mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨huv, hu, hv⟩)⟩
  let E_del := G.edgeFinset \ H.edgeFinset
  have htri_diff : ∑ T ∈ triFinset G, 2 * x T - ∑ T ∈ triFinset H, 2 * x' T ≤
      ∑ e ∈ E_del, ∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), 2 * x T := by
    have hEqH : ∑ T ∈ triFinset H, 2 * x' T = ∑ T ∈ triFinset H, 2 * x T :=
      Finset.sum_congr rfl (fun T hT => by simp [x', hT])
    rw [hEqH, ← Finset.sum_sdiff htri_sub, add_sub_cancel_right]
    have hswap : ∑ e ∈ E_del, ∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), 2 * x T =
        ∑ T ∈ triFinset G, ((E_del.filter (fun e => e ∈ cliqueEdgeFinset T)).card : ℝ) * (2 * x T) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    calc ∑ T ∈ triFinset G \ triFinset H, 2 * x T
        ≤ ∑ T ∈ triFinset G \ triFinset H,
            ((E_del.filter (fun e => e ∈ cliqueEdgeFinset T)).card : ℝ) * (2 * x T) := by
          refine Finset.sum_le_sum (fun T hT => ?_)
          obtain ⟨hTG, hnotTH⟩ := Finset.mem_sdiff.mp hT
          obtain ⟨hclqG, hcard⟩ := mem_triFinset.mp hTG
          have hnotclqH : ¬ H.IsClique (T : Set V) := fun hc => hnotTH (mem_triFinset.mpr ⟨hc, hcard⟩)
          obtain ⟨e, heDel, heT⟩ := hclq_has_del T hclqG hnotclqH
          have hc_ge1 : (1 : ℝ) ≤ ((E_del.filter (fun e => e ∈ cliqueEdgeFinset T)).card : ℝ) := by
            have : 1 ≤ (E_del.filter (fun e => e ∈ cliqueEdgeFinset T)).card :=
              Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heDel, heT⟩⟩
            exact_mod_cast this
          have h2x : 0 ≤ 2 * x T := mul_nonneg (by norm_num) (hfeasG.1 T)
          nlinarith
      _ ≤ ∑ T ∈ triFinset G,
            ((E_del.filter (fun e => e ∈ cliqueEdgeFinset T)).card : ℝ) * (2 * x T) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun T _ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hfeasG.1 T)))
  have hk4_diff : ∑ K ∈ k4Finset G, 5 * z K - ∑ K ∈ k4Finset H, 5 * z' K ≤
      ∑ e ∈ E_del, ∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), 5 * z K := by
    have hEqH : ∑ K ∈ k4Finset H, 5 * z' K = ∑ K ∈ k4Finset H, 5 * z K :=
      Finset.sum_congr rfl (fun K hK => by simp [z', hK])
    rw [hEqH, ← Finset.sum_sdiff hk4_sub, add_sub_cancel_right]
    have hswap : ∑ e ∈ E_del, ∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), 5 * z K =
        ∑ K ∈ k4Finset G, ((E_del.filter (fun e => e ∈ cliqueEdgeFinset K)).card : ℝ) * (5 * z K) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun K _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    calc ∑ K ∈ k4Finset G \ k4Finset H, 5 * z K
        ≤ ∑ K ∈ k4Finset G \ k4Finset H,
            ((E_del.filter (fun e => e ∈ cliqueEdgeFinset K)).card : ℝ) * (5 * z K) := by
          refine Finset.sum_le_sum (fun K hK => ?_)
          obtain ⟨hKG, hnotKH⟩ := Finset.mem_sdiff.mp hK
          obtain ⟨hclqG, hcard⟩ := mem_k4Finset.mp hKG
          have hnotclqH : ¬ H.IsClique (K : Set V) := fun hc => hnotKH (mem_k4Finset.mpr ⟨hc, hcard⟩)
          obtain ⟨e, heDel, heK⟩ := hclq_has_del K hclqG hnotclqH
          have hc_ge1 : (1 : ℝ) ≤ ((E_del.filter (fun e => e ∈ cliqueEdgeFinset K)).card : ℝ) := by
            have : 1 ≤ (E_del.filter (fun e => e ∈ cliqueEdgeFinset K)).card :=
              Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heDel, heK⟩⟩
            exact_mod_cast this
          have h5z : 0 ≤ 5 * z K := mul_nonneg (by norm_num) (hfeasG.2.2.1 K)
          nlinarith
      _ ≤ ∑ K ∈ k4Finset G,
            ((E_del.filter (fun e => e ∈ cliqueEdgeFinset K)).card : ℝ) * (5 * z K) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun K _ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hfeasG.2.2.1 K)))
  have hsum_ed : ∑ e ∈ E_del,
      ((∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), 2 * x T) +
       (∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), 5 * z K)) ≤ 5 * (E_del.card : ℝ) := by
    calc ∑ e ∈ E_del, ((∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), 2 * x T) +
          (∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), 5 * z K))
        ≤ ∑ _e ∈ E_del, (5 : ℝ) := by
          refine Finset.sum_le_sum (fun e he => ?_)
          have heG : e ∈ G.edgeFinset := (Finset.mem_sdiff.mp he).1
          have hload := hfeasG.2.2.2.2 e heG
          have ht_le : ∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), 2 * x T ≤
              5 * ∑ T ∈ (triFinset G).filter (fun T => e ∈ cliqueEdgeFinset T), x T := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum (fun T _ => by linarith [hfeasG.1 T])
          have hk_eq : ∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), 5 * z K =
              5 * ∑ K ∈ (k4Finset G).filter (fun K => e ∈ cliqueEdgeFinset K), z K := by
            rw [Finset.mul_sum]
          linarith
      _ = 5 * (E_del.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib] at hsum_ed
  unfold primalObj at hobjG hH_ge
  simp_rw [Finset.mul_sum] at hobjG hH_ge
  linarith

end EdgeDeletion

/-! ### Part 2: Elementary Exponential Dominance Lemma -/

/-- For any `c > 0`, there exists `l₀ ≥ 7` such that `100 ≤ 4 ^ k * (c / k ^ 12) ^ 5` for all
`k ≥ l₀`. Proved solely from Bernoulli's inequality and `exp_le_one_add_add_two_sq`. -/
lemma exists_l0_four_pow_ge {c : ℝ} (hc : 0 < c) :
    ∃ l₀ : ℕ, 7 ≤ l₀ ∧ ∀ k : ℕ, l₀ ≤ k → 100 ≤ (4 : ℝ) ^ k * (c / (k : ℝ) ^ 12) ^ 5 := by
  have hpoly : ∀ k : ℕ, (k : ℝ) ^ 60 ≤ (120 : ℝ) ^ 60 * (2 : ℝ) ^ k := by
    intro k
    have hbern : 1 + (k : ℝ) * (1 / 120 : ℝ) ≤ (1 + (1 / 120 : ℝ)) ^ k :=
      one_add_mul_le_pow (a := (1 / 120 : ℝ)) (by norm_num) k
    have hk_le : (k : ℝ) ≤ 120 * (1 + (1 / 120 : ℝ)) ^ k := by linarith
    have hbase : (1 + (1 / 120 : ℝ)) ^ 60 ≤ (2 : ℝ) := by
      have h1 : 1 + (1 / 120 : ℝ) ≤ Real.exp (1 / 120 : ℝ) := by
        have := Real.add_one_le_exp (1 / 120 : ℝ); linarith
      have h2 : (1 + (1 / 120 : ℝ)) ^ 60 ≤ (Real.exp (1 / 120 : ℝ)) ^ 60 :=
        pow_le_pow_left₀ (by norm_num) h1 60
      have h3 : (Real.exp (1 / 120 : ℝ)) ^ 60 = Real.exp ((60 : ℕ) * (1 / 120 : ℝ)) :=
        (Real.exp_natCast_mul 60 (1 / 120 : ℝ)).symm
      have h4 : ((60 : ℕ) : ℝ) * (1 / 120 : ℝ) = (1 / 2 : ℝ) := by norm_num
      have h5 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have := exp_le_one_add_add_two_sq (x := (1 / 2 : ℝ)) (by norm_num)
        linarith
      rw [h3, h4] at h2
      exact h2.trans h5
    calc (k : ℝ) ^ 60 ≤ (120 * (1 + (1 / 120 : ℝ)) ^ k) ^ 60 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 60
      _ = (120 : ℝ) ^ 60 * ((1 + (1 / 120 : ℝ)) ^ 60) ^ k := by
          rw [mul_pow, ← pow_mul, mul_comm k 60, pow_mul]
      _ ≤ (120 : ℝ) ^ 60 * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase k) (by positivity)
  let l₀ : ℕ := max 7 (Nat.ceil (100 * (120 : ℝ) ^ 60 / c ^ 5) + 1)
  refine ⟨l₀, le_max_left _ _, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pow_ge_k : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) k
    norm_num at this
    linarith
  have hk_ge_bound : 100 * (120 : ℝ) ^ 60 / c ^ 5 ≤ (k : ℝ) := by
    have h1 : Nat.ceil (100 * (120 : ℝ) ^ 60 / c ^ 5) ≤ k := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h2k_ge : 100 * (120 : ℝ) ^ 60 ≤ c ^ 5 * (2 : ℝ) ^ k := by
    rw [div_le_iff₀ (by positivity)] at hk_ge_bound
    calc 100 * (120 : ℝ) ^ 60 ≤ (k : ℝ) * c ^ 5 := hk_ge_bound
      _ ≤ (2 : ℝ) ^ k * c ^ 5 := mul_le_mul_of_nonneg_right h2pow_ge_k (by positivity)
      _ = c ^ 5 * (2 : ℝ) ^ k := mul_comm _ _
  have h4pow : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  have h100 : 100 * (k : ℝ) ^ 60 ≤ (4 : ℝ) ^ k * c ^ 5 := by
    rw [h4pow]
    calc 100 * (k : ℝ) ^ 60 ≤ 100 * ((120 : ℝ) ^ 60 * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (hpoly k) (by norm_num)
      _ = (100 * (120 : ℝ) ^ 60) * (2 : ℝ) ^ k := by ring
      _ ≤ (c ^ 5 * (2 : ℝ) ^ k) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right h2k_ge (by positivity)
      _ = (2 : ℝ) ^ k * (2 : ℝ) ^ k * c ^ 5 := by ring
  have hrw : (4 : ℝ) ^ k * (c / (k : ℝ) ^ 12) ^ 5 = ((4 : ℝ) ^ k * c ^ 5) / (k : ℝ) ^ 60 := by
    rw [div_pow, ← pow_mul]; ring
  rw [hrw, le_div_iff₀ (by positivity)]
  exact h100

/-! ### Part 3: Unconditional Two-Level / Strong Regularity Lemma -/

section StrongRegularity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Q` equally refines `P` with factor `m` if every part `U ∈ P.parts` is partitioned into
exactly `m` parts of `Q`. -/
def IsEqualRefinement (P Q : Finpartition (Finset.univ : Finset V)) (m : ℕ) : Prop :=
  ∀ U ∈ P.parts,
    (Q.parts.filter (fun A => A ⊆ U)).card = m ∧
    (Q.parts.filter (fun A => A ⊆ U)).biUnion id = U

lemma isEqualRefinement_refl (P : Finpartition (Finset.univ : Finset V)) :
    IsEqualRefinement P P 1 := by
  intro U hU
  have hfilt : P.parts.filter (fun A => A ⊆ U) = {U} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hAP, hAU⟩
      obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hAP
      exact P.disjoint.elim_finset hAP hU x hxA (hAU hxA)
    · rintro rfl; exact ⟨hU, Finset.Subset.refl _⟩
  rw [hfilt]; simp

lemma isEqualRefinement_trans {P Q R : Finpartition (Finset.univ : Finset V)} {m₁ m₂ : ℕ}
    (hPQ : IsEqualRefinement P Q m₁) (hQR : IsEqualRefinement Q R m₂) :
    IsEqualRefinement P R (m₁ * m₂) := by
  intro U hU
  have hset : R.parts.filter (fun B => B ⊆ U) =
      (Q.parts.filter (fun A => A ⊆ U)).biUnion (fun A => R.parts.filter (fun B => B ⊆ A)) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hBR, hBU⟩
      obtain ⟨x, hxB⟩ := R.nonempty_of_mem_parts hBR
      obtain ⟨A, hAQ, hxA⟩ := Q.exists_mem (Finset.mem_univ x)
      have hBA : B ⊆ A := by
        have hbi := (hQR A hAQ).2
        have hx_bi : x ∈ (R.parts.filter (fun B' => B' ⊆ A)).biUnion id := hbi.symm ▸ hxA
        rcases Finset.mem_biUnion.mp hx_bi with ⟨B', hB'f, hxB'⟩
        obtain ⟨hB'R, hB'A⟩ := Finset.mem_filter.mp hB'f
        have hBB' : B = B' := R.disjoint.elim_finset hBR hB'R x hxB hxB'
        exact hBB' ▸ hB'A
      have hAU : A ⊆ U := by
        have hbi := (hPQ U hU).2
        have hx_bi : x ∈ (Q.parts.filter (fun A' => A' ⊆ U)).biUnion id := hbi.symm ▸ (hBU hxB)
        rcases Finset.mem_biUnion.mp hx_bi with ⟨A', hA'f, hxA'⟩
        obtain ⟨hA'Q, hA'U⟩ := Finset.mem_filter.mp hA'f
        have hAA' : A = A' := Q.disjoint.elim_finset hAQ hA'Q x hxA hxA'
        exact hAA' ▸ hA'U
      exact ⟨A, ⟨hAQ, hAU⟩, hBR, hBA⟩
    · rintro ⟨A, ⟨_, hAU⟩, hBR, hBA⟩
      exact ⟨hBR, hBA.trans hAU⟩
  constructor
  · rw [hset, Finset.card_biUnion]
    · calc ∑ A ∈ Q.parts.filter (fun A => A ⊆ U), (R.parts.filter (fun B => B ⊆ A)).card
          = ∑ _A ∈ Q.parts.filter (fun A => A ⊆ U), m₂ :=
            Finset.sum_congr rfl (fun A hA => (hQR A (Finset.mem_filter.mp hA).1).1)
        _ = (Q.parts.filter (fun A => A ⊆ U)).card * m₂ := by rw [Finset.sum_const, smul_eq_mul]
        _ = m₁ * m₂ := by rw [(hPQ U hU).1]
    · intro A₁ hA₁ A₂ hA₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro B hB₁ hB₂
      obtain ⟨hBR, hBA₁⟩ := Finset.mem_filter.mp hB₁
      obtain ⟨_, hBA₂⟩ := Finset.mem_filter.mp hB₂
      obtain ⟨x, hxB⟩ := R.nonempty_of_mem_parts hBR
      exact hne (Q.disjoint.elim_finset (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₂).1
        x (hBA₁ hxB) (hBA₂ hxB))
  · rw [hset, Finset.biUnion_biUnion]
    calc (Q.parts.filter (fun A => A ⊆ U)).biUnion (fun A => (R.parts.filter (fun B => B ⊆ A)).biUnion id)
        = (Q.parts.filter (fun A => A ⊆ U)).biUnion id :=
          Finset.biUnion_congr rfl (fun A hA => (hQR A (Finset.mem_filter.mp hA).1).2)
      _ = U := (hPQ U hU).2

lemma isEqualRefinement_card {P Q : Finpartition (Finset.univ : Finset V)} {m : ℕ}
    (hPQ : IsEqualRefinement P Q m) : Q.parts.card = P.parts.card * m := by
  have hparts : Q.parts = P.parts.biUnion (fun U => Q.parts.filter (fun A => A ⊆ U)) := by
    ext A
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hAQ
      obtain ⟨x, hxA⟩ := Q.nonempty_of_mem_parts hAQ
      obtain ⟨U, hUP, hxU⟩ := P.exists_mem (Finset.mem_univ x)
      have hbi := (hPQ U hUP).2
      have hx_bi : x ∈ (Q.parts.filter (fun A' => A' ⊆ U)).biUnion id := hbi.symm ▸ hxU
      rcases Finset.mem_biUnion.mp hx_bi with ⟨A', hA'f, hxA'⟩
      obtain ⟨hA'Q, hA'U⟩ := Finset.mem_filter.mp hA'f
      have hAA' : A = A' := Q.disjoint.elim_finset hAQ hA'Q x hxA hxA'
      exact ⟨U, hUP, hAQ, hAA' ▸ hA'U⟩
    · rintro ⟨_, _, hAQ, _⟩; exact hAQ
  rw [hparts, Finset.card_biUnion]
  · calc ∑ U ∈ P.parts, (Q.parts.filter (fun A => A ⊆ U)).card
        = ∑ _U ∈ P.parts, m := Finset.sum_congr rfl (fun U hU => (hPQ U hU).1)
      _ = P.parts.card * m := by rw [Finset.sum_const, smul_eq_mul]
  · intro U₁ hU₁ U₂ hU₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro A hA₁ hA₂
    obtain ⟨hAQ, hAU₁⟩ := Finset.mem_filter.mp hA₁
    obtain ⟨_, hAU₂⟩ := Finset.mem_filter.mp hA₂
    obtain ⟨x, hxA⟩ := Q.nonempty_of_mem_parts hAQ
    exact hne (P.disjoint.elim_finset hU₁ hU₂ x (hAU₁ hxA) (hAU₂ hxA))

lemma isEqualRefinement_increment [Nonempty V] {P : Finpartition (Finset.univ : Finset V)}
    (hP : P.IsEquipartition) (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ)
    (hPα : P.parts.card * 16 ^ P.parts.card ≤ Fintype.card V) :
    IsEqualRefinement P (SzemerediRegularity.increment hP G ε) (4 ^ P.parts.card) := by
  intro U hU
  have hfilt : (SzemerediRegularity.increment hP G ε).parts.filter (fun A => A ⊆ U) =
      (SzemerediRegularity.chunk hP G ε hU).parts := by
    ext A
    simp only [Finset.mem_filter, SzemerediRegularity.increment, Finpartition.mem_bind]
    constructor
    · rintro ⟨⟨U', hU', hA⟩, hAU⟩
      obtain ⟨x, hxA⟩ := (SzemerediRegularity.chunk hP G ε hU').nonempty_of_mem_parts hA
      have hxU' : x ∈ U' := Finpartition.le _ hA hxA
      have hUU' : U' = U := P.disjoint.elim_finset hU' hU x hxU' (hAU hxA)
      subst hUU'; exact hA
    · intro hA
      exact ⟨⟨U, hU, hA⟩, Finpartition.le _ hA⟩
  rw [hfilt]
  refine ⟨SzemerediRegularity.card_chunk (SzemerediRegularity.m_pos hPα).ne', ?_⟩
  exact (SzemerediRegularity.chunk hP G ε hU).biUnion_parts

private lemma iterate_le_of_le_self {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) {a b : ℕ} (hab : a ≤ b)
    (x : ℕ) : f^[a] x ≤ f^[b] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    exact ih.trans (hf _)

/-- Tower bound for refining a `k`-part equipartition to an `ε`-uniform equipartition. -/
noncomputable def refBound (ε : ℝ) (k : ℕ) : ℕ :=
  stepBound^[Nat.floor (4 / ε ^ 5) + 1] k

/-- Starting from any equipartition `P` with `7 ≤ #P.parts` and `100 ≤ 4 ^ #P.parts * ε ^ 5`,
repeatedly applying `increment` produces an `ε`-uniform equipartition `Q` equally refining `P`. -/
theorem regular_refinement [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) (hP_eq : P.IsEquipartition)
    (hP7 : 7 ≤ P.parts.card) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hPε : 100 ≤ (4 : ℝ) ^ P.parts.card * ε ^ 5)
    (hV : refBound ε P.parts.card * 16 ^ refBound ε P.parts.card ≤ Fintype.card V) :
    ∃ (Q : Finpartition (Finset.univ : Finset V)) (m : ℕ),
      Q.IsEquipartition ∧
      Q.IsUniform G ε ∧
      IsEqualRefinement P Q m ∧
      (m = 1 ∨ 4 ^ P.parts.card ≤ m) ∧
      Q.parts.card = P.parts.card * m ∧
      Q.parts.card ≤ refBound ε P.parts.card := by
  let k := P.parts.card
  suffices hind : ∀ i : ℕ, ∃ (Q : Finpartition (Finset.univ : Finset V)) (m : ℕ),
      Q.IsEquipartition ∧
      IsEqualRefinement P Q m ∧
      (m = 1 ∨ 4 ^ k ≤ m) ∧
      k ≤ Q.parts.card ∧
      Q.parts.card ≤ stepBound^[i] k ∧
      (Q.IsUniform G ε ∨ ε ^ 5 / 4 * (i : ℝ) ≤ (Q.energy G : ℝ)) by
    obtain ⟨Q, m, hQeq, hPQ, hm, _, hQle, hQu⟩ := hind (Nat.floor (4 / ε ^ 5) + 1)
    have hQ_unif : Q.IsUniform G ε := hQu.resolve_right (fun hE => by
      have hlt := Nat.lt_floor_add_one (4 / ε ^ 5)
      have h1 : (1 : ℝ) = ε ^ 5 / 4 * (4 / ε ^ 5) := by field_simp
      have h2 : (1 : ℝ) < ε ^ 5 / 4 * ((Nat.floor (4 / ε ^ 5) + 1 : ℕ) : ℝ) := by
        rw [h1, Nat.cast_add, Nat.cast_one]
        exact mul_lt_mul_of_pos_left hlt (by positivity)
      have hE1 : (Q.energy G : ℝ) ≤ 1 := by exact_mod_cast Q.energy_le_one G
      linarith)
    exact ⟨Q, m, hQeq, hQ_unif, hPQ, hm, isEqualRefinement_card hPQ, hQle⟩
  intro i
  induction i with
  | zero =>
    refine ⟨P, 1, hP_eq, isEqualRefinement_refl P, Or.inl rfl, le_rfl, le_rfl, Or.inr ?_⟩
    rw [Nat.cast_zero, mul_zero]
    exact_mod_cast P.energy_nonneg G
  | succ i ih =>
    obtain ⟨Q, m, hQeq, hPQ, hm, hQk, hQle, hQu⟩ := ih
    by_cases hunif : Q.IsUniform G ε
    · refine ⟨Q, m, hQeq, hPQ, hm, hQk, ?_, Or.inl hunif⟩
      rw [Function.iterate_succ_apply']
      exact hQle.trans (le_stepBound _)
    · have hE := hQu.resolve_left hunif
      have hi : (i : ℝ) ≤ 4 / ε ^ 5 := by
        have hE1 : (Q.energy G : ℝ) ≤ 1 := by exact_mod_cast Q.energy_le_one G
        have hprod : ε ^ 5 / 4 * (i : ℝ) ≤ 1 := hE.trans hE1
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)] at hprod
        rw [le_div_iff₀ (pow_pos hε0 5)]
        linarith
      have hQle_ref : Q.parts.card ≤ refBound ε k := by
        have hstep_le : stepBound^[i] k ≤ stepBound^[Nat.floor (4 / ε ^ 5) + 1] k :=
          iterate_le_of_le_self le_stepBound (Nat.le_succ_of_le (Nat.le_floor hi)) k
        exact hQle.trans hstep_le
      have hQα : Q.parts.card * 16 ^ Q.parts.card ≤ Fintype.card V :=
        (Nat.mul_le_mul hQle_ref (Nat.pow_le_pow_right (by norm_num) hQle_ref)).trans hV
      have hQε : 100 ≤ (4 : ℝ) ^ Q.parts.card * ε ^ 5 :=
        hPε.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hQk) (by positivity))
      have hQ7 : 7 ≤ Q.parts.card := hP7.trans hQk
      let Q' := SzemerediRegularity.increment hQeq G ε
      have hQ'eq := SzemerediRegularity.increment_isEquipartition hQeq G ε
      have hQQ' := isEqualRefinement_increment hQeq G ε hQα
      have hPQ' := isEqualRefinement_trans hPQ hQQ'
      have hcardQ' : Q'.parts.card = stepBound Q.parts.card :=
        SzemerediRegularity.card_increment hQα hunif
      have hE' := SzemerediRegularity.energy_increment hQeq hQ7 hQε hQα hunif hε0.le hε1
      have hm_pos : 1 ≤ m := by
        rcases hm with rfl | hge
        · omega
        · exact (Nat.one_le_pow k 4 (by norm_num)).trans hge
      have hm'_ge : 4 ^ k ≤ m * 4 ^ Q.parts.card := by
        calc 4 ^ k ≤ 4 ^ Q.parts.card := Nat.pow_le_pow_right (by norm_num) hQk
          _ = 1 * 4 ^ Q.parts.card := (one_mul _).symm
          _ ≤ m * 4 ^ Q.parts.card := Nat.mul_le_mul_right _ hm_pos
      refine ⟨Q', m * 4 ^ Q.parts.card, hQ'eq, hPQ', Or.inr hm'_ge, ?_, ?_, Or.inr ?_⟩
      · rw [hcardQ']; exact hQk.trans (le_stepBound _)
      · rw [hcardQ', Function.iterate_succ_apply']; exact stepBound_mono hQle
      · rw [Nat.cast_succ, mul_add, mul_one]; linarith

/-- Monotone one-step tower bound for the strong regularity outer iteration. -/
noncomputable def strongStep (F : ℕ → ℝ) (M : ℕ) : ℕ :=
  max M ((Finset.range (M + 1)).sup (fun k => refBound (F k) k))

lemma le_strongStep (F : ℕ → ℝ) (M : ℕ) : M ≤ strongStep F M := le_max_left _ _

lemma refBound_le_strongStep (F : ℕ → ℝ) {k M : ℕ} (hk : k ≤ M) :
    refBound (F k) k ≤ strongStep F M :=
  (Finset.le_sup (f := fun j => refBound (F j) j) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

/-- **Unconditional Two-Level / Strong Regularity Lemma:**
Given `η > 0`, `l₀ ≥ 7`, and `F : ℕ → ℝ` satisfying `0 < F k ≤ 1` and `100 ≤ 4^k * (F k)^5` for all
`k ≥ l₀`, there exist bounds `M_strong, N_strong : ℕ` (independent of `V` and `G`) such that every
graph `G` on `|V| ≥ N_strong` vertices admits two equipartitions `P, Q` with `Q` equally refining `P`
by factor `m` (`m = 1 ∨ 4^l₀ ≤ m`), `l₀ ≤ #P.parts`, `#Q.parts ≤ M_strong`, `Q.IsUniform G (F #P.parts)`,
and `Q.energy G < P.energy G + η`. -/
theorem strong_regularity {η : ℝ} (hη : 0 < η) {l₀ : ℕ} (hl₀ : 7 ≤ l₀)
    (F : ℕ → ℝ) (hF0 : ∀ k, l₀ ≤ k → 0 < F k) (hF1 : ∀ k, l₀ ≤ k → F k ≤ 1)
    (hF100 : ∀ k, l₀ ≤ k → 100 ≤ (4 : ℝ) ^ k * (F k) ^ 5) :
    ∃ (M_strong N_strong : ℕ), l₀ ≤ M_strong ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N_strong ≤ Fintype.card V →
      ∃ (P Q : Finpartition (Finset.univ : Finset V)) (m : ℕ),
        P.IsEquipartition ∧ Q.IsEquipartition ∧
        IsEqualRefinement P Q m ∧
        l₀ ≤ P.parts.card ∧
        Q.parts.card = P.parts.card * m ∧
        Q.parts.card ≤ M_strong ∧
        (m = 1 ∨ 4 ^ l₀ ≤ m) ∧
        Q.IsUniform G (F P.parts.card) ∧
        (Q.energy G : ℝ) < (P.energy G : ℝ) + η := by
  let R : ℕ := Nat.floor (1 / η) + 1
  let M_strong : ℕ := (strongStep F)^[R] l₀
  have hl₀_le_M : l₀ ≤ M_strong :=
    iterate_le_of_le_self (le_strongStep F) (Nat.zero_le R) l₀
  let N_strong : ℕ := max l₀ (M_strong * 16 ^ M_strong)
  refine ⟨M_strong, N_strong, hl₀_le_M, ?_⟩
  intro V _ _ G _ hV
  have hV_l0 : l₀ ≤ Fintype.card V := (le_max_left _ _).trans hV
  have hV_big : M_strong * 16 ^ M_strong ≤ Fintype.card V := (le_max_right _ _).trans hV
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let GoodPair : Prop :=
    ∃ (P Q : Finpartition (Finset.univ : Finset V)) (m : ℕ),
      P.IsEquipartition ∧ Q.IsEquipartition ∧ IsEqualRefinement P Q m ∧
      l₀ ≤ P.parts.card ∧ Q.parts.card = P.parts.card * m ∧ Q.parts.card ≤ M_strong ∧
      (m = 1 ∨ 4 ^ l₀ ≤ m) ∧ Q.IsUniform G (F P.parts.card) ∧
      (Q.energy G : ℝ) < (P.energy G : ℝ) + η
  suffices hind : ∀ i : ℕ, i ≤ R →
      GoodPair ∨ ∃ P : Finpartition (Finset.univ : Finset V),
        P.IsEquipartition ∧ l₀ ≤ P.parts.card ∧ P.parts.card ≤ (strongStep F)^[i] l₀ ∧
        (i : ℝ) * η ≤ (P.energy G : ℝ) by
    rcases hind R le_rfl with hgood | ⟨P, _, _, _, hE⟩
    · exact hgood
    · exfalso
      have hE1 : (P.energy G : ℝ) ≤ 1 := by exact_mod_cast P.energy_le_one G
      have hR_gt : (1 : ℝ) < (R : ℝ) * η := by
        have hlt := Nat.lt_floor_add_one (1 / η)
        have h1 : (1 : ℝ) = (1 / η) * η := by field_simp
        rw [h1]; dsimp only [R]; rw [Nat.cast_add, Nat.cast_one]
        exact mul_lt_mul_of_pos_right hlt hη
      linarith
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨P₀, hP₀_eq, hP₀_card⟩ :=
      Finpartition.exists_equipartition_card_eq (s := (Finset.univ : Finset V)) (n := l₀)
        (by omega) (by simpa using hV_l0)
    refine Or.inr ⟨P₀, hP₀_eq, hP₀_card.ge, hP₀_card.le, ?_⟩
    rw [Nat.cast_zero, zero_mul]
    exact_mod_cast P₀.energy_nonneg G
  | succ i ih =>
    intro hiR
    rcases ih (by omega) with hgood | ⟨P, hPeq, hPl₀, hPbound, hPE⟩
    · exact Or.inl hgood
    · have hM_step : (strongStep F)^[i + 1] l₀ ≤ M_strong :=
        iterate_le_of_le_self (le_strongStep F) hiR l₀
      have href_le_next : refBound (F P.parts.card) P.parts.card ≤ (strongStep F)^[i + 1] l₀ := by
        rw [Function.iterate_succ_apply']
        exact refBound_le_strongStep F hPbound
      have href_le_M : refBound (F P.parts.card) P.parts.card ≤ M_strong := href_le_next.trans hM_step
      have hV_ref : refBound (F P.parts.card) P.parts.card *
          16 ^ refBound (F P.parts.card) P.parts.card ≤ Fintype.card V :=
        (Nat.mul_le_mul href_le_M (Nat.pow_le_pow_right (by norm_num) href_le_M)).trans hV_big
      obtain ⟨Q, m, hQeq, hQu, hPQ, hm, hQcard, hQle_ref⟩ :=
        regular_refinement G P hPeq (hl₀.trans hPl₀) (hF0 _ hPl₀) (hF1 _ hPl₀) (hF100 _ hPl₀) hV_ref
      by_cases hgap : (Q.energy G : ℝ) < (P.energy G : ℝ) + η
      · refine Or.inl ⟨P, Q, m, hPeq, hQeq, hPQ, hPl₀, hQcard, hQle_ref.trans href_le_M, ?_, hQu, hgap⟩
        rcases hm with rfl | hge
        · exact Or.inl rfl
        · exact Or.inr ((Nat.pow_le_pow_right (by norm_num) hPl₀).trans hge)
      · push Not at hgap
        refine Or.inr ⟨Q, hQeq, ?_, hQle_ref.trans href_le_next, ?_⟩
        · have hm_pos : 1 ≤ m := by
            rcases hm with rfl | hge
            · omega
            · exact (Nat.one_le_pow _ 4 (by norm_num)).trans hge
          calc l₀ ≤ P.parts.card := hPl₀
            _ = P.parts.card * 1 := (mul_one _).symm
            _ ≤ P.parts.card * m := Nat.mul_le_mul_left _ hm_pos
            _ = Q.parts.card := hQcard.symm
        · rw [Nat.cast_succ, add_mul, one_mul]; linarith

end StrongRegularity

/-! ### Part 4: Trimmed Edge-Density Perturbation and Energy Variance Bound -/

section VarianceBound

variable {V : Type*} [DecidableEq V]

/-- Trimming `U` and `U'` down to `A ⊆ U, B ⊆ U'` of exact size `t` (`U.card, U'.card ≤ t + r`,
`r ≤ t`, `1 ≤ t`) changes the edge density by at most `3 * (r / t)`. -/
lemma edgeDensity_subset_diff_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B U U' : Finset V} {t r : ℕ}
    (hA : A ⊆ U) (hB : B ⊆ U') (hAc : A.card = t) (hBc : B.card = t)
    (hUc : U.card ≤ t + r) (hU'c : U'.card ≤ t + r) (ht : 1 ≤ t) (hrt : r ≤ t) :
    |(G.edgeDensity A B : ℝ) - (G.edgeDensity U U' : ℝ)| ≤ 3 * ((r : ℝ) / (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_ge_t : t ≤ U.card := hAc ▸ Finset.card_le_card hA
  have hU'_ge_t : t ≤ U'.card := hBc ▸ Finset.card_le_card hB
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU'_pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have he_le : (G.interedges A B).card ≤ (G.interedges U U').card :=
    Finset.card_le_card (SimpleGraph.interedges_mono G hA hB)
  have he_diff : (G.interedges U U').card - (G.interedges A B).card ≤ 3 * r * t := by
    have hsub : G.interedges U U' \ G.interedges A B ⊆
        ((U \ A) ×ˢ U') ∪ (A ×ˢ (U' \ B)) := by
      rintro ⟨x, y⟩ hp
      obtain ⟨hUU', hnotAB⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hxU, hyU', hadj⟩ := G.mem_interedges_iff.mp hUU'
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
      by_cases hxA : x ∈ A
      · right
        refine ⟨hxA, Finset.mem_sdiff.mpr ⟨hyU', fun hyB => hnotAB (G.mem_interedges_iff.mpr ⟨hxA, hyB, hadj⟩)⟩⟩
      · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hxU, hxA⟩, hyU'⟩
    have hUA : (U \ A).card ≤ r := by
      rw [Finset.card_sdiff_of_subset hA, hAc]; omega
    have hU'B : (U' \ B).card ≤ r := by
      rw [Finset.card_sdiff_of_subset hB, hBc]; omega
    have hcard_sd : (G.interedges U U' \ G.interedges A B).card =
        (G.interedges U U').card - (G.interedges A B).card :=
      Finset.card_sdiff_of_subset (SimpleGraph.interedges_mono G hA hB)
    rw [← hcard_sd]
    calc (G.interedges U U' \ G.interedges A B).card
        ≤ (((U \ A) ×ˢ U') ∪ (A ×ˢ (U' \ B))).card := Finset.card_le_card hsub
      _ ≤ ((U \ A) ×ˢ U').card + (A ×ˢ (U' \ B)).card := Finset.card_union_le _ _
      _ = (U \ A).card * U'.card + A.card * (U' \ B).card := by rw [Finset.card_product, Finset.card_product]
      _ ≤ r * (t + r) + t * r := Nat.add_le_add (Nat.mul_le_mul hUA hU'c) (hAc ▸ Nat.mul_le_mul_left t hU'B)
      _ = 2 * r * t + r * r := by ring
      _ ≤ 2 * r * t + r * t := Nat.add_le_add_left (Nat.mul_le_mul_left r hrt) _
      _ = 3 * r * t := by ring
  have hdA : (G.edgeDensity A B : ℝ) = ((G.interedges A B).card : ℝ) / ((t : ℝ) * (t : ℝ)) := by
    rw [SimpleGraph.edgeDensity_def, hAc, hBc]; push_cast; rfl
  have hdU : (G.edgeDensity U U' : ℝ) = ((G.interedges U U').card : ℝ) / ((U.card : ℝ) * (U'.card : ℝ)) := by
    rw [SimpleGraph.edgeDensity_def]; push_cast; rfl
  have hUU'_ge : (t : ℝ) * (t : ℝ) ≤ (U.card : ℝ) * (U'.card : ℝ) :=
    mul_le_mul (by exact_mod_cast hU_ge_t) (by exact_mod_cast hU'_ge_t) ht_pos.le hU_pos.le
  have hUU'_le : (U.card : ℝ) * (U'.card : ℝ) ≤ ((t : ℝ) + (r : ℝ)) * ((t : ℝ) + (r : ℝ)) :=
    mul_le_mul (by exact_mod_cast hUc) (by exact_mod_cast hU'c) hU'_pos.le (by positivity)
  have hdU_le1 : (G.edgeDensity U U' : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one U U'
  have hr_le_t : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hrt
  rw [abs_le]
  constructor
  · -- Lower bound: `dU - dA ≤ 3 * (r / t)`.
    have h1 : (G.edgeDensity U U' : ℝ) ≤ ((G.interedges U U').card : ℝ) / ((t : ℝ) * (t : ℝ)) := by
      rw [hdU]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hUU'_ge
    have h2 : ((G.interedges U U').card : ℝ) - ((G.interedges A B).card : ℝ) ≤ 3 * (r : ℝ) * (t : ℝ) := by
      have : ((G.interedges U U').card - (G.interedges A B).card : ℕ) ≤ 3 * r * t := he_diff
      have hcast : (((G.interedges U U').card - (G.interedges A B).card : ℕ) : ℝ) ≤ 3 * (r : ℝ) * (t : ℝ) := by
        exact_mod_cast this
      rwa [Nat.cast_sub he_le] at hcast
    have h3 : ((G.interedges U U').card : ℝ) / ((t : ℝ) * (t : ℝ)) - (G.edgeDensity A B : ℝ) ≤
        3 * ((r : ℝ) / (t : ℝ)) := by
      rw [hdA, ← sub_div, div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) * (t : ℝ))]
      have : 3 * ((r : ℝ) / (t : ℝ)) * ((t : ℝ) * (t : ℝ)) = 3 * (r : ℝ) * (t : ℝ) := by field_simp
      linarith
    linarith
  · -- Upper bound: `dA - dU ≤ 3 * (r / t)`.
    have h1 : (G.edgeDensity A B : ℝ) ≤ ((G.interedges U U').card : ℝ) / ((t : ℝ) * (t : ℝ)) := by
      rw [hdA]; exact div_le_div_of_nonneg_right (by exact_mod_cast he_le) (by positivity)
    have hdiff_id : ((G.interedges U U').card : ℝ) / ((t : ℝ) * (t : ℝ)) - (G.edgeDensity U U' : ℝ) =
        (G.edgeDensity U U' : ℝ) * (((U.card : ℝ) * (U'.card : ℝ) - (t : ℝ) * (t : ℝ)) / ((t : ℝ) * (t : ℝ))) := by
      rw [hdU]; field_simp
    have hnum_le : (U.card : ℝ) * (U'.card : ℝ) - (t : ℝ) * (t : ℝ) ≤ 3 * (r : ℝ) * (t : ℝ) := by
      nlinarith
    have hfrac_le : ((U.card : ℝ) * (U'.card : ℝ) - (t : ℝ) * (t : ℝ)) / ((t : ℝ) * (t : ℝ)) ≤
        3 * ((r : ℝ) / (t : ℝ)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) * (t : ℝ))]
      have : 3 * ((r : ℝ) / (t : ℝ)) * ((t : ℝ) * (t : ℝ)) = 3 * (r : ℝ) * (t : ℝ) := by field_simp
      linarith
    have hfrac_nn : 0 ≤ ((U.card : ℝ) * (U'.card : ℝ) - (t : ℝ) * (t : ℝ)) / ((t : ℝ) * (t : ℝ)) :=
      div_nonneg (by linarith) (by positivity)
    have hmul : (G.edgeDensity U U' : ℝ) * (((U.card : ℝ) * (U'.card : ℝ) - (t : ℝ) * (t : ℝ)) / ((t : ℝ) * (t : ℝ))) ≤
        1 * (3 * ((r : ℝ) / (t : ℝ))) :=
      mul_le_mul hdU_le1 hfrac_le hfrac_nn zero_le_one
    linarith

/-- Mean squared deviation of trimmed subcluster densities around trimmed coarse cluster densities
is bounded by `Q.energy G - P.energy G + 12 / s`. -/
theorem energy_variance_bound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P Q : Finpartition (Finset.univ : Finset V)} {k m s : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hPk : P.parts.card = k) (hQkm : Q.parts.card = k * m)
    (U : Fin k ≃ {A : Finset V // A ∈ P.parts})
    (subU : Fin k → Fin m → Finset V)
    (hsub_mem : ∀ a r, subU a r ∈ Q.parts)
    (hsub_inj : Function.Injective (fun p : Fin k × Fin m => subU p.1 p.2))
    (hsub_card : ∀ a r, (subU a r).card ≤ s + 1)
    (hU_card : ∀ a, (U a).1.card ≤ m * s + m)
    (W : Fin k → Fin m → Finset V)
    (hW_sub : ∀ a r, W a r ⊆ subU a r)
    (hW_subU : ∀ a r, W a r ⊆ (U a).1)
    (hW_card : ∀ a r, (W a r).card = s) :
    let Wbig (a : Fin k) : Finset V := Finset.univ.biUnion (fun r : Fin m => W a r)
    (∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
      ∑ r : Fin m, ∑ t : Fin m,
        ((G.edgeDensity (W ab.1 r) (W ab.2 t) : ℝ) - (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ)) ^ 2) /
      (((k * m : ℕ) : ℝ) ^ 2) ≤
    (Q.energy G : ℝ) - (P.energy G : ℝ) + 12 / (s : ℝ) := by
  intro Wbig
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Pairwise disjointness of `W a r` across `(a, r)`.
  have hW_disj : ∀ a₁ r₁ a₂ r₂, (a₁, r₁) ≠ (a₂, r₂) → Disjoint (W a₁ r₁) (W a₂ r₂) := by
    intro a₁ r₁ a₂ r₂ hne
    have hsub_ne : subU a₁ r₁ ≠ subU a₂ r₂ := fun h => hne (hsub_inj h)
    exact (Q.disjoint (hsub_mem a₁ r₁) (hsub_mem a₂ r₂) hsub_ne).mono (hW_sub a₁ r₁) (hW_sub a₂ r₂)
  have hWbig_card : ∀ a : Fin k, (Wbig a).card = m * s := by
    intro a
    dsimp only [Wbig]
    rw [Finset.card_biUnion]
    · simp [hW_card]
    · intro r₁ _ r₂ _ hne
      exact hW_disj a r₁ a r₂ (fun h => hne (congrArg Prod.snd h))
  have hWbig_sub : ∀ a : Fin k, Wbig a ⊆ (U a).1 := by
    intro a; exact Finset.biUnion_subset.mpr (fun r _ => hW_subU a r)
  -- Exact average identity for `Wbig a` and `Wbig b`.
  have havg : ∀ a b : Fin k,
      (G.edgeDensity (Wbig a) (Wbig b) : ℝ) =
        (∑ r : Fin m, ∑ t : Fin m, (G.edgeDensity (W a r) (W b t) : ℝ)) / ((m : ℝ) ^ 2) := by
    intro a b
    have hinter : (G.interedges (Wbig a) (Wbig b)).card =
        ∑ r : Fin m, ∑ t : Fin m, (G.interedges (W a r) (W b t)).card := by
      dsimp only [Wbig]
      rw [SimpleGraph.interedges_biUnion, Finset.card_biUnion]
      · rw [Finset.sum_product]
      · rintro ⟨r₁, t₁⟩ _ ⟨r₂, t₂⟩ _ hne
        by_cases hr : r₁ = r₂
        · subst hr
          have ht : t₁ ≠ t₂ := fun h => hne (congrArg (r₁, ·) h)
          exact SimpleGraph.interedges_disjoint_right G _ (hW_disj b t₁ b t₂ (fun h => ht (congrArg Prod.snd h)))
        · refine Finset.disjoint_left.mpr (fun e he1 he2 => ?_)
          have h1 : e.1 ∈ W a r₁ := (G.mem_interedges_iff.mp he1).1
          have h2 : e.1 ∈ W a r₂ := (G.mem_interedges_iff.mp he2).1
          exact Finset.disjoint_left.mp (hW_disj a r₁ a r₂ (fun h => hr (congrArg Prod.snd h))) h1 h2
    have hdens_sub : ∀ r t : Fin m,
        (G.edgeDensity (W a r) (W b t) : ℝ) = ((G.interedges (W a r) (W b t)).card : ℝ) / ((s : ℝ) ^ 2) := by
      intro r t; rw [SimpleGraph.edgeDensity_def, hW_card, hW_card]; push_cast; ring
    simp_rw [hdens_sub, ← Finset.sum_div]
    rw [SimpleGraph.edgeDensity_def, hWbig_card, hWbig_card, hinter]
    push_cast
    rw [div_div]
    congr 1; ring
  -- Per-pair variance identity: `∑_{r, t} (d_{rt} - d̄)^2 = ∑_{r, t} d_{rt}^2 - m^2 * d̄^2`.
  have hvar_pair : ∀ a b : Fin k,
      ∑ r : Fin m, ∑ t : Fin m,
        ((G.edgeDensity (W a r) (W b t) : ℝ) - (G.edgeDensity (Wbig a) (Wbig b) : ℝ)) ^ 2 =
      (∑ r : Fin m, ∑ t : Fin m, (G.edgeDensity (W a r) (W b t) : ℝ) ^ 2) -
        ((m : ℝ) ^ 2) * (G.edgeDensity (Wbig a) (Wbig b) : ℝ) ^ 2 := by
    intro a b
    set μ := (G.edgeDensity (Wbig a) (Wbig b) : ℝ)
    have hsum_d : ∑ r : Fin m, ∑ t : Fin m, (G.edgeDensity (W a r) (W b t) : ℝ) = (m : ℝ) ^ 2 * μ := by
      have h := havg a b
      rw [eq_div_iff (by positivity : (m : ℝ) ^ 2 ≠ 0)] at h
      linarith
    have hexp : ∀ r t : Fin m,
        ((G.edgeDensity (W a r) (W b t) : ℝ) - μ) ^ 2 =
        (G.edgeDensity (W a r) (W b t) : ℝ) ^ 2 - 2 * μ * (G.edgeDensity (W a r) (W b t) : ℝ) + μ ^ 2 := by
      intro r t; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_d]
    ring
  -- Perturbation on squared densities: `|x^2 - y^2| ≤ 2 * |x - y|` for `x, y ∈ [0, 1]`.
  have hsq_diff : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |x ^ 2 - y ^ 2| ≤ 2 * |x - y| := by
    intro x y hx0 hx1 hy0 hy1
    have hfac : x ^ 2 - y ^ 2 = (x + y) * (x - y) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  -- Step A: Upper bound on first term `(∑_{a≠b} ∑_{r,t} d(W a r, W b t)^2) / (k m)^2 ≤ Q.energy G + 6 / s`.
  have hQ_upper : (∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
      ∑ r : Fin m, ∑ t : Fin m, (G.edgeDensity (W ab.1 r) (W ab.2 t) : ℝ) ^ 2) / (((k * m : ℕ) : ℝ) ^ 2) ≤
      (Q.energy G : ℝ) + 6 / (s : ℝ) := by
    have hterm_le : ∀ a b : Fin k, ∀ r t : Fin m,
        (G.edgeDensity (W a r) (W b t) : ℝ) ^ 2 ≤
          (G.edgeDensity (subU a r) (subU b t) : ℝ) ^ 2 + 6 / (s : ℝ) := by
      intro a b r t
      have hd := edgeDensity_subset_diff_le G (hW_sub a r) (hW_sub b t) (hW_card a r) (hW_card b t)
        (hsub_card a r) (hsub_card b t) hs hs
      rw [Nat.cast_one] at hd
      have hsq := hsq_diff (x := (G.edgeDensity (W a r) (W b t) : ℝ))
        (y := (G.edgeDensity (subU a r) (subU b t) : ℝ))
        (by exact_mod_cast G.edgeDensity_nonneg (W a r) (W b t))
        (by exact_mod_cast G.edgeDensity_le_one (W a r) (W b t))
        (by exact_mod_cast G.edgeDensity_nonneg (subU a r) (subU b t))
        (by exact_mod_cast G.edgeDensity_le_one (subU a r) (subU b t))
      have h2hd : 2 * |(G.edgeDensity (W a r) (W b t) : ℝ) - (G.edgeDensity (subU a r) (subU b t) : ℝ)| ≤
          6 / (s : ℝ) := by
        have h6 : 2 * (3 * (1 / (s : ℝ))) = 6 / (s : ℝ) := by ring
        linarith
      have h1 := (abs_le.mp (hsq.trans h2hd)).2
      linarith
    have hsum1 : ∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
        ∑ r : Fin m, ∑ t : Fin m, (G.edgeDensity (W ab.1 r) (W ab.2 t) : ℝ) ^ 2 ≤
        (∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
          ∑ r : Fin m, ∑ t : Fin m, (G.edgeDensity (subU ab.1 r) (subU ab.2 t) : ℝ) ^ 2) +
        (((k * m : ℕ) : ℝ) ^ 2) * (6 / (s : ℝ)) := by
      have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)).offDiag)
        (fun ab _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
          (fun r _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
            (fun t _ => hterm_le ab.1 ab.2 r t)))
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hoff_le : (((Finset.univ : Finset (Fin k)).offDiag.card : ℝ)) ≤ (k : ℝ) ^ 2 := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
        have : k * k - k ≤ k * k := Nat.sub_le _ _
        have hcast : ((k * k - k : ℕ) : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast this
        linarith [sq (k : ℝ)]
      have hconst_le : (((Finset.univ : Finset (Fin k)).offDiag.card : ℝ)) *
          ((m : ℝ) * ((m : ℝ) * (6 / (s : ℝ)))) ≤ (((k * m : ℕ) : ℝ) ^ 2) * (6 / (s : ℝ)) := by
        have h1 : (((k * m : ℕ) : ℝ) ^ 2) * (6 / (s : ℝ)) =
            (k : ℝ) ^ 2 * ((m : ℝ) * ((m : ℝ) * (6 / (s : ℝ)))) := by push_cast; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right hoff_le (by positivity)
      linarith
    -- Inject `(a, b, r, t)` with `a ≠ b` into `Q.parts.offDiag` via `(subU a r, subU b t)`!
    have hsub_sum_le : ∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
        ∑ r : Fin m, ∑ t : Fin m, (G.edgeDensity (subU ab.1 r) (subU ab.2 t) : ℝ) ^ 2 ≤
        ∑ uv ∈ Q.parts.offDiag, (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 := by
      let idx := (Finset.univ : Finset (Fin k)).offDiag ×ˢ
        ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)))
      have hlhs : ∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
          ∑ r : Fin m, ∑ t : Fin m, (G.edgeDensity (subU ab.1 r) (subU ab.2 t) : ℝ) ^ 2 =
          ∑ x ∈ idx, (G.edgeDensity (subU x.1.1 x.2.1) (subU x.1.2 x.2.2) : ℝ) ^ 2 := by
        dsimp only [idx]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun ab _ => ?_)
        rw [Finset.sum_product]
      rw [hlhs]
      let f : (Fin k × Fin k) × (Fin m × Fin m) → Finset V × Finset V :=
        fun x => (subU x.1.1 x.2.1, subU x.1.2 x.2.2)
      have hinj : Set.InjOn f (idx : Set _) := by
        rintro ⟨⟨a₁, b₁⟩, ⟨r₁, t₁⟩⟩ _ ⟨⟨a₂, b₂⟩, ⟨r₂, t₂⟩⟩ _ heq
        have h1 : (a₁, r₁) = (a₂, r₂) := hsub_inj (show subU a₁ r₁ = subU a₂ r₂ from congrArg Prod.fst heq)
        have h2 : (b₁, t₁) = (b₂, t₂) := hsub_inj (show subU b₁ t₁ = subU b₂ t₂ from congrArg Prod.snd heq)
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        rfl
      have hsub : idx.image f ⊆ Q.parts.offDiag := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨⟨⟨a, b⟩, ⟨r, t⟩⟩, hx, rfl⟩
        have hab : a ≠ b := (Finset.mem_offDiag.mp (Finset.mem_product.mp hx).1).2.2
        refine Finset.mem_offDiag.mpr ⟨hsub_mem a r, hsub_mem b t, fun heq => ?_⟩
        have hpair : (a, r) = (b, t) := hsub_inj heq
        exact hab (congrArg Prod.fst hpair)
      have heq_img : ∑ x ∈ idx, (G.edgeDensity (subU x.1.1 x.2.1) (subU x.1.2 x.2.2) : ℝ) ^ 2 =
          ∑ uv ∈ idx.image f, (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 :=
        (Finset.sum_image (f := fun uv : Finset V × Finset V => (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2)
          (fun x hx y hy h => hinj hx hy h)).symm
      rw [heq_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    rw [Finpartition.coe_energy, hQkm]
    have hdenom : (0 : ℝ) < (((k * m : ℕ) : ℝ) ^ 2) := by positivity
    rw [div_le_iff₀ hdenom, add_mul, div_mul_cancel₀ _ hdenom.ne']
    linarith
  -- Step B: Lower bound on second term `(∑_{a≠b} d(Wbig a, Wbig b)^2) / k^2 ≥ P.energy G - 6 / s`.
  have hP_lower : (P.energy G : ℝ) - 6 / (s : ℝ) ≤
      (∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
        (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) ^ 2) / ((k : ℝ) ^ 2) := by
    have hterm_ge : ∀ a b : Fin k,
        (G.edgeDensity (U a).1 (U b).1 : ℝ) ^ 2 - 6 / (s : ℝ) ≤
          (G.edgeDensity (Wbig a) (Wbig b) : ℝ) ^ 2 := by
      intro a b
      have hd := edgeDensity_subset_diff_le G (hWbig_sub a) (hWbig_sub b)
        (hWbig_card a) (hWbig_card b) (hU_card a) (hU_card b) (by nlinarith) (by nlinarith)
      have hdiv_eq : 3 * ((m : ℝ) / ((m * s : ℕ) : ℝ)) = 3 / (s : ℝ) := by
        rw [Nat.cast_mul]; field_simp
      rw [hdiv_eq] at hd
      have hsq := hsq_diff (x := (G.edgeDensity (Wbig a) (Wbig b) : ℝ))
        (y := (G.edgeDensity (U a).1 (U b).1 : ℝ))
        (by exact_mod_cast G.edgeDensity_nonneg (Wbig a) (Wbig b))
        (by exact_mod_cast G.edgeDensity_le_one (Wbig a) (Wbig b))
        (by exact_mod_cast G.edgeDensity_nonneg (U a).1 (U b).1)
        (by exact_mod_cast G.edgeDensity_le_one (U a).1 (U b).1)
      have h2hd : 2 * |(G.edgeDensity (Wbig a) (Wbig b) : ℝ) - (G.edgeDensity (U a).1 (U b).1 : ℝ)| ≤
          6 / (s : ℝ) := by
        have h6 : 2 * (3 / (s : ℝ)) = 6 / (s : ℝ) := by ring
        linarith
      have h1 := (abs_le.mp (hsq.trans h2hd)).1
      linarith
    have hbij : ∑ uv ∈ P.parts.offDiag, (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2 =
        ∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag, (G.edgeDensity (U ab.1).1 (U ab.2).1 : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun uv huv => (U.symm ⟨uv.1, (Finset.mem_offDiag.mp huv).1⟩,
          U.symm ⟨uv.2, (Finset.mem_offDiag.mp huv).2.1⟩)) ?_ ?_ ?_ ?_
      · intro uv huv
        obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp huv
        refine Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hne ?_⟩
        exact congrArg Subtype.val (U.symm.injective h)
      · intro uv₁ h1 uv₂ h2 h
        have h1' := U.symm.injective (congrArg Prod.fst h)
        have h2' := U.symm.injective (congrArg Prod.snd h)
        exact Prod.ext (congrArg Subtype.val h1') (congrArg Subtype.val h2')
      · rintro ⟨a, b⟩ hab
        have hne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
        refine ⟨((U a).1, (U b).1), Finset.mem_offDiag.mpr ⟨(U a).2, (U b).2, fun h => hne (U.injective (Subtype.ext h))⟩, ?_⟩
        simp
      · intro uv huv; simp
    have hsum_ge : (∑ uv ∈ P.parts.offDiag, (G.edgeDensity uv.1 uv.2 : ℝ) ^ 2) -
        ((k : ℝ) ^ 2) * (6 / (s : ℝ)) ≤
        ∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag, (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) ^ 2 := by
      rw [hbij]
      have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)).offDiag)
        (fun ab _ => hterm_ge ab.1 ab.2)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hle
      have hoff_le : (((Finset.univ : Finset (Fin k)).offDiag.card : ℝ)) ≤ (k : ℝ) ^ 2 := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
        have hcast : ((k * k - k : ℕ) : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast Nat.sub_le (k * k) k
        linarith [sq (k : ℝ)]
      have := mul_le_mul_of_nonneg_right hoff_le (by positivity : 0 ≤ 6 / (s : ℝ))
      linarith
    rw [Finpartition.coe_energy, hPk]
    have hdenom : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hdenom, sub_mul, div_mul_cancel₀ _ hdenom.ne']
    linarith [hsum_ge]
  -- Combine `hvar_pair`, `hQ_upper`, and `hP_lower`!
  have hsplit_var : (∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
      ∑ r : Fin m, ∑ t : Fin m,
        ((G.edgeDensity (W ab.1 r) (W ab.2 t) : ℝ) - (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ)) ^ 2) /
      (((k * m : ℕ) : ℝ) ^ 2) =
      (∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
        ∑ r : Fin m, ∑ t : Fin m, (G.edgeDensity (W ab.1 r) (W ab.2 t) : ℝ) ^ 2) / (((k * m : ℕ) : ℝ) ^ 2) -
      (∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
        (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) ^ 2) / ((k : ℝ) ^ 2) := by
    simp_rw [hvar_pair, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div]
    congr 1
    rw [Nat.cast_mul, mul_pow]
    field_simp
  rw [hsplit_var]
  have h12 : 6 / (s : ℝ) + 6 / (s : ℝ) = 12 / (s : ℝ) := by ring
  linarith

end VarianceBound

/-! ### Part 5: Orthogonal Latin Squares on `Fin m'` for Odd `m'` -/

section LatinSquares

/-- Four coordinates `(r, t, (r + t) % m', (r + 2 * t) % m')` on `Fin m' × Fin m'`. -/
def latinCoord {m' : ℕ} (hm' : 0 < m') (pos : Fin 4) (r t : Fin m') : Fin m' :=
  match pos with
  | 0 => r
  | 1 => t
  | 2 => ⟨(r.1 + t.1) % m', Nat.mod_lt _ hm'⟩
  | 3 => ⟨(r.1 + 2 * t.1) % m', Nat.mod_lt _ hm'⟩

/-- For any odd `m' ≥ 1` and any two distinct coordinate positions `p ≠ q` in `Fin 4`,
the map `(r, t) ↦ (latinCoord p r t, latinCoord q r t)` is injective on `Fin m' × Fin m'`. -/
lemma latinCoord_pair_inj {m' : ℕ} (hm'_odd : m' % 2 = 1) {p q : Fin 4} (hpq : p ≠ q) :
    Function.Injective (fun rt : Fin m' × Fin m' =>
      (latinCoord (by omega : 0 < m') p rt.1 rt.2, latinCoord (by omega : 0 < m') q rt.1 rt.2)) := by
  have hm' : 0 < m' := by omega
  have hcop : Nat.Coprime 2 m' := by
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr hm'_odd
  have hmod_cancel_left : ∀ {a b c : ℕ}, b < m' → c < m' → (a + b) % m' = (a + c) % m' → b = c := by
    intro a b c hb hc h
    have hme : a + b ≡ a + c [MOD m'] := h
    have hbc : b ≡ c [MOD m'] := Nat.ModEq.add_left_cancel' a hme
    change b % m' = c % m' at hbc
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at hbc
    exact hbc
  have hmod_cancel_two : ∀ {a b c : ℕ}, b < m' → c < m' → (a + 2 * b) % m' = (a + 2 * c) % m' → b = c := by
    intro a b c hb hc h
    have hme : a + 2 * b ≡ a + 2 * c [MOD m'] := h
    have h2 : 2 * b ≡ 2 * c [MOD m'] := Nat.ModEq.add_left_cancel' a hme
    have hbc : b ≡ c [MOD m'] := Nat.ModEq.cancel_left_of_coprime hcop.symm h2
    change b % m' = c % m' at hbc
    rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at hbc
    exact hbc
  have hmod_cancel_23 : ∀ {r₁ t₁ r₂ t₂ : ℕ}, r₁ < m' → t₁ < m' → r₂ < m' → t₂ < m' →
      (r₁ + t₁) % m' = (r₂ + t₂) % m' → (r₁ + 2 * t₁) % m' = (r₂ + 2 * t₂) % m' →
      r₁ = r₂ ∧ t₁ = t₂ := by
    intro r₁ t₁ r₂ t₂ hr₁ ht₁ hr₂ ht₂ h12 h13
    have hm1 : r₁ + t₁ ≡ r₂ + t₂ [MOD m'] := h12
    have hm2 : r₁ + t₁ + t₁ ≡ r₂ + t₂ + t₂ [MOD m'] := by
      have e1 : r₁ + t₁ + t₁ = r₁ + 2 * t₁ := by omega
      have e2 : r₂ + t₂ + t₂ = r₂ + 2 * t₂ := by omega
      rw [e1, e2]; exact h13
    have hm3 : r₁ + t₁ + t₁ ≡ r₁ + t₁ + t₂ [MOD m'] :=
      hm2.trans ((hm1.symm).add_right t₂)
    have ht_eq : t₁ = t₂ := hmod_cancel_left ht₁ ht₂ hm3
    subst ht_eq
    have hr_eq : r₁ = r₂ := hmod_cancel_left hr₁ hr₂ (by
      rw [Nat.add_comm t₁ r₁, Nat.add_comm t₁ r₂]; exact h12)
    exact ⟨hr_eq, rfl⟩
  rintro ⟨r₁, t₁⟩ ⟨r₂, t₂⟩ heq
  have hp : latinCoord hm' p r₁ t₁ = latinCoord hm' p r₂ t₂ := congrArg Prod.fst heq
  have hq : latinCoord hm' q r₁ t₁ = latinCoord hm' q r₂ t₂ := congrArg Prod.snd heq
  fin_cases p <;> fin_cases q <;> simp only [latinCoord] at hp hq
  · exact (hpq rfl).elim
  · exact Prod.ext hp hq
  · subst hp
    exact Prod.ext rfl (Fin.ext (hmod_cancel_left t₁.2 t₂.2 (congrArg Fin.val hq)))
  · subst hp
    exact Prod.ext rfl (Fin.ext (hmod_cancel_two t₁.2 t₂.2 (congrArg Fin.val hq)))
  · exact Prod.ext hq hp
  · exact (hpq rfl).elim
  · subst hp
    have hr : r₁.1 = r₂.1 := hmod_cancel_left r₁.2 r₂.2 (by
      have hv := congrArg Fin.val hq; dsimp only at hv
      rw [Nat.add_comm t₁.1 r₁.1, Nat.add_comm t₁.1 r₂.1]; exact hv)
    exact Prod.ext (Fin.ext hr) rfl
  · subst hp
    have hr : r₁.1 = r₂.1 := hmod_cancel_left r₁.2 r₂.2 (by
      have hv := congrArg Fin.val hq; dsimp only at hv
      rw [Nat.add_comm (2 * t₁.1) r₁.1, Nat.add_comm (2 * t₁.1) r₂.1]; exact hv)
    exact Prod.ext (Fin.ext hr) rfl
  · subst hq
    exact Prod.ext rfl (Fin.ext (hmod_cancel_left t₁.2 t₂.2 (congrArg Fin.val hp)))
  · subst hq
    have hr : r₁.1 = r₂.1 := hmod_cancel_left r₁.2 r₂.2 (by
      have hv := congrArg Fin.val hp; dsimp only at hv
      rw [Nat.add_comm t₁.1 r₁.1, Nat.add_comm t₁.1 r₂.1]; exact hv)
    exact Prod.ext (Fin.ext hr) rfl
  · exact (hpq rfl).elim
  · obtain ⟨hr, ht⟩ := hmod_cancel_23 r₁.2 t₁.2 r₂.2 t₂.2 (congrArg Fin.val hp) (congrArg Fin.val hq)
    exact Prod.ext (Fin.ext hr) (Fin.ext ht)
  · subst hq
    exact Prod.ext rfl (Fin.ext (hmod_cancel_two t₁.2 t₂.2 (congrArg Fin.val hp)))
  · subst hq
    have hr : r₁.1 = r₂.1 := hmod_cancel_left r₁.2 r₂.2 (by
      have hv := congrArg Fin.val hp; dsimp only at hv
      rw [Nat.add_comm (2 * t₁.1) r₁.1, Nat.add_comm (2 * t₁.1) r₂.1]; exact hv)
    exact Prod.ext (Fin.ext hr) rfl
  · obtain ⟨hr, ht⟩ := hmod_cancel_23 r₁.2 t₁.2 r₂.2 t₂.2 (congrArg Fin.val hq) (congrArg Fin.val hp)
    exact Prod.ext (Fin.ext hr) (Fin.ext ht)
  · exact (hpq rfl).elim

end LatinSquares

end JSP000098
