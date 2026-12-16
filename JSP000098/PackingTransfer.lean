import JSP000098.RegularPacking
import JSP000098.StrongRegularity

/-!
# Uniform `{K_3, K_4}` Packing Transfer Theorem

This module proves the unconditional uniform `{K_3, K_4}` packing transfer theorem:
for every `ε > 0`, there exists `T : ℕ` such that every graph `G` on `n ≥ T` vertices satisfies
`W4Frac G - (W4 G : ℝ) ≤ ε * n ^ 2`.

The proof combines:
1. Two-level / strong regularity (`strong_regularity`), yielding equipartitions `P` (`k` parts)
   and `Q` (`k * m` parts) with `Q.IsUniform G (F k)` and `Q.energy G < P.energy G + η`.
2. Coarse edge cleaning (`coarseCleanedGraph`) + edge-deletion stability
   (`W4Frac_sub_le_five_mul_edge_diff`).
3. Subcluster density variance control (`energy_variance_bound`).
4. Orthogonal Latin-square sub-tuple decomposition (`latinCoord_pair_inj`) and deterministic
   regular edge-splitting (`exists_regular_edge_splitting`).
5. Uniform regular 3-partite triangle packing (`regular_tri_packing`) and 4-partite `K_4` packing
   (`regular_k4_packing`), assembled across pairwise edge-disjoint split subgraphs into a single
   integral mixed packing witnessing `W4 G ≥ W4Frac G - ε * n ^ 2`.
-/

namespace JSP000098

open SimpleGraph Finpartition

/-! ### Part 1: Coarse Cleaned Graph and Edge-Count Bound -/

section CoarseCleanup

/-- Subgraph of `G` retaining only edges between distinct trimmed coarse clusters `Wbig a, Wbig b`
whose density is at least `d₀`. -/
private def coarseCleanedGraph {V : Type*} [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wbig : Fin k → Finset V) (d₀ : ℝ) :
    SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∃ a b : Fin k, a ≠ b ∧ x ∈ Wbig a ∧ y ∈ Wbig b ∧
    d₀ ≤ (G.edgeDensity (Wbig a) (Wbig b) : ℝ)
  symm := ⟨fun _ _ ⟨hadj, a, b, hab, hx, hy, hd⟩ =>
    ⟨hadj.symm, b, a, hab.symm, hy, hx, by rwa [SimpleGraph.edgeDensity_comm]⟩⟩
  loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl x hadj⟩

private lemma coarseCleanedGraph_le {V : Type*} [DecidableEq V] {k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wbig : Fin k → Finset V) (d₀ : ℝ) :
    coarseCleanedGraph G Wbig d₀ ≤ G := fun _ _ h => h.1

/-- Upper bound on the number of edges deleted when passing from `G` to `coarseCleanedGraph`. -/
private lemma card_sdiff_coarseCleanedGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    {k m s : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (Wbig : Fin k → Finset V)
    (hW_disj : ∀ a b : Fin k, a ≠ b → Disjoint (Wbig a) (Wbig b))
    (hW_card : ∀ a : Fin k, (Wbig a).card = m * s)
    (hk : 1 ≤ k) (hkm_le : k * (m * s) ≤ Fintype.card V)
    (hrem_le : Fintype.card V - k * (m * s) ≤ k * m)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) [DecidableRel (coarseCleanedGraph G Wbig d₀).Adj] :
    ((G.edgeFinset \ (coarseCleanedGraph G Wbig d₀).edgeFinset).card : ℝ) ≤
      ((k * m : ℕ) : ℝ) * (Fintype.card V : ℝ) +
      (Fintype.card V : ℝ) ^ 2 / (2 * (k : ℝ)) +
      (d₀ / 2) * (Fintype.card V : ℝ) ^ 2 := by
  letI : DecidablePred (fun ab : Fin k × Fin k => (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) < d₀) :=
    Classical.decPred _
  let G₁ := coarseCleanedGraph G Wbig d₀
  let E_del := G.edgeFinset \ G₁.edgeFinset
  let OrdDel := (Finset.univ ×ˢ Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ ¬ G₁.Adj p.1 p.2)
  -- `2 * E_del.card ≤ OrdDel.card` (each deleted undirected edge gives 2 distinct ordered pairs).
  have h2_le : 2 * E_del.card ≤ OrdDel.card := by
    have hmap : E_del.biUnion (fun e => OrdDel.filter (fun p => s(p.1, p.2) = e)) ⊆ OrdDel :=
      Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _)
    have hdisj : (E_del : Set (Sym2 V)).PairwiseDisjoint
        (fun e => OrdDel.filter (fun p => s(p.1, p.2) = e)) := by
      intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have heach : ∀ e ∈ E_del, 2 ≤ (OrdDel.filter (fun p => s(p.1, p.2) = e)).card := by
      intro e he
      obtain ⟨heG, heNot⟩ := Finset.mem_sdiff.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
        have hnot1 : ¬ G₁.Adj u v := fun h => heNot (SimpleGraph.mem_edgeFinset.mpr h)
        have hne : u ≠ v := G.ne_of_adj huv
        have h1 : (u, v) ∈ OrdDel.filter (fun p => s(p.1, p.2) = s(u, v)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            huv, hnot1⟩, rfl⟩
        have h2 : (v, u) ∈ OrdDel.filter (fun p => s(p.1, p.2) = s(u, v)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            huv.symm, fun h => hnot1 h.symm⟩, Sym2.eq_swap⟩
        have hpair_ne : (u, v) ≠ (v, u) := fun h => hne (congrArg Prod.fst h)
        have hsub : ({(u, v), (v, u)} : Finset (V × V)) ⊆ OrdDel.filter (fun p => s(p.1, p.2) = s(u, v)) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc2 : ({(u, v), (v, u)} : Finset (V × V)).card = 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [hpair_ne]
        exact hc2 ▸ Finset.card_le_card hsub
    calc 2 * E_del.card = ∑ _e ∈ E_del, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ E_del, (OrdDel.filter (fun p => s(p.1, p.2) = e)).card := Finset.sum_le_sum heach
      _ = (E_del.biUnion (fun e => OrdDel.filter (fun p => s(p.1, p.2) = e))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ OrdDel.card := Finset.card_le_card hmap
  -- Cover `OrdDel` by trimmed pairs, intra-cluster pairs, and sparse inter-cluster pairs.
  let Uall : Finset V := Finset.univ.biUnion Wbig
  let T : Finset V := Finset.univ \ Uall
  have hUall_card : Uall.card = k * (m * s) := by
    dsimp only [Uall]
    rw [Finset.card_biUnion (fun a _ b _ hab => hW_disj a b hab)]
    simp [hW_card]
  have hT_card : T.card ≤ k * m := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hUall_card]
    exact hrem_le
  let P_trim := (T ×ˢ (Finset.univ : Finset V)) ∪ ((Finset.univ : Finset V) ×ˢ T)
  let P_in := (Finset.univ : Finset (Fin k)).biUnion (fun a => Wbig a ×ˢ Wbig a)
  let P_sp := ((Finset.univ : Finset (Fin k)).offDiag.filter
      (fun ab => (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) < d₀)).biUnion
      (fun ab => G.interedges (Wbig ab.1) (Wbig ab.2))
  have hcov : OrdDel ⊆ P_trim ∪ P_in ∪ P_sp := by
    rintro ⟨x, y⟩ hp
    obtain ⟨_, hadj, hnot1⟩ := Finset.mem_filter.mp hp
    by_cases hx : x ∈ Uall
    · by_cases hy : y ∈ Uall
      · rcases Finset.mem_biUnion.mp hx with ⟨a, _, hxa⟩
        rcases Finset.mem_biUnion.mp hy with ⟨b, _, hyb⟩
        by_cases hab : a = b
        · subst hab
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_product.mpr ⟨hxa, hyb⟩⟩))
        · have hlt : (G.edgeDensity (Wbig a) (Wbig b) : ℝ) < d₀ := by
            by_contra hge; push Not at hge
            exact hnot1 ⟨hadj, a, b, hab, hxa, hyb, hge⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩, hlt⟩,
             G.mem_interedges_iff.mpr ⟨hxa, hyb, hadj⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_univ x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩, Finset.mem_univ y⟩)))
  have hP_trim : (P_trim.card : ℝ) ≤ 2 * ((k * m : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
    have hnat : P_trim.card ≤ 2 * (k * m) * Fintype.card V := by
      calc P_trim.card ≤ (T ×ˢ Finset.univ).card + (Finset.univ ×ˢ T).card := Finset.card_union_le _ _
        _ = T.card * Fintype.card V + Fintype.card V * T.card := by
            rw [Finset.card_product, Finset.card_product, Finset.card_univ]
        _ = 2 * T.card * Fintype.card V := by ring
        _ ≤ 2 * (k * m) * Fintype.card V := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hT_card)
    exact_mod_cast hnat
  have hkms_le_n : ((k * (m * s) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hkm_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_in : (P_in.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / (k : ℝ) := by
    have hnat : P_in.card ≤ k * ((m * s) * (m * s)) := by
      calc P_in.card ≤ ∑ a : Fin k, (Wbig a ×ˢ Wbig a).card := Finset.card_biUnion_le
        _ = ∑ _a : Fin k, (m * s) * (m * s) :=
            Finset.sum_congr rfl (fun a _ => by rw [Finset.card_product, hW_card a])
        _ = k * ((m * s) * (m * s)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcast : (P_in.card : ℝ) ≤ (k : ℝ) * (((m * s : ℕ) : ℝ) ^ 2) := by
      have : (P_in.card : ℝ) ≤ (k : ℝ) * (((m * s : ℕ) : ℝ) * ((m * s : ℕ) : ℝ)) := by exact_mod_cast hnat
      linarith [sq ((m * s : ℕ) : ℝ)]
    have hsq : ((k : ℝ) * ((m * s : ℕ) : ℝ)) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 := by
      have hle : (k : ℝ) * ((m * s : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
        simpa [Nat.cast_mul] using hkms_le_n
      exact pow_le_pow_left₀ (by positivity) hle 2
    rw [le_div_iff₀ hk_pos]
    nlinarith
  have hP_sp : (P_sp.card : ℝ) ≤ d₀ * (Fintype.card V : ℝ) ^ 2 := by
    have hnat : P_sp.card ≤
        ∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag.filter
          (fun ab => (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) < d₀),
          (G.interedges (Wbig ab.1) (Wbig ab.2)).card := Finset.card_biUnion_le
    have hcast : (P_sp.card : ℝ) ≤
        ∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag.filter
          (fun ab => (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) < d₀),
          ((G.interedges (Wbig ab.1) (Wbig ab.2)).card : ℝ) := by exact_mod_cast hnat
    have heach : ∀ ab ∈ (Finset.univ : Finset (Fin k)).offDiag.filter
        (fun ab => (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) < d₀),
        ((G.interedges (Wbig ab.1) (Wbig ab.2)).card : ℝ) ≤ d₀ * (((m * s : ℕ) : ℝ) ^ 2) := by
      intro ab hab
      have hlt : (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) < d₀ := (Finset.mem_filter.mp hab).2
      by_cases hms0 : m * s = 0
      · have h0 : (G.interedges (Wbig ab.1) (Wbig ab.2)).card = 0 := by
          have := G.card_interedges_le_mul (Wbig ab.1) (Wbig ab.2)
          rw [hW_card, hW_card, hms0] at this; omega
        rw [h0, Nat.cast_zero]; positivity
      · have hms_r : (0 : ℝ) < (m : ℝ) * (s : ℝ) := by
          have : 0 < m * s := Nat.pos_of_ne_zero hms0
          exact_mod_cast this
        rw [SimpleGraph.edgeDensity_def, hW_card, hW_card] at hlt
        push_cast at hlt
        rw [div_lt_iff₀ (mul_pos hms_r hms_r)] at hlt
        have heq_ms : ((m * s : ℕ) : ℝ) ^ 2 = ((m : ℝ) * (s : ℝ)) * ((m : ℝ) * (s : ℝ)) := by
          push_cast; ring
        rw [heq_ms]
        linarith
    have hcard_le_k2 : (((Finset.univ : Finset (Fin k)).offDiag.filter
        (fun ab => (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) < d₀)).card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1 : ((Finset.univ : Finset (Fin k)).offDiag.filter
          (fun ab => (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) < d₀)).card ≤ k * k := by
        calc _ ≤ (Finset.univ : Finset (Fin k)).offDiag.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = k * k - k := by rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
          _ ≤ k * k := Nat.sub_le _ _
      have hcast1 : (((Finset.univ : Finset (Fin k)).offDiag.filter
          (fun ab => (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) < d₀)).card : ℝ) ≤ (k : ℝ) * (k : ℝ) := by
        exact_mod_cast h1
      linarith [sq (k : ℝ)]
    have hsq : ((k : ℝ) * ((m * s : ℕ) : ℝ)) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 := by
      have hle : (k : ℝ) * ((m * s : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by simpa [Nat.cast_mul] using hkms_le_n
      exact pow_le_pow_left₀ (by positivity) hle 2
    calc (P_sp.card : ℝ)
        ≤ ∑ _ab ∈ (Finset.univ : Finset (Fin k)).offDiag.filter
            (fun ab => (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) < d₀),
            (d₀ * (((m * s : ℕ) : ℝ) ^ 2)) := hcast.trans (Finset.sum_le_sum heach)
      _ = (((Finset.univ : Finset (Fin k)).offDiag.filter
            (fun ab => (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ) < d₀)).card : ℝ) *
            (d₀ * (((m * s : ℕ) : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ 2 * (d₀ * (((m * s : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard_le_k2 (by positivity)
      _ = d₀ * ((k : ℝ) * ((m * s : ℕ) : ℝ)) ^ 2 := by ring
      _ ≤ d₀ * (Fintype.card V : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hd₀
  have hOrd_le : (OrdDel.card : ℝ) ≤ (P_trim.card : ℝ) + (P_in.card : ℝ) + (P_sp.card : ℝ) := by
    have hnat : OrdDel.card ≤ P_trim.card + P_in.card + P_sp.card :=
      (Finset.card_le_card hcov).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hnat
  have h2_r : 2 * ((G.edgeFinset \ (coarseCleanedGraph G Wbig d₀).edgeFinset).card : ℝ) ≤ (OrdDel.card : ℝ) := by
    exact_mod_cast h2_le
  have htrim2 : 2 * ((k * m : ℕ) : ℝ) * (Fintype.card V : ℝ) =
      2 * (((k * m : ℕ) : ℝ) * (Fintype.card V : ℝ)) := by ring
  have h2k : (Fintype.card V : ℝ) ^ 2 / (k : ℝ) = 2 * ((Fintype.card V : ℝ) ^ 2 / (2 * (k : ℝ))) := by ring
  have hd02 : d₀ * (Fintype.card V : ℝ) ^ 2 = 2 * ((d₀ / 2) * (Fintype.card V : ℝ) ^ 2) := by ring
  linarith

end CoarseCleanup

/-! ### Part 2: Disjoint-Pair Union Graphs & `BipRegular` Transfer -/

section UnionGraphs

/-- Union of bipartite graphs indexed by pairs `i < j` in `Fin r`. -/
private def triUnionGraph {V : Type*} (H₀₁ H₀₂ H₁₂ : SimpleGraph V) : SimpleGraph V :=
  H₀₁ ⊔ H₀₂ ⊔ H₁₂

private def k4UnionGraph {V : Type*} (H₀₁ H₀₂ H₀₃ H₁₂ H₁₃ H₂₃ : SimpleGraph V) : SimpleGraph V :=
  H₀₁ ⊔ H₀₂ ⊔ H₀₃ ⊔ H₁₂ ⊔ H₁₃ ⊔ H₂₃

/-- If two graphs agree on adjacency between `A` and `B`, then `BipRegular` transfers between them. -/
private lemma bipRegular_congr_adj {V : Type*} {H₁ H₂ : SimpleGraph V}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {A B : Finset V} {p γ : ℝ}
    (hagree : ∀ x ∈ A, ∀ y ∈ B, H₁.Adj x y ↔ H₂.Adj x y)
    (hreg : BipRegular H₁ A B p γ) : BipRegular H₂ A B p γ := by
  intro X hX Y hY hXc hYc
  have heq : H₂.interedges X Y = H₁.interedges X Y := by
    ext ⟨x, y⟩
    simp only [H₁.mem_interedges_iff, H₂.mem_interedges_iff]
    constructor
    · rintro ⟨hx, hy, hadj⟩; exact ⟨hx, hy, (hagree x (hX hx) y (hY hy)).mpr hadj⟩
    · rintro ⟨hx, hy, hadj⟩; exact ⟨hx, hy, (hagree x (hX hx) y (hY hy)).mp hadj⟩
  rw [heq]
  exact hreg X hX Y hY hXc hYc

/-- Regularity transfer to `triUnionGraph` when the three constituent graphs live between the three
distinct pairs of three disjoint vertex sets `W 0, W 1, W 2`. -/
private lemma triUnionGraph_bipRegular {V : Type*} [DecidableEq V]
    {H₀₁ H₀₂ H₁₂ : SimpleGraph V}
    {W : Fin 3 → Finset V} {p γ : ℝ}
    (hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (W i) (W j))
    (he01 : ∀ u v, H₀₁.Adj u v → (u ∈ W 0 ∧ v ∈ W 1) ∨ (u ∈ W 1 ∧ v ∈ W 0))
    (he02 : ∀ u v, H₀₂.Adj u v → (u ∈ W 0 ∧ v ∈ W 2) ∨ (u ∈ W 2 ∧ v ∈ W 0))
    (he12 : ∀ u v, H₁₂.Adj u v → (u ∈ W 1 ∧ v ∈ W 2) ∨ (u ∈ W 2 ∧ v ∈ W 1))
    (hr01 : @BipRegular V H₀₁ (Classical.decRel _) (W 0) (W 1) p γ)
    (hr02 : @BipRegular V H₀₂ (Classical.decRel _) (W 0) (W 2) p γ)
    (hr12 : @BipRegular V H₁₂ (Classical.decRel _) (W 1) (W 2) p γ) :
    ∀ i j : Fin 3, i ≠ j →
      @BipRegular V (triUnionGraph H₀₁ H₀₂ H₁₂) (Classical.decRel _) (W i) (W j) p γ := by
  letI : DecidableRel H₀₁.Adj := Classical.decRel _
  letI : DecidableRel H₀₂.Adj := Classical.decRel _
  letI : DecidableRel H₁₂.Adj := Classical.decRel _
  letI : DecidableRel (triUnionGraph H₀₁ H₀₂ H₁₂).Adj := Classical.decRel _
  have hkill : ∀ {i j c d : Fin 3} {G' : SimpleGraph V} {u v : V},
      (∀ x y, G'.Adj x y → (x ∈ W c ∧ y ∈ W d) ∨ (x ∈ W d ∧ y ∈ W c)) →
      (i ≠ c ∧ i ≠ d ∨ j ≠ c ∧ j ≠ d) → u ∈ W i → v ∈ W j → ¬ G'.Adj u v := by
    intro i j c d G' u v he hne hu hv hadj
    rcases he u v hadj with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
    · rcases hne with ⟨hic, _⟩ | ⟨_, hjd⟩
      · exact Finset.disjoint_left.mp (hdisj i c hic) hu hu1
      · exact Finset.disjoint_left.mp (hdisj j d hjd) hv hv1
    · rcases hne with ⟨_, hid⟩ | ⟨hjc, _⟩
      · exact Finset.disjoint_left.mp (hdisj i d hid) hu hu1
      · exact Finset.disjoint_left.mp (hdisj j c hjc) hv hv1
  have hreg_lt : ∀ i j : Fin 3, i < j →
      @BipRegular V (triUnionGraph H₀₁ H₀₂ H₁₂) (Classical.decRel _) (W i) (W j) p γ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · refine bipRegular_congr_adj ?_ hr01
      intro u hu v hv; constructor
      · intro h; exact Or.inl (Or.inl h)
      · rintro ((h | h) | h)
        · exact h
        · exact (hkill he02 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he12 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
    · refine bipRegular_congr_adj ?_ hr02
      intro u hu v hv; constructor
      · intro h; exact Or.inl (Or.inr h)
      · rintro ((h | h) | h)
        · exact (hkill he01 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact h
        · exact (hkill he12 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
    · refine bipRegular_congr_adj ?_ hr12
      intro u hu v hv; constructor
      · intro h; exact Or.inr h
      · rintro ((h | h) | h)
        · exact (hkill he01 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he02 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact h
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hreg_lt i j hlt
  · exact bipRegular_symm (hreg_lt j i hgt)

/-- Regularity transfer to `k4UnionGraph` when the six constituent graphs live between the six
distinct pairs of four disjoint vertex sets `W 0, W 1, W 2, W 3`. -/
private lemma k4UnionGraph_bipRegular {V : Type*} [DecidableEq V]
    {H₀₁ H₀₂ H₀₃ H₁₂ H₁₃ H₂₃ : SimpleGraph V}
    {W : Fin 4 → Finset V} {p γ : ℝ}
    (hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (W i) (W j))
    (he01 : ∀ u v, H₀₁.Adj u v → (u ∈ W 0 ∧ v ∈ W 1) ∨ (u ∈ W 1 ∧ v ∈ W 0))
    (he02 : ∀ u v, H₀₂.Adj u v → (u ∈ W 0 ∧ v ∈ W 2) ∨ (u ∈ W 2 ∧ v ∈ W 0))
    (he03 : ∀ u v, H₀₃.Adj u v → (u ∈ W 0 ∧ v ∈ W 3) ∨ (u ∈ W 3 ∧ v ∈ W 0))
    (he12 : ∀ u v, H₁₂.Adj u v → (u ∈ W 1 ∧ v ∈ W 2) ∨ (u ∈ W 2 ∧ v ∈ W 1))
    (he13 : ∀ u v, H₁₃.Adj u v → (u ∈ W 1 ∧ v ∈ W 3) ∨ (u ∈ W 3 ∧ v ∈ W 1))
    (he23 : ∀ u v, H₂₃.Adj u v → (u ∈ W 2 ∧ v ∈ W 3) ∨ (u ∈ W 3 ∧ v ∈ W 2))
    (hr01 : @BipRegular V H₀₁ (Classical.decRel _) (W 0) (W 1) p γ)
    (hr02 : @BipRegular V H₀₂ (Classical.decRel _) (W 0) (W 2) p γ)
    (hr03 : @BipRegular V H₀₃ (Classical.decRel _) (W 0) (W 3) p γ)
    (hr12 : @BipRegular V H₁₂ (Classical.decRel _) (W 1) (W 2) p γ)
    (hr13 : @BipRegular V H₁₃ (Classical.decRel _) (W 1) (W 3) p γ)
    (hr23 : @BipRegular V H₂₃ (Classical.decRel _) (W 2) (W 3) p γ) :
    ∀ i j : Fin 4, i ≠ j →
      @BipRegular V (k4UnionGraph H₀₁ H₀₂ H₀₃ H₁₂ H₁₃ H₂₃) (Classical.decRel _) (W i) (W j) p γ := by
  letI : DecidableRel H₀₁.Adj := Classical.decRel _
  letI : DecidableRel H₀₂.Adj := Classical.decRel _
  letI : DecidableRel H₀₃.Adj := Classical.decRel _
  letI : DecidableRel H₁₂.Adj := Classical.decRel _
  letI : DecidableRel H₁₃.Adj := Classical.decRel _
  letI : DecidableRel H₂₃.Adj := Classical.decRel _
  letI : DecidableRel (k4UnionGraph H₀₁ H₀₂ H₀₃ H₁₂ H₁₃ H₂₃).Adj := Classical.decRel _
  have hkill : ∀ {i j c d : Fin 4} {G' : SimpleGraph V} {u v : V},
      (∀ x y, G'.Adj x y → (x ∈ W c ∧ y ∈ W d) ∨ (x ∈ W d ∧ y ∈ W c)) →
      (i ≠ c ∧ i ≠ d ∨ j ≠ c ∧ j ≠ d) → u ∈ W i → v ∈ W j → ¬ G'.Adj u v := by
    intro i j c d G' u v he hne hu hv hadj
    rcases he u v hadj with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
    · rcases hne with ⟨hic, _⟩ | ⟨_, hjd⟩
      · exact Finset.disjoint_left.mp (hdisj i c hic) hu hu1
      · exact Finset.disjoint_left.mp (hdisj j d hjd) hv hv1
    · rcases hne with ⟨_, hid⟩ | ⟨hjc, _⟩
      · exact Finset.disjoint_left.mp (hdisj i d hid) hu hu1
      · exact Finset.disjoint_left.mp (hdisj j c hjc) hv hv1
  have hreg_lt : ∀ i j : Fin 4, i < j →
      @BipRegular V (k4UnionGraph H₀₁ H₀₂ H₀₃ H₁₂ H₁₃ H₂₃) (Classical.decRel _) (W i) (W j) p γ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · refine bipRegular_congr_adj ?_ hr01
      intro u hu v hv; constructor
      · intro h; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · rintro (((((h | h) | h) | h) | h) | h)
        · exact h
        · exact (hkill he02 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he03 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he12 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he13 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he23 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
    · refine bipRegular_congr_adj ?_ hr02
      intro u hu v hv; constructor
      · intro h; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · rintro (((((h | h) | h) | h) | h) | h)
        · exact (hkill he01 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact h
        · exact (hkill he03 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he12 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he13 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he23 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
    · refine bipRegular_congr_adj ?_ hr03
      intro u hu v hv; constructor
      · intro h; exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · rintro (((((h | h) | h) | h) | h) | h)
        · exact (hkill he01 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he02 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact h
        · exact (hkill he12 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he13 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he23 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
    · refine bipRegular_congr_adj ?_ hr12
      intro u hu v hv; constructor
      · intro h; exact Or.inl (Or.inl (Or.inr h))
      · rintro (((((h | h) | h) | h) | h) | h)
        · exact (hkill he01 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he02 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he03 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact h
        · exact (hkill he13 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he23 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
    · refine bipRegular_congr_adj ?_ hr13
      intro u hu v hv; constructor
      · intro h; exact Or.inl (Or.inr h)
      · rintro (((((h | h) | h) | h) | h) | h)
        · exact (hkill he01 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he02 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he03 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he12 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact h
        · exact (hkill he23 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
    · refine bipRegular_congr_adj ?_ hr23
      intro u hu v hv; constructor
      · intro h; exact Or.inr h
      · rintro (((((h | h) | h) | h) | h) | h)
        · exact (hkill he01 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he02 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he03 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he12 (Or.inr ⟨by decide, by decide⟩) hu hv h).elim
        · exact (hkill he13 (Or.inl ⟨by decide, by decide⟩) hu hv h).elim
        · exact h
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hreg_lt i j hlt
  · exact bipRegular_symm (hreg_lt j i hgt)

end UnionGraphs

/-! ### Part 3: Coarse Tuple Types and Bucket Cardinality Bounds -/

section CoarseTuples

/-- Ordered coarse triples `(a, b, c)` with `a < b < c` in `Fin k`. -/
private abbrev TriIdx (k : ℕ) := {t : Fin k × Fin k × Fin k // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- Ordered coarse quadruples `(a, b, c, d)` with `a < b < c < d` in `Fin k`. -/
private abbrev K4Idx (k : ℕ) :=
  {q : Fin k × Fin k × Fin k × Fin k // q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2}

private def triHasPair {k : ℕ} (a b : Fin k) (t : TriIdx k) : Prop :=
  (t.1.1 = a ∧ t.1.2.1 = b) ∨ (t.1.1 = a ∧ t.1.2.2 = b) ∨ (t.1.2.1 = a ∧ t.1.2.2 = b)

private def k4HasPair {k : ℕ} (a b : Fin k) (q : K4Idx k) : Prop :=
  (q.1.1 = a ∧ q.1.2.1 = b) ∨ (q.1.1 = a ∧ q.1.2.2.1 = b) ∨ (q.1.1 = a ∧ q.1.2.2.2 = b) ∨
  (q.1.2.1 = a ∧ q.1.2.2.1 = b) ∨ (q.1.2.1 = a ∧ q.1.2.2.2 = b) ∨ (q.1.2.2.1 = a ∧ q.1.2.2.2 = b)

private instance instDecidableTriHasPair {k : ℕ} (a b : Fin k) (t : TriIdx k) :
    Decidable (triHasPair a b t) := by unfold triHasPair; infer_instance

private instance instDecidableK4HasPair {k : ℕ} (a b : Fin k) (q : K4Idx k) :
    Decidable (k4HasPair a b q) := by unfold k4HasPair; infer_instance

private lemma card_triIdx_le (k : ℕ) : Fintype.card (TriIdx k) ≤ k ^ 3 := by
  calc Fintype.card (TriIdx k) ≤ Fintype.card (Fin k × Fin k × Fin k) := Fintype.card_subtype_le _
    _ = k ^ 3 := by simp [pow_succ, mul_assoc]

private lemma card_k4Idx_le (k : ℕ) : Fintype.card (K4Idx k) ≤ k ^ 4 := by
  calc Fintype.card (K4Idx k) ≤ Fintype.card (Fin k × Fin k × Fin k × Fin k) := Fintype.card_subtype_le _
    _ = k ^ 4 := by simp [pow_succ, mul_assoc]

private lemma card_triHasPair_le (k : ℕ) (a b : Fin k) :
    (Finset.univ.filter (triHasPair a b)).card ≤ 3 * k := by
  let S1 := Finset.univ.filter (fun t : TriIdx k => t.1.1 = a ∧ t.1.2.1 = b)
  let S2 := Finset.univ.filter (fun t : TriIdx k => t.1.1 = a ∧ t.1.2.2 = b)
  let S3 := Finset.univ.filter (fun t : TriIdx k => t.1.2.1 = a ∧ t.1.2.2 = b)
  have hsub : Finset.univ.filter (triHasPair a b) ⊆ S1 ∪ S2 ∪ S3 := by
    intro t ht; rcases (Finset.mem_filter.mp ht).2 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have h1 : S1.card ≤ k := by
    calc S1.card ≤ (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_le_card_of_injOn (fun t => t.1.2.2) (fun _ _ => Finset.mem_univ _) ?_
          intro t₁ ht₁ t₂ ht₂ heq
          obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp ht₁).2
          obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp ht₂).2
          exact Subtype.ext (Prod.ext (h1a.trans h2a.symm) (Prod.ext (h1b.trans h2b.symm) heq))
      _ = k := by simp
  have h2 : S2.card ≤ k := by
    calc S2.card ≤ (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_le_card_of_injOn (fun t => t.1.2.1) (fun _ _ => Finset.mem_univ _) ?_
          intro t₁ ht₁ t₂ ht₂ heq
          obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp ht₁).2
          obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp ht₂).2
          exact Subtype.ext (Prod.ext (h1a.trans h2a.symm) (Prod.ext heq (h1b.trans h2b.symm)))
      _ = k := by simp
  have h3 : S3.card ≤ k := by
    calc S3.card ≤ (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_le_card_of_injOn (fun t => t.1.1) (fun _ _ => Finset.mem_univ _) ?_
          intro t₁ ht₁ t₂ ht₂ heq
          obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp ht₁).2
          obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp ht₂).2
          exact Subtype.ext (Prod.ext heq (Prod.ext (h1a.trans h2a.symm) (h1b.trans h2b.symm)))
      _ = k := by simp
  calc (Finset.univ.filter (triHasPair a b)).card
      ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card + S3.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ 3 * k := by omega

private lemma card_k4HasPair_le (k : ℕ) (a b : Fin k) :
    (Finset.univ.filter (k4HasPair a b)).card ≤ 6 * (k * k) := by
  let S1 := Finset.univ.filter (fun q : K4Idx k => q.1.1 = a ∧ q.1.2.1 = b)
  let S2 := Finset.univ.filter (fun q : K4Idx k => q.1.1 = a ∧ q.1.2.2.1 = b)
  let S3 := Finset.univ.filter (fun q : K4Idx k => q.1.1 = a ∧ q.1.2.2.2 = b)
  let S4 := Finset.univ.filter (fun q : K4Idx k => q.1.2.1 = a ∧ q.1.2.2.1 = b)
  let S5 := Finset.univ.filter (fun q : K4Idx k => q.1.2.1 = a ∧ q.1.2.2.2 = b)
  let S6 := Finset.univ.filter (fun q : K4Idx k => q.1.2.2.1 = a ∧ q.1.2.2.2 = b)
  have hsub : Finset.univ.filter (k4HasPair a b) ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 := by
    intro q hq; rcases (Finset.mem_filter.mp hq).2 with h | h | h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hkk : (Finset.univ : Finset (Fin k × Fin k)).card = k * k := by simp
  have h1 : S1.card ≤ k * k := by
    rw [← hkk]; refine Finset.card_le_card_of_injOn (fun q => (q.1.2.2.1, q.1.2.2.2)) (fun _ _ => Finset.mem_univ _) ?_
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hq₁).2; obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hq₂).2
    exact Subtype.ext (Prod.ext (h1a.trans h2a.symm) (Prod.ext (h1b.trans h2b.symm) heq))
  have h2 : S2.card ≤ k * k := by
    rw [← hkk]; refine Finset.card_le_card_of_injOn (fun q => (q.1.2.1, q.1.2.2.2)) (fun _ _ => Finset.mem_univ _) ?_
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hq₁).2; obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hq₂).2
    obtain ⟨he1, he2⟩ := Prod.mk.inj heq
    exact Subtype.ext (Prod.ext (h1a.trans h2a.symm) (Prod.ext he1 (Prod.ext (h1b.trans h2b.symm) he2)))
  have h3 : S3.card ≤ k * k := by
    rw [← hkk]; refine Finset.card_le_card_of_injOn (fun q => (q.1.2.1, q.1.2.2.1)) (fun _ _ => Finset.mem_univ _) ?_
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hq₁).2; obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hq₂).2
    obtain ⟨he1, he2⟩ := Prod.mk.inj heq
    exact Subtype.ext (Prod.ext (h1a.trans h2a.symm) (Prod.ext he1 (Prod.ext he2 (h1b.trans h2b.symm))))
  have h4 : S4.card ≤ k * k := by
    rw [← hkk]; refine Finset.card_le_card_of_injOn (fun q => (q.1.1, q.1.2.2.2)) (fun _ _ => Finset.mem_univ _) ?_
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hq₁).2; obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hq₂).2
    obtain ⟨he1, he2⟩ := Prod.mk.inj heq
    exact Subtype.ext (Prod.ext he1 (Prod.ext (h1a.trans h2a.symm) (Prod.ext (h1b.trans h2b.symm) he2)))
  have h5 : S5.card ≤ k * k := by
    rw [← hkk]; refine Finset.card_le_card_of_injOn (fun q => (q.1.1, q.1.2.2.1)) (fun _ _ => Finset.mem_univ _) ?_
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hq₁).2; obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hq₂).2
    obtain ⟨he1, he2⟩ := Prod.mk.inj heq
    exact Subtype.ext (Prod.ext he1 (Prod.ext (h1a.trans h2a.symm) (Prod.ext he2 (h1b.trans h2b.symm))))
  have h6 : S6.card ≤ k * k := by
    rw [← hkk]; refine Finset.card_le_card_of_injOn (fun q => (q.1.1, q.1.2.1)) (fun _ _ => Finset.mem_univ _) ?_
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hq₁).2; obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hq₂).2
    obtain ⟨he1, he2⟩ := Prod.mk.inj heq
    exact Subtype.ext (Prod.ext he1 (Prod.ext he2 (Prod.ext (h1a.trans h2a.symm) (h1b.trans h2b.symm))))
  calc (Finset.univ.filter (k4HasPair a b)).card
      ≤ (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card + S3.card + S4.card + S5.card + S6.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _)) _)
    _ ≤ 6 * (k * k) := by omega

/-- Bucket type for edge-splitting a single coarse pair `(a, b)` with `a < b`. -/
private abbrev PairBucket (k : ℕ) (a b : Fin k) :=
  Sum {t : TriIdx k // triHasPair a b t} {q : K4Idx k // k4HasPair a b q}

private lemma card_pairBucket_le (k : ℕ) (hk : 1 ≤ k) (a b : Fin k) :
    Fintype.card (PairBucket k a b) ≤ 9 * k ^ 2 := by
  rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
  have h1 := card_triHasPair_le k a b
  have h2 := card_k4HasPair_le k a b
  have hk_sq : k ≤ k * k := Nat.le_mul_self k
  rw [sq]
  calc (Finset.univ.filter (triHasPair a b)).card + (Finset.univ.filter (k4HasPair a b)).card
      ≤ 3 * k + 6 * (k * k) := Nat.add_le_add h1 h2
    _ ≤ 3 * (k * k) + 6 * (k * k) := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hk_sq) _
    _ = 9 * (k * k) := by ring

/-- Unique coarse-cluster index of a triangle in `coarseCleanedGraph`. -/
private lemma tri_in_coarseCleaned_unique_idx {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {Wbig : Fin k → Finset V} {d₀ : ℝ}
    (hW_disj : ∀ a b : Fin k, a ≠ b → Disjoint (Wbig a) (Wbig b))
    {T : Finset V} (hT : T ∈ @triFinset V _ _ (coarseCleanedGraph G Wbig d₀) (Classical.decRel _)) :
    ∃! t : TriIdx k,
      (T ∩ Wbig t.1.1).Nonempty ∧ (T ∩ Wbig t.1.2.1).Nonempty ∧ (T ∩ Wbig t.1.2.2).Nonempty := by
  letI : DecidableRel (coarseCleanedGraph G Wbig d₀).Adj := Classical.decRel _
  obtain ⟨hclq, hcard⟩ := mem_triFinset.mp hT
  obtain ⟨v₀, v₁, v₂, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp hcard
  have hadj01 := hclq (by simp) (by simp) h01
  have hadj02 := hclq (by simp) (by simp) h02
  have hadj12 := hclq (by simp) (by simp) h12
  obtain ⟨_, a₀, a₁, hne01, hv0a, hv1a, _⟩ := hadj01
  obtain ⟨_, b₀, a₂, hne02, hv0b, hv2a, _⟩ := hadj02
  obtain ⟨_, b₁, b₂, hne12, hv1b, hv2b, _⟩ := hadj12
  have hpart : ∀ {u : V} {a b : Fin k}, u ∈ Wbig a → u ∈ Wbig b → a = b := by
    intro u a b ha hb; by_contra hne; exact Finset.disjoint_left.mp (hW_disj a b hne) ha hb
  have hb0 : b₀ = a₀ := hpart hv0b hv0a
  have hb1 : b₁ = a₁ := hpart hv1b hv1a
  have hb2 : b₂ = a₂ := hpart hv2b hv2a
  have hne02' : a₀ ≠ a₂ := hb0 ▸ hne02
  have hne12' : a₁ ≠ a₂ := hb1 ▸ hb2 ▸ hne12
  -- Sort `{a₀, a₁, a₂}` as `c₀ < c₁ < c₂`.
  let S : Finset (Fin k) := {a₀, a₁, a₂}
  have hSc : S.card = 3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne12']
    · simp [hne01, hne02']
  let emb := S.orderEmbOfFin hSc
  let t₀ : TriIdx k := ⟨(emb 0, emb 1, emb 2), emb.strictMono (by decide), emb.strictMono (by decide)⟩
  have hS_iff : ∀ c : Fin k, (({v₀, v₁, v₂} : Finset V) ∩ Wbig c).Nonempty ↔ c ∈ S := by
    intro c; constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hxT, hxW⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl
      · rw [hpart hxW hv0a]; simp [S]
      · rw [hpart hxW hv1a]; simp [S]
      · rw [hpart hxW hv2a]; simp [S]
    · intro hc
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨v₀, Finset.mem_inter.mpr ⟨by simp, hv0a⟩⟩
      · exact ⟨v₁, Finset.mem_inter.mpr ⟨by simp, hv1a⟩⟩
      · exact ⟨v₂, Finset.mem_inter.mpr ⟨by simp, hv2a⟩⟩
  refine ⟨t₀, ⟨(hS_iff _).mpr (S.orderEmbOfFin_mem hSc 0),
    (hS_iff _).mpr (S.orderEmbOfFin_mem hSc 1),
    (hS_iff _).mpr (S.orderEmbOfFin_mem hSc 2)⟩, ?_⟩
  intro t ⟨h1, h2, h3⟩
  have hmem1 : t.1.1 ∈ S := (hS_iff _).mp h1
  have hmem2 : t.1.2.1 ∈ S := (hS_iff _).mp h2
  have hmem3 : t.1.2.2 ∈ S := (hS_iff _).mp h3
  have hsub : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin k)) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc3 : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin k)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [t.2.2.ne]
    · simp [t.2.1.ne, (t.2.1.trans t.2.2).ne]
  have heqS : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin k)) = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  have h012_eq : ∀ i : Fin 3, (match i with | 0 => t.1.1 | 1 => t.1.2.1 | 2 => t.1.2.2) = emb i := by
    let g : Fin 3 ↪o Fin k :=
      OrderEmbedding.ofStrictMono (fun i : Fin 3 => match i with | 0 => t.1.1 | 1 => t.1.2.1 | 2 => t.1.2.2)
        (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [t.2.1, t.2.2, t.2.1.trans t.2.2])
    have hrange : Set.range g = (S : Set (Fin k)) := by
      ext x; rw [← heqS]; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g, OrderEmbedding.ofStrictMono]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hge := Finset.orderEmbOfFin_unique hSc (fun i => by rw [← Finset.mem_coe, ← hrange]; exact ⟨i, rfl⟩) g.strictMono
    intro i; exact congrArg (fun f => f i) hge
  exact Subtype.ext (Prod.ext (h012_eq 0) (Prod.ext (h012_eq 1) (h012_eq 2)))

/-- Unique coarse-cluster index of a `K_4` in `coarseCleanedGraph`. -/
private lemma k4_in_coarseCleaned_unique_idx {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {Wbig : Fin k → Finset V} {d₀ : ℝ}
    (hW_disj : ∀ a b : Fin k, a ≠ b → Disjoint (Wbig a) (Wbig b))
    {K : Finset V} (hK : K ∈ @k4Finset V _ _ (coarseCleanedGraph G Wbig d₀) (Classical.decRel _)) :
    ∃! q : K4Idx k,
      (K ∩ Wbig q.1.1).Nonempty ∧ (K ∩ Wbig q.1.2.1).Nonempty ∧
      (K ∩ Wbig q.1.2.2.1).Nonempty ∧ (K ∩ Wbig q.1.2.2.2).Nonempty := by
  letI : DecidableRel (coarseCleanedGraph G Wbig d₀).Adj := Classical.decRel _
  obtain ⟨hclq, hcard⟩ := mem_k4Finset.mp hK
  have hpart : ∀ {u : V} {a b : Fin k}, u ∈ Wbig a → u ∈ Wbig b → a = b := by
    intro u a b ha hb; by_contra hne; exact Finset.disjoint_left.mp (hW_disj a b hne) ha hb
  -- Every vertex `u ∈ K` has a unique part `idxOf u : Fin k` (since `K.card = 4 ≥ 2`), and distinct
  -- vertices of `K` lie in distinct parts.
  have hex_part : ∀ u ∈ K, ∃ a : Fin k, u ∈ Wbig a := by
    intro u hu
    have her : 0 < (K.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp her
    obtain ⟨hvu, hvK⟩ := Finset.mem_erase.mp hv
    obtain ⟨_, a, _, _, hua, _, _⟩ := hclq hu hvK hvu.symm
    exact ⟨a, hua⟩
  let S : Finset (Fin k) := Finset.univ.filter (fun a => (K ∩ Wbig a).Nonempty)
  have hSc : S.card = 4 := by
    rw [← hcard]
    refine Finset.card_bij (fun a ha => (Finset.mem_filter.mp ha).2.choose) ?_ ?_ ?_
    · intro a ha; exact (Finset.mem_inter.mp (Finset.mem_filter.mp ha).2.choose_spec).1
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Finset.mem_inter.mp (Finset.mem_filter.mp ha₁).2.choose_spec).2
      have h2 := (Finset.mem_inter.mp (Finset.mem_filter.mp ha₂).2.choose_spec).2
      exact hpart h1 (heq ▸ h2)
    · intro u hu
      obtain ⟨a, hua⟩ := hex_part u hu
      have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, u, Finset.mem_inter.mpr ⟨hu, hua⟩⟩
      refine ⟨a, haS, ?_⟩
      set v := (Finset.mem_filter.mp haS).2.choose
      obtain ⟨hvK, hva⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp haS).2.choose_spec
      by_contra hne
      obtain ⟨_, a', b', hab', hva', hub', _⟩ := hclq hvK hu hne
      exact hab' ((hpart hva' hva).trans (hpart hub' hua).symm)
  let emb := S.orderEmbOfFin hSc
  let q₀ : K4Idx k :=
    ⟨(emb 0, emb 1, emb 2, emb 3), emb.strictMono (by decide), emb.strictMono (by decide), emb.strictMono (by decide)⟩
  refine ⟨q₀, ⟨(Finset.mem_filter.mp (S.orderEmbOfFin_mem hSc 0)).2,
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem hSc 1)).2,
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem hSc 2)).2,
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem hSc 3)).2⟩, ?_⟩
  intro q ⟨h1, h2, h3, h4⟩
  have hsub : ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin k)) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have hc4 : ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin k)).card = 4 := by
    have h01 := q.2.1; have h12 := q.2.2.1; have h23 := q.2.2.2
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23.ne]
    · simp [h12.ne, (h12.trans h23).ne]
    · simp [h01.ne, (h01.trans h12).ne, ((h01.trans h12).trans h23).ne]
  have heqS : ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin k)) = S :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have h0123_eq : ∀ i : Fin 4,
      (match i with | 0 => q.1.1 | 1 => q.1.2.1 | 2 => q.1.2.2.1 | 3 => q.1.2.2.2) = emb i := by
    have h01 := q.2.1; have h12 := q.2.2.1; have h23 := q.2.2.2
    let g : Fin 4 ↪o Fin k :=
      OrderEmbedding.ofStrictMono
        (fun i : Fin 4 => match i with | 0 => q.1.1 | 1 => q.1.2.1 | 2 => q.1.2.2.1 | 3 => q.1.2.2.2)
        (by intro i j hij; fin_cases i <;> fin_cases j <;>
            simp_all [h01, h12, h23, h01.trans h12, h12.trans h23, (h01.trans h12).trans h23])
    have hrange : Set.range g = (S : Set (Fin k)) := by
      ext x; rw [← heqS]; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g, OrderEmbedding.ofStrictMono]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hge := Finset.orderEmbOfFin_unique hSc (fun i => by rw [← Finset.mem_coe, ← hrange]; exact ⟨i, rfl⟩) g.strictMono
    intro i; exact congrArg (fun f => f i) hge
  exact Subtype.ext (Prod.ext (h0123_eq 0) (Prod.ext (h0123_eq 1) (Prod.ext (h0123_eq 2) (h0123_eq 3))))

private def k4Coord {k : ℕ} (q : K4Idx k) (p : Fin 4) : Fin k :=
  match p with | 0 => q.1.1 | 1 => q.1.2.1 | 2 => q.1.2.2.1 | 3 => q.1.2.2.2

private lemma k4Coord_strictMono {k : ℕ} (q : K4Idx k) : StrictMono (k4Coord q) := by
  intro p₁ p₂ hp
  have h01 := q.2.1; have h12 := q.2.2.1; have h23 := q.2.2.2
  have h02 := h01.trans h12; have h13 := h12.trans h23; have h03 := h02.trans h23
  fin_cases p₁ <;> fin_cases p₂ <;> simp_all [k4Coord]

private lemma k4Coord_inj {k : ℕ} (q : K4Idx k) : Function.Injective (k4Coord q) :=
  (k4Coord_strictMono q).injective

end CoarseTuples

/-! ### Part 4: Main Unconditional `{K_3, K_4}` Packing Transfer Theorem -/

set_option maxHeartbeats 4000000 in
/-- **Unconditional Uniform `{K_3, K_4}` Packing Transfer Theorem:**
For every `ε > 0`, there exists `T : ℕ` such that every finite graph `G` on `n ≥ T` vertices
satisfies `W4Frac G - (W4 G : ℝ) ≤ ε * n ^ 2`. -/
theorem packing_transfer :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      T ≤ Fintype.card V →
      W4Frac G - (W4 G : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  intro ε hε
  -- Step 1: Fix explicit parameter hierarchy depending ONLY on `ε₁ = min ε 1`.
  let ε₁ : ℝ := min ε 1
  have hε₁0 : 0 < ε₁ := lt_min hε zero_lt_one
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  let d₀ : ℝ := ε₁ / 100
  have hd₀0 : 0 < d₀ := by dsimp only [d₀]; positivity
  let δd : ℝ := ε₁ ^ 2 / 100000
  have hδd0 : 0 < δd := by dsimp only [δd]; positivity
  have hδd_small : 2 * δd / d₀ = ε₁ / 500 := by dsimp only [δd, d₀]; field_simp; ring
  have hδd_le_half_d₀ : 2 * δd ≤ d₀ / 2 := by
    dsimp only [δd, d₀]; nlinarith
  let η : ℝ := δd ^ 3
  have hη0 : 0 < η := pow_pos hδd0 3
  -- Coarse weight threshold & regularity function `F k = (c_F / k^12)`.
  let τFun (k : ℕ) : ℝ := ε₁ / (200 * (k : ℝ) ^ 2)
  let cF : ℝ := ε₁ ^ 6 / (4000 * (200 : ℝ) ^ 6)
  have hcF0 : 0 < cF := by dsimp only [cF]; positivity
  let F (k : ℕ) : ℝ := cF / (k : ℝ) ^ 12
  obtain ⟨l_exp, hl_exp7, hl_exp⟩ := exists_l0_four_pow_ge hcF0
  let l₀ : ℕ := max l_exp (Nat.ceil (100 / ε₁) + 7)
  have hl₀7 : 7 ≤ l₀ := by omega
  have hl₀_eps : 100 / ε₁ ≤ (l₀ : ℝ) := by
    have : Nat.ceil (100 / ε₁) ≤ l₀ := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hF0 : ∀ k, l₀ ≤ k → 0 < F k := by
    intro k hk; dsimp only [F]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hF_eq_tau6 : ∀ k : ℕ, 1 ≤ k → F k = (τFun k) ^ 6 / 4000 := by
    intro k hk
    dsimp only [F, cF, τFun]
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    rw [div_pow, mul_pow, ← pow_mul]
    field_simp
  have hF_le_δd : ∀ k, l₀ ≤ k → F k ≤ δd := by
    intro k hk
    rw [hF_eq_tau6 k (by omega)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hτ_le : τFun k ≤ ε₁ / 200 := by
      dsimp only [τFun]
      refine div_le_div_of_nonneg_left hε₁0.le (by positivity) ?_
      nlinarith
    have hτ6 : (τFun k) ^ 6 ≤ (ε₁ / 200) ^ 6 := pow_le_pow_left₀ (by dsimp only [τFun]; positivity) hτ_le 6
    have hε6_le2 : ε₁ ^ 6 ≤ ε₁ ^ 2 := by
      have h1 : ε₁ ^ 4 ≤ 1 := pow_le_one₀ hε₁0.le hε₁_le1
      have : ε₁ ^ 6 = ε₁ ^ 2 * ε₁ ^ 4 := by ring
      nlinarith [sq_nonneg ε₁]
    dsimp only [δd]
    have hnum : (ε₁ / 200) ^ 6 / 4000 ≤ ε₁ ^ 2 / 100000 := by
      rw [div_pow]
      nlinarith
    linarith
  have hF1 : ∀ k, l₀ ≤ k → F k ≤ 1 := by
    intro k hk
    have h1 := hF_le_δd k hk
    dsimp only [δd] at h1
    nlinarith
  have hF100 : ∀ k, l₀ ≤ k → 100 ≤ (4 : ℝ) ^ k * (F k) ^ 5 := fun k hk => hl_exp k (by omega)
  have h4F_le_tri : ∀ k, l₀ ≤ k → 4 * F k ≤ triRegEps (τFun k) (τFun k) := by
    intro k hk
    rw [hF_eq_tau6 k (by omega)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hτ0 : 0 < τFun k := by dsimp only [τFun]; positivity
    have hτ_le : τFun k ≤ 1 / 200 := by
      dsimp only [τFun]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hτ2 : τFun k ^ 2 ≤ τFun k := by nlinarith
    have hτ3 : τFun k ^ 3 ≤ τFun k ^ 2 := by nlinarith
    have hτ4 : τFun k ^ 4 ≤ τFun k ^ 3 := by nlinarith
    have hτ6 : τFun k ^ 6 ≤ τFun k ^ 3 := by
      have : τFun k ^ 6 = τFun k ^ 3 * τFun k ^ 3 := by ring
      have : τFun k ^ 3 ≤ 1 := pow_le_one₀ hτ0.le (by linarith)
      nlinarith [pow_nonneg hτ0.le 3]
    unfold triRegEps
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · nlinarith
    · nlinarith
    · have : τFun k * τFun k ^ 2 = τFun k ^ 3 := by ring
      nlinarith
    · have : τFun k ^ 6 ≤ 1 := pow_le_one₀ hτ0.le (by linarith)
      linarith
  have h4F_le_k4 : ∀ k, l₀ ≤ k → 4 * F k ≤ k4RegEps (τFun k) (τFun k) := by
    intro k hk
    rw [hF_eq_tau6 k (by omega)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hτ0 : 0 < τFun k := by dsimp only [τFun]; positivity
    have hτ_le : τFun k ≤ 1 / 200 := by
      dsimp only [τFun]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hτ6_le5 : τFun k ^ 6 ≤ τFun k ^ 5 := by
      have : τFun k ^ 6 = τFun k ^ 5 * τFun k := by ring
      nlinarith [pow_nonneg hτ0.le 5]
    have hτ5_le2 : τFun k ^ 5 ≤ τFun k ^ 2 := by
      have : τFun k ^ 5 = τFun k ^ 2 * τFun k ^ 3 := by ring
      have : τFun k ^ 3 ≤ 1 := pow_le_one₀ hτ0.le (by linarith)
      nlinarith [sq_nonneg (τFun k)]
    unfold k4RegEps
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · nlinarith
    · nlinarith
    · have : τFun k * τFun k ^ 5 = τFun k ^ 6 := by ring
      linarith
    · have : τFun k ^ 6 ≤ 1 := pow_le_one₀ hτ0.le (by linarith)
      linarith
  -- Step 2: Obtain uniform strong regularity bounds `M_strong, N_strong` and finite sup of `S₀(k)`.
  obtain ⟨M_strong, N_strong, hl₀_le_M, hstrong⟩ := strong_regularity hη0 hl₀7 F hF0 hF1 hF100
  let S_tri (k : ℕ) : ℕ :=
    if h : l₀ ≤ k then (regular_tri_packing (τ := τFun k) (ε₀ := τFun k)
      (by dsimp only [τFun]; have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
      (by dsimp only [τFun]; have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega); positivity)).choose else 1
  let S_k4 (k : ℕ) : ℕ :=
    if h : l₀ ≤ k then (regular_k4_packing (τ := τFun k) (ε₀ := τFun k)
      (by dsimp only [τFun]; have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
      (by dsimp only [τFun]; have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega); positivity)).choose else 1
  let S_split (k : ℕ) : ℕ :=
    if h : l₀ ≤ k then Nat.ceil ((48 + 32 * (9 * (k : ℝ) ^ 2)) / (4 * F k) ^ 4) + 1 else 1
  let S_var : ℕ := Nat.ceil (12 / η) + 1
  let S_trim : ℕ := Nat.ceil (100 / ε₁) + 1
  let S_max : ℕ := max (max S_var S_trim)
    ((Finset.Icc l₀ M_strong).sup (fun k => max (S_split k) (max (S_tri k) (S_k4 k))))
  let T_thresh : ℕ := max N_strong (M_strong * S_max + M_strong)
  refine ⟨T_thresh, ?_⟩
  -- Step 3: Given any graph `G` on `n ≥ T_thresh` vertices, apply `strong_regularity`.
  intro V _ _ G _ hV
  classical
  let n : ℕ := Fintype.card V
  have hV_strong : N_strong ≤ n := (le_max_left _ _).trans hV
  have hV_big : M_strong * S_max + M_strong ≤ n := (le_max_right _ _).trans hV
  obtain ⟨P, Q, m, hP_eq, hQ_eq, hPQ_ref, hl₀_le_k, hQ_km, hQ_le_M, hm_cases, hQ_unif, hE_gap⟩ :=
    hstrong G hV_strong
  let k : ℕ := P.parts.card
  have hk_ge7 : 7 ≤ k := hl₀7.trans hl₀_le_k
  have hk_pos : 1 ≤ k := by omega
  have hm_pos : 1 ≤ m := by
    rcases hm_cases with rfl | hge
    · omega
    · exact (Nat.one_le_pow l₀ 4 (by norm_num)).trans hge
  have hk_le_M : k ≤ M_strong := by
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * m := Nat.mul_le_mul_left k hm_pos
      _ = Q.parts.card := hQ_km.symm
      _ ≤ M_strong := hQ_le_M
  let s : ℕ := n / (k * m)
  have hs_ge_Smax : S_max ≤ s := by
    dsimp only [s]
    have hkm_pos : 0 < k * m := Nat.mul_pos (by omega) (by omega)
    have hkm_le_M : k * m ≤ M_strong := hQ_km ▸ hQ_le_M
    rw [Nat.le_div_iff_mul_le hkm_pos]
    calc S_max * (k * m) ≤ S_max * M_strong := Nat.mul_le_mul_left S_max hkm_le_M
      _ = M_strong * S_max := mul_comm _ _
      _ ≤ n := by omega
  have hs_ge_var : S_var ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs_ge_Smax
  have hs_ge_trim : S_trim ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs_ge_Smax
  have hk_in_Icc : k ∈ Finset.Icc l₀ M_strong := Finset.mem_Icc.mpr ⟨hl₀_le_k, hk_le_M⟩
  have hsup_k : max (S_split k) (max (S_tri k) (S_k4 k)) ≤ s :=
    ((Finset.le_sup (f := fun j => max (S_split j) (max (S_tri j) (S_k4 j))) hk_in_Icc).trans
      (le_max_right _ _)).trans hs_ge_Smax
  have hs_ge_split : S_split k ≤ s := (le_max_left _ _).trans hsup_k
  have hs_ge_tri : S_tri k ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hsup_k
  have hs_ge_k4 : S_k4 k ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hsup_k
  have hs_pos : 1 ≤ s := by
    have : 1 ≤ S_trim := by dsimp only [S_trim]; omega
    omega
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkms_le_n : k * (m * s) ≤ n := by
    rw [← mul_assoc]; exact Nat.mul_div_le n (k * m)
  have hrem_le_km : n - k * (m * s) ≤ k * m := by
    have hlt : n % (k * m) < k * m := Nat.mod_lt n (Nat.mul_pos (by omega) (by omega))
    have hdiv := Nat.div_add_mod n (k * m)
    have heq : k * (m * s) = k * m * (n / (k * m)) := by ring
    omega
  -- Step 4: Enumerate `P.parts` by `Fin k`, `Q.parts` inside each `U a` by `Fin m`, and trim each to size `s`.
  let U : Fin k ≃ {A : Finset V // A ∈ P.parts} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let subEqv (a : Fin k) : Fin m ≃ {B : Finset V // B ∈ Q.parts.filter (fun B => B ⊆ (U a).1)} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact (hPQ_ref (U a).1 (U a).2).1)).symm
  let subU (a : Fin k) (r : Fin m) : Finset V := (subEqv a r).1
  have hsub_mem : ∀ a r, subU a r ∈ Q.parts := fun a r => (Finset.mem_filter.mp (subEqv a r).2).1
  have hsub_subU : ∀ a r, subU a r ⊆ (U a).1 := fun a r => (Finset.mem_filter.mp (subEqv a r).2).2
  have hsub_inj : Function.Injective (fun p : Fin k × Fin m => subU p.1 p.2) := by
    rintro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ heq
    have ha : a₁ = a₂ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts (hsub_mem a₁ r₁)
      have hx1 : x ∈ (U a₁).1 := hsub_subU a₁ r₁ hx
      have heq' : subU a₁ r₁ = subU a₂ r₂ := heq
      have hx2 : x ∈ (U a₂).1 := hsub_subU a₂ r₂ (heq' ▸ hx)
      have hUeq : (U a₁).1 = (U a₂).1 := P.disjoint.elim_finset (U a₁).2 (U a₂).2 x hx1 hx2
      exact hne (U.injective (Subtype.ext hUeq))
    subst ha
    exact Prod.ext rfl ((subEqv a₁).injective (Subtype.ext heq))
  have hsub_card_ge : ∀ a r, s ≤ (subU a r).card := by
    intro a r
    have h := hQ_eq.average_le_card_part (hsub_mem a r)
    simpa [s, n, hQ_km] using h
  have hsub_card_le : ∀ a r, (subU a r).card ≤ s + 1 := by
    intro a r
    have h := hQ_eq.card_part_le_average_add_one (hsub_mem a r)
    simpa [s, n, hQ_km] using h
  have hU_card_le : ∀ a, (U a).1.card ≤ m * s + m := by
    intro a
    have hbi := (hPQ_ref (U a).1 (U a).2).2
    rw [← hbi]
    calc ((Q.parts.filter (fun B => B ⊆ (U a).1)).biUnion id).card
        ≤ ∑ B ∈ Q.parts.filter (fun B => B ⊆ (U a).1), B.card := Finset.card_biUnion_le
      _ ≤ ∑ _B ∈ Q.parts.filter (fun B => B ⊆ (U a).1), (s + 1) := by
          refine Finset.sum_le_sum (fun B hB => ?_)
          have h := hQ_eq.card_part_le_average_add_one (Finset.mem_filter.mp hB).1
          simpa [s, n, hQ_km] using h
      _ = m * (s + 1) := by rw [Finset.sum_const, smul_eq_mul, (hPQ_ref (U a).1 (U a).2).1]
      _ = m * s + m := by ring
  let W (a : Fin k) (r : Fin m) : Finset V :=
    (Finset.exists_subset_card_eq (hsub_card_ge a r)).choose
  have hW_sub : ∀ a r, W a r ⊆ subU a r := fun a r => (Finset.exists_subset_card_eq (hsub_card_ge a r)).choose_spec.1
  have hW_card : ∀ a r, (W a r).card = s := fun a r => (Finset.exists_subset_card_eq (hsub_card_ge a r)).choose_spec.2
  have hW_subU : ∀ a r, W a r ⊆ (U a).1 := fun a r => (hW_sub a r).trans (hsub_subU a r)
  have hW_disj : ∀ a₁ r₁ a₂ r₂, (a₁, r₁) ≠ (a₂, r₂) → Disjoint (W a₁ r₁) (W a₂ r₂) := by
    intro a₁ r₁ a₂ r₂ hne
    exact (Q.disjoint (hsub_mem a₁ r₁) (hsub_mem a₂ r₂) (fun h => hne (hsub_inj h))).mono
      (hW_sub a₁ r₁) (hW_sub a₂ r₂)
  let Wbig (a : Fin k) : Finset V := Finset.univ.biUnion (fun r : Fin m => W a r)
  have hWbig_disj : ∀ a b : Fin k, a ≠ b → Disjoint (Wbig a) (Wbig b) := by
    intro a b hab
    exact (P.disjoint (U a).2 (U b).2 (fun h => hab (U.injective (Subtype.ext h)))).mono
      (Finset.biUnion_subset.mpr (fun r _ => hW_subU a r))
      (Finset.biUnion_subset.mpr (fun r _ => hW_subU b r))
  have hWbig_card : ∀ a : Fin k, (Wbig a).card = m * s := by
    intro a; dsimp only [Wbig]
    rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hW_disj a r₁ a r₂ (fun h => hne (congrArg Prod.snd h)))]
    simp [hW_card]
  -- Step 5: Coarse cleaned graph `G₁`, primal LP solution, and aggregate coarse weights `α_raw, β_raw`.
  let G₁ := coarseCleanedGraph G Wbig d₀
  letI : DecidableRel G₁.Adj := Classical.decRel _
  have hG₁_loss : W4Frac G - W4Frac G₁ ≤ (ε₁ / 10) * (n : ℝ) ^ 2 := by
    have hdel := W4Frac_sub_le_five_mul_edge_diff (coarseCleanedGraph_le G Wbig d₀)
    have hcard := card_sdiff_coarseCleanedGraph_le G Wbig hWbig_disj hWbig_card hk_pos hkms_le_n hrem_le_km hd₀0.le
    have hkm_n : ((k * m : ℕ) : ℝ) * (n : ℝ) ≤ (ε₁ / 100) * (n : ℝ) ^ 2 := by
      have hs_100 : 100 / ε₁ ≤ (s : ℝ) := by
        have h1 : Nat.ceil (100 / ε₁) ≤ s := by dsimp only [S_trim] at hs_ge_trim; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hkm_s_le : ((k * m : ℕ) : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
        have : k * m * s ≤ n := by simpa [mul_assoc] using hkms_le_n
        exact_mod_cast this
      have hkm_le : ((k * m : ℕ) : ℝ) ≤ (ε₁ / 100) * (n : ℝ) := by
        have h1 : (100 / ε₁) * ((k * m : ℕ) : ℝ) ≤ (n : ℝ) := by nlinarith
        have h2 : ((k * m : ℕ) : ℝ) ≤ (n : ℝ) / (100 / ε₁) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        have h3 : (n : ℝ) / (100 / ε₁) = (ε₁ / 100) * (n : ℝ) := by field_simp
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hk_term : (n : ℝ) ^ 2 / (2 * (k : ℝ)) ≤ (ε₁ / 200) * (n : ℝ) ^ 2 := by
      have hk_100 : 100 / ε₁ ≤ (k : ℝ) := hl₀_eps.trans (by exact_mod_cast hl₀_le_k)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
      have h1 : 1 ≤ (ε₁ / 200) * (2 * (k : ℝ)) := by
        rw [div_le_iff₀ hε₁0] at hk_100; linarith
      nlinarith [sq_nonneg (n : ℝ)]
    have hd₀_term : (d₀ / 2) * (n : ℝ) ^ 2 = (ε₁ / 200) * (n : ℝ) ^ 2 := by dsimp only [d₀]; ring
    have h5sum : 5 * ((ε₁ / 100) * (n : ℝ) ^ 2 + (ε₁ / 200) * (n : ℝ) ^ 2 + (ε₁ / 200) * (n : ℝ) ^ 2) =
        (ε₁ / 10) * (n : ℝ) ^ 2 := by ring
    linarith
  have hW4Frac_G₁_le : W4Frac G₁ ≤ 5 * (n : ℝ) ^ 2 := by
    have hbot : W4Frac (⊥ : SimpleGraph V) = 0 := by
      obtain ⟨x, z, hfeas, hobj⟩ := W4Frac_attained (⊥ : SimpleGraph V)
      have ht0 : triFinset (⊥ : SimpleGraph V) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T hT; obtain ⟨hclq, hcard⟩ := mem_triFinset.mp hT
        obtain ⟨u, v, _, huv, _, _, rfl⟩ := Finset.card_eq_three.mp hcard
        exact hclq (by simp) (by simp) huv
      have hk0 : k4Finset (⊥ : SimpleGraph V) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro K hK; obtain ⟨hclq, hcard⟩ := mem_k4Finset.mp hK
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega)
        exact hclq hu (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm
      rw [← hobj, primalObj, ht0, hk0]; simp
    have hdiff := W4Frac_sub_le_five_mul_edge_diff (G := G₁) (H := ⊥) bot_le
    rw [hbot, sub_zero] at hdiff
    have hedge_le : (G₁.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : G₁.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      have h2 : Fintype.card (Sym2 V) ≤ n * n := by
        rw [Sym2.card, Nat.choose_two_right]
        change (n + 1) * n / 2 ≤ n * n
        rcases n with _ | n'
        · simp
        · exact Nat.div_le_of_le_mul (by nlinarith)
      have h3 : (G₁.edgeFinset.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h1.trans h2
      linarith [sq (n : ℝ)]
    calc W4Frac G₁
        ≤ 5 * ((G₁.edgeFinset \ @SimpleGraph.edgeFinset V ⊥ (⊥ : SimpleGraph V).fintypeEdgeSet).card : ℝ) := hdiff
      _ ≤ 5 * (G₁.edgeFinset.card : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (by norm_num)
      _ ≤ 5 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hedge_le (by norm_num)
  obtain ⟨x, z, hfeasG₁, hobjG₁⟩ := W4Frac_attained G₁
  let triCell (t : TriIdx k) : Finset (Finset V) :=
    (triFinset G₁).filter (fun T =>
      (T ∩ Wbig t.1.1).Nonempty ∧ (T ∩ Wbig t.1.2.1).Nonempty ∧ (T ∩ Wbig t.1.2.2).Nonempty)
  let k4Cell (q : K4Idx k) : Finset (Finset V) :=
    (k4Finset G₁).filter (fun K =>
      (K ∩ Wbig q.1.1).Nonempty ∧ (K ∩ Wbig q.1.2.1).Nonempty ∧
      (K ∩ Wbig q.1.2.2.1).Nonempty ∧ (K ∩ Wbig q.1.2.2.2).Nonempty)
  let α_raw (t : TriIdx k) : ℝ := (∑ T ∈ triCell t, x T) / (((m * s : ℕ) : ℝ) ^ 2)
  let β_raw (q : K4Idx k) : ℝ := (∑ K ∈ k4Cell q, z K) / (((m * s : ℕ) : ℝ) ^ 2)
  have hms_pos : (0 : ℝ) < ((m * s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hα_nn : ∀ t, 0 ≤ α_raw t := fun t => div_nonneg (Finset.sum_nonneg (fun T _ => hfeasG₁.1 T)) (sq_nonneg _)
  have hβ_nn : ∀ q, 0 ≤ β_raw q := fun q => div_nonneg (Finset.sum_nonneg (fun K _ => hfeasG₁.2.2.1 K)) (sq_nonneg _)
  -- Exact partition of `triFinset G₁` and `k4Finset G₁` across `TriIdx k` and `K4Idx k`.
  have htri_part : ∑ t : TriIdx k, ∑ T ∈ triCell t, 2 * x T = ∑ T ∈ triFinset G₁, 2 * x T := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext T
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, triCell, Finset.mem_filter]
      constructor
      · rintro ⟨_, hT, _⟩; exact hT
      · intro hT; obtain ⟨t, ht, _⟩ := tri_in_coarseCleaned_unique_idx hWbig_disj hT
        exact ⟨t, hT, ht⟩
    · intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro T h1 h2
      obtain ⟨hT, ht₁⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, ht₂⟩ := Finset.mem_filter.mp h2
      obtain ⟨t, _, huniq⟩ := tri_in_coarseCleaned_unique_idx hWbig_disj hT
      exact hne ((huniq t₁ ht₁).trans (huniq t₂ ht₂).symm)
  have hk4_part : ∑ q : K4Idx k, ∑ K ∈ k4Cell q, 5 * z K = ∑ K ∈ k4Finset G₁, 5 * z K := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext K
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, k4Cell, Finset.mem_filter]
      constructor
      · rintro ⟨_, hK, _⟩; exact hK
      · intro hK; obtain ⟨q, hq, _⟩ := k4_in_coarseCleaned_unique_idx hWbig_disj hK
        exact ⟨q, hK, hq⟩
    · intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro K h1 h2
      obtain ⟨hK, hq₁⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, hq₂⟩ := Finset.mem_filter.mp h2
      obtain ⟨q, _, huniq⟩ := k4_in_coarseCleaned_unique_idx hWbig_disj hK
      exact hne ((huniq q₁ hq₁).trans (huniq q₂ hq₂).symm)
  have hW4Frac_G₁_eq : W4Frac G₁ =
      (((m * s : ℕ) : ℝ) ^ 2) * (∑ t : TriIdx k, 2 * α_raw t + ∑ q : K4Idx k, 5 * β_raw q) := by
    rw [← hobjG₁, primalObj]
    simp_rw [Finset.mul_sum]
    rw [← htri_part, ← hk4_part]
    have h1 : ∀ t : TriIdx k, (((m * s : ℕ) : ℝ) ^ 2) * (2 * α_raw t) = ∑ T ∈ triCell t, 2 * x T := by
      intro t; dsimp only [α_raw]; rw [← Finset.mul_sum]; field_simp
    have h2 : ∀ q : K4Idx k, (((m * s : ℕ) : ℝ) ^ 2) * (5 * β_raw q) = ∑ K ∈ k4Cell q, 5 * z K := by
      intro q; dsimp only [β_raw]; rw [← Finset.mul_sum]; field_simp
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl (fun t _ => h1 t),
      Finset.sum_congr rfl (fun q _ => h2 q)]
  -- Coarse pair capacity bound: for every `a < b`, total coarse weight on `(a, b)` ≤ `d(Wbig a, Wbig b)`
  -- (and `= 0` if `d(Wbig a, Wbig b) < d₀`!).
  have hpair_cap : ∀ a b : Fin k, a < b →
      (∑ t ∈ Finset.univ.filter (triHasPair a b), α_raw t) +
      (∑ q ∈ Finset.univ.filter (k4HasPair a b), β_raw q) ≤
        if d₀ ≤ (G.edgeDensity (Wbig a) (Wbig b) : ℝ) then (G.edgeDensity (Wbig a) (Wbig b) : ℝ) else 0 := by
    intro a b hab
    let Eab : Finset (Sym2 V) := (G₁.interedges (Wbig a) (Wbig b)).image (fun p => s(p.1, p.2))
    have hEab_sub : Eab ⊆ G₁.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr (G₁.mem_interedges_iff.mp huv).2.2
    have hEab_card : (Eab.card : ℝ) ≤
        (if d₀ ≤ (G.edgeDensity (Wbig a) (Wbig b) : ℝ) then (G.edgeDensity (Wbig a) (Wbig b) : ℝ) else 0) *
        (((m * s : ℕ) : ℝ) ^ 2) := by
      by_cases hd : d₀ ≤ (G.edgeDensity (Wbig a) (Wbig b) : ℝ)
      · rw [ite_eq_left hd]
        have hsub : G₁.interedges (Wbig a) (Wbig b) ⊆ G.interedges (Wbig a) (Wbig b) := by
          intro p hp; obtain ⟨h1, h2, hadj⟩ := G₁.mem_interedges_iff.mp hp
          exact G.mem_interedges_iff.mpr ⟨h1, h2, hadj.1⟩
        have hc : Eab.card ≤ (G.interedges (Wbig a) (Wbig b)).card :=
          Finset.card_image_le.trans (Finset.card_le_card hsub)
        have hd_eq : (G.edgeDensity (Wbig a) (Wbig b) : ℝ) * (((m * s : ℕ) : ℝ) ^ 2) =
            ((G.interedges (Wbig a) (Wbig b)).card : ℝ) := by
          rw [SimpleGraph.edgeDensity_def, hWbig_card a, hWbig_card b]; push_cast; field_simp
        rw [hd_eq]; exact_mod_cast hc
      · rw [ite_eq_right hd, zero_mul]
        have hempty : G₁.interedges (Wbig a) (Wbig b) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro ⟨u, v⟩ hp
          obtain ⟨hua, hvb, _, a', b', hab', hua', hvb', hd'⟩ := G₁.mem_interedges_iff.mp hp
          have hpart : ∀ {w : V} {x y : Fin k}, w ∈ Wbig x → w ∈ Wbig y → x = y := by
            intro w x y hx hy; by_contra hne; exact Finset.disjoint_left.mp (hWbig_disj x y hne) hx hy
          rw [hpart hua' hua, hpart hvb' hvb] at hd'
          exact hd hd'
        simp [Eab, hempty]
    -- Every `T ∈ triCell t` (`triHasPair a b t`) contains an edge `e ∈ Eab`, and similarly for `K ∈ k4Cell q`.
    have htri_in : ∀ t ∈ Finset.univ.filter (triHasPair a b), ∀ T ∈ triCell t,
        ∃ e ∈ Eab, e ∈ cliqueEdgeFinset T := by
      intro t ht T hT
      have hhas := (Finset.mem_filter.mp ht).2
      obtain ⟨hTtri, h1, h2, h3⟩ := Finset.mem_filter.mp hT
      have ha_ne : (T ∩ Wbig a).Nonempty := by
        rcases hhas with ⟨ha', _⟩ | ⟨ha', _⟩ | ⟨ha', _⟩
        · exact ha' ▸ h1
        · exact ha' ▸ h1
        · exact ha' ▸ h2
      have hb_ne : (T ∩ Wbig b).Nonempty := by
        rcases hhas with ⟨_, hb'⟩ | ⟨_, hb'⟩ | ⟨_, hb'⟩
        · exact hb' ▸ h2
        · exact hb' ▸ h3
        · exact hb' ▸ h3
      obtain ⟨u, hu⟩ := ha_ne; obtain ⟨v, hv⟩ := hb_ne
      obtain ⟨huT, hua⟩ := Finset.mem_inter.mp hu
      obtain ⟨hvT, hvb⟩ := Finset.mem_inter.mp hv
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp (hWbig_disj a b hab.ne) hua (h ▸ hvb)
      have hadj : G₁.Adj u v := (mem_triFinset.mp hTtri).1 huT hvT huv
      exact ⟨s(u, v), Finset.mem_image.mpr ⟨(u, v), G₁.mem_interedges_iff.mpr ⟨hua, hvb, hadj⟩, rfl⟩,
        mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨huv, huT, hvT⟩)⟩
    have hk4_in : ∀ q ∈ Finset.univ.filter (k4HasPair a b), ∀ K ∈ k4Cell q,
        ∃ e ∈ Eab, e ∈ cliqueEdgeFinset K := by
      intro q hq K hK
      have hhas := (Finset.mem_filter.mp hq).2
      obtain ⟨hKk4, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hK
      have ha_ne : (K ∩ Wbig a).Nonempty := by
        rcases hhas with ⟨ha', _⟩ | ⟨ha', _⟩ | ⟨ha', _⟩ | ⟨ha', _⟩ | ⟨ha', _⟩ | ⟨ha', _⟩
        · exact ha' ▸ h1
        · exact ha' ▸ h1
        · exact ha' ▸ h1
        · exact ha' ▸ h2
        · exact ha' ▸ h2
        · exact ha' ▸ h3
      have hb_ne : (K ∩ Wbig b).Nonempty := by
        rcases hhas with ⟨_, hb'⟩ | ⟨_, hb'⟩ | ⟨_, hb'⟩ | ⟨_, hb'⟩ | ⟨_, hb'⟩ | ⟨_, hb'⟩
        · exact hb' ▸ h2
        · exact hb' ▸ h3
        · exact hb' ▸ h4
        · exact hb' ▸ h3
        · exact hb' ▸ h4
        · exact hb' ▸ h4
      obtain ⟨u, hu⟩ := ha_ne; obtain ⟨v, hv⟩ := hb_ne
      obtain ⟨huK, hua⟩ := Finset.mem_inter.mp hu
      obtain ⟨hvK, hvb⟩ := Finset.mem_inter.mp hv
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp (hWbig_disj a b hab.ne) hua (h ▸ hvb)
      have hadj : G₁.Adj u v := (mem_k4Finset.mp hKk4).1 huK hvK huv
      exact ⟨s(u, v), Finset.mem_image.mpr ⟨(u, v), G₁.mem_interedges_iff.mpr ⟨hua, hvb, hadj⟩, rfl⟩,
        mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨huv, huK, hvK⟩)⟩
    have htri_disj : ((Finset.univ.filter (triHasPair a b)) : Set (TriIdx k)).PairwiseDisjoint triCell := by
      intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro T h1 h2
      obtain ⟨hT, ht₁⟩ := Finset.mem_filter.mp h1; obtain ⟨_, ht₂⟩ := Finset.mem_filter.mp h2
      obtain ⟨t, _, huniq⟩ := tri_in_coarseCleaned_unique_idx hWbig_disj hT
      exact hne ((huniq t₁ ht₁).trans (huniq t₂ ht₂).symm)
    have hk4_disj : ((Finset.univ.filter (k4HasPair a b)) : Set (K4Idx k)).PairwiseDisjoint k4Cell := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro K h1 h2
      obtain ⟨hK, hq₁⟩ := Finset.mem_filter.mp h1; obtain ⟨_, hq₂⟩ := Finset.mem_filter.mp h2
      obtain ⟨q, _, huniq⟩ := k4_in_coarseCleaned_unique_idx hWbig_disj hK
      exact hne ((huniq q₁ hq₁).trans (huniq q₂ hq₂).symm)
    have htri_sum_le : ∑ t ∈ Finset.univ.filter (triHasPair a b), ∑ T ∈ triCell t, x T ≤
        ∑ e ∈ Eab, ∑ T ∈ (triFinset G₁).filter (fun T => e ∈ cliqueEdgeFinset T), x T := by
      rw [← Finset.sum_biUnion htri_disj]
      have hswap : ∑ e ∈ Eab, ∑ T ∈ (triFinset G₁).filter (fun T => e ∈ cliqueEdgeFinset T), x T =
          ∑ T ∈ triFinset G₁, ((Eab.filter (fun e => e ∈ cliqueEdgeFinset T)).card : ℝ) * x T := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun T _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hsub_tri : (Finset.univ.filter (triHasPair a b)).biUnion triCell ⊆ triFinset G₁ :=
        Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _)
      calc ∑ T ∈ (Finset.univ.filter (triHasPair a b)).biUnion triCell, x T
          ≤ ∑ T ∈ (Finset.univ.filter (triHasPair a b)).biUnion triCell,
              ((Eab.filter (fun e => e ∈ cliqueEdgeFinset T)).card : ℝ) * x T := by
            refine Finset.sum_le_sum (fun T hT => ?_)
            rcases Finset.mem_biUnion.mp hT with ⟨t, ht, hTt⟩
            obtain ⟨e, heE, heT⟩ := htri_in t ht T hTt
            have hc1 : (1 : ℝ) ≤ ((Eab.filter (fun e => e ∈ cliqueEdgeFinset T)).card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, heT⟩⟩
            nlinarith [hfeasG₁.1 T]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_tri
            (fun T _ _ => mul_nonneg (Nat.cast_nonneg _) (hfeasG₁.1 T))
    have hk4_sum_le : ∑ q ∈ Finset.univ.filter (k4HasPair a b), ∑ K ∈ k4Cell q, z K ≤
        ∑ e ∈ Eab, ∑ K ∈ (k4Finset G₁).filter (fun K => e ∈ cliqueEdgeFinset K), z K := by
      rw [← Finset.sum_biUnion hk4_disj]
      have hswap : ∑ e ∈ Eab, ∑ K ∈ (k4Finset G₁).filter (fun K => e ∈ cliqueEdgeFinset K), z K =
          ∑ K ∈ k4Finset G₁, ((Eab.filter (fun e => e ∈ cliqueEdgeFinset K)).card : ℝ) * z K := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun K _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hsub_k4 : (Finset.univ.filter (k4HasPair a b)).biUnion k4Cell ⊆ k4Finset G₁ :=
        Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _)
      calc ∑ K ∈ (Finset.univ.filter (k4HasPair a b)).biUnion k4Cell, z K
          ≤ ∑ K ∈ (Finset.univ.filter (k4HasPair a b)).biUnion k4Cell,
              ((Eab.filter (fun e => e ∈ cliqueEdgeFinset K)).card : ℝ) * z K := by
            refine Finset.sum_le_sum (fun K hK => ?_)
            rcases Finset.mem_biUnion.mp hK with ⟨q, hq, hKq⟩
            obtain ⟨e, heE, heK⟩ := hk4_in q hq K hKq
            have hc1 : (1 : ℝ) ≤ ((Eab.filter (fun e => e ∈ cliqueEdgeFinset K)).card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, heK⟩⟩
            nlinarith [hfeasG₁.2.2.1 K]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_k4
            (fun K _ _ => mul_nonneg (Nat.cast_nonneg _) (hfeasG₁.2.2.1 K))
    have hEab_load : (∑ e ∈ Eab, ∑ T ∈ (triFinset G₁).filter (fun T => e ∈ cliqueEdgeFinset T), x T) +
        (∑ e ∈ Eab, ∑ K ∈ (k4Finset G₁).filter (fun K => e ∈ cliqueEdgeFinset K), z K) ≤ (Eab.card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ e ∈ Eab, ((∑ T ∈ (triFinset G₁).filter (fun T => e ∈ cliqueEdgeFinset T), x T) +
            (∑ K ∈ (k4Finset G₁).filter (fun K => e ∈ cliqueEdgeFinset K), z K))
          ≤ ∑ _e ∈ Eab, (1 : ℝ) := Finset.sum_le_sum (fun e he => hfeasG₁.2.2.2.2 e (hEab_sub he))
        _ = (Eab.card : ℝ) := by simp
    dsimp only [α_raw, β_raw]
    rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, div_le_iff₀ (sq_pos_of_pos hms_pos)]
    linarith
  -- Step 6: Scale weights by `scale = 1 - 2 δd / d₀` and zero out entries `< τ = τFun k`.
  let scale : ℝ := 1 - 2 * δd / d₀
  have hscale_pos : 0 < scale := by dsimp only [scale]; linarith [hδd_small]
  have hscale_le1 : scale ≤ 1 := by dsimp only [scale]; linarith [hδd_small]
  let τ : ℝ := τFun k
  have hτ_pos : 0 < τ := by dsimp only [τ, τFun]; positivity
  let α' (t : TriIdx k) : ℝ := if τ ≤ scale * α_raw t then scale * α_raw t else 0
  let β' (q : K4Idx k) : ℝ := if τ ≤ scale * β_raw q then scale * β_raw q else 0
  have hα'_nn : ∀ t, 0 ≤ α' t := fun t => by dsimp only [α']; split_ifs; exact mul_nonneg hscale_pos.le (hα_nn t); exact le_rfl
  have hβ'_nn : ∀ q, 0 ≤ β' q := fun q => by dsimp only [β']; split_ifs; exact mul_nonneg hscale_pos.le (hβ_nn q); exact le_rfl
  have hα'_le : ∀ t, α' t ≤ scale * α_raw t := fun t => by
    dsimp only [α']; split_ifs; exact le_rfl; exact mul_nonneg hscale_pos.le (hα_nn t)
  have hβ'_le : ∀ q, β' q ≤ scale * β_raw q := fun q => by
    dsimp only [β']; split_ifs; exact le_rfl; exact mul_nonneg hscale_pos.le (hβ_nn q)
  have hα'_le1 : ∀ t, α' t ≤ 1 := fun t => by
    have hcap := hpair_cap t.1.1 t.1.2.1 t.2.1
    have hmem : t ∈ Finset.univ.filter (triHasPair t.1.1 t.1.2.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, Or.inl ⟨rfl, rfl⟩⟩
    have h1 : α_raw t ≤ ∑ t' ∈ Finset.univ.filter (triHasPair t.1.1 t.1.2.1), α_raw t' :=
      Finset.single_le_sum (fun t' _ => hα_nn t') hmem
    have h2 : 0 ≤ ∑ q' ∈ Finset.univ.filter (k4HasPair t.1.1 t.1.2.1), β_raw q' :=
      Finset.sum_nonneg (fun q' _ => hβ_nn q')
    have h3 : (if d₀ ≤ (G.edgeDensity (Wbig t.1.1) (Wbig t.1.2.1) : ℝ) then
        (G.edgeDensity (Wbig t.1.1) (Wbig t.1.2.1) : ℝ) else 0) ≤ 1 := by
      split_ifs; exact_mod_cast G.edgeDensity_le_one _ _; norm_num
    have hα1 : α_raw t ≤ 1 := by linarith
    exact (hα'_le t).trans (by nlinarith [hα_nn t])
  have hβ'_le1 : ∀ q, β' q ≤ 1 := fun q => by
    have hcap := hpair_cap q.1.1 q.1.2.1 q.2.1
    have hmem : q ∈ Finset.univ.filter (k4HasPair q.1.1 q.1.2.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, Or.inl ⟨rfl, rfl⟩⟩
    have h1 : β_raw q ≤ ∑ q' ∈ Finset.univ.filter (k4HasPair q.1.1 q.1.2.1), β_raw q' :=
      Finset.single_le_sum (fun q' _ => hβ_nn q') hmem
    have h2 : 0 ≤ ∑ t' ∈ Finset.univ.filter (triHasPair q.1.1 q.1.2.1), α_raw t' :=
      Finset.sum_nonneg (fun t' _ => hα_nn t')
    have h3 : (if d₀ ≤ (G.edgeDensity (Wbig q.1.1) (Wbig q.1.2.1) : ℝ) then
        (G.edgeDensity (Wbig q.1.1) (Wbig q.1.2.1) : ℝ) else 0) ≤ 1 := by
      split_ifs; exact_mod_cast G.edgeDensity_le_one _ _; norm_num
    have hβ1 : β_raw q ≤ 1 := by linarith
    exact (hβ'_le q).trans (by nlinarith [hβ_nn q])
  -- Scaling + thresholding loss: `W4Frac G₁ - (m s)^2 * (∑ 2 α' + ∑ 5 β') ≤ (ε₁ / 20) * n^2`.
  have hscale_loss : W4Frac G₁ -
      (((m * s : ℕ) : ℝ) ^ 2) * (∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q) ≤
      (ε₁ / 20) * (n : ℝ) ^ 2 := by
    have htri_drop : ∑ t : TriIdx k, (2 * (scale * α_raw t) - 2 * α' t) ≤ 2 * (k : ℝ) ^ 3 * τ := by
      calc ∑ t : TriIdx k, (2 * (scale * α_raw t) - 2 * α' t)
          ≤ ∑ _t : TriIdx k, (2 * τ) := by
            refine Finset.sum_le_sum (fun t _ => ?_)
            dsimp only [α']; split_ifs with h
            · linarith
            · push Not at h; linarith
        _ = (Fintype.card (TriIdx k) : ℝ) * (2 * τ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((k : ℝ) ^ 3) * (2 * τ) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_triIdx_le k) (by positivity)
        _ = 2 * (k : ℝ) ^ 3 * τ := by ring
    have hk4_drop : ∑ q : K4Idx k, (5 * (scale * β_raw q) - 5 * β' q) ≤ 5 * (k : ℝ) ^ 4 * τ := by
      calc ∑ q : K4Idx k, (5 * (scale * β_raw q) - 5 * β' q)
          ≤ ∑ _q : K4Idx k, (5 * τ) := by
            refine Finset.sum_le_sum (fun q _ => ?_)
            dsimp only [β']; split_ifs with h
            · linarith
            · push Not at h; linarith
        _ = (Fintype.card (K4Idx k) : ℝ) * (5 * τ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((k : ℝ) ^ 4) * (5 * τ) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_k4Idx_le k) (by positivity)
        _ = 5 * (k : ℝ) ^ 4 * τ := by ring
    have hms_le_nk : ((m * s : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hk_pos_r)]
      have hle : ((m * s : ℕ) : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
        have h1 : m * s * k ≤ n := by simpa [mul_comm, mul_left_comm] using hkms_le_n
        exact_mod_cast h1
      have hsq : (((m * s : ℕ) : ℝ) * (k : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      rwa [mul_pow] at hsq
    have hdrop_total : (((m * s : ℕ) : ℝ) ^ 2) * (2 * (k : ℝ) ^ 3 * τ + 5 * (k : ℝ) ^ 4 * τ) ≤
        (7 / 200) * ε₁ * (n : ℝ) ^ 2 := by
      have hk3_le4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        nlinarith [pow_nonneg hk_pos_r.le 3]
      have hsum_k : 2 * (k : ℝ) ^ 3 * τ + 5 * (k : ℝ) ^ 4 * τ ≤ 7 * (k : ℝ) ^ 4 * τ := by
        nlinarith
      have h1 : 7 * (k : ℝ) ^ 4 * τ = (7 / 200) * ε₁ * (k : ℝ) ^ 2 := by
        dsimp only [τ, τFun]; field_simp
      calc (((m * s : ℕ) : ℝ) ^ 2) * (2 * (k : ℝ) ^ 3 * τ + 5 * (k : ℝ) ^ 4 * τ)
          ≤ ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) * (7 * (k : ℝ) ^ 4 * τ) :=
            mul_le_mul hms_le_nk hsum_k (by positivity) (by positivity)
        _ = ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) * ((7 / 200) * ε₁ * (k : ℝ) ^ 2) := by rw [h1]
        _ = (7 / 200) * ε₁ * (n : ℝ) ^ 2 := by field_simp
    have hscale_gap : (1 - scale) * W4Frac G₁ ≤ (ε₁ / 100) * (n : ℝ) ^ 2 := by
      have h1ms : 1 - scale = ε₁ / 500 := by dsimp only [scale]; linarith [hδd_small]
      rw [h1ms]; nlinarith [hW4Frac_G₁_le]
    have hrew : W4Frac G₁ - (((m * s : ℕ) : ℝ) ^ 2) * (∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q) =
        (1 - scale) * W4Frac G₁ +
        (((m * s : ℕ) : ℝ) ^ 2) *
          ((∑ t : TriIdx k, (2 * (scale * α_raw t) - 2 * α' t)) +
           (∑ q : K4Idx k, (5 * (scale * β_raw q) - 5 * β' q))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hW4Frac_G₁_eq]
      have h1 : ∑ t : TriIdx k, 2 * (scale * α_raw t) = scale * ∑ t : TriIdx k, 2 * α_raw t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      have h2 : ∑ q : K4Idx k, 5 * (scale * β_raw q) = scale * ∑ q : K4Idx k, 5 * β_raw q := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1, h2]; ring
    rw [hrew]
    have hmul_drop := mul_le_mul_of_nonneg_left (add_le_add htri_drop hk4_drop) (sq_nonneg ((m * s : ℕ) : ℝ))
    have hsum_eps : (ε₁ / 100) * (n : ℝ) ^ 2 + (7 / 200) * ε₁ * (n : ℝ) ^ 2 ≤ (ε₁ / 20) * (n : ℝ) ^ 2 := by
      have : (ε₁ / 100) * (n : ℝ) ^ 2 + (7 / 200) * ε₁ * (n : ℝ) ^ 2 = (9 / 200) * (ε₁ * (n : ℝ) ^ 2) := by ring
      have h2 : (ε₁ / 20) * (n : ℝ) ^ 2 = (10 / 200) * (ε₁ * (n : ℝ) ^ 2) := by ring
      rw [this, h2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  -- Step 7: Good sub-pairs + energy variance bound + deterministic regular edge-splitting on every good sub-pair!
  let m' : ℕ := if m % 2 = 1 then m else m - 1
  have hm'_odd : m' % 2 = 1 := by dsimp only [m']; split_ifs with h <;> omega
  have hm'_pos : 0 < m' := by omega
  have hm'_le_m : m' ≤ m := by dsimp only [m']; split_ifs <;> omega
  have hm'_diff : ((m : ℝ) - (m' : ℝ)) ≤ (m : ℝ) / (l₀ : ℝ) := by
    rcases hm_cases with rfl | hge
    · dsimp only [m']; norm_num
    · have hl0_le_m : l₀ ≤ m := by
        have : l₀ ≤ 4 ^ l₀ := by
          have := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) l₀
          norm_num at this
          have hcast : (l₀ : ℝ) ≤ (4 : ℝ) ^ l₀ := by linarith
          exact_mod_cast hcast
        exact this.trans hge
      have hdiff1 : (m : ℝ) - (m' : ℝ) ≤ 1 := by
        have : m - m' ≤ 1 := by dsimp only [m']; split_ifs <;> omega
        have hcast : ((m - m' : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
        rwa [Nat.cast_sub hm'_le_m] at hcast
      have h1_le : (1 : ℝ) ≤ (m : ℝ) / (l₀ : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega)), one_mul]
        exact_mod_cast hl0_le_m
      linarith
  let embM (r : Fin m') : Fin m := ⟨r.1, lt_of_lt_of_le r.2 hm'_le_m⟩
  let isGoodSubPair (a b : Fin k) (r t : Fin m) : Prop :=
    d₀ ≤ (G.edgeDensity (Wbig a) (Wbig b) : ℝ) ∧
    G.IsUniform (F k) (subU a r) (subU b t) ∧
    |(G.edgeDensity (W a r) (W b t) : ℝ) - (G.edgeDensity (Wbig a) (Wbig b) : ℝ)| ≤ δd
  -- Count bad sub-pairs `(a, b, r, t)` with `a < b` and `d(Wbig a, Wbig b) ≥ d₀`: `≤ 3 * δd * (k * m)^2`.
  let BadSubPairs := ((Finset.univ : Finset (Fin k)).offDiag ×ˢ
      ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)))).filter
      (fun x => x.1.1 < x.1.2 ∧ d₀ ≤ (G.edgeDensity (Wbig x.1.1) (Wbig x.1.2) : ℝ) ∧
        ¬ isGoodSubPair x.1.1 x.1.2 x.2.1 x.2.2)
  have hBadSubPairs_card : (BadSubPairs.card : ℝ) ≤ 3 * δd * (((k * m : ℕ) : ℝ) ^ 2) := by
    let B_nonuni := ((Finset.univ : Finset (Fin k)).offDiag ×ˢ
        ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)))).filter
        (fun x => ¬ G.IsUniform (F k) (subU x.1.1 x.2.1) (subU x.1.2 x.2.2))
    let B_dev := ((Finset.univ : Finset (Fin k)).offDiag ×ˢ
        ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)))).filter
        (fun x => δd < |(G.edgeDensity (W x.1.1 x.2.1) (W x.1.2 x.2.2) : ℝ) -
          (G.edgeDensity (Wbig x.1.1) (Wbig x.1.2) : ℝ)|)
    have hsub_B : BadSubPairs ⊆ B_nonuni ∪ B_dev := by
      intro x hx
      obtain ⟨hmem, _, hd, hnot⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hu : G.IsUniform (F k) (subU x.1.1 x.2.1) (subU x.1.2 x.2.2)
      · right; refine ⟨hmem, ?_⟩
        by_contra hle; push Not at hle; exact hnot ⟨hd, hu, hle⟩
      · exact Or.inl ⟨hmem, hu⟩
    have hB_nonuni : (B_nonuni.card : ℝ) ≤ F k * (((k * m : ℕ) : ℝ) ^ 2) := by
      have hinj : B_nonuni.card ≤ (Q.nonUniforms G (F k)).card := by
        refine Finset.card_le_card_of_injOn
          (fun x => (subU x.1.1 x.2.1, subU x.1.2 x.2.2)) ?_ ?_
        · intro x hx
          obtain ⟨hmem, hnu⟩ := Finset.mem_filter.mp hx
          have hab : x.1.1 ≠ x.1.2 := (Finset.mem_offDiag.mp (Finset.mem_product.mp hmem).1).2.2
          dsimp only
          rw [Finset.mem_coe, Finpartition.mk_mem_nonUniforms]
          refine ⟨hsub_mem _ _, hsub_mem _ _, fun h => ?_, hnu⟩
          have hp : (x.1.1, x.2.1) = (x.1.2, x.2.2) := hsub_inj h
          exact hab (congrArg Prod.fst hp)
        · rintro ⟨⟨a₁, b₁⟩, ⟨r₁, t₁⟩⟩ _ ⟨⟨a₂, b₂⟩, ⟨r₂, t₂⟩⟩ _ heq
          have h1 : (a₁, r₁) = (a₂, r₂) := hsub_inj (show subU a₁ r₁ = subU a₂ r₂ from congrArg Prod.fst heq)
          have h2 : (b₁, t₁) = (b₂, t₂) := hsub_inj (show subU b₁ t₁ = subU b₂ t₂ from congrArg Prod.snd heq)
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          rfl
      have hQu : ((Q.nonUniforms G (F k)).card : ℝ) ≤ ((Q.parts.card * (Q.parts.card - 1) : ℕ) : ℝ) * F k := hQ_unif
      have hkm_le_sq : ((Q.parts.card * (Q.parts.card - 1) : ℕ) : ℝ) ≤ (((k * m : ℕ) : ℝ) ^ 2) := by
        rw [hQ_km]
        have : (k * m) * (k * m - 1) ≤ (k * m) * (k * m) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hcast : (((k * m) * (k * m - 1) : ℕ) : ℝ) ≤ ((k * m : ℕ) : ℝ) * ((k * m : ℕ) : ℝ) := by exact_mod_cast this
        linarith [sq ((k * m : ℕ) : ℝ)]
      have hinj_r : (B_nonuni.card : ℝ) ≤ ((Q.nonUniforms G (F k)).card : ℝ) := by exact_mod_cast hinj
      have hFnn : 0 ≤ F k := (hF0 k hl₀_le_k).le
      nlinarith
    have hB_dev : (B_dev.card : ℝ) ≤ 2 * δd * (((k * m : ℕ) : ℝ) ^ 2) := by
      have hvar := energy_variance_bound G hk_pos hm_pos hs_pos rfl hQ_km U subU hsub_mem hsub_inj
        hsub_card_le hU_card_le W hW_sub hW_subU hW_card
      have hs_12η : 12 / (s : ℝ) ≤ η := by
        have h1 : Nat.ceil (12 / η) ≤ s := by dsimp only [S_var] at hs_ge_var; omega
        have h2 : 12 / η ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
        rw [div_le_iff₀ hη0] at h2
        rw [div_le_iff₀ hs_pos_r]; linarith
      have hvar_2η : (∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
          ∑ r : Fin m, ∑ t : Fin m,
            ((G.edgeDensity (W ab.1 r) (W ab.2 t) : ℝ) - (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ)) ^ 2) ≤
          2 * η * (((k * m : ℕ) : ℝ) ^ 2) := by
        have hlt : (Q.energy G : ℝ) - (P.energy G : ℝ) + 12 / (s : ℝ) ≤ 2 * η := by linarith
        have hdiv := hvar.trans hlt
        rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (((k * m : ℕ) : ℝ) ^ 2))] at hdiv
      have hmarkov : (B_dev.card : ℝ) * δd ^ 2 ≤
          ∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
            ∑ r : Fin m, ∑ t : Fin m,
              ((G.edgeDensity (W ab.1 r) (W ab.2 t) : ℝ) - (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ)) ^ 2 := by
        let allIdx := (Finset.univ : Finset (Fin k)).offDiag ×ˢ
          ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)))
        have hsum_eq : ∑ ab ∈ (Finset.univ : Finset (Fin k)).offDiag,
            ∑ r : Fin m, ∑ t : Fin m,
              ((G.edgeDensity (W ab.1 r) (W ab.2 t) : ℝ) - (G.edgeDensity (Wbig ab.1) (Wbig ab.2) : ℝ)) ^ 2 =
            ∑ x ∈ allIdx, ((G.edgeDensity (W x.1.1 x.2.1) (W x.1.2 x.2.2) : ℝ) -
              (G.edgeDensity (Wbig x.1.1) (Wbig x.1.2) : ℝ)) ^ 2 := by
          dsimp only [allIdx]; rw [Finset.sum_product]
          refine Finset.sum_congr rfl (fun ab _ => by rw [Finset.sum_product])
        rw [hsum_eq]
        calc (B_dev.card : ℝ) * δd ^ 2 = ∑ _x ∈ B_dev, δd ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ B_dev, ((G.edgeDensity (W x.1.1 x.2.1) (W x.1.2 x.2.2) : ℝ) -
                (G.edgeDensity (Wbig x.1.1) (Wbig x.1.2) : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              have hgt := (Finset.mem_filter.mp hx).2
              have hsq : δd ^ 2 ≤ (|(G.edgeDensity (W x.1.1 x.2.1) (W x.1.2 x.2.2) : ℝ) -
                  (G.edgeDensity (Wbig x.1.1) (Wbig x.1.2) : ℝ)|) ^ 2 :=
                pow_le_pow_left₀ hδd0.le hgt.le 2
              rwa [sq_abs] at hsq
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
      have h1 : (B_dev.card : ℝ) * δd ^ 2 ≤ (2 * δd * (((k * m : ℕ) : ℝ) ^ 2)) * δd ^ 2 := by
        have hη_eq : 2 * η * (((k * m : ℕ) : ℝ) ^ 2) = (2 * δd * (((k * m : ℕ) : ℝ) ^ 2)) * δd ^ 2 := by
          dsimp only [η]; ring
        linarith
      exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hδd0)
    have hnat : BadSubPairs.card ≤ B_nonuni.card + B_dev.card :=
      (Finset.card_le_card hsub_B).trans (Finset.card_union_le _ _)
    have hcast : (BadSubPairs.card : ℝ) ≤ (B_nonuni.card : ℝ) + (B_dev.card : ℝ) := by exact_mod_cast hnat
    have hF_le : F k * (((k * m : ℕ) : ℝ) ^ 2) ≤ δd * (((k * m : ℕ) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (hF_le_δd k hl₀_le_k) (sq_nonneg _)
    linarith
  -- Perform deterministic regular edge-splitting on every good sub-pair `(a, b, r, t)` with `a < b`.
  let bucketWeight (a b : Fin k) (bu : PairBucket k a b) : ℝ :=
    match bu with
    | Sum.inl t => α' t.1
    | Sum.inr q => β' q.1
  have hsplit_exists : ∀ (a b : Fin k) (hab : a < b) (r t : Fin m), isGoodSubPair a b r t →
      ∃ sub : PairBucket k a b → SimpleGraph V,
        (∀ bu, sub bu ≤ G) ∧
        (∀ bu x y, (sub bu).Adj x y → (x ∈ W a r ∧ y ∈ W b t) ∨ (x ∈ W b t ∧ y ∈ W a r)) ∧
        (∀ bu₁ bu₂, bu₁ ≠ bu₂ → ∀ x y, ¬ ((sub bu₁).Adj x y ∧ (sub bu₂).Adj x y)) ∧
        (∀ bu, @BipRegular V (sub bu) (Classical.decRel _) (W a r) (W b t) (bucketWeight a b bu) (4 * F k)) := by
    intro a b hab r t hgood
    obtain ⟨hd₀_le, huni, hdev⟩ := hgood
    have hF_half : 2 * F k ≤ 1 := by linarith [hF_le_δd k hl₀_le_k, show δd ≤ 1 / 100000 by dsimp only [δd]; nlinarith]
    have h4F_le1 : 4 * F k ≤ 1 := by linarith [hF_le_δd k hl₀_le_k, show δd ≤ 1 / 100000 by dsimp only [δd]; nlinarith]
    have hbipG := (bipRegular_of_isUniform huni (hW_sub a r) (hW_sub b t) (hW_card a r) (hW_card b t)
      (hsub_card_le a r) (hsub_card_le b t) hs_pos (hF0 k hl₀_le_k) hF_half).1
    have hd_sub_pos : 0 < (G.edgeDensity (W a r) (W b t) : ℝ) := by
      have h1 := (abs_le.mp hdev).1
      linarith
    have hw_sum : ∑ bu : PairBucket k a b, bucketWeight a b bu ≤ (G.edgeDensity (W a r) (W b t) : ℝ) := by
      rw [Fintype.sum_sum_type]
      have h1 : ∑ t : {t : TriIdx k // triHasPair a b t}, α' t.1 ≤
          scale * ∑ t ∈ Finset.univ.filter (triHasPair a b), α_raw t := by
        rw [Finset.mul_sum]
        calc ∑ t : {t : TriIdx k // triHasPair a b t}, α' t.1
            = ∑ t ∈ Finset.univ.filter (triHasPair a b), α' t := by
              refine Finset.sum_bij (fun t _ => t.1)
                (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun t ht => ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
          _ ≤ ∑ t ∈ Finset.univ.filter (triHasPair a b), scale * α_raw t :=
              Finset.sum_le_sum (fun t _ => hα'_le t)
      have h2 : ∑ q : {q : K4Idx k // k4HasPair a b q}, β' q.1 ≤
          scale * ∑ q ∈ Finset.univ.filter (k4HasPair a b), β_raw q := by
        rw [Finset.mul_sum]
        calc ∑ q : {q : K4Idx k // k4HasPair a b q}, β' q.1
            = ∑ q ∈ Finset.univ.filter (k4HasPair a b), β' q := by
              refine Finset.sum_bij (fun q _ => q.1)
                (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
          _ ≤ ∑ q ∈ Finset.univ.filter (k4HasPair a b), scale * β_raw q :=
              Finset.sum_le_sum (fun q _ => hβ'_le q)
      have hcap := hpair_cap a b hab
      rw [ite_eq_left hd₀_le] at hcap
      have hsc_le : scale * (G.edgeDensity (Wbig a) (Wbig b) : ℝ) ≤
          (G.edgeDensity (Wbig a) (Wbig b) : ℝ) - 2 * δd := by
        dsimp only [scale]
        have hmul : (2 * δd / d₀) * d₀ ≤ (2 * δd / d₀) * (G.edgeDensity (Wbig a) (Wbig b) : ℝ) :=
          mul_le_mul_of_nonneg_left hd₀_le (by positivity)
        have hcancel : (2 * δd / d₀) * d₀ = 2 * δd := by field_simp
        linarith
      have hdev_lo := (abs_le.mp hdev).1
      have hprod := mul_le_mul_of_nonneg_left hcap hscale_pos.le
      linarith
    have hs_split : (48 + 32 * (Fintype.card (PairBucket k a b) : ℝ)) / (4 * F k) ^ 4 + 1 ≤ (s : ℝ) := by
      have hcard_b : (Fintype.card (PairBucket k a b) : ℝ) ≤ 9 * (k : ℝ) ^ 2 := by
        exact_mod_cast card_pairBucket_le k hk_pos a b
      have hSsp : Nat.ceil ((48 + 32 * (9 * (k : ℝ) ^ 2)) / (4 * F k) ^ 4) + 1 ≤ s := by
        have hlk : l₀ ≤ k := hl₀_le_k
        have h := hs_ge_split
        dsimp only [S_split] at h
        rwa [dite_eq_left hlk] at h
      have hceil : (48 + 32 * (9 * (k : ℝ) ^ 2)) / (4 * F k) ^ 4 + 1 ≤ (s : ℝ) := by
        have h1 : (Nat.ceil ((48 + 32 * (9 * (k : ℝ) ^ 2)) / (4 * F k) ^ 4) : ℝ) + 1 ≤ (s : ℝ) := by
          exact_mod_cast hSsp
        linarith [Nat.le_ceil ((48 + 32 * (9 * (k : ℝ) ^ 2)) / (4 * F k) ^ 4)]
      have hnum : (48 + 32 * (Fintype.card (PairBucket k a b) : ℝ)) / (4 * F k) ^ 4 ≤
          (48 + 32 * (9 * (k : ℝ) ^ 2)) / (4 * F k) ^ 4 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact exists_regular_edge_splitting G (hW_disj a r b t (fun h => hab.ne (congrArg Prod.fst h)))
      (hW_card a r) (hW_card b t) hs_pos hbipG hd_sub_pos (by linarith [hF0 k hl₀_le_k])
      (by linarith) h4F_le1 (bucketWeight a b)
      (fun bu => by cases bu with | inl t => exact hα'_nn t.1 | inr q => exact hβ'_nn q.1)
      hw_sum hs_split
  let splitSub (a b : Fin k) (hab : a < b) (r t : Fin m) (bu : PairBucket k a b) : SimpleGraph V :=
    if h : isGoodSubPair a b r t then (hsplit_exists a b hab r t h).choose bu else ⊥
  -- Step 8: Extract edge-disjoint triangles on every active good Latin sub-triple `(t, r, t')`
  -- and edge-disjoint `K_4`s on every active good Latin sub-quad `(q, r, t')`!
  let subTriActive : Finset (TriIdx k × (Fin m' × Fin m')) :=
    Finset.univ.filter (fun x =>
      let t := x.1; let r0 := embM (latinCoord hm'_pos 0 x.2.1 x.2.2)
      let r1 := embM (latinCoord hm'_pos 1 x.2.1 x.2.2)
      let r2 := embM (latinCoord hm'_pos 2 x.2.1 x.2.2)
      τ ≤ α' t ∧
      isGoodSubPair t.1.1 t.1.2.1 r0 r1 ∧
      isGoodSubPair t.1.1 t.1.2.2 r0 r2 ∧
      isGoodSubPair t.1.2.1 t.1.2.2 r1 r2)
  let subK4Active : Finset (K4Idx k × (Fin m' × Fin m')) :=
    Finset.univ.filter (fun x =>
      let q := x.1
      let r0 := embM (latinCoord hm'_pos 0 x.2.1 x.2.2)
      let r1 := embM (latinCoord hm'_pos 1 x.2.1 x.2.2)
      let r2 := embM (latinCoord hm'_pos 2 x.2.1 x.2.2)
      let r3 := embM (latinCoord hm'_pos 3 x.2.1 x.2.2)
      τ ≤ β' q ∧
      isGoodSubPair q.1.1 q.1.2.1 r0 r1 ∧
      isGoodSubPair q.1.1 q.1.2.2.1 r0 r2 ∧
      isGoodSubPair q.1.1 q.1.2.2.2 r0 r3 ∧
      isGoodSubPair q.1.2.1 q.1.2.2.1 r1 r2 ∧
      isGoodSubPair q.1.2.1 q.1.2.2.2 r1 r3 ∧
      isGoodSubPair q.1.2.2.1 q.1.2.2.2 r2 r3)
  -- For each `x ∈ subTriActive`, define its 3-partite union graph `Htri x` and apply `regular_tri_packing`.
  let Htri (x : TriIdx k × (Fin m' × Fin m')) : SimpleGraph V :=
    let t := x.1
    let r0 := embM (latinCoord hm'_pos 0 x.2.1 x.2.2)
    let r1 := embM (latinCoord hm'_pos 1 x.2.1 x.2.2)
    let r2 := embM (latinCoord hm'_pos 2 x.2.1 x.2.2)
    triUnionGraph
      (splitSub t.1.1 t.1.2.1 t.2.1 r0 r1 (Sum.inl ⟨t, Or.inl ⟨rfl, rfl⟩⟩))
      (splitSub t.1.1 t.1.2.2 (t.2.1.trans t.2.2) r0 r2 (Sum.inl ⟨t, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
      (splitSub t.1.2.1 t.1.2.2 t.2.2 r1 r2 (Sum.inl ⟨t, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))
  let Hk4 (x : K4Idx k × (Fin m' × Fin m')) : SimpleGraph V :=
    let q := x.1
    let r0 := embM (latinCoord hm'_pos 0 x.2.1 x.2.2)
    let r1 := embM (latinCoord hm'_pos 1 x.2.1 x.2.2)
    let r2 := embM (latinCoord hm'_pos 2 x.2.1 x.2.2)
    let r3 := embM (latinCoord hm'_pos 3 x.2.1 x.2.2)
    k4UnionGraph
      (splitSub q.1.1 q.1.2.1 q.2.1 r0 r1 (Sum.inr ⟨q, Or.inl ⟨rfl, rfl⟩⟩))
      (splitSub q.1.1 q.1.2.2.1 (q.2.1.trans q.2.2.1) r0 r2 (Sum.inr ⟨q, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
      (splitSub q.1.1 q.1.2.2.2 ((q.2.1.trans q.2.2.1).trans q.2.2.2) r0 r3
        (Sum.inr ⟨q, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
      (splitSub q.1.2.1 q.1.2.2.1 q.2.2.1 r1 r2
        (Sum.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))
      (splitSub q.1.2.1 q.1.2.2.2 (q.2.2.1.trans q.2.2.2) r1 r3
        (Sum.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩))
      (splitSub q.1.2.2.1 q.1.2.2.2 q.2.2.2 r2 r3
        (Sum.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩))
  -- Helper properties of `splitSub`.
  have hsplit_le : ∀ a b hab r t bu, splitSub a b hab r t bu ≤ G := by
    intro a b hab r t bu; dsimp only [splitSub]; split_ifs with h
    · exact (hsplit_exists a b hab r t h).choose_spec.1 bu
    · exact bot_le
  have hsplit_ends : ∀ a b hab r t bu u v, (splitSub a b hab r t bu).Adj u v →
      (u ∈ W a r ∧ v ∈ W b t) ∨ (u ∈ W b t ∧ v ∈ W a r) := by
    intro a b hab r t bu u v huv; dsimp only [splitSub] at huv; split_ifs at huv with h
    · exact (hsplit_exists a b hab r t h).choose_spec.2.1 bu u v huv
    · exact huv.elim
  have hsplit_disj : ∀ a b hab r t bu₁ bu₂, bu₁ ≠ bu₂ → ∀ u v,
      ¬ ((splitSub a b hab r t bu₁).Adj u v ∧ (splitSub a b hab r t bu₂).Adj u v) := by
    intro a b hab r t bu₁ bu₂ hne u v ⟨h1, h2⟩
    dsimp only [splitSub] at h1 h2; split_ifs at h1 h2 with h
    · exact (hsplit_exists a b hab r t h).choose_spec.2.2.1 bu₁ bu₂ hne u v ⟨h1, h2⟩
    · exact h1.elim
  have hsplit_reg : ∀ a b hab r t (hgood : isGoodSubPair a b r t) bu,
      @BipRegular V (splitSub a b hab r t bu) (Classical.decRel _) (W a r) (W b t)
        (bucketWeight a b bu) (4 * F k) := by
    intro a b hab r t hgood bu
    have heq : splitSub a b hab r t bu = (hsplit_exists a b hab r t hgood).choose bu := by
      dsimp only [splitSub]; exact dite_eq_left hgood
    refine bipRegular_congr_adj (H₁ := (hsplit_exists a b hab r t hgood).choose bu)
      (fun u _ v _ => by rw [heq]) ((hsplit_exists a b hab r t hgood).choose_spec.2.2.2 bu)
  -- Subgraph and pairwise edge-disjointness of `Htri` and `Hk4` across ALL active sub-tuples!
  have hHtri_le : ∀ x, Htri x ≤ G := by
    intro x; dsimp only [Htri, triUnionGraph]
    exact sup_le (sup_le (hsplit_le _ _ x.1.2.1 _ _ _) (hsplit_le _ _ (x.1.2.1.trans x.1.2.2) _ _ _))
      (hsplit_le _ _ x.1.2.2 _ _ _)
  have hHk4_le : ∀ x, Hk4 x ≤ G := by
    intro x; dsimp only [Hk4, k4UnionGraph]
    exact sup_le (sup_le (sup_le (sup_le (sup_le (hsplit_le _ _ x.1.2.1 _ _ _)
      (hsplit_le _ _ (x.1.2.1.trans x.1.2.2.1) _ _ _))
      (hsplit_le _ _ ((x.1.2.1.trans x.1.2.2.1).trans x.1.2.2.2) _ _ _))
      (hsplit_le _ _ x.1.2.2.1 _ _ _))
      (hsplit_le _ _ (x.1.2.2.1.trans x.1.2.2.2) _ _ _))
      (hsplit_le _ _ x.1.2.2.2 _ _ _)
  -- Helper: two `splitSub` edges can only coincide if `(a, b, r, t)` AND `bu` ALL coincide!
  have hsplit_same : ∀ {a₁ b₁ hab₁ r₁ t₁ bu₁ a₂ b₂ hab₂ r₂ t₂ bu₂ u v},
      (splitSub a₁ b₁ hab₁ r₁ t₁ bu₁).Adj u v → (splitSub a₂ b₂ hab₂ r₂ t₂ bu₂).Adj u v →
      a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = r₂ ∧ t₁ = t₂ ∧ HEq bu₁ bu₂ := by
    intro a₁ b₁ hab₁ r₁ t₁ bu₁ a₂ b₂ hab₂ r₂ t₂ bu₂ u v h1 h2
    have hpart : ∀ {w : V} {a b : Fin k} {r t : Fin m}, w ∈ W a r → w ∈ W b t → a = b ∧ r = t := by
      intro w a b r t hwa hwb
      by_contra hne
      have hne' : (a, r) ≠ (b, t) := fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      exact Finset.disjoint_left.mp (hW_disj a r b t hne') hwa hwb
    have he1 := hsplit_ends a₁ b₁ hab₁ r₁ t₁ bu₁ u v h1
    have he2 := hsplit_ends a₂ b₂ hab₂ r₂ t₂ bu₂ u v h2
    have habrt : a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = r₂ ∧ t₁ = t₂ := by
      rcases he1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases he2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
      · obtain ⟨ha, hr⟩ := hpart hu1 hu2; obtain ⟨hb, ht⟩ := hpart hv1 hv2; exact ⟨ha, hb, hr, ht⟩
      · obtain ⟨ha, _⟩ := hpart hu1 hu2; obtain ⟨hb, _⟩ := hpart hv1 hv2
        exact absurd (ha ▸ hb ▸ hab₁) (not_lt.mpr hab₂.le)
      · obtain ⟨hb, _⟩ := hpart hu1 hu2; obtain ⟨ha, _⟩ := hpart hv1 hv2
        exact absurd (ha ▸ hb ▸ hab₁) (not_lt.mpr hab₂.le)
      · obtain ⟨hb, ht⟩ := hpart hu1 hu2; obtain ⟨ha, hr⟩ := hpart hv1 hv2; exact ⟨ha, hb, hr, ht⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := habrt
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    by_contra hne
    have hne' : bu₁ ≠ bu₂ := fun h => hne (by rw [h])
    exact hsplit_disj a₁ b₁ hab₁ r₁ t₁ bu₁ bu₂ hne' u v ⟨h1, h2⟩
  -- Pairwise edge-disjointness between any two distinct active sub-triples / sub-quads!
  have hHtri_disj : ∀ x₁ x₂ : TriIdx k × (Fin m' × Fin m'), x₁ ≠ x₂ →
      ∀ u v, ¬ ((Htri x₁).Adj u v ∧ (Htri x₂).Adj u v) := by
    intro x₁ x₂ hne u v ⟨h1, h2⟩
    have hemb_inj : Function.Injective embM := fun a b h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    -- Extract the bucket `Sum.inl t` from both `h1` and `h2` — forces `x₁.1 = x₂.1` AND same two Latin coords → `x₁.2 = x₂.2`!
    have htri_cases : ∀ (x : TriIdx k × (Fin m' × Fin m')), (Htri x).Adj u v →
        ∃ (p q : Fin 4) (hpq : p < q) (a b : Fin k) (hab : a < b) (hhas : triHasPair a b x.1),
          (p = 0 ∧ q = 1 ∧ a = x.1.1.1 ∧ b = x.1.1.2.1 ∨
           p = 0 ∧ q = 2 ∧ a = x.1.1.1 ∧ b = x.1.1.2.2 ∨
           p = 1 ∧ q = 2 ∧ a = x.1.1.2.1 ∧ b = x.1.1.2.2) ∧
          (splitSub a b hab (embM (latinCoord hm'_pos p x.2.1 x.2.2))
            (embM (latinCoord hm'_pos q x.2.1 x.2.2)) (Sum.inl ⟨x.1, hhas⟩)).Adj u v := by
      intro x hx
      rcases hx with (h01 | h02) | h12
      · exact ⟨0, 1, by decide, x.1.1.1, x.1.1.2.1, x.1.2.1, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩, h01⟩
      · exact ⟨0, 2, by decide, x.1.1.1, x.1.1.2.2, x.1.2.1.trans x.1.2.2, Or.inr (Or.inl ⟨rfl, rfl⟩),
          Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), h02⟩
      · exact ⟨1, 2, by decide, x.1.1.2.1, x.1.1.2.2, x.1.2.2, Or.inr (Or.inr ⟨rfl, rfl⟩),
          Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩), h12⟩
    obtain ⟨p₁, q₁, hpq₁, a₁, b₁, hab₁, hhas₁, hc₁, hs₁⟩ := htri_cases x₁ h1
    obtain ⟨p₂, q₂, hpq₂, a₂, b₂, hab₂, hhas₂, hc₂, hs₂⟩ := htri_cases x₂ h2
    obtain ⟨rfl, rfl, hr_eq, ht_eq, hbu⟩ := hsplit_same (hab₁ := hab₁) (hab₂ := hab₂) hs₁ hs₂
    have ht_idx : x₁.1 = x₂.1 := by
      have hbu' : (Sum.inl ⟨x₁.1, hhas₁⟩ : PairBucket k a₁ b₁) = Sum.inl ⟨x₂.1, hhas₂⟩ := eq_of_heq hbu
      exact congrArg Subtype.val (Sum.inl.inj hbu')
    have hpq_eq : p₁ = p₂ ∧ q₁ = q₂ := by
      have h01 := x₁.1.2.1; have h12 := x₁.1.2.2; have h02 := h01.trans h12
      rcases hc₁ with ⟨rfl, rfl, ha1, hb1⟩ | ⟨rfl, rfl, ha1, hb1⟩ | ⟨rfl, rfl, ha1, hb1⟩ <;>
      rcases hc₂ with ⟨rfl, rfl, ha2, hb2⟩ | ⟨rfl, rfl, ha2, hb2⟩ | ⟨rfl, rfl, ha2, hb2⟩
      · exact ⟨rfl, rfl⟩
      · exfalso; rw [← ht_idx] at hb2; exact h12.ne (hb1.symm.trans hb2)
      · exfalso; rw [← ht_idx] at ha2; exact h01.ne (ha1.symm.trans ha2)
      · exfalso; rw [← ht_idx] at hb2; exact h12.ne (hb2.symm.trans hb1)
      · exact ⟨rfl, rfl⟩
      · exfalso; rw [← ht_idx] at ha2; exact h01.ne (ha1.symm.trans ha2)
      · exfalso; rw [← ht_idx] at ha2; exact h01.ne (ha2.symm.trans ha1)
      · exfalso; rw [← ht_idx] at ha2; exact h01.ne (ha2.symm.trans ha1)
      · exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hpq_eq
    have hrt : x₁.2 = x₂.2 := latinCoord_pair_inj hm'_odd hpq₁.ne (Prod.ext (hemb_inj hr_eq) (hemb_inj ht_eq))
    exact hne (Prod.ext ht_idx hrt)
  have hHk4_disj : ∀ x₁ x₂ : K4Idx k × (Fin m' × Fin m'), x₁ ≠ x₂ →
      ∀ u v, ¬ ((Hk4 x₁).Adj u v ∧ (Hk4 x₂).Adj u v) := by
    intro x₁ x₂ hne u v ⟨h1, h2⟩
    have hemb_inj : Function.Injective embM := fun a b h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    have hk4_cases : ∀ (x : K4Idx k × (Fin m' × Fin m')), (Hk4 x).Adj u v →
        ∃ (p q : Fin 4) (hpq : p < q) (a b : Fin k) (hab : a < b) (hhas : k4HasPair a b x.1),
          a = k4Coord x.1 p ∧ b = k4Coord x.1 q ∧
          (splitSub a b hab (embM (latinCoord hm'_pos p x.2.1 x.2.2))
            (embM (latinCoord hm'_pos q x.2.1 x.2.2)) (Sum.inr ⟨x.1, hhas⟩)).Adj u v := by
      intro x hx
      rcases hx with (((((h01 | h02) | h03) | h12) | h13) | h23)
      · exact ⟨0, 1, by decide, _, _, x.1.2.1, Or.inl ⟨rfl, rfl⟩, rfl, rfl, h01⟩
      · exact ⟨0, 2, by decide, _, _, x.1.2.1.trans x.1.2.2.1, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, rfl, h02⟩
      · exact ⟨0, 3, by decide, _, _, (x.1.2.1.trans x.1.2.2.1).trans x.1.2.2.2,
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, rfl, h03⟩
      · exact ⟨1, 2, by decide, _, _, x.1.2.2.1, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl, rfl, h12⟩
      · exact ⟨1, 3, by decide, _, _, x.1.2.2.1.trans x.1.2.2.2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), rfl, rfl, h13⟩
      · exact ⟨2, 3, by decide, _, _, x.1.2.2.2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), rfl, rfl, h23⟩
    obtain ⟨p₁, q₁, hpq₁, a₁, b₁, hab₁, hhas₁, ha₁, hb₁, hs₁⟩ := hk4_cases x₁ h1
    obtain ⟨p₂, q₂, hpq₂, a₂, b₂, hab₂, hhas₂, ha₂, hb₂, hs₂⟩ := hk4_cases x₂ h2
    obtain ⟨rfl, rfl, hr_eq, ht_eq, hbu⟩ := hsplit_same (hab₁ := hab₁) (hab₂ := hab₂) hs₁ hs₂
    have hq_idx : x₁.1 = x₂.1 := by
      have hbu' : (Sum.inr ⟨x₁.1, hhas₁⟩ : PairBucket k a₁ b₁) = Sum.inr ⟨x₂.1, hhas₂⟩ := eq_of_heq hbu
      exact congrArg Subtype.val (Sum.inr.inj hbu')
    have hp_eq : p₁ = p₂ := k4Coord_inj x₁.1 (ha₁.symm.trans (hq_idx ▸ ha₂))
    have hq_eq : q₁ = q₂ := k4Coord_inj x₁.1 (hb₁.symm.trans (hq_idx ▸ hb₂))
    subst hp_eq; subst hq_eq
    have hrt : x₁.2 = x₂.2 := latinCoord_pair_inj hm'_odd hpq₁.ne (Prod.ext (hemb_inj hr_eq) (hemb_inj ht_eq))
    exact hne (Prod.ext hq_idx hrt)
  have hHtri_Hk4_disj : ∀ (x₁ : TriIdx k × (Fin m' × Fin m')) (x₂ : K4Idx k × (Fin m' × Fin m')),
      ∀ u v, ¬ ((Htri x₁).Adj u v ∧ (Hk4 x₂).Adj u v) := by
    intro x₁ x₂ u v ⟨h1, h2⟩
    have htri_ex : ∃ a₁ b₁ hab₁ r₁ t₁ hhas₁,
        (splitSub a₁ b₁ hab₁ r₁ t₁ (Sum.inl ⟨x₁.1, hhas₁⟩)).Adj u v := by
      rcases h1 with (h | h) | h
      · exact ⟨_, _, x₁.1.2.1, _, _, Or.inl ⟨rfl, rfl⟩, h⟩
      · exact ⟨_, _, x₁.1.2.1.trans x₁.1.2.2, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
      · exact ⟨_, _, x₁.1.2.2, _, _, Or.inr (Or.inr ⟨rfl, rfl⟩), h⟩
    have hk4_ex : ∃ a₂ b₂ hab₂ r₂ t₂ hhas₂,
        (splitSub a₂ b₂ hab₂ r₂ t₂ (Sum.inr ⟨x₂.1, hhas₂⟩)).Adj u v := by
      rcases h2 with (((((h | h) | h) | h) | h) | h)
      · exact ⟨_, _, x₂.1.2.1, _, _, Or.inl ⟨rfl, rfl⟩, h⟩
      · exact ⟨_, _, x₂.1.2.1.trans x₂.1.2.2.1, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
      · exact ⟨_, _, (x₂.1.2.1.trans x₂.1.2.2.1).trans x₂.1.2.2.2, _, _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), h⟩
      · exact ⟨_, _, x₂.1.2.2.1, _, _, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), h⟩
      · exact ⟨_, _, x₂.1.2.2.1.trans x₂.1.2.2.2, _, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), h⟩
      · exact ⟨_, _, x₂.1.2.2.2, _, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), h⟩
    obtain ⟨a₁, b₁, hab₁, r₁, t₁, hhas₁, hs₁⟩ := htri_ex
    obtain ⟨a₂, b₂, hab₂, r₂, t₂, hhas₂, hs₂⟩ := hk4_ex
    obtain ⟨rfl, rfl, _, _, hbu⟩ := hsplit_same (hab₁ := hab₁) (hab₂ := hab₂) hs₁ hs₂
    have hbu' : (Sum.inl ⟨x₁.1, hhas₁⟩ : PairBucket k a₁ b₁) = Sum.inr ⟨x₂.1, hhas₂⟩ := eq_of_heq hbu
    cases hbu'
  -- Step 9: Apply `regular_tri_packing` to every `x ∈ subTriActive` and `regular_k4_packing` to every `x ∈ subK4Active`!
  have htri_pack_ex : ∀ x ∈ subTriActive, ∃ 𝒯x : Finset (Finset V),
      𝒯x ⊆ @triFinset V _ _ (Htri x) (Classical.decRel _) ∧
      (∀ T₁ ∈ 𝒯x, ∀ T₂ ∈ 𝒯x, T₁ ≠ T₂ → Disjoint (cliqueEdgeFinset T₁) (cliqueEdgeFinset T₂)) ∧
      (α' x.1 - τ) * (s : ℝ) ^ 2 ≤ (𝒯x.card : ℝ) := by
    intro x hx
    obtain ⟨_, hα_ge, hg01, hg02, hg12⟩ := Finset.mem_filter.mp hx
    let t := x.1
    let r0 := embM (latinCoord hm'_pos 0 x.2.1 x.2.2)
    let r1 := embM (latinCoord hm'_pos 1 x.2.1 x.2.2)
    let r2 := embM (latinCoord hm'_pos 2 x.2.1 x.2.2)
    let Wt : Fin 3 → Finset V := fun i => match i with | 0 => W t.1.1 r0 | 1 => W t.1.2.1 r1 | 2 => W t.1.2.2 r2
    have hWt_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (Wt i) (Wt j) := by
      intro i j hij
      have h01 := t.2.1; have h12 := t.2.2; have h02 := h01.trans h12
      fin_cases i <;> fin_cases j <;> simp only [Wt]
      · exact (hij rfl).elim
      · exact hW_disj _ _ _ _ (fun h => h01.ne (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h02.ne (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h01.ne.symm (congrArg Prod.fst h))
      · exact (hij rfl).elim
      · exact hW_disj _ _ _ _ (fun h => h12.ne (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h02.ne.symm (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h12.ne.symm (congrArg Prod.fst h))
      · exact (hij rfl).elim
    have hWt_reg : ∀ i j : Fin 3, i ≠ j →
        @BipRegular V (Htri x) (Classical.decRel _) (Wt i) (Wt j) (α' t) (4 * F k) :=
      triUnionGraph_bipRegular (W := Wt) hWt_disj
        (hsplit_ends _ _ t.2.1 r0 r1 _)
        (hsplit_ends _ _ (t.2.1.trans t.2.2) r0 r2 _)
        (hsplit_ends _ _ t.2.2 r1 r2 _)
        (hsplit_reg _ _ t.2.1 r0 r1 hg01 (Sum.inl ⟨t, Or.inl ⟨rfl, rfl⟩⟩))
        (hsplit_reg _ _ (t.2.1.trans t.2.2) r0 r2 hg02 (Sum.inl ⟨t, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
        (hsplit_reg _ _ t.2.2 r1 r2 hg12 (Sum.inl ⟨t, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))
    have hS_tri : (regular_tri_packing (τ := τ) (ε₀ := τ) hτ_pos hτ_pos).choose ≤ s := by
      have hlk : l₀ ≤ k := hl₀_le_k
      have h := hs_ge_tri
      dsimp only [S_tri] at h
      rwa [dite_eq_left hlk] at h
    exact (regular_tri_packing (τ := τ) (ε₀ := τ) hτ_pos hτ_pos).choose_spec
      (Htri x) (s := s) Wt hS_tri hWt_disj (fun i => by fin_cases i <;> exact hW_card _ _)
      hα_ge (hα'_le1 t) (by linarith [hF0 k hl₀_le_k]) (h4F_le_tri k hl₀_le_k) hWt_reg
  have hk4_pack_ex : ∀ x ∈ subK4Active, ∃ 𝒬x : Finset (Finset V),
      𝒬x ⊆ @k4Finset V _ _ (Hk4 x) (Classical.decRel _) ∧
      (∀ K₁ ∈ 𝒬x, ∀ K₂ ∈ 𝒬x, K₁ ≠ K₂ → Disjoint (cliqueEdgeFinset K₁) (cliqueEdgeFinset K₂)) ∧
      (β' x.1 - τ) * (s : ℝ) ^ 2 ≤ (𝒬x.card : ℝ) := by
    intro x hx
    obtain ⟨_, hβ_ge, hg01, hg02, hg03, hg12, hg13, hg23⟩ := Finset.mem_filter.mp hx
    let q := x.1
    let r0 := embM (latinCoord hm'_pos 0 x.2.1 x.2.2)
    let r1 := embM (latinCoord hm'_pos 1 x.2.1 x.2.2)
    let r2 := embM (latinCoord hm'_pos 2 x.2.1 x.2.2)
    let r3 := embM (latinCoord hm'_pos 3 x.2.1 x.2.2)
    let Wq : Fin 4 → Finset V := fun i =>
      match i with | 0 => W q.1.1 r0 | 1 => W q.1.2.1 r1 | 2 => W q.1.2.2.1 r2 | 3 => W q.1.2.2.2 r3
    have hWq_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (Wq i) (Wq j) := by
      intro i j hij
      have h01 := q.2.1; have h12 := q.2.2.1; have h23 := q.2.2.2
      have h02 := h01.trans h12; have h13 := h12.trans h23; have h03 := h02.trans h23
      fin_cases i <;> fin_cases j <;> simp only [Wq]
      · exact (hij rfl).elim
      · exact hW_disj _ _ _ _ (fun h => h01.ne (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h02.ne (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h03.ne (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h01.ne.symm (congrArg Prod.fst h))
      · exact (hij rfl).elim
      · exact hW_disj _ _ _ _ (fun h => h12.ne (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h13.ne (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h02.ne.symm (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h12.ne.symm (congrArg Prod.fst h))
      · exact (hij rfl).elim
      · exact hW_disj _ _ _ _ (fun h => h23.ne (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h03.ne.symm (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h13.ne.symm (congrArg Prod.fst h))
      · exact hW_disj _ _ _ _ (fun h => h23.ne.symm (congrArg Prod.fst h))
      · exact (hij rfl).elim
    have hWq_reg : ∀ i j : Fin 4, i ≠ j →
        @BipRegular V (Hk4 x) (Classical.decRel _) (Wq i) (Wq j) (β' q) (4 * F k) :=
      k4UnionGraph_bipRegular (W := Wq) hWq_disj
        (hsplit_ends _ _ q.2.1 r0 r1 _)
        (hsplit_ends _ _ (q.2.1.trans q.2.2.1) r0 r2 _)
        (hsplit_ends _ _ ((q.2.1.trans q.2.2.1).trans q.2.2.2) r0 r3 _)
        (hsplit_ends _ _ q.2.2.1 r1 r2 _)
        (hsplit_ends _ _ (q.2.2.1.trans q.2.2.2) r1 r3 _)
        (hsplit_ends _ _ q.2.2.2 r2 r3 _)
        (hsplit_reg _ _ q.2.1 r0 r1 hg01 (Sum.inr ⟨q, Or.inl ⟨rfl, rfl⟩⟩))
        (hsplit_reg _ _ (q.2.1.trans q.2.2.1) r0 r2 hg02 (Sum.inr ⟨q, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
        (hsplit_reg _ _ ((q.2.1.trans q.2.2.1).trans q.2.2.2) r0 r3 hg03
          (Sum.inr ⟨q, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
        (hsplit_reg _ _ q.2.2.1 r1 r2 hg12 (Sum.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))
        (hsplit_reg _ _ (q.2.2.1.trans q.2.2.2) r1 r3 hg13
          (Sum.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩))
        (hsplit_reg _ _ q.2.2.2 r2 r3 hg23
          (Sum.inr ⟨q, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩))
    have hS_k4 : (regular_k4_packing (τ := τ) (ε₀ := τ) hτ_pos hτ_pos).choose ≤ s := by
      have hlk : l₀ ≤ k := hl₀_le_k
      have h := hs_ge_k4
      dsimp only [S_k4] at h
      rwa [dite_eq_left hlk] at h
    exact (regular_k4_packing (τ := τ) (ε₀ := τ) hτ_pos hτ_pos).choose_spec
      (Hk4 x) (s := s) Wq hS_k4 hWq_disj (fun i => by fin_cases i <;> exact hW_card _ _)
      hβ_ge (hβ'_le1 q) (by linarith [hF0 k hl₀_le_k]) (h4F_le_k4 k hl₀_le_k) hWq_reg
  -- Step 10: Take `biUnion` of all chosen `𝒯x` and `𝒬x` to form a valid integral `IsMixedPacking G 𝒯_all 𝒬_all`!
  let 𝒯x (x : TriIdx k × (Fin m' × Fin m')) : Finset (Finset V) :=
    if h : x ∈ subTriActive then (htri_pack_ex x h).choose else ∅
  let 𝒬x (x : K4Idx k × (Fin m' × Fin m')) : Finset (Finset V) :=
    if h : x ∈ subK4Active then (hk4_pack_ex x h).choose else ∅
  let 𝒯_all : Finset (Finset V) := subTriActive.biUnion 𝒯x
  let 𝒬_all : Finset (Finset V) := subK4Active.biUnion 𝒬x
  have h𝒯x_sub : ∀ x ∈ subTriActive, 𝒯x x ⊆ @triFinset V _ _ (Htri x) (Classical.decRel _) := fun x hx => by
    dsimp only [𝒯x]; rw [dite_eq_left hx]; exact (htri_pack_ex x hx).choose_spec.1
  have h𝒬x_sub : ∀ x ∈ subK4Active, 𝒬x x ⊆ @k4Finset V _ _ (Hk4 x) (Classical.decRel _) := fun x hx => by
    dsimp only [𝒬x]; rw [dite_eq_left hx]; exact (hk4_pack_ex x hx).choose_spec.1
  have h𝒯x_disj : ∀ x₁ ∈ subTriActive, ∀ x₂ ∈ subTriActive, x₁ ≠ x₂ →
      Disjoint (𝒯x x₁) (𝒯x x₂) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    letI : DecidableRel (Htri x₁).Adj := Classical.decRel _
    letI : DecidableRel (Htri x₂).Adj := Classical.decRel _
    obtain ⟨hclq₁, hcard₁⟩ := mem_triFinset.mp (h𝒯x_sub x₁ hx₁ hT₁)
    obtain ⟨hclq₂, _⟩ := mem_triFinset.mp (h𝒯x_sub x₂ hx₂ hT₂)
    obtain ⟨u, v, _, huv, _, _, rfl⟩ := Finset.card_eq_three.mp hcard₁
    exact hHtri_disj x₁ x₂ hne u v ⟨hclq₁ (by simp) (by simp) huv, hclq₂ (by simp) (by simp) huv⟩
  have h𝒬x_disj : ∀ x₁ ∈ subK4Active, ∀ x₂ ∈ subK4Active, x₁ ≠ x₂ →
      Disjoint (𝒬x x₁) (𝒬x x₂) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Finset.disjoint_left]
    intro K hK₁ hK₂
    letI : DecidableRel (Hk4 x₁).Adj := Classical.decRel _
    letI : DecidableRel (Hk4 x₂).Adj := Classical.decRel _
    obtain ⟨hclq₁, hcard₁⟩ := mem_k4Finset.mp (h𝒬x_sub x₁ hx₁ hK₁)
    obtain ⟨hclq₂, _⟩ := mem_k4Finset.mp (h𝒬x_sub x₂ hx₂ hK₂)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega)
    exact hHk4_disj x₁ x₂ hne u v ⟨hclq₁ hu (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm,
      hclq₂ hu (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm⟩
  have hmixed : IsMixedPacking G 𝒯_all 𝒬_all := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro T hT
      rcases Finset.mem_biUnion.mp hT with ⟨x, hx, hTx⟩
      letI : DecidableRel (Htri x).Adj := Classical.decRel _
      obtain ⟨hclq, hcard⟩ := mem_triFinset.mp (h𝒯x_sub x hx hTx)
      exact mem_triFinset.mpr ⟨hclq.mono (hHtri_le x), hcard⟩
    · intro K hK
      rcases Finset.mem_biUnion.mp hK with ⟨x, hx, hKx⟩
      letI : DecidableRel (Hk4 x).Adj := Classical.decRel _
      obtain ⟨hclq, hcard⟩ := mem_k4Finset.mp (h𝒬x_sub x hx hKx)
      exact mem_k4Finset.mpr ⟨hclq.mono (hHk4_le x), hcard⟩
    · intro T₁ hT₁ T₂ hT₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_biUnion.mp hT₁ with ⟨x₁, hx₁, hTx₁⟩
      rcases Finset.mem_biUnion.mp hT₂ with ⟨x₂, hx₂, hTx₂⟩
      by_cases hx : x₁ = x₂
      · subst hx
        have hpd := (htri_pack_ex x₁ hx₁).choose_spec.2.1
        dsimp only [𝒯x] at hTx₁ hTx₂; rw [dite_eq_left hx₁] at hTx₁ hTx₂
        exact Finset.disjoint_left.mp (hpd T₁ hTx₁ T₂ hTx₂ hne) he₁ he₂
      · induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨huv, hu1, hv1⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp he₁)
          obtain ⟨_, hu2, hv2⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp he₂)
          letI : DecidableRel (Htri x₁).Adj := Classical.decRel _
          letI : DecidableRel (Htri x₂).Adj := Classical.decRel _
          exact hHtri_disj x₁ x₂ hx u v
            ⟨(mem_triFinset.mp (h𝒯x_sub x₁ hx₁ hTx₁)).1 hu1 hv1 huv,
             (mem_triFinset.mp (h𝒯x_sub x₂ hx₂ hTx₂)).1 hu2 hv2 huv⟩
    · intro K₁ hK₁ K₂ hK₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_biUnion.mp hK₁ with ⟨x₁, hx₁, hKx₁⟩
      rcases Finset.mem_biUnion.mp hK₂ with ⟨x₂, hx₂, hKx₂⟩
      by_cases hx : x₁ = x₂
      · subst hx
        have hpd := (hk4_pack_ex x₁ hx₁).choose_spec.2.1
        dsimp only [𝒬x] at hKx₁ hKx₂; rw [dite_eq_left hx₁] at hKx₁ hKx₂
        exact Finset.disjoint_left.mp (hpd K₁ hKx₁ K₂ hKx₂ hne) he₁ he₂
      · induction e using Sym2.ind with
        | _ u v =>
          obtain ⟨huv, hu1, hv1⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp he₁)
          obtain ⟨_, hu2, hv2⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp he₂)
          letI : DecidableRel (Hk4 x₁).Adj := Classical.decRel _
          letI : DecidableRel (Hk4 x₂).Adj := Classical.decRel _
          exact hHk4_disj x₁ x₂ hx u v
            ⟨(mem_k4Finset.mp (h𝒬x_sub x₁ hx₁ hKx₁)).1 hu1 hv1 huv,
             (mem_k4Finset.mp (h𝒬x_sub x₂ hx₂ hKx₂)).1 hu2 hv2 huv⟩
    · intro T hT K hK
      rw [Finset.disjoint_left]
      intro e heT heK
      rcases Finset.mem_biUnion.mp hT with ⟨x₁, hx₁, hTx⟩
      rcases Finset.mem_biUnion.mp hK with ⟨x₂, hx₂, hKx⟩
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨huv, hu1, hv1⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heT)
        obtain ⟨_, hu2, hv2⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heK)
        letI : DecidableRel (Htri x₁).Adj := Classical.decRel _
        letI : DecidableRel (Hk4 x₂).Adj := Classical.decRel _
        exact hHtri_Hk4_disj x₁ x₂ u v
          ⟨(mem_triFinset.mp (h𝒯x_sub x₁ hx₁ hTx)).1 hu1 hv1 huv,
           (mem_k4Finset.mp (h𝒬x_sub x₂ hx₂ hKx)).1 hu2 hv2 huv⟩
  -- Step 11: Final accounting for `W4 G ≥ 2 * 𝒯_all.card + 5 * 𝒬_all.card ≥ W4Frac G - ε * n^2`!
  have hW4_ge : 2 * (𝒯_all.card : ℝ) + 5 * (𝒬_all.card : ℝ) ≤ (W4 G : ℝ) := by
    exact_mod_cast le_W4 hmixed
  have h𝒯_sum : (∑ x ∈ subTriActive, (α' x.1 - τ) * (s : ℝ) ^ 2) ≤ (𝒯_all.card : ℝ) := by
    have hcard_eq : 𝒯_all.card = ∑ x ∈ subTriActive, (𝒯x x).card :=
      Finset.card_biUnion (fun x₁ hx₁ x₂ hx₂ hne => h𝒯x_disj x₁ hx₁ x₂ hx₂ hne)
    rw [hcard_eq, Nat.cast_sum]
    refine Finset.sum_le_sum (fun x hx => ?_)
    dsimp only [𝒯x]; rw [dite_eq_left hx]
    exact (htri_pack_ex x hx).choose_spec.2.2
  have h𝒬_sum : (∑ x ∈ subK4Active, (β' x.1 - τ) * (s : ℝ) ^ 2) ≤ (𝒬_all.card : ℝ) := by
    have hcard_eq : 𝒬_all.card = ∑ x ∈ subK4Active, (𝒬x x).card :=
      Finset.card_biUnion (fun x₁ hx₁ x₂ hx₂ hne => h𝒬x_disj x₁ hx₁ x₂ hx₂ hne)
    rw [hcard_eq, Nat.cast_sum]
    refine Finset.sum_le_sum (fun x hx => ?_)
    dsimp only [𝒬x]; rw [dite_eq_left hx]
    exact (hk4_pack_ex x hx).choose_spec.2.2
  -- Bound the loss from: (a) per-subtuple `τ` error, (b) inactive bad sub-tuples, (c) `m → m'` rounding!
  let AllSubTri : Finset (TriIdx k × (Fin m' × Fin m')) := Finset.univ.filter (fun x => τ ≤ α' x.1)
  let AllSubK4 : Finset (K4Idx k × (Fin m' × Fin m')) := Finset.univ.filter (fun x => τ ≤ β' x.1)
  have hsubTri_sub : subTriActive ⊆ AllSubTri := by
    intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  have hsubK4_sub : subK4Active ⊆ AllSubK4 := by
    intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  -- Every `x ∈ AllSubTri \ subTriActive` touches at least one bad sub-pair in `BadSubPairs`!
  -- And for each `bp = ((a, b), (r, t)) ∈ BadSubPairs`, by `latinCoord_pair_inj`, EVERY coarse triple `t₀`
  -- with `triHasPair a b t₀` has AT MOST ONE `(r₀, t₀')` hitting `bp`, so total weight hitting `bp` is `≤ 5 * s^2`!
  have hbad_sub_loss :
      (∑ x ∈ AllSubTri \ subTriActive, 2 * α' x.1 * (s : ℝ) ^ 2) +
      (∑ x ∈ AllSubK4 \ subK4Active, 5 * β' x.1 * (s : ℝ) ^ 2) ≤
      5 * (BadSubPairs.card : ℝ) * (s : ℝ) ^ 2 := by
    let hitTri (bp : (Fin k × Fin k) × (Fin m × Fin m)) (x : TriIdx k × (Fin m' × Fin m')) : Prop :=
      (x.1.1.1 = bp.1.1 ∧ x.1.1.2.1 = bp.1.2 ∧
        embM (latinCoord hm'_pos 0 x.2.1 x.2.2) = bp.2.1 ∧ embM (latinCoord hm'_pos 1 x.2.1 x.2.2) = bp.2.2) ∨
      (x.1.1.1 = bp.1.1 ∧ x.1.1.2.2 = bp.1.2 ∧
        embM (latinCoord hm'_pos 0 x.2.1 x.2.2) = bp.2.1 ∧ embM (latinCoord hm'_pos 2 x.2.1 x.2.2) = bp.2.2) ∨
      (x.1.1.2.1 = bp.1.1 ∧ x.1.1.2.2 = bp.1.2 ∧
        embM (latinCoord hm'_pos 1 x.2.1 x.2.2) = bp.2.1 ∧ embM (latinCoord hm'_pos 2 x.2.1 x.2.2) = bp.2.2)
    let hitK4 (bp : (Fin k × Fin k) × (Fin m × Fin m)) (x : K4Idx k × (Fin m' × Fin m')) : Prop :=
      (x.1.1.1 = bp.1.1 ∧ x.1.1.2.1 = bp.1.2 ∧
        embM (latinCoord hm'_pos 0 x.2.1 x.2.2) = bp.2.1 ∧ embM (latinCoord hm'_pos 1 x.2.1 x.2.2) = bp.2.2) ∨
      (x.1.1.1 = bp.1.1 ∧ x.1.1.2.2.1 = bp.1.2 ∧
        embM (latinCoord hm'_pos 0 x.2.1 x.2.2) = bp.2.1 ∧ embM (latinCoord hm'_pos 2 x.2.1 x.2.2) = bp.2.2) ∨
      (x.1.1.1 = bp.1.1 ∧ x.1.1.2.2.2 = bp.1.2 ∧
        embM (latinCoord hm'_pos 0 x.2.1 x.2.2) = bp.2.1 ∧ embM (latinCoord hm'_pos 3 x.2.1 x.2.2) = bp.2.2) ∨
      (x.1.1.2.1 = bp.1.1 ∧ x.1.1.2.2.1 = bp.1.2 ∧
        embM (latinCoord hm'_pos 1 x.2.1 x.2.2) = bp.2.1 ∧ embM (latinCoord hm'_pos 2 x.2.1 x.2.2) = bp.2.2) ∨
      (x.1.1.2.1 = bp.1.1 ∧ x.1.1.2.2.2 = bp.1.2 ∧
        embM (latinCoord hm'_pos 1 x.2.1 x.2.2) = bp.2.1 ∧ embM (latinCoord hm'_pos 3 x.2.1 x.2.2) = bp.2.2) ∨
      (x.1.1.2.2.1 = bp.1.1 ∧ x.1.1.2.2.2 = bp.1.2 ∧
        embM (latinCoord hm'_pos 2 x.2.1 x.2.2) = bp.2.1 ∧ embM (latinCoord hm'_pos 3 x.2.1 x.2.2) = bp.2.2)
    have htri_dense : ∀ t : TriIdx k, τ ≤ α' t →
        d₀ ≤ (G.edgeDensity (Wbig t.1.1) (Wbig t.1.2.1) : ℝ) ∧
        d₀ ≤ (G.edgeDensity (Wbig t.1.1) (Wbig t.1.2.2) : ℝ) ∧
        d₀ ≤ (G.edgeDensity (Wbig t.1.2.1) (Wbig t.1.2.2) : ℝ) := by
      intro t hα
      have hα_pos : 0 < α_raw t := by
        by_contra h0; push Not at h0
        have hle := hα'_le t
        have : scale * α_raw t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hscale_pos.le h0
        linarith
      have hchk : ∀ a b : Fin k, a < b → triHasPair a b t → d₀ ≤ (G.edgeDensity (Wbig a) (Wbig b) : ℝ) := by
        intro a b hab hhas
        by_contra hlt
        have hcap := hpair_cap a b hab
        rw [ite_eq_right hlt] at hcap
        have h1 : α_raw t ≤ ∑ t' ∈ Finset.univ.filter (triHasPair a b), α_raw t' :=
          Finset.single_le_sum (fun t' _ => hα_nn t') (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hhas⟩)
        have h2 : 0 ≤ ∑ q' ∈ Finset.univ.filter (k4HasPair a b), β_raw q' :=
          Finset.sum_nonneg (fun q' _ => hβ_nn q')
        linarith
      exact ⟨hchk _ _ t.2.1 (Or.inl ⟨rfl, rfl⟩), hchk _ _ (t.2.1.trans t.2.2) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        hchk _ _ t.2.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    have hk4_dense : ∀ q : K4Idx k, τ ≤ β' q →
        d₀ ≤ (G.edgeDensity (Wbig q.1.1) (Wbig q.1.2.1) : ℝ) ∧
        d₀ ≤ (G.edgeDensity (Wbig q.1.1) (Wbig q.1.2.2.1) : ℝ) ∧
        d₀ ≤ (G.edgeDensity (Wbig q.1.1) (Wbig q.1.2.2.2) : ℝ) ∧
        d₀ ≤ (G.edgeDensity (Wbig q.1.2.1) (Wbig q.1.2.2.1) : ℝ) ∧
        d₀ ≤ (G.edgeDensity (Wbig q.1.2.1) (Wbig q.1.2.2.2) : ℝ) ∧
        d₀ ≤ (G.edgeDensity (Wbig q.1.2.2.1) (Wbig q.1.2.2.2) : ℝ) := by
      intro q hβ
      have hβ_pos : 0 < β_raw q := by
        by_contra h0; push Not at h0
        have hle := hβ'_le q
        have : scale * β_raw q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hscale_pos.le h0
        linarith
      have hchk : ∀ a b : Fin k, a < b → k4HasPair a b q → d₀ ≤ (G.edgeDensity (Wbig a) (Wbig b) : ℝ) := by
        intro a b hab hhas
        by_contra hlt
        have hcap := hpair_cap a b hab
        rw [ite_eq_right hlt] at hcap
        have h1 : β_raw q ≤ ∑ q' ∈ Finset.univ.filter (k4HasPair a b), β_raw q' :=
          Finset.single_le_sum (fun q' _ => hβ_nn q') (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hhas⟩)
        have h2 : 0 ≤ ∑ t' ∈ Finset.univ.filter (triHasPair a b), α_raw t' :=
          Finset.sum_nonneg (fun t' _ => hα_nn t')
        linarith
      exact ⟨hchk _ _ q.2.1 (Or.inl ⟨rfl, rfl⟩),
        hchk _ _ (q.2.1.trans q.2.2.1) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        hchk _ _ ((q.2.1.trans q.2.2.1).trans q.2.2.2) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        hchk _ _ q.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
        hchk _ _ (q.2.2.1.trans q.2.2.2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
        hchk _ _ q.2.2.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩
    have htri_hit_ex : ∀ x ∈ AllSubTri \ subTriActive, ∃ bp ∈ BadSubPairs, hitTri bp x := by
      intro x hx
      obtain ⟨hxA, hxNot⟩ := Finset.mem_sdiff.mp hx
      have hα := (Finset.mem_filter.mp hxA).2
      obtain ⟨hd01, hd02, hd12⟩ := htri_dense x.1 hα
      by_cases g01 : isGoodSubPair x.1.1.1 x.1.1.2.1 (embM (latinCoord hm'_pos 0 x.2.1 x.2.2))
          (embM (latinCoord hm'_pos 1 x.2.1 x.2.2))
      · by_cases g02 : isGoodSubPair x.1.1.1 x.1.1.2.2 (embM (latinCoord hm'_pos 0 x.2.1 x.2.2))
            (embM (latinCoord hm'_pos 2 x.2.1 x.2.2))
        · have g12 : ¬ isGoodSubPair x.1.1.2.1 x.1.1.2.2 (embM (latinCoord hm'_pos 1 x.2.1 x.2.2))
              (embM (latinCoord hm'_pos 2 x.2.1 x.2.2)) :=
            fun g12 => hxNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα, g01, g02, g12⟩)
          refine ⟨((x.1.1.2.1, x.1.1.2.2), (embM (latinCoord hm'_pos 1 x.2.1 x.2.2),
            embM (latinCoord hm'_pos 2 x.2.1 x.2.2))), ?_, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _, x.1.2.2.ne⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
            x.1.2.2, hd12, g12⟩
        · refine ⟨((x.1.1.1, x.1.1.2.2), (embM (latinCoord hm'_pos 0 x.2.1 x.2.2),
            embM (latinCoord hm'_pos 2 x.2.1 x.2.2))), ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _, (x.1.2.1.trans x.1.2.2).ne⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
            x.1.2.1.trans x.1.2.2, hd02, g02⟩
      · refine ⟨((x.1.1.1, x.1.1.2.1), (embM (latinCoord hm'_pos 0 x.2.1 x.2.2),
          embM (latinCoord hm'_pos 1 x.2.1 x.2.2))), ?_, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, x.1.2.1.ne⟩,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
          x.1.2.1, hd01, g01⟩
    have hk4_hit_ex : ∀ x ∈ AllSubK4 \ subK4Active, ∃ bp ∈ BadSubPairs, hitK4 bp x := by
      intro x hx
      obtain ⟨hxA, hxNot⟩ := Finset.mem_sdiff.mp hx
      have hβ := (Finset.mem_filter.mp hxA).2
      obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := hk4_dense x.1 hβ
      have h01 := x.1.2.1; have h12 := x.1.2.2.1; have h23 := x.1.2.2.2
      have h02 := h01.trans h12; have h13 := h12.trans h23; have h03 := h02.trans h23
      by_cases g01 : isGoodSubPair x.1.1.1 x.1.1.2.1 (embM (latinCoord hm'_pos 0 x.2.1 x.2.2))
          (embM (latinCoord hm'_pos 1 x.2.1 x.2.2))
      · by_cases g02 : isGoodSubPair x.1.1.1 x.1.1.2.2.1 (embM (latinCoord hm'_pos 0 x.2.1 x.2.2))
            (embM (latinCoord hm'_pos 2 x.2.1 x.2.2))
        · by_cases g03 : isGoodSubPair x.1.1.1 x.1.1.2.2.2 (embM (latinCoord hm'_pos 0 x.2.1 x.2.2))
              (embM (latinCoord hm'_pos 3 x.2.1 x.2.2))
          · by_cases g12 : isGoodSubPair x.1.1.2.1 x.1.1.2.2.1 (embM (latinCoord hm'_pos 1 x.2.1 x.2.2))
                (embM (latinCoord hm'_pos 2 x.2.1 x.2.2))
            · by_cases g13 : isGoodSubPair x.1.1.2.1 x.1.1.2.2.2 (embM (latinCoord hm'_pos 1 x.2.1 x.2.2))
                  (embM (latinCoord hm'_pos 3 x.2.1 x.2.2))
              · have g23 : ¬ isGoodSubPair x.1.1.2.2.1 x.1.1.2.2.2 (embM (latinCoord hm'_pos 2 x.2.1 x.2.2))
                    (embM (latinCoord hm'_pos 3 x.2.1 x.2.2)) :=
                  fun g23 => hxNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ, g01, g02, g03, g12, g13, g23⟩)
                refine ⟨((x.1.1.2.2.1, x.1.1.2.2.2), (embM (latinCoord hm'_pos 2 x.2.1 x.2.2),
                  embM (latinCoord hm'_pos 3 x.2.1 x.2.2))), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
                  ⟨Finset.mem_univ _, Finset.mem_univ _, h23.ne⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
                  h23, hd23, g23⟩
              · refine ⟨((x.1.1.2.1, x.1.1.2.2.2), (embM (latinCoord hm'_pos 1 x.2.1 x.2.2),
                  embM (latinCoord hm'_pos 3 x.2.1 x.2.2))), ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
                  ⟨Finset.mem_univ _, Finset.mem_univ _, h13.ne⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
                  h13, hd13, g13⟩
            · refine ⟨((x.1.1.2.1, x.1.1.2.2.1), (embM (latinCoord hm'_pos 1 x.2.1 x.2.2),
                embM (latinCoord hm'_pos 2 x.2.1 x.2.2))), ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
                ⟨Finset.mem_univ _, Finset.mem_univ _, h12.ne⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
                h12, hd12, g12⟩
          · refine ⟨((x.1.1.1, x.1.1.2.2.2), (embM (latinCoord hm'_pos 0 x.2.1 x.2.2),
              embM (latinCoord hm'_pos 3 x.2.1 x.2.2))), ?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _, h03.ne⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
              h03, hd03, g03⟩
        · refine ⟨((x.1.1.1, x.1.1.2.2.1), (embM (latinCoord hm'_pos 0 x.2.1 x.2.2),
            embM (latinCoord hm'_pos 2 x.2.1 x.2.2))), ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _, h02.ne⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
            h02, hd02, g02⟩
      · refine ⟨((x.1.1.1, x.1.1.2.1), (embM (latinCoord hm'_pos 0 x.2.1 x.2.2),
          embM (latinCoord hm'_pos 1 x.2.1 x.2.2))), ?_, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, h01.ne⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
          h01, hd01, g01⟩
    -- Per bad sub-pair `bp`, `∑_{hitTri bp x} α' x.1 + ∑_{hitK4 bp x} β' x.1 ≤ 1`!
    have hemb_inj : Function.Injective embM := fun a b h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    have hper_bp : ∀ bp ∈ BadSubPairs,
        (∑ x ∈ Finset.univ.filter (hitTri bp), 2 * α' x.1) +
        (∑ x ∈ Finset.univ.filter (hitK4 bp), 5 * β' x.1) ≤ 5 := by
      intro bp hbp
      have hab : bp.1.1 < bp.1.2 := (Finset.mem_filter.mp hbp).2.1
      -- Map `Finset.univ.filter (hitTri bp)` injectively into `Finset.univ.filter (triHasPair bp.1.1 bp.1.2)` via `Prod.fst`!
      have htri_inj : Set.InjOn (Prod.fst : TriIdx k × (Fin m' × Fin m') → TriIdx k)
          ((Finset.univ.filter (hitTri bp)) : Set _) := by
        rintro ⟨t₁, rt₁⟩ h1 ⟨t₂, rt₂⟩ h2 (rfl : t₁ = t₂)
        have h01 := t₁.2.1; have h12 := t₁.2.2
        have hh1 := (Finset.mem_filter.mp h1).2; have hh2 := (Finset.mem_filter.mp h2).2
        have hrt : rt₁ = rt₂ := by
          rcases hh1 with ⟨ha1, hb1, hr1, ht1⟩ | ⟨ha1, hb1, hr1, ht1⟩ | ⟨ha1, hb1, hr1, ht1⟩ <;>
          rcases hh2 with ⟨ha2, hb2, hr2, ht2⟩ | ⟨ha2, hb2, hr2, ht2⟩ | ⟨ha2, hb2, hr2, ht2⟩
          · exact latinCoord_pair_inj hm'_odd (by decide : (0 : Fin 4) ≠ 1)
              (Prod.ext (hemb_inj (hr1.trans hr2.symm)) (hemb_inj (ht1.trans ht2.symm)))
          · exact (h12.ne (hb1.trans hb2.symm)).elim
          · exact (h01.ne (ha1.trans ha2.symm)).elim
          · exact (h12.ne (hb2.trans hb1.symm)).elim
          · exact latinCoord_pair_inj hm'_odd (by decide : (0 : Fin 4) ≠ 2)
              (Prod.ext (hemb_inj (hr1.trans hr2.symm)) (hemb_inj (ht1.trans ht2.symm)))
          · exact (h01.ne (ha1.trans ha2.symm)).elim
          · exact (h01.ne (ha2.trans ha1.symm)).elim
          · exact (h01.ne (ha2.trans ha1.symm)).elim
          · exact latinCoord_pair_inj hm'_odd (by decide : (1 : Fin 4) ≠ 2)
              (Prod.ext (hemb_inj (hr1.trans hr2.symm)) (hemb_inj (ht1.trans ht2.symm)))
        exact Prod.ext rfl hrt
      have hk4_inj : Set.InjOn (Prod.fst : K4Idx k × (Fin m' × Fin m') → K4Idx k)
          ((Finset.univ.filter (hitK4 bp)) : Set _) := by
        rintro ⟨q₁, rt₁⟩ h1 ⟨q₂, rt₂⟩ h2 (rfl : q₁ = q₂)
        have hhit_ex : ∀ {rt}, hitK4 bp (q₁, rt) →
            ∃ p q : Fin 4, p < q ∧ k4Coord q₁ p = bp.1.1 ∧ k4Coord q₁ q = bp.1.2 ∧
              embM (latinCoord hm'_pos p rt.1 rt.2) = bp.2.1 ∧
              embM (latinCoord hm'_pos q rt.1 rt.2) = bp.2.2 := by
          intro rt hh
          rcases hh with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
            ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
          · exact ⟨0, 1, by decide, h1, h2, h3, h4⟩
          · exact ⟨0, 2, by decide, h1, h2, h3, h4⟩
          · exact ⟨0, 3, by decide, h1, h2, h3, h4⟩
          · exact ⟨1, 2, by decide, h1, h2, h3, h4⟩
          · exact ⟨1, 3, by decide, h1, h2, h3, h4⟩
          · exact ⟨2, 3, by decide, h1, h2, h3, h4⟩
        obtain ⟨p₁, r₁, hpr₁, ha₁, hb₁, hr₁, ht₁⟩ := hhit_ex (Finset.mem_filter.mp h1).2
        obtain ⟨p₂, r₂, hpr₂, ha₂, hb₂, hr₂, ht₂⟩ := hhit_ex (Finset.mem_filter.mp h2).2
        have hp_eq := k4Coord_inj q₁ (ha₁.trans ha₂.symm)
        have hr_eq := k4Coord_inj q₁ (hb₁.trans hb₂.symm)
        subst hp_eq; subst hr_eq
        exact Prod.ext rfl (latinCoord_pair_inj hm'_odd hpr₁.ne
          (Prod.ext (hemb_inj (hr₁.trans hr₂.symm)) (hemb_inj (ht₁.trans ht₂.symm))))
      have hsum_t : ∑ x ∈ Finset.univ.filter (hitTri bp), α' x.1 ≤
          ∑ t ∈ Finset.univ.filter (triHasPair bp.1.1 bp.1.2), α_raw t := by
        have himg : (Finset.univ.filter (hitTri bp)).image Prod.fst ⊆ Finset.univ.filter (triHasPair bp.1.1 bp.1.2) := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
        calc ∑ x ∈ Finset.univ.filter (hitTri bp), α' x.1
            = ∑ t ∈ (Finset.univ.filter (hitTri bp)).image Prod.fst, α' t :=
              (Finset.sum_image (fun x hx y hy h => htri_inj hx hy h)).symm
          _ ≤ ∑ t ∈ (Finset.univ.filter (hitTri bp)).image Prod.fst, α_raw t :=
              Finset.sum_le_sum (fun t _ => (hα'_le t).trans (by nlinarith [hα_nn t]))
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg (fun t _ _ => hα_nn t)
      have hsum_q : ∑ x ∈ Finset.univ.filter (hitK4 bp), β' x.1 ≤
          ∑ q ∈ Finset.univ.filter (k4HasPair bp.1.1 bp.1.2), β_raw q := by
        have himg : (Finset.univ.filter (hitK4 bp)).image Prod.fst ⊆ Finset.univ.filter (k4HasPair bp.1.1 bp.1.2) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ |
            ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))
        calc ∑ x ∈ Finset.univ.filter (hitK4 bp), β' x.1
            = ∑ q ∈ (Finset.univ.filter (hitK4 bp)).image Prod.fst, β' q :=
              (Finset.sum_image (fun x hx y hy h => hk4_inj hx hy h)).symm
          _ ≤ ∑ q ∈ (Finset.univ.filter (hitK4 bp)).image Prod.fst, β_raw q :=
              Finset.sum_le_sum (fun q _ => (hβ'_le q).trans (by nlinarith [hβ_nn q]))
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg (fun q _ _ => hβ_nn q)
      have hcap := hpair_cap bp.1.1 bp.1.2 hab
      have hcap1 : (∑ t ∈ Finset.univ.filter (triHasPair bp.1.1 bp.1.2), α_raw t) +
          (∑ q ∈ Finset.univ.filter (k4HasPair bp.1.1 bp.1.2), β_raw q) ≤ 1 := by
        refine hcap.trans ?_
        split_ifs; exact_mod_cast G.edgeDensity_le_one _ _; norm_num
      have h2t : ∑ x ∈ Finset.univ.filter (hitTri bp), 2 * α' x.1 ≤
          5 * ∑ x ∈ Finset.univ.filter (hitTri bp), α' x.1 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun x _ => by linarith [hα'_nn x.1])
      have h5q : ∑ x ∈ Finset.univ.filter (hitK4 bp), 5 * β' x.1 =
          5 * ∑ x ∈ Finset.univ.filter (hitK4 bp), β' x.1 := by rw [Finset.mul_sum]
      linarith
    -- Double-count over `bp ∈ BadSubPairs`!
    have htri_bd : ∑ x ∈ AllSubTri \ subTriActive, 2 * α' x.1 ≤
        ∑ bp ∈ BadSubPairs, ∑ x ∈ Finset.univ.filter (hitTri bp), 2 * α' x.1 := by
      have hswap : ∑ bp ∈ BadSubPairs, ∑ x ∈ Finset.univ.filter (hitTri bp), 2 * α' x.1 =
          ∑ x : TriIdx k × (Fin m' × Fin m'), ((BadSubPairs.filter (fun bp => hitTri bp x)).card : ℝ) * (2 * α' x.1) := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      calc ∑ x ∈ AllSubTri \ subTriActive, 2 * α' x.1
          ≤ ∑ x ∈ AllSubTri \ subTriActive, ((BadSubPairs.filter (fun bp => hitTri bp x)).card : ℝ) * (2 * α' x.1) := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            obtain ⟨bp, hbp, hhit⟩ := htri_hit_ex x hx
            have hc1 : (1 : ℝ) ≤ ((BadSubPairs.filter (fun bp => hitTri bp x)).card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨bp, Finset.mem_filter.mpr ⟨hbp, hhit⟩⟩
            nlinarith [hα'_nn x.1]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hα'_nn x.1)))
    have hk4_bd : ∑ x ∈ AllSubK4 \ subK4Active, 5 * β' x.1 ≤
        ∑ bp ∈ BadSubPairs, ∑ x ∈ Finset.univ.filter (hitK4 bp), 5 * β' x.1 := by
      have hswap : ∑ bp ∈ BadSubPairs, ∑ x ∈ Finset.univ.filter (hitK4 bp), 5 * β' x.1 =
          ∑ x : K4Idx k × (Fin m' × Fin m'), ((BadSubPairs.filter (fun bp => hitK4 bp x)).card : ℝ) * (5 * β' x.1) := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      calc ∑ x ∈ AllSubK4 \ subK4Active, 5 * β' x.1
          ≤ ∑ x ∈ AllSubK4 \ subK4Active, ((BadSubPairs.filter (fun bp => hitK4 bp x)).card : ℝ) * (5 * β' x.1) := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            obtain ⟨bp, hbp, hhit⟩ := hk4_hit_ex x hx
            have hc1 : (1 : ℝ) ≤ ((BadSubPairs.filter (fun bp => hitK4 bp x)).card : ℝ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨bp, Finset.mem_filter.mpr ⟨hbp, hhit⟩⟩
            nlinarith [hβ'_nn x.1]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hβ'_nn x.1)))
    have hsum_bp : (∑ bp ∈ BadSubPairs, ∑ x ∈ Finset.univ.filter (hitTri bp), 2 * α' x.1) +
        (∑ bp ∈ BadSubPairs, ∑ x ∈ Finset.univ.filter (hitK4 bp), 5 * β' x.1) ≤ 5 * (BadSubPairs.card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ _bp ∈ BadSubPairs, (5 : ℝ) := Finset.sum_le_sum hper_bp
        _ = 5 * (BadSubPairs.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [← Finset.sum_mul]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg (s : ℝ))
  -- Exact sum over `AllSubTri` and `AllSubK4`: equals `(m' * s)^2 * (∑ 2 α' + ∑ 5 β')`.
  have hAll_eq : (∑ x ∈ AllSubTri, 2 * α' x.1 * (s : ℝ) ^ 2) + (∑ x ∈ AllSubK4, 5 * β' x.1 * (s : ℝ) ^ 2) =
      ((m' : ℝ) ^ 2 * (s : ℝ) ^ 2) * (∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q) := by
    have h1 : ∑ x ∈ AllSubTri, 2 * α' x.1 = (m' : ℝ) ^ 2 * ∑ t : TriIdx k, 2 * α' t := by
      have hfull : ∑ x ∈ AllSubTri, 2 * α' x.1 = ∑ x : TriIdx k × (Fin m' × Fin m'), 2 * α' x.1 := by
        refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hnot => ?_)
        have hlt : ¬ τ ≤ α' x.1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h0 : α' x.1 = 0 := by
          dsimp only [α'] at hlt ⊢; split_ifs at hlt ⊢ with h
          · exact (hlt h).elim
          · rfl
        simp [h0]
      rw [hfull, Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      congr 1; push_cast; ring
    have h2 : ∑ x ∈ AllSubK4, 5 * β' x.1 = (m' : ℝ) ^ 2 * ∑ q : K4Idx k, 5 * β' q := by
      have hfull : ∑ x ∈ AllSubK4, 5 * β' x.1 = ∑ x : K4Idx k × (Fin m' × Fin m'), 5 * β' x.1 := by
        refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hnot => ?_)
        have hlt : ¬ τ ≤ β' x.1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h0 : β' x.1 = 0 := by
          dsimp only [β'] at hlt ⊢; split_ifs at hlt ⊢ with h
          · exact (hlt h).elim
          · rfl
        simp [h0]
      rw [hfull, Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      congr 1; push_cast; ring
    simp_rw [← Finset.sum_mul, h1, h2]; ring
  -- Bound per-subtuple `τ` error: `≤ (7 / 200) * ε₁ * n^2`.
  have htau_err : (∑ _x ∈ subTriActive, 2 * τ * (s : ℝ) ^ 2) + (∑ _x ∈ subK4Active, 5 * τ * (s : ℝ) ^ 2) ≤
      (7 / 200) * ε₁ * (n : ℝ) ^ 2 := by
    have ht_c : (subTriActive.card : ℝ) ≤ (k : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
      have h1 : subTriActive.card ≤ Fintype.card (TriIdx k) * (m' * m') := by
        calc subTriActive.card ≤ Fintype.card (TriIdx k × (Fin m' × Fin m')) := Finset.card_le_univ _
          _ = Fintype.card (TriIdx k) * (m' * m') := by simp
      have h2 : Fintype.card (TriIdx k) * (m' * m') ≤ k ^ 3 * (m * m) :=
        Nat.mul_le_mul (card_triIdx_le k) (Nat.mul_le_mul hm'_le_m hm'_le_m)
      have hcast : (subTriActive.card : ℝ) ≤ (k : ℝ) ^ 3 * ((m : ℝ) * (m : ℝ)) := by exact_mod_cast h1.trans h2
      linarith [sq (m : ℝ)]
    have hq_c : (subK4Active.card : ℝ) ≤ (k : ℝ) ^ 4 * (m : ℝ) ^ 2 := by
      have h1 : subK4Active.card ≤ Fintype.card (K4Idx k) * (m' * m') := by
        calc subK4Active.card ≤ Fintype.card (K4Idx k × (Fin m' × Fin m')) := Finset.card_le_univ _
          _ = Fintype.card (K4Idx k) * (m' * m') := by simp
      have h2 : Fintype.card (K4Idx k) * (m' * m') ≤ k ^ 4 * (m * m) :=
        Nat.mul_le_mul (card_k4Idx_le k) (Nat.mul_le_mul hm'_le_m hm'_le_m)
      have hcast : (subK4Active.card : ℝ) ≤ (k : ℝ) ^ 4 * ((m : ℝ) * (m : ℝ)) := by exact_mod_cast h1.trans h2
      linarith [sq (m : ℝ)]
    have hms_le_nk : (m : ℝ) ^ 2 * (s : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hk_pos_r)]
      have h1 : (k : ℝ) * (m : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
        have : k * (m * s) ≤ n := hkms_le_n
        have hcast : (k : ℝ) * ((m : ℝ) * (s : ℝ)) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hsq : ((k : ℝ) * (m : ℝ) * (s : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have hrew : ((k : ℝ) * (m : ℝ) * (s : ℝ)) ^ 2 = (m : ℝ) ^ 2 * (s : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
      linarith
    have hk3_le4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have := mul_le_mul_of_nonneg_left hk1 (pow_nonneg hk_pos_r.le 3)
      simpa [pow_succ] using this
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hcomb : (subTriActive.card : ℝ) * (2 * τ * (s : ℝ) ^ 2) +
        (subK4Active.card : ℝ) * (5 * τ * (s : ℝ) ^ 2) ≤
        ((m : ℝ) ^ 2 * (s : ℝ) ^ 2) * (7 * (k : ℝ) ^ 4 * τ) := by
      have h1 := mul_le_mul_of_nonneg_right ht_c (by positivity : 0 ≤ 2 * τ * (s : ℝ) ^ 2)
      have h2 := mul_le_mul_of_nonneg_right hq_c (by positivity : 0 ≤ 5 * τ * (s : ℝ) ^ 2)
      have h3 : (k : ℝ) ^ 3 * (m : ℝ) ^ 2 * (2 * τ * (s : ℝ) ^ 2) ≤
          (k : ℝ) ^ 4 * (m : ℝ) ^ 2 * (2 * τ * (s : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk3_le4 (sq_nonneg _)) (by positivity)
      have hr : (k : ℝ) ^ 4 * (m : ℝ) ^ 2 * (2 * τ * (s : ℝ) ^ 2) +
          (k : ℝ) ^ 4 * (m : ℝ) ^ 2 * (5 * τ * (s : ℝ) ^ 2) =
          ((m : ℝ) ^ 2 * (s : ℝ) ^ 2) * (7 * (k : ℝ) ^ 4 * τ) := by ring
      linarith
    have h7k4 : 7 * (k : ℝ) ^ 4 * τ = (7 / 200) * ε₁ * (k : ℝ) ^ 2 := by dsimp only [τ, τFun]; field_simp
    calc (subTriActive.card : ℝ) * (2 * τ * (s : ℝ) ^ 2) + (subK4Active.card : ℝ) * (5 * τ * (s : ℝ) ^ 2)
        ≤ ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) * (7 * (k : ℝ) ^ 4 * τ) :=
          hcomb.trans (mul_le_mul_of_nonneg_right hms_le_nk (by positivity))
      _ = ((n : ℝ) ^ 2 / (k : ℝ) ^ 2) * ((7 / 200) * ε₁ * (k : ℝ) ^ 2) := by rw [h7k4]
      _ = (7 / 200) * ε₁ * (n : ℝ) ^ 2 := by field_simp
  -- Bound odd-`m'` rounding loss: `≤ (ε₁ / 10) * n^2`.
  have hodd_loss :
      ((((m * s : ℕ) : ℝ) ^ 2) - (m' : ℝ) ^ 2 * (s : ℝ) ^ 2) *
        (∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q) ≤ (ε₁ / 10) * (n : ℝ) ^ 2 := by
    have hsum_le : (((m * s : ℕ) : ℝ) ^ 2) * (∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q) ≤ W4Frac G₁ := by
      rw [hW4Frac_G₁_eq]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
      · refine Finset.sum_le_sum (fun t _ => ?_)
        exact mul_le_mul_of_nonneg_left ((hα'_le t).trans (mul_le_of_le_one_left (hα_nn t) hscale_le1)) (by norm_num)
      · refine Finset.sum_le_sum (fun q _ => ?_)
        exact mul_le_mul_of_nonneg_left ((hβ'_le q).trans (mul_le_of_le_one_left (hβ_nn q) hscale_le1)) (by norm_num)
    have hfactor : (((m * s : ℕ) : ℝ) ^ 2) - (m' : ℝ) ^ 2 * (s : ℝ) ^ 2 ≤
        (2 / (l₀ : ℝ)) * (((m * s : ℕ) : ℝ) ^ 2) := by
      have hm'_le_r : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le_m
      have hdiff_sq : (m : ℝ) ^ 2 - (m' : ℝ) ^ 2 ≤ (2 / (l₀ : ℝ)) * (m : ℝ) ^ 2 := by
        have h1 : (m : ℝ) ^ 2 - (m' : ℝ) ^ 2 = ((m : ℝ) + (m' : ℝ)) * ((m : ℝ) - (m' : ℝ)) := by ring
        rw [h1]
        have h2 : (m : ℝ) + (m' : ℝ) ≤ 2 * (m : ℝ) := by linarith
        calc ((m : ℝ) + (m' : ℝ)) * ((m : ℝ) - (m' : ℝ))
            ≤ (2 * (m : ℝ)) * ((m : ℝ) / (l₀ : ℝ)) :=
              mul_le_mul h2 hm'_diff (by linarith) (by positivity)
          _ = (2 / (l₀ : ℝ)) * (m : ℝ) ^ 2 := by ring
      rw [Nat.cast_mul, mul_pow]
      have hm := mul_le_mul_of_nonneg_right hdiff_sq (sq_nonneg (s : ℝ))
      have hlhs : ((m : ℝ) ^ 2 - (m' : ℝ) ^ 2) * (s : ℝ) ^ 2 = (m : ℝ) ^ 2 * (s : ℝ) ^ 2 - (m' : ℝ) ^ 2 * (s : ℝ) ^ 2 := by ring
      have hrhs : (2 / (l₀ : ℝ)) * (m : ℝ) ^ 2 * (s : ℝ) ^ 2 = (2 / (l₀ : ℝ)) * ((m : ℝ) ^ 2 * (s : ℝ) ^ 2) := by ring
      linarith
    have h2l0 : 2 / (l₀ : ℝ) ≤ ε₁ / 50 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
      rw [div_le_iff₀ hε₁0] at hl₀_eps
      have hr : (ε₁ / 50) * (l₀ : ℝ) = (ε₁ * (l₀ : ℝ)) / 50 := by ring
      linarith
    have hnn_sum : 0 ≤ ∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q :=
      add_nonneg (Finset.sum_nonneg (fun t _ => mul_nonneg (by norm_num) (hα'_nn t)))
        (Finset.sum_nonneg (fun q _ => mul_nonneg (by norm_num) (hβ'_nn q)))
    calc ((((m * s : ℕ) : ℝ) ^ 2) - (m' : ℝ) ^ 2 * (s : ℝ) ^ 2) *
          (∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q)
        ≤ ((2 / (l₀ : ℝ)) * (((m * s : ℕ) : ℝ) ^ 2)) *
            (∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q) :=
          mul_le_mul_of_nonneg_right hfactor hnn_sum
      _ = (2 / (l₀ : ℝ)) * ((((m * s : ℕ) : ℝ) ^ 2) * (∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q)) := by ring
      _ ≤ (ε₁ / 50) * (5 * (n : ℝ) ^ 2) :=
          mul_le_mul h2l0 (hsum_le.trans hW4Frac_G₁_le) (mul_nonneg (sq_nonneg _) hnn_sum) (by positivity)
      _ = (ε₁ / 10) * (n : ℝ) ^ 2 := by ring
  -- Bound `5 * BadSubPairs.card * s^2 ≤ (ε₁ / 100) * n^2`.
  have hbad_pair_err : 5 * (BadSubPairs.card : ℝ) * (s : ℝ) ^ 2 ≤ (ε₁ / 100) * (n : ℝ) ^ 2 := by
    have hkms2 : (((k * m : ℕ) : ℝ) ^ 2) * (s : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hle : ((k * m : ℕ) : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
        have h1 : k * m * s ≤ n := by simpa [mul_assoc] using hkms_le_n
        exact_mod_cast h1
      have hsq : (((k * m : ℕ) : ℝ) * (s : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      rwa [mul_pow] at hsq
    have h15δ : 15 * δd ≤ ε₁ / 100 := by
      dsimp only [δd]
      have hsq : ε₁ ^ 2 ≤ ε₁ := by
        have := mul_le_mul_of_nonneg_left hε₁_le1 hε₁0.le
        simpa [sq] using this
      linarith
    calc 5 * (BadSubPairs.card : ℝ) * (s : ℝ) ^ 2
        ≤ 5 * (3 * δd * (((k * m : ℕ) : ℝ) ^ 2)) * (s : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBadSubPairs_card (by norm_num)) (sq_nonneg _)
      _ = (15 * δd) * ((((k * m : ℕ) : ℝ) ^ 2) * (s : ℝ) ^ 2) := by ring
      _ ≤ (ε₁ / 100) * (n : ℝ) ^ 2 := mul_le_mul h15δ hkms2 (by positivity) (by positivity)
  -- Put ALL pieces together!
  have hact_split_tri : (∑ x ∈ subTriActive, 2 * ((α' x.1 - τ) * (s : ℝ) ^ 2)) =
      (∑ x ∈ AllSubTri, 2 * α' x.1 * (s : ℝ) ^ 2) -
      (∑ x ∈ AllSubTri \ subTriActive, 2 * α' x.1 * (s : ℝ) ^ 2) -
      (∑ _x ∈ subTriActive, 2 * τ * (s : ℝ) ^ 2) := by
    have h1 : ∑ x ∈ subTriActive, 2 * ((α' x.1 - τ) * (s : ℝ) ^ 2) =
        (∑ x ∈ subTriActive, 2 * α' x.1 * (s : ℝ) ^ 2) - (∑ _x ∈ subTriActive, 2 * τ * (s : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, ← Finset.sum_sdiff hsubTri_sub]; ring
  have hact_split_k4 : (∑ x ∈ subK4Active, 5 * ((β' x.1 - τ) * (s : ℝ) ^ 2)) =
      (∑ x ∈ AllSubK4, 5 * β' x.1 * (s : ℝ) ^ 2) -
      (∑ x ∈ AllSubK4 \ subK4Active, 5 * β' x.1 * (s : ℝ) ^ 2) -
      (∑ _x ∈ subK4Active, 5 * τ * (s : ℝ) ^ 2) := by
    have h1 : ∑ x ∈ subK4Active, 5 * ((β' x.1 - τ) * (s : ℝ) ^ 2) =
        (∑ x ∈ subK4Active, 5 * β' x.1 * (s : ℝ) ^ 2) - (∑ _x ∈ subK4Active, 5 * τ * (s : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, ← Finset.sum_sdiff hsubK4_sub]; ring
  have h2𝒯 : ∑ x ∈ subTriActive, 2 * ((α' x.1 - τ) * (s : ℝ) ^ 2) ≤ 2 * (𝒯_all.card : ℝ) := by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h𝒯_sum (by norm_num)
  have h5𝒬 : ∑ x ∈ subK4Active, 5 * ((β' x.1 - τ) * (s : ℝ) ^ 2) ≤ 5 * (𝒬_all.card : ℝ) := by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h𝒬_sum (by norm_num)
  have hdist_odd : (((m * s : ℕ) : ℝ) ^ 2) * (∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q) -
      ((m' : ℝ) ^ 2 * (s : ℝ) ^ 2) * (∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q) =
      ((((m * s : ℕ) : ℝ) ^ 2) - (m' : ℝ) ^ 2 * (s : ℝ) ^ 2) *
        (∑ t : TriIdx k, 2 * α' t + ∑ q : K4Idx k, 5 * β' q) := by ring
  have hsum_err : (ε₁ / 10) * (n : ℝ) ^ 2 + (ε₁ / 20) * (n : ℝ) ^ 2 + (ε₁ / 10) * (n : ℝ) ^ 2 +
      (ε₁ / 100) * (n : ℝ) ^ 2 + (7 / 200) * ε₁ * (n : ℝ) ^ 2 ≤ ε₁ * (n : ℝ) ^ 2 := by
    have h1 : (ε₁ / 10) * (n : ℝ) ^ 2 + (ε₁ / 20) * (n : ℝ) ^ 2 + (ε₁ / 10) * (n : ℝ) ^ 2 +
        (ε₁ / 100) * (n : ℝ) ^ 2 + (7 / 200) * ε₁ * (n : ℝ) ^ 2 = (59 / 200) * (ε₁ * (n : ℝ) ^ 2) := by ring
    rw [h1]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hε_step : ε₁ * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hε₁_le (sq_nonneg _)
  linarith

end JSP000098
