import JSP000098.EdgeColoring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Root Construction, Strict Regularization, and Quantitative Local Stability

This file proves the integral local stability framework around a root clique `P` of a chordal
graph `G`, completely unconditionally (using Vizing's theorem, balanced edge-coloring, and the
greedy + Galvin list edge-coloring bound `(p - 2) + (p + 1) / 2` from `JSP000098.EdgeColoring`,
with no Häggkvist–Janssen assumption).

## Main results
- `terminal_construction`: constructive `K_3`-bounded clique partition bound around any root clique
  `P` satisfying `2 * D + 4 * t + (p - 2) + (p + 1) / 2 ≤ q`.
- `strict_terminal_bound`: negative coefficients `-1/39` on `m` and `-1/2` on `A` when
  `c ≤ 39p/20` and `2(w - 1) ≤ p/2`.
- `nonadjacency_deg_bound`: outside degree bound `d_H(u) ≤ D + w - 2` for vertices nonadjacent to
  some vertex of `P`.
- `strict_root_regularization`: demotion + `19/10`-threshold promotion produces a regularized root
  clique `P'` satisfying `cpLe G 3 ≤ p' * q' - C(p', 2) - m'/39 - A'/2`.
- `local_root_exists`: for `n ≥ 1000` and `distSp G ≤ 10^{-12} n^2`, `G` contains a clique
  satisfying the regularization hypotheses.
- `local_stability`: for `n ≥ 1000` and `distSp G ≤ 10^{-12} n^2`, `cpLe G 3 ≤ extremalCp n`, and
  for any `Φ_val ≤ cpLe G 3`, setting `D = Q(n) - Φ_val` yields `D ≥ 0` and
  `distSp G ≤ 39 * D + n * √(2 * D / 3) + n`.
-/

namespace JSP000098

open SimpleGraph Finset

/-! ### Part 1: Root Data and Basic Combinatorial Helpers -/

section RootData

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices outside the root set `P`. -/
def outVerts (P : Finset V) : Finset V := Finset.univ \ P

lemma mem_outVerts {P : Finset V} {v : V} : v ∈ outVerts P ↔ v ∉ P := by
  simp [outVerts]

lemma card_outVerts (P : Finset V) : (outVerts P).card = Fintype.card V - P.card := by
  rw [outVerts, Finset.card_sdiff]
  simp

/-- The induced subgraph `H = G - P` on `{v : V // v ∉ P}`. -/
def outGraph (G : SimpleGraph V) (P : Finset V) : SimpleGraph {v : V // v ∉ P} :=
  G.induce {v : V | v ∉ P}

instance instDecidableRelOutGraph (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :
    DecidableRel (outGraph G P).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1))

/-- Number of edges in `H = G - P`. -/
def outEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : ℕ :=
  (outGraph G P).edgeFinset.card

/-- Maximum degree `Δ(H)` in `H = G - P`. -/
def outMaxDeg (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : ℕ :=
  Finset.univ.sup (fun u : {v : V // v ∉ P} => (outGraph G P).degree u)

lemma outGraph_degree_le_outMaxDeg (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (u : {v : V // v ∉ P}) :
    (outGraph G P).degree u ≤ outMaxDeg G P :=
  Finset.le_sup (f := fun u : {v : V // v ∉ P} => (outGraph G P).degree u) (Finset.mem_univ u)

/-- Clique number `ω(H)` of `H = G - P`. -/
noncomputable def outCliqueNum (G : SimpleGraph V) (P : Finset V) : ℕ := by
  classical
  exact Finset.univ.sup (fun S : Finset {v : V // v ∉ P} =>
    if (outGraph G P).IsClique (S : Set {v : V // v ∉ P}) then S.card else 0)

lemma card_le_outCliqueNum (G : SimpleGraph V) (P : Finset V)
    (S : Finset {v : V // v ∉ P}) (hS : (outGraph G P).IsClique (S : Set {v : V // v ∉ P})) :
    S.card ≤ outCliqueNum G P := by
  classical
  unfold outCliqueNum
  have h := Finset.le_sup (s := (Finset.univ : Finset (Finset {v : V // v ∉ P})))
    (f := fun T : Finset {v : V // v ∉ P} =>
      if (outGraph G P).IsClique (T : Set {v : V // v ∉ P}) then T.card else 0)
    (Finset.mem_univ S)
  simpa [hS] using h

lemma exists_clique_card_eq_outCliqueNum (G : SimpleGraph V) (P : Finset V) :
    ∃ S : Finset {v : V // v ∉ P},
      (outGraph G P).IsClique (S : Set {v : V // v ∉ P}) ∧ S.card = outCliqueNum G P := by
  classical
  have hne : (Finset.univ : Finset (Finset {v : V // v ∉ P})).Nonempty := ⟨∅, Finset.mem_univ _⟩
  obtain ⟨S, _, hSmax⟩ := Finset.exists_max_image Finset.univ
    (fun T : Finset {v : V // v ∉ P} =>
      if (outGraph G P).IsClique (T : Set {v : V // v ∉ P}) then T.card else 0) hne
  have hsup : outCliqueNum G P =
      (if (outGraph G P).IsClique (S : Set {v : V // v ∉ P}) then S.card else 0) := by
    unfold outCliqueNum
    apply le_antisymm
    · exact Finset.sup_le (fun T hT => hSmax T hT)
    · exact Finset.le_sup (f := fun T : Finset {v : V // v ∉ P} =>
        if (outGraph G P).IsClique (T : Set {v : V // v ∉ P}) then T.card else 0) (Finset.mem_univ S)
  by_cases hcl : (outGraph G P).IsClique (S : Set {v : V // v ∉ P})
  · exact ⟨S, hcl, by simp [hsup, hcl]⟩
  · refine ⟨∅, by simp, ?_⟩
    simp [hsup, hcl]

lemma outCliqueNum_choose_two_le (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :
    (outCliqueNum G P).choose 2 ≤ outEdgeCount G P := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_clique_card_eq_outCliqueNum G P
  rw [← hScard, outEdgeCount]
  rw [← cliqueEdgeFinset_card S]
  apply Finset.card_le_card
  intro e he
  rw [mem_cliqueEdgeFinset] at he
  exact (outGraph G P).mem_edgeFinset.mpr (edgeInClique_mem_edgeSet hS he)

lemma outCliqueNum_mono {G : SimpleGraph V} {P₁ P₂ : Finset V} (hsub : P₁ ⊆ P₂) :
    outCliqueNum G P₂ ≤ outCliqueNum G P₁ := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_clique_card_eq_outCliqueNum G P₂
  let emb : {v : V // v ∉ P₂} ↪ {v : V // v ∉ P₁} :=
    ⟨fun x => ⟨x.1, fun h => x.2 (hsub h)⟩,
      fun x y h => Subtype.ext (congrArg (Subtype.val : {v : V // v ∉ P₁} → V) h)⟩
  let S' : Finset {v : V // v ∉ P₁} := S.map emb
  have hS' : (outGraph G P₁).IsClique (S' : Set {v : V // v ∉ P₁}) := by
    intro a ha b hb hne
    rw [Finset.mem_coe, Finset.mem_map] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => hne (by rw [h])
    exact hS hx hy hxy
  rw [← hScard, ← Finset.card_map emb]
  exact card_le_outCliqueNum G P₁ S' hS'

/-- Missing outside neighbors of root vertex `x ∈ P`. -/
def missingCol (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (x : V) : Finset V :=
  (outVerts P).filter (fun u => ¬ G.Adj x u)

/-- Total number `A` of missing incidences between `P` and `V \ P`. -/
def missingIncidences (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : ℕ :=
  ∑ x ∈ P, (missingCol G P x).card

/-- Maximum missing column `D = max_{x ∈ P} |V(H) \ N_G(x)|`. -/
def maxMissingCol (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : ℕ :=
  P.sup (fun x => (missingCol G P x).card)

lemma missingCol_card_le_maxMissingCol (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    {x : V} (hx : x ∈ P) :
    (missingCol G P x).card ≤ maxMissingCol G P :=
  Finset.le_sup (f := fun x => (missingCol G P x).card) hx

lemma missingIncidences_eq_sum_out (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :
    missingIncidences G P = ∑ u ∈ outVerts P, (P.filter (fun x => ¬ G.Adj x u)).card := by
  unfold missingIncidences missingCol
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]

lemma card_outGraph_verts (P : Finset V) :
    Fintype.card {v : V // v ∉ P} = (outVerts P).card := by
  classical
  rw [outVerts, Fintype.card_subtype]
  congr 1; ext v; simp

/-- Exact edge decomposition of `G` with respect to a clique `P`:
`e(G) + A = C(p, 2) + p * q + m`. -/
lemma edgeFinset_card_root_decomp (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} (hP : G.IsClique (P : Set V)) :
    G.edgeFinset.card + missingIncidences G P =
      P.card.choose 2 + P.card * (outVerts P).card + outEdgeCount G P := by
  classical
  let E_in := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ P)
  let E_out := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∉ P)
  let E_cross := G.edgeFinset.filter (fun e => (∃ v ∈ e, v ∈ P) ∧ (∃ v ∈ e, v ∉ P))
  have hpart : G.edgeFinset.card = E_in.card + E_cross.card + E_out.card := by
    have hd1 : Disjoint E_in E_cross := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases (Finset.mem_filter.mp h2).2.2 with ⟨v, hv, hvnot⟩
      exact hvnot ((Finset.mem_filter.mp h1).2 v hv)
    have hd2 : Disjoint (E_in ∪ E_cross) E_out := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hout := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · induction e using Sym2.ind with
        | _ u v => exact hout u (by simp) ((Finset.mem_filter.mp h1).2 u (by simp))
      · rcases (Finset.mem_filter.mp h1).2.1 with ⟨v, hv, hvP⟩
        exact hout v hv hvP
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
    congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, E_in, E_cross, E_out]
    constructor
    · intro he
      by_cases h1 : ∀ v ∈ e, v ∈ P
      · exact Or.inl (Or.inl ⟨he, h1⟩)
      · push Not at h1
        by_cases h2 : ∀ v ∈ e, v ∉ P
        · exact Or.inr ⟨he, h2⟩
        · push Not at h2
          exact Or.inl (Or.inr ⟨he, h2, h1⟩)
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hEin : E_in.card = P.card.choose 2 := by
    rw [← cliqueEdgeFinset_card P]
    congr 1; ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_cliqueEdgeFinset, edgeInClique_mk, Finset.mem_filter, G.mem_edgeFinset]
      constructor
      · intro ⟨hadj, hall⟩
        exact ⟨hadj.ne, hall u (by simp), hall v (by simp)⟩
      · intro ⟨hne, hu, hv⟩
        refine ⟨hP hu hv hne, fun w hw => ?_⟩
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> assumption
  have hEout : E_out.card = outEdgeCount G P := by
    unfold outEdgeCount
    refine Finset.card_bij (fun e he => e.map Subtype.val) ?_ ?_ ?_ |>.symm
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        change s(u.1, v.1) ∈ E_out
        simp only [Finset.mem_filter, G.mem_edgeFinset, E_out]
        have hadj : G.Adj u.1 v.1 := (outGraph G P).mem_edgeFinset.mp he
        refine ⟨hadj, fun w hw => ?_⟩
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact u.2
        · exact v.2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∉ P := hall u (by simp)
        have hv : v ∉ P := hall v (by simp)
        have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (outGraph G P).mem_edgeFinset.mpr hadj, by simp⟩
  have hEcross : E_cross.card + missingIncidences G P = P.card * (outVerts P).card := by
    let crossPairs := (P ×ˢ outVerts P).filter (fun xu => G.Adj xu.1 xu.2)
    let missPairs := (P ×ˢ outVerts P).filter (fun xu => ¬ G.Adj xu.1 xu.2)
    have hsplit : crossPairs.card + missPairs.card = P.card * (outVerts P).card := by
      have hd : Disjoint crossPairs missPairs := by
        rw [Finset.disjoint_left]; intro xu h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hd]
      have hu : crossPairs ∪ missPairs = P ×ˢ outVerts P := by
        ext xu; simp only [Finset.mem_union, Finset.mem_filter, crossPairs, missPairs]; tauto
      rw [hu, Finset.card_product]
    have hcross_eq : E_cross.card = crossPairs.card := by
      symm
      refine Finset.card_bij (fun xu _ => s(xu.1, xu.2)) ?_ ?_ ?_
      · intro xu hxu
        obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hxu
        obtain ⟨hxP, huO⟩ := Finset.mem_product.mp hmem
        refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj,
          ⟨xu.1, by simp, hxP⟩, ⟨xu.2, by simp, mem_outVerts.mp huO⟩⟩
      · intro ⟨x₁, u₁⟩ h₁ ⟨x₂, u₂⟩ h₂ heq
        have hx₁ := (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1
        have hu₁ := mem_outVerts.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2
        have hx₂ := (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).1
        have hu₂ := mem_outVerts.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hu₁ hx₂).elim
      · intro e he
        obtain ⟨heG, ⟨x, hx, hxP⟩, ⟨u, hu, huO⟩⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
          simp only [Sym2.mem_iff] at hx hu
          rcases hx with rfl | rfl <;> rcases hu with rfl | rfl
          · exact (huO hxP).elim
          · exact ⟨(x, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hxP, mem_outVerts.mpr huO⟩, hadj⟩, rfl⟩
          · exact ⟨(x, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hxP, mem_outVerts.mpr huO⟩, hadj.symm⟩, Sym2.eq_swap⟩
          · exact (huO hxP).elim
    have hmiss_eq : missingIncidences G P = missPairs.card := by
      unfold missingIncidences missingCol
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
      · intro ⟨x, u⟩ hp
        obtain ⟨hxP, hu⟩ := Finset.mem_sigma.mp hp
        obtain ⟨huO, hnadj⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxP, huO⟩, hnadj⟩
      · intro ⟨x₁, u₁⟩ _ ⟨x₂, u₂⟩ _ h
        cases h; rfl
      · intro ⟨x, u⟩ hp
        obtain ⟨hmem, hnadj⟩ := Finset.mem_filter.mp hp
        obtain ⟨hxP, huO⟩ := Finset.mem_product.mp hmem
        exact ⟨⟨x, u⟩, Finset.mem_sigma.mpr ⟨hxP, Finset.mem_filter.mpr ⟨huO, hnadj⟩⟩, rfl⟩
    omega
  omega

/-- Subset averaging lemma: for `1 ≤ p ≤ c` and `f : Fin c → ℕ`, there exists a `p`-subset `S`
whose sum is at least `(p / c)` times the total sum. Proved by iteratively dropping a minimum. -/
lemma exists_subset_sum_ge_avg {c p : ℕ} (hp : 1 ≤ p) (hpc : p ≤ c) (f : Fin c → ℕ) :
    ∃ S : Finset (Fin c), S.card = p ∧ p * (∑ γ : Fin c, f γ) ≤ c * (∑ γ ∈ S, f γ) := by
  suffices h : ∀ k : ℕ, ∀ T : Finset (Fin c), T.card = p + k →
      ∃ S : Finset (Fin c), S ⊆ T ∧ S.card = p ∧ p * (∑ γ ∈ T, f γ) ≤ T.card * (∑ γ ∈ S, f γ) by
    obtain ⟨S, _, hScard, hSavg⟩ := h (c - p) Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    rw [Finset.card_univ, Fintype.card_fin] at hSavg
    exact ⟨S, hScard, hSavg⟩
  intro k
  induction k with
  | zero =>
    intro T hT
    exact ⟨T, Finset.Subset.refl T, by omega, by rw [hT]; simp⟩
  | succ k ih =>
    intro T hT
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨γ₀, hγ₀T, hγ₀min⟩ := Finset.exists_min_image T f hTne
    let T' := T.erase γ₀
    have hT'card : T'.card = p + k := by
      rw [Finset.card_erase_of_mem hγ₀T]; omega
    obtain ⟨S, hST', hScard, hSavg⟩ := ih T' hT'card
    have hmin_bound : T.card * f γ₀ ≤ ∑ γ ∈ T, f γ := by
      calc T.card * f γ₀ = ∑ _γ ∈ T, f γ₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ γ ∈ T, f γ := Finset.sum_le_sum (fun γ hγ => hγ₀min γ hγ)
    have hsum_split : ∑ γ ∈ T, f γ = f γ₀ + ∑ γ ∈ T', f γ := by
      rw [← Finset.add_sum_erase T f hγ₀T]
    have hstep : T'.card * (∑ γ ∈ T, f γ) ≤ T.card * (∑ γ ∈ T', f γ) := by
      have hcard_eq : T.card = T'.card + 1 := by omega
      have h1 : T'.card * f γ₀ ≤ ∑ γ ∈ T', f γ := by nlinarith
      calc T'.card * ∑ γ ∈ T, f γ
          = T'.card * (f γ₀ + ∑ γ ∈ T', f γ) := by rw [hsum_split]
        _ = T'.card * f γ₀ + T'.card * ∑ γ ∈ T', f γ := by ring
        _ ≤ ∑ γ ∈ T', f γ + T'.card * ∑ γ ∈ T', f γ := Nat.add_le_add_right h1 _
        _ = T.card * ∑ γ ∈ T', f γ := by rw [hcard_eq]; ring
    have hT'pos : 0 < T'.card := by omega
    have hmul : T'.card * (p * ∑ γ ∈ T, f γ) ≤ T'.card * (T.card * ∑ γ ∈ S, f γ) := by
      calc T'.card * (p * ∑ γ ∈ T, f γ)
          = p * (T'.card * ∑ γ ∈ T, f γ) := by ring
        _ ≤ p * (T.card * ∑ γ ∈ T', f γ) := Nat.mul_le_mul_left p hstep
        _ = T.card * (p * ∑ γ ∈ T', f γ) := by ring
        _ ≤ T.card * (T'.card * ∑ γ ∈ S, f γ) := Nat.mul_le_mul_left T.card hSavg
        _ = T'.card * (T.card * ∑ γ ∈ S, f γ) := by ring
    exact ⟨S, hST'.trans (Finset.erase_subset _ _), hScard,
      Nat.le_of_mul_le_mul_left hmul hT'pos⟩

/-- Cyclic-shift averaging on `Fin p`: for `p ≥ 1`, there exists `k : Fin p` attaining at most
the average of `g : Fin p → ℕ`. -/
lemma exists_fin_le_avg {p : ℕ} (hp : 1 ≤ p) (g : Fin p → ℕ) :
    ∃ k : Fin p, p * g k ≤ ∑ j : Fin p, g j := by
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := by
    exact ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hkmin⟩ := Finset.exists_min_image Finset.univ g hne
  refine ⟨k, ?_⟩
  calc p * g k = ∑ _j : Fin p, g k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ j : Fin p, g j := Finset.sum_le_sum (fun j _ => hkmin j (Finset.mem_univ j))

end RootData

/-! ### Part 2: Terminal Construction and Strict Terminal Bound -/

section TerminalConstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 800000 in
/-- **Terminal Construction (`lem:terminal-construction` with unconditional Greedy+Galvin bound):**
Let `P` be a nonempty clique in a chordal graph `G`. Put `c = max p (Δ(H) + 1)` and
`t = ⌈m / c⌉ = (m + c - 1) / c`. If `2 * D + 4 * t + (p - 2) + (p + 1) / 2 ≤ q`, then
`cpLe G 3 ≤ p * q - C(p, 2) + (1 - 2 * p / c) * m - (1 - 2 * (w - 1) / p) * A`. -/
theorem terminal_construction {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsChordal G) (P : Finset V) (hP : G.IsClique (P : Set V)) (hp : 1 ≤ P.card)
    (hhost : 2 * maxMissingCol G P +
        4 * ((outEdgeCount G P + max P.card (outMaxDeg G P + 1) - 1) /
          max P.card (outMaxDeg G P + 1)) +
        (P.card - 2) + (P.card + 1) / 2 ≤ (outVerts P).card) :
    (cpLe G 3 : ℝ) ≤
      (P.card * (outVerts P).card : ℝ) - (P.card.choose 2 : ℝ) +
      (1 - 2 * (P.card : ℝ) / (max P.card (outMaxDeg G P + 1) : ℝ)) * (outEdgeCount G P : ℝ) -
      (1 - 2 * ((outCliqueNum G P - 1 : ℕ) : ℝ) / (P.card : ℝ)) * (missingIncidences G P : ℝ) := by
  classical
  let p := P.card
  let H := outGraph G P
  let q := (outVerts P).card
  let m := outEdgeCount G P
  let w := outCliqueNum G P
  let A := missingIncidences G P
  let D := maxMissingCol G P
  let c := max p (outMaxDeg G P + 1)
  let t := (m + c - 1) / c
  have hc_pos : 0 < c := by omega
  have hpc : p ≤ c := le_max_left _ _
  have hdeg_lt : ∀ u : {v : V // v ∉ P}, H.degree u < c := by
    intro u
    have h1 : H.degree u ≤ outMaxDeg G P := outGraph_degree_le_outMaxDeg G P u
    have h2 : outMaxDeg G P + 1 ≤ c := le_max_right _ _
    omega
  -- Step 1: Balanced `c`-edge-coloring of `H = G - P`.
  obtain ⟨col, hcol_prop, hcol_bal⟩ := exists_balanced_edgeColoring H hdeg_lt
  let cls (γ : Fin c) : Finset (Sym2 {v : V // v ∉ P}) :=
    H.edgeFinset.filter (fun e => col e = some γ)
  have hcls_le_t : ∀ γ : Fin c, (cls γ).card ≤ t :=
    fun γ => balanced_class_card_le hc_pos hcol_prop hcol_bal γ
  have hcls_sum : ∑ γ : Fin c, (cls γ).card = m := by
    rw [← Finset.card_biUnion]
    · change (Finset.univ.biUnion cls).card = H.edgeFinset.card
      congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, cls]
      constructor
      · rintro ⟨_, he, _⟩; exact he
      · intro he
        obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.mp (hcol_prop.2 e (H.mem_edgeFinset.mp he))
        exact ⟨γ, he, hγ⟩
    · intro γ₁ _ γ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      exact hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  -- Step 2: Select `p` color classes whose total edge count is at least `(p / c) * m`.
  obtain ⟨Scol, hScol_card, hScol_avg⟩ := exists_subset_sum_ge_avg hp hpc (fun γ => (cls γ).card)
  rw [hcls_sum] at hScol_avg
  -- Step 3: Bound invalid-host incidences over all outside edges using a PEO ending in `P`.
  let badHosts (e : Sym2 {v : V // v ∉ P}) : Finset V :=
    P.filter (fun x => ∃ u ∈ e, ¬ G.Adj x u.1)
  have hbad_sum : ∑ e ∈ H.edgeFinset, (badHosts e).card ≤ (w - 1) * A := by
    obtain ⟨ord, hpeo, hordP⟩ := hG.exists_peo_ending_in_clique P hP
    let laterH (u : {v : V // v ∉ P}) : Finset {v : V // v ∉ P} :=
      Finset.univ.filter (fun v => H.Adj u v ∧ ord u.1 < ord v.1)
    have hlater_card : ∀ u : {v : V // v ∉ P}, (laterH u).card ≤ w - 1 := by
      intro u
      have hcl : (outGraph G P).IsClique (((insert u (laterH u) : Finset _) : Set {v : V // v ∉ P})) := by
        intro a ha b hb hne
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, laterH] at ha hb
        rcases ha with rfl | ⟨hau, haord⟩
        · rcases hb with rfl | ⟨hbu, _⟩
          · exact (hne rfl).elim
          · exact hbu
        · rcases hb with rfl | ⟨hbu, hbord⟩
          · exact hau.symm
          · exact hpeo u.1 ⟨hau, haord⟩ ⟨hbu, hbord⟩ (fun h => hne (Subtype.ext h))
      have hnotmem : u ∉ laterH u := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, laterH]
        intro h; exact H.loopless.irrefl u h.1
      have hle := card_le_outCliqueNum G P (insert u (laterH u)) hcl
      rw [Finset.card_insert_of_notMem hnotmem] at hle
      omega
    have hbad_eq : ∀ u v : {v : V // v ∉ P}, H.Adj u v → ord u.1 < ord v.1 →
        badHosts s(u, v) = P.filter (fun x => ¬ G.Adj x u.1) := by
      intro u v huv hlt
      ext x
      simp only [Finset.mem_filter, badHosts]
      constructor
      · rintro ⟨hxP, ⟨z, hz, hnadj⟩⟩
        refine ⟨hxP, ?_⟩
        simp only [Sym2.mem_iff] at hz
        rcases hz with hzu | hzv
        · rw [hzu] at hnadj; exact hnadj
        · rw [hzv] at hnadj
          intro hxu
          have hxv : G.Adj x v.1 := by
            have hux : G.Adj u.1 x := hxu.symm
            have huvG : G.Adj u.1 v.1 := huv
            have hordx : ord u.1 < ord x := hordP u.1 x u.2 hxP
            have hne_xv : x ≠ v.1 := fun h => v.2 (h ▸ hxP)
            exact hpeo u.1 ⟨hux, hordx⟩ ⟨huvG, hlt⟩ hne_xv
          exact hnadj hxv
      · rintro ⟨hxP, hnadj⟩
        exact ⟨hxP, u, by simp, hnadj⟩
    -- Biject `H.edgeFinset` with `Σ u, laterH u`.
    let pairs : Finset (Σ _ : {v : V // v ∉ P}, {v : V // v ∉ P}) := Finset.univ.sigma laterH
    have hsum_eq : ∑ e ∈ H.edgeFinset, (badHosts e).card =
        ∑ uv ∈ pairs, (badHosts s(uv.1, uv.2)).card := by
      symm
      refine Finset.sum_bij (fun uv _ => s(uv.1, uv.2)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨u, v⟩ huv
        obtain ⟨_, hv⟩ := Finset.mem_sigma.mp huv
        exact H.mem_edgeFinset.mpr (Finset.mem_filter.mp hv).2.1
      · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
        have hlt₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).2.2
        have hlt₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).2.2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : H.Adj u v := H.mem_edgeFinset.mp he
          have hne : ord u.1 ≠ ord v.1 := fun h => hadj.ne (Subtype.ext (ord.injective h))
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hlt⟩⟩, rfl⟩
          · exact ⟨⟨v, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hgt⟩⟩, Sym2.eq_swap⟩
    rw [hsum_eq, Finset.sum_sigma]
    calc ∑ u : {v : V // v ∉ P}, ∑ v ∈ laterH u, (badHosts s(u, v)).card
        = ∑ u : {v : V // v ∉ P}, ∑ _v ∈ laterH u, (P.filter (fun x => ¬ G.Adj x u.1)).card := by
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v hv => ?_))
          obtain ⟨_, huv, hlt⟩ := Finset.mem_filter.mp hv
          rw [hbad_eq u v huv hlt]
      _ = ∑ u : {v : V // v ∉ P}, (laterH u).card * (P.filter (fun x => ¬ G.Adj x u.1)).card := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u : {v : V // v ∉ P}, (w - 1) * (P.filter (fun x => ¬ G.Adj x u.1)).card := by
          refine Finset.sum_le_sum (fun u _ => Nat.mul_le_mul_right _ (hlater_card u))
      _ = (w - 1) * ∑ u : {v : V // v ∉ P}, (P.filter (fun x => ¬ G.Adj x u.1)).card := by
          rw [← Finset.mul_sum]
      _ = (w - 1) * A := by
          congr 1
          change ∑ u : {v : V // v ∉ P}, (P.filter (fun x => ¬ G.Adj x u.1)).card =
            missingIncidences G P
          rw [missingIncidences_eq_sum_out]
          refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro u _; exact mem_outVerts.mpr u.2
          · intro u₁ _ u₂ _ h; exact Subtype.ext h
          · intro u hu; exact ⟨⟨u, mem_outVerts.mp hu⟩, Finset.mem_univ _, rfl⟩
  -- Step 4: Cyclic-shift averaging assigns the `p` selected classes bijectively to `P`.
  let eS : Fin p ≃ {γ : Fin c // γ ∈ Scol} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hScol_card)).symm
  let eP : Fin p ≃ {x : V // x ∈ P} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let shift (k i : Fin p) : Fin p := ⟨(i.1 + k.1) % p, Nat.mod_lt _ hp⟩
  have hshift_inj : ∀ k : Fin p, Function.Injective (shift k) := by
    intro k i₁ i₂ h
    have hmod : (i₁.1 + k.1) % p = (i₂.1 + k.1) % p := congrArg Fin.val h
    have h1 : i₁.1 < p := i₁.2
    have h2 : i₂.1 < p := i₂.2
    have hk : k.1 < p := k.2
    have hval : ∀ a : ℕ, a < p → (a + k.1) % p = if a + k.1 < p then a + k.1 else a + k.1 - p := by
      intro a ha
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hsub : a + k.1 = (a + k.1 - p) + p := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hval i₁.1 h1, hval i₂.1 h2] at hmod
    apply Fin.ext
    split_ifs at hmod <;> omega
  have hshift_k_bij : ∀ i j : Fin p, ∃! k : Fin p, shift k i = j := by
    intro i j
    let kv : ℕ := (j.1 + p - i.1) % p
    have hkv : kv < p := Nat.mod_lt _ hp
    refine ⟨⟨kv, hkv⟩, ?_, ?_⟩
    · apply Fin.ext
      change (i.1 + (j.1 + p - i.1) % p) % p = j.1
      have hi : i.1 < p := i.2
      have hj : j.1 < p := j.2
      by_cases hle : i.1 ≤ j.1
      · have h1 : (j.1 + p - i.1) % p = j.1 - i.1 := by
          have : j.1 + p - i.1 = (j.1 - i.1) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt hj]
      · have h1 : (j.1 + p - i.1) % p = j.1 + p - i.1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, show i.1 + (j.1 + p - i.1) = j.1 + p by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · intro k' hk'
      have hmod : (i.1 + k'.1) % p = j.1 := congrArg Fin.val hk'
      have hi : i.1 < p := i.2
      have hj : j.1 < p := j.2
      have hk'lt : k'.1 < p := k'.2
      have hstep1 : (i.1 + k'.1) % p = if i.1 + k'.1 < p then i.1 + k'.1 else i.1 + k'.1 - p := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have hsub : i.1 + k'.1 = (i.1 + k'.1 - p) + p := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hstep2 : (j.1 + p - i.1) % p = if i.1 ≤ j.1 then j.1 - i.1 else j.1 + p - i.1 := by
        split_ifs with hle
        · have hsub : j.1 + p - i.1 = (j.1 - i.1) + p := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      apply Fin.ext
      change k'.1 = (j.1 + p - i.1) % p
      rw [hstep1] at hmod
      rw [hstep2]
      split_ifs at hmod ⊢ <;> omega
  let dropped (k : Fin p) : ℕ :=
    ∑ i : Fin p, ((cls (eS i).1).filter (fun e => (eP (shift k i)).1 ∈ badHosts e)).card
  let retained (k : Fin p) : ℕ :=
    ∑ i : Fin p, ((cls (eS i).1).filter (fun e => (eP (shift k i)).1 ∉ badHosts e)).card
  let M_sel : ℕ := ∑ γ ∈ Scol, (cls γ).card
  have hMsel_eq : ∑ i : Fin p, (cls (eS i).1).card = M_sel := by
    refine Finset.sum_bij (fun i _ => (eS i).1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _; exact (eS i).2
    · intro i₁ _ i₂ _ h; exact eS.injective (Subtype.ext h)
    · intro γ hγ; exact ⟨eS.symm ⟨γ, hγ⟩, Finset.mem_univ _, by simp⟩
  have hret_add_drop : ∀ k : Fin p, retained k + dropped k = M_sel := by
    intro k
    rw [← hMsel_eq]
    unfold retained dropped
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hd : Disjoint
        ((cls (eS i).1).filter (fun e => (eP (shift k i)).1 ∉ badHosts e))
        ((cls (eS i).1).filter (fun e => (eP (shift k i)).1 ∈ badHosts e)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdrop_sum : ∑ k : Fin p, dropped k ≤ (w - 1) * A := by
    unfold dropped
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin p,
        ∑ k : Fin p, ((cls (eS i).1).filter (fun e => (eP (shift k i)).1 ∈ badHosts e)).card =
        ∑ e ∈ cls (eS i).1, (badHosts e).card := by
      intro i
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun k _ => (eP (shift k i)).1) ?_ ?_ ?_
      · intro k hk; exact (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ heq
        have hsh : shift k₁ i = shift k₂ i := eP.injective (Subtype.ext heq)
        obtain ⟨k, _, huniq⟩ := hshift_k_bij i (shift k₁ i)
        exact (huniq k₁ rfl).trans (huniq k₂ hsh.symm).symm
      · intro x hx
        have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
        obtain ⟨k, hk, _⟩ := hshift_k_bij i (eP.symm ⟨x, hxP⟩)
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [hk] using hx
        · simp [hk]
    simp_rw [hinner]
    calc ∑ i : Fin p, ∑ e ∈ cls (eS i).1, (badHosts e).card
        = ∑ γ ∈ Scol, ∑ e ∈ cls γ, (badHosts e).card := by
          refine Finset.sum_bij (fun i _ => (eS i).1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i _; exact (eS i).2
          · intro i₁ _ i₂ _ h; exact eS.injective (Subtype.ext h)
          · intro γ hγ; exact ⟨eS.symm ⟨γ, hγ⟩, Finset.mem_univ _, by simp⟩
      _ = ∑ e ∈ Scol.biUnion cls, (badHosts e).card := by
          rw [Finset.sum_biUnion]
          intro γ₁ _ γ₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro e h1 h2
          exact hne (Option.some.inj
            ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      _ ≤ ∑ e ∈ H.edgeFinset, (badHosts e).card := by
          refine Finset.sum_le_sum_of_subset ?_
          intro e he
          rcases Finset.mem_biUnion.mp he with ⟨_, _, he'⟩
          exact (Finset.mem_filter.mp he').1
      _ ≤ (w - 1) * A := hbad_sum
  obtain ⟨k₀, hk₀⟩ := exists_fin_le_avg hp dropped
  have hdrop_k0 : p * dropped k₀ ≤ (w - 1) * A := hk₀.trans hdrop_sum
  -- Assignment: class `i : Fin p` goes to root vertex `hostOf i := (eP (shift k₀ i)).1`.
  let hostOf (i : Fin p) : V := (eP (shift k₀ i)).1
  have hhostOf_mem : ∀ i : Fin p, hostOf i ∈ P := fun i => (eP (shift k₀ i)).2
  have hhostOf_inj : Function.Injective hostOf := fun i₁ i₂ h =>
    hshift_inj k₀ (eP.injective (Subtype.ext h))
  let retEdges (i : Fin p) : Finset (Sym2 {v : V // v ∉ P}) :=
    (cls (eS i).1).filter (fun e => hostOf i ∉ badHosts e)
  -- Step 5: Build the outside-edge triangle packing `𝒯_out`.
  let mkOutTri (i : Fin p) (e : Sym2 {v : V // v ∉ P}) : Finset V :=
    insert (hostOf i) (e.toFinset.image Subtype.val)
  let outPairs : Finset (Σ _ : Fin p, Sym2 {v : V // v ∉ P}) := Finset.univ.sigma retEdges
  let 𝒯_out : Finset (Finset V) := outPairs.image (fun ie => mkOutTri ie.1 ie.2)
  have hmkOutTri_props : ∀ i : Fin p, ∀ e ∈ retEdges i,
      G.IsClique (mkOutTri i e : Set V) ∧ (mkOutTri i e).card = 3 ∧
      (∀ u ∈ e, G.Adj (hostOf i) u.1) ∧
      (e.map Subtype.val) ∈ cliqueEdgeFinset (mkOutTri i e) := by
    intro i e he
    obtain ⟨hecls, hnotbad⟩ := Finset.mem_filter.mp he
    obtain ⟨heH, _⟩ := Finset.mem_filter.mp hecls
    have hall_adj : ∀ u ∈ e, G.Adj (hostOf i) u.1 := by
      intro u hu
      by_contra hnadj
      exact hnotbad (Finset.mem_filter.mpr ⟨hhostOf_mem i, u, hu, hnadj⟩)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u.1 v.1 := H.mem_edgeFinset.mp heH
      have hxu : G.Adj (hostOf i) u.1 := hall_adj u (by simp)
      have hxv : G.Adj (hostOf i) v.1 := hall_adj v (by simp)
      have hset : mkOutTri i s(u, v) = {hostOf i, u.1, v.1} := by
        ext z; simp [mkOutTri, Sym2.toFinset_mk_eq]
      have hcl : G.IsClique (mkOutTri i s(u, v) : Set V) := by
        rw [hset]
        intro a ha b hb hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact hxu
        · exact hxv
        · exact hxu.symm
        · exact (hne rfl).elim
        · exact huv
        · exact hxv.symm
        · exact huv.symm
        · exact (hne rfl).elim
      have hcard : (mkOutTri i s(u, v)).card = 3 := by
        rw [hset]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [huv.ne]
        · simp [hxu.ne, hxv.ne]
      have hedge : s(u, v).map Subtype.val ∈ cliqueEdgeFinset (mkOutTri i s(u, v)) := by
        change s(u.1, v.1) ∈ cliqueEdgeFinset (mkOutTri i s(u, v))
        rw [mem_cliqueEdgeFinset, edgeInClique_mk, hset]
        exact ⟨huv.ne, by simp, by simp⟩
      exact ⟨hcl, hcard, hall_adj, hedge⟩
  have h𝒯_out_inj : Set.InjOn (fun ie : Σ _ : Fin p, Sym2 {v : V // v ∉ P} => mkOutTri ie.1 ie.2)
      (outPairs : Set _) := by
    intro ⟨i₁, e₁⟩ h₁ ⟨i₂, e₂⟩ h₂ heq
    dsimp only at heq
    have he₁ : e₁ ∈ retEdges i₁ := (Finset.mem_sigma.mp h₁).2
    have he₂ : e₂ ∈ retEdges i₂ := (Finset.mem_sigma.mp h₂).2
    have hhi : hostOf i₁ = hostOf i₂ := by
      have hmem : hostOf i₁ ∈ mkOutTri i₂ e₂ := heq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with h | h
      · exact h
      · rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
        exact absurd (hu ▸ hhostOf_mem i₁) u.2
    have hi : i₁ = i₂ := hhostOf_inj hhi
    subst hi
    have he_eq : e₁.toFinset = e₂.toFinset := by
      ext u
      have hiff : u.1 ∈ mkOutTri i₁ e₁ ↔ u.1 ∈ mkOutTri i₁ e₂ := by rw [heq]
      have hne : u.1 ≠ hostOf i₁ := fun h => u.2 (h ▸ hhostOf_mem i₁)
      simp only [mkOutTri, Finset.mem_insert, hne, false_or, Finset.mem_image,
        Subtype.val_injective.eq_iff, exists_eq_right] at hiff
      exact hiff
    have he₁_nd : ¬ e₁.IsDiag := by
      have := H.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
      exact H.not_isDiag_of_mem_edgeSet this
    have he₂_nd : ¬ e₂.IsDiag := by
      have := H.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).1
      exact H.not_isDiag_of_mem_edgeSet this
    have he_eq' : e₁ = e₂ := by
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : u₁ ∈ s(u₂, v₂) := by
            have : u₁ ∈ s(u₁, v₁).toFinset := by simp
            rw [he_eq] at this; simpa using this
          have h2 : v₁ ∈ s(u₂, v₂) := by
            have : v₁ ∈ s(u₁, v₁).toFinset := by simp
            rw [he_eq] at this; simpa using this
          have hne₁ : u₁ ≠ v₁ := by simpa using he₁_nd
          simp only [Sym2.mem_iff] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact (hne₁ rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hne₁ rfl).elim
    cases he_eq'
    rfl
  have h𝒯_out_card : 𝒯_out.card = retained k₀ := by
    rw [Finset.card_image_of_injOn h𝒯_out_inj, Finset.card_sigma]
  have h𝒯_out_disj : (𝒯_out : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset := by
    intro T₁ hT₁ T₂ hT₂ hneT
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp hT₁ with ⟨⟨i₁, e₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp hT₂ with ⟨⟨i₂, e₂⟩, h₂, rfl⟩
    have hret₁ := (Finset.mem_sigma.mp h₁).2
    have hret₂ := (Finset.mem_sigma.mp h₂).2
    have hcls₁ := (Finset.mem_filter.mp hret₁).1
    have hcls₂ := (Finset.mem_filter.mp hret₂).1
    have hcol₁ : col e₁ = some (eS i₁).1 := (Finset.mem_filter.mp hcls₁).2
    have hcol₂ : col e₂ = some (eS i₂).1 := (Finset.mem_filter.mp hcls₂).2
    rw [mem_cliqueEdgeFinset] at he₁ he₂
    induction e using Sym2.ind with
    | _ a b =>
      rw [edgeInClique_mk] at he₁ he₂
      obtain ⟨hab, ha₁, hb₁⟩ := he₁
      obtain ⟨_, ha₂, hb₂⟩ := he₂
      -- Case on whether `a` or `b` is in `P`.
      have hmem_mk : ∀ i e' w, w ∈ mkOutTri i e' → w ∈ P → w = hostOf i := by
        intro i e' w hw hwP
        rcases Finset.mem_insert.mp hw with rfl | h
        · rfl
        · rcases Finset.mem_image.mp h with ⟨u, _, rfl⟩
          exact (u.2 hwP).elim
      have hmem_out : ∀ i e' w, w ∈ mkOutTri i e' → (hw : w ∉ P) → (⟨w, hw⟩ : {v : V // v ∉ P}) ∈ e' := by
        intro i e' w hw hwO
        rcases Finset.mem_insert.mp hw with rfl | h
        · exact (hwO (hhostOf_mem i)).elim
        · rcases Finset.mem_image.mp h with ⟨u, hu, hequ⟩
          have : u = ⟨w, hwO⟩ := Subtype.ext hequ
          rw [← this]; exact Sym2.mem_toFinset.mp hu
      by_cases haP : a ∈ P
      · have ha1 : a = hostOf i₁ := hmem_mk i₁ e₁ a ha₁ haP
        have ha2 : a = hostOf i₂ := hmem_mk i₂ e₂ a ha₂ haP
        have hi : i₁ = i₂ := hhostOf_inj (ha1.symm.trans ha2)
        subst hi
        have hbO : b ∉ P := fun hbP => hab (ha1.trans (hmem_mk i₁ e₁ b hb₁ hbP).symm)
        have hb_e₁ : ⟨b, hbO⟩ ∈ e₁ := hmem_out i₁ e₁ b hb₁ hbO
        have hb_e₂ : ⟨b, hbO⟩ ∈ e₂ := hmem_out i₁ e₂ b hb₂ hbO
        induction e₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
            have he₁₂ : s(u₁, v₁) = s(u₂, v₂) := by
              simp only [Sym2.mem_iff] at hb_e₁ hb_e₂
              rcases hb_e₁ with h1 | h1 <;> rcases hb_e₂ with h2 | h2
              · rw [← h1] at hcol₁; rw [← h2] at hcol₂
                rw [← h1, ← h2, hcol_prop.1.2 ⟨b, hbO⟩ v₁ v₂ (eS i₁).1 hcol₁ hcol₂]
              · rw [← h1] at hcol₁; rw [Sym2.eq_swap, ← h2] at hcol₂
                rw [← h1, ← h2, hcol_prop.1.2 ⟨b, hbO⟩ v₁ u₂ (eS i₁).1 hcol₁ hcol₂]; exact Sym2.eq_swap
              · rw [Sym2.eq_swap, ← h1] at hcol₁; rw [← h2] at hcol₂
                rw [← h1, ← h2, hcol_prop.1.2 ⟨b, hbO⟩ u₁ v₂ (eS i₁).1 hcol₁ hcol₂]; exact Sym2.eq_swap
              · rw [Sym2.eq_swap, ← h1] at hcol₁; rw [Sym2.eq_swap, ← h2] at hcol₂
                rw [← h1, ← h2, hcol_prop.1.2 ⟨b, hbO⟩ u₁ u₂ (eS i₁).1 hcol₁ hcol₂]
            exact hneT (by rw [he₁₂])
      · by_cases hbP : b ∈ P
        · have hb1 : b = hostOf i₁ := hmem_mk i₁ e₁ b hb₁ hbP
          have hb2 : b = hostOf i₂ := hmem_mk i₂ e₂ b hb₂ hbP
          have hi : i₁ = i₂ := hhostOf_inj (hb1.symm.trans hb2)
          subst hi
          have ha_e₁ : ⟨a, haP⟩ ∈ e₁ := hmem_out i₁ e₁ a ha₁ haP
          have ha_e₂ : ⟨a, haP⟩ ∈ e₂ := hmem_out i₁ e₂ a ha₂ haP
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              have he₁₂ : s(u₁, v₁) = s(u₂, v₂) := by
                simp only [Sym2.mem_iff] at ha_e₁ ha_e₂
                rcases ha_e₁ with h1 | h1 <;> rcases ha_e₂ with h2 | h2
                · rw [← h1] at hcol₁; rw [← h2] at hcol₂
                  rw [← h1, ← h2, hcol_prop.1.2 ⟨a, haP⟩ v₁ v₂ (eS i₁).1 hcol₁ hcol₂]
                · rw [← h1] at hcol₁; rw [Sym2.eq_swap, ← h2] at hcol₂
                  rw [← h1, ← h2, hcol_prop.1.2 ⟨a, haP⟩ v₁ u₂ (eS i₁).1 hcol₁ hcol₂]; exact Sym2.eq_swap
                · rw [Sym2.eq_swap, ← h1] at hcol₁; rw [← h2] at hcol₂
                  rw [← h1, ← h2, hcol_prop.1.2 ⟨a, haP⟩ u₁ v₂ (eS i₁).1 hcol₁ hcol₂]; exact Sym2.eq_swap
                · rw [Sym2.eq_swap, ← h1] at hcol₁; rw [Sym2.eq_swap, ← h2] at hcol₂
                  rw [← h1, ← h2, hcol_prop.1.2 ⟨a, haP⟩ u₁ u₂ (eS i₁).1 hcol₁ hcol₂]
              exact hneT (by rw [he₁₂])
        · -- Both `a, b ∉ P`, so `e₁ = s(⟨a,haP⟩, ⟨b,hbP⟩) = e₂`.
          have ha_e₁ := hmem_out i₁ e₁ a ha₁ haP
          have hb_e₁ := hmem_out i₁ e₁ b hb₁ hbP
          have ha_e₂ := hmem_out i₂ e₂ a ha₂ haP
          have hb_e₂ := hmem_out i₂ e₂ b hb₂ hbP
          have hne_ab : (⟨a, haP⟩ : {v : V // v ∉ P}) ≠ ⟨b, hbP⟩ :=
            fun h => hab (congrArg Subtype.val h)
          have h1eq : e₁ = s(⟨a, haP⟩, ⟨b, hbP⟩) := by
            induction e₁ using Sym2.ind with
            | _ u v =>
              simp only [Sym2.mem_iff] at ha_e₁ hb_e₁
              rcases ha_e₁ with rfl | rfl <;> rcases hb_e₁ with h | h
              · exact (hne_ab h.symm).elim
              · subst h; rfl
              · subst h; exact Sym2.eq_swap
              · exact (hne_ab h.symm).elim
          have h2eq : e₂ = s(⟨a, haP⟩, ⟨b, hbP⟩) := by
            induction e₂ using Sym2.ind with
            | _ u v =>
              simp only [Sym2.mem_iff] at ha_e₂ hb_e₂
              rcases ha_e₂ with rfl | rfl <;> rcases hb_e₂ with h | h
              · exact (hne_ab h.symm).elim
              · subst h; rfl
              · subst h; exact Sym2.eq_swap
              · exact (hne_ab h.symm).elim
          have he₁₂ : e₁ = e₂ := h1eq.trans h2eq.symm
          subst he₁₂
          have hi : i₁ = i₂ := eS.injective (Subtype.ext (Option.some.inj (hcol₁.symm.trans hcol₂)))
          subst hi
          exact hneT rfl
  -- Step 6: List edge-coloring of `K_P` avoiding spokes used by `𝒯_out`.
  let usedSpokes (x : {v : V // v ∈ P}) : Finset V :=
    let i := (shift k₀ (eP.symm x)) -- Wait: we want the index `i` with `hostOf i = x.1`!
    Finset.univ.filter (fun z => z ∉ P ∧ ∃ T ∈ 𝒯_out, s(x.1, z) ∈ cliqueEdgeFinset T)
  have husedSpokes_card : ∀ x : {v : V // v ∈ P}, (usedSpokes x).card ≤ 2 * t := by
    intro x
    obtain ⟨i, hi, _⟩ := hshift_k_bij (eP.symm x) k₀
    -- Wait: we want `i` such that `hostOf i = x.1`, i.e., `shift k₀ i = eP.symm x`!
    -- Since `shift k₀` is injective on `Fin p`, it is surjective too.
    have hsurj : Function.Surjective (shift k₀) := Finite.injective_iff_surjective.mp (hshift_inj k₀)
    obtain ⟨i₀, hi₀⟩ := hsurj (eP.symm x)
    have hhost_i₀ : hostOf i₀ = x.1 := by
      show (eP (shift k₀ i₀)).1 = x.1; rw [hi₀]; simp
    have hsub : usedSpokes x ⊆ (cls (eS i₀).1).biUnion (fun e => e.toFinset.image Subtype.val) := by
      intro z hz
      obtain ⟨_, hzO, T, hT, heT⟩ := Finset.mem_filter.mp hz
      rcases Finset.mem_image.mp hT with ⟨⟨i', e'⟩, hi'e', rfl⟩
      rw [mem_cliqueEdgeFinset, edgeInClique_mk] at heT
      obtain ⟨_, hx_in, hz_in⟩ := heT
      have hhi' : hostOf i' = x.1 := by
        rcases Finset.mem_insert.mp hx_in with h | h
        · exact h.symm
        · rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
          exact (u.2 (hu ▸ x.2)).elim
      have hi_eq : i' = i₀ := hhostOf_inj (hhi'.trans hhost_i₀.symm)
      subst hi_eq
      have hz_img : z ∈ e'.toFinset.image Subtype.val := by
        rcases Finset.mem_insert.mp hz_in with h | h
        · exact (hzO (h ▸ hhostOf_mem i')).elim
        · exact h
      exact Finset.mem_biUnion.mpr ⟨e', (Finset.mem_filter.mp (Finset.mem_sigma.mp hi'e').2).1, hz_img⟩
    calc (usedSpokes x).card
        ≤ ((cls (eS i₀).1).biUnion (fun e => e.toFinset.image Subtype.val)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ cls (eS i₀).1, (e.toFinset.image Subtype.val).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ cls (eS i₀).1, 2 := by
          refine Finset.sum_le_sum (fun e _ => ?_)
          calc (e.toFinset.image Subtype.val).card ≤ e.toFinset.card := Finset.card_image_le
            _ ≤ 2 := by
              induction e using Sym2.ind with
              | _ u v =>
                rw [Sym2.toFinset_mk_eq]
                exact (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * (cls (eS i₀).1).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * t := Nat.mul_le_mul_left 2 (hcls_le_t (eS i₀).1)
  let L : Sym2 {v : V // v ∈ P} → Finset V :=
    Sym2.lift ⟨fun x y =>
      ((outVerts P \ missingCol G P x.1) \ missingCol G P y.1) \ (usedSpokes x ∪ usedSpokes y),
      by
        intro x y; ext z
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto⟩
  have hL_card : ∀ x y : {v : V // v ∈ P}, x ≠ y →
      (Fintype.card {v : V // v ∈ P} - 2) + (Fintype.card {v : V // v ∈ P} + 1) / 2 ≤
        (L s(x, y)).card := by
    intro x y _
    rw [Fintype.card_coe]
    have hsub_le : (outVerts P).card ≤ (L s(x, y)).card +
        (missingCol G P x.1).card + (missingCol G P y.1).card +
        (usedSpokes x).card + (usedSpokes y).card := by
      have h1 : outVerts P ⊆ L s(x, y) ∪ missingCol G P x.1 ∪ missingCol G P y.1 ∪
          usedSpokes x ∪ usedSpokes y := by
        intro z hz
        simp only [L, Sym2.lift_mk, Finset.mem_union, Finset.mem_sdiff]
        tauto
      calc (outVerts P).card
          ≤ (L s(x, y) ∪ missingCol G P x.1 ∪ missingCol G P y.1 ∪ usedSpokes x ∪ usedSpokes y).card :=
            Finset.card_le_card h1
        _ ≤ (L s(x, y) ∪ missingCol G P x.1 ∪ missingCol G P y.1 ∪ usedSpokes x).card + (usedSpokes y).card :=
            Finset.card_union_le _ _
        _ ≤ (L s(x, y) ∪ missingCol G P x.1 ∪ missingCol G P y.1).card + (usedSpokes x).card + (usedSpokes y).card := by
            have := Finset.card_union_le (L s(x, y) ∪ missingCol G P x.1 ∪ missingCol G P y.1) (usedSpokes x); omega
        _ ≤ (L s(x, y) ∪ missingCol G P x.1).card + (missingCol G P y.1).card + (usedSpokes x).card + (usedSpokes y).card := by
            have := Finset.card_union_le (L s(x, y) ∪ missingCol G P x.1) (missingCol G P y.1); omega
        _ ≤ (L s(x, y)).card + (missingCol G P x.1).card + (missingCol G P y.1).card +
            (usedSpokes x).card + (usedSpokes y).card := by
            have := Finset.card_union_le (L s(x, y)) (missingCol G P x.1); omega
    have hDx := missingCol_card_le_maxMissingCol G P x.2
    have hDy := missingCol_card_le_maxMissingCol G P y.2
    have hux := husedSpokes_card x
    have huy := husedSpokes_card y
    dsimp only [t, m, c, p] at hux huy
    omega
  obtain ⟨f_root, hf_mem, hf_prop⟩ := exists_listEdgeColoring_complete L hL_card
  -- Build root triangles `𝒯_root` indexed by `cliqueEdgeFinset (Finset.univ : Finset {v // v ∈ P})`.
  let rootEdges : Finset (Sym2 {v : V // v ∈ P}) := cliqueEdgeFinset Finset.univ
  have hrootEdges_card : rootEdges.card = p.choose 2 := by
    rw [cliqueEdgeFinset_card, Finset.card_univ, Fintype.card_coe]
  let mkRootTri (e : Sym2 {v : V // v ∈ P}) : Finset V :=
    match f_root e with
    | some z => insert z (e.toFinset.image Subtype.val)
    | none => ∅
  let 𝒯_root : Finset (Finset V) := rootEdges.image mkRootTri
  have hroot_spec : ∀ e ∈ rootEdges, ∃ z : V, f_root e = some z ∧ z ∈ L e ∧
      mkRootTri e = insert z (e.toFinset.image Subtype.val) ∧
      z ∉ P ∧
      (∀ x ∈ e, G.Adj x.1 z ∧ s(x.1, z) ∉ 𝒯_out.biUnion cliqueEdgeFinset) ∧
      G.IsClique (mkRootTri e : Set V) ∧ (mkRootTri e).card = 3 := by
    intro e he
    rw [mem_cliqueEdgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      rw [edgeInClique_mk] at he
      obtain ⟨hxy, _, _⟩ := he
      obtain ⟨z, hzL, hfz⟩ := hf_mem x y hxy
      have hzL' : z ∈ outVerts P ∧ z ∉ missingCol G P x.1 ∧ z ∉ missingCol G P y.1 ∧
          z ∉ usedSpokes x ∧ z ∉ usedSpokes y := by
        simpa [L, Sym2.lift_mk, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc] using hzL
      have hzO : z ∉ P := mem_outVerts.mp hzL'.1
      have hxz : G.Adj x.1 z := by
        by_contra hn; exact hzL'.2.1 (Finset.mem_filter.mpr ⟨hzL'.1, hn⟩)
      have hyz : G.Adj y.1 z := by
        by_contra hn; exact hzL'.2.2.1 (Finset.mem_filter.mpr ⟨hzL'.1, hn⟩)
      have hxyG : G.Adj x.1 y.1 := hP x.2 y.2 (fun h => hxy (Subtype.ext h))
      have hset : mkRootTri s(x, y) = {z, x.1, y.1} := by
        simp only [mkRootTri, hfz, Sym2.toFinset_mk_eq]
        ext w; simp
      have hcl : G.IsClique (mkRootTri s(x, y) : Set V) := by
        rw [hset]
        intro a ha b hb hne
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact hxz.symm
        · exact hyz.symm
        · exact hxz
        · exact (hne rfl).elim
        · exact hxyG
        · exact hyz
        · exact hxyG.symm
        · exact (hne rfl).elim
      have hcard : (mkRootTri s(x, y)).card = 3 := by
        rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hxyG.ne]
        · simp [hxz.ne.symm, hyz.ne.symm]
      refine ⟨z, hfz, hzL, by simp [mkRootTri, hfz], hzO, ?_, hcl, hcard⟩
      intro w hw
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · refine ⟨hxz, fun hmem => hzL'.2.2.2.1 ?_⟩
        rcases Finset.mem_biUnion.mp hmem with ⟨T, hT, heT⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzO, T, hT, heT⟩
      · refine ⟨hyz, fun hmem => hzL'.2.2.2.2 ?_⟩
        rcases Finset.mem_biUnion.mp hmem with ⟨T, hT, heT⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzO, T, hT, heT⟩
  have h𝒯_root_inj : Set.InjOn mkRootTri (rootEdges : Set _) := by
    intro e₁ h₁ e₂ h₂ heq
    obtain ⟨z₁, _, _, hmk₁, hz₁O, _, _, _⟩ := hroot_spec e₁ h₁
    obtain ⟨z₂, _, _, hmk₂, hz₂O, _, _, _⟩ := hroot_spec e₂ h₂
    have hPpart : e₁.toFinset = e₂.toFinset := by
      ext x
      have hiff : x.1 ∈ mkRootTri e₁ ↔ x.1 ∈ mkRootTri e₂ := by rw [heq]
      rw [hmk₁, hmk₂] at hiff
      have hne1 : x.1 ≠ z₁ := fun h => hz₁O (h ▸ x.2)
      have hne2 : x.1 ≠ z₂ := fun h => hz₂O (h ▸ x.2)
      simp only [Finset.mem_insert, hne1, hne2, false_or, Finset.mem_image,
        Subtype.val_injective.eq_iff, exists_eq_right] at hiff
      exact hiff
    rw [Finset.mem_coe, mem_cliqueEdgeFinset] at h₁ h₂
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        rw [edgeInClique_mk] at h₁ h₂
        have hx : x₁ ∈ s(x₂, y₂) := by
          have : x₁ ∈ s(x₁, y₁).toFinset := by simp
          rw [hPpart] at this; simpa using this
        have hy : y₁ ∈ s(x₂, y₂) := by
          have : y₁ ∈ s(x₁, y₁).toFinset := by simp
          rw [hPpart] at this; simpa using this
        simp only [Sym2.mem_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (h₁.1 rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (h₁.1 rfl).elim
  have h𝒯_root_card : 𝒯_root.card = p.choose 2 := by
    rw [Finset.card_image_of_injOn h𝒯_root_inj, hrootEdges_card]
  have h𝒯_root_disj : (𝒯_root : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset := by
    intro T₁ hT₁ T₂ hT₂ hneT
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp hT₁ with ⟨e₁, h₁, rfl⟩
    rcases Finset.mem_image.mp hT₂ with ⟨e₂, h₂, rfl⟩
    obtain ⟨z₁, hf₁, _, hmk₁, hz₁O, _, _, _⟩ := hroot_spec e₁ h₁
    obtain ⟨z₂, hf₂, _, hmk₂, hz₂O, _, _, _⟩ := hroot_spec e₂ h₂
    rw [mem_cliqueEdgeFinset] at he₁ he₂
    induction e using Sym2.ind with
    | _ a b =>
      rw [edgeInClique_mk] at he₁ he₂
      obtain ⟨hab, ha₁, hb₁⟩ := he₁
      obtain ⟨_, ha₂, hb₂⟩ := he₂
      rw [hmk₁] at ha₁ hb₁; rw [hmk₂] at ha₂ hb₂
      have hmemP : ∀ (z : V) (hzO : z ∉ P) (e' : Sym2 {v : V // v ∈ P}) (w : V),
          w ∈ insert z (e'.toFinset.image Subtype.val) → (hw : w ∈ P) →
          (⟨w, hw⟩ : {v : V // v ∈ P}) ∈ e' := by
        intro z hzO e' w hw hwP
        rcases Finset.mem_insert.mp hw with rfl | h
        · exact (hzO hwP).elim
        · rcases Finset.mem_image.mp h with ⟨u, hu, rfl⟩
          exact Sym2.mem_toFinset.mp hu
      have hmemO : ∀ (z : V) (e' : Sym2 {v : V // v ∈ P}) (w : V),
          w ∈ insert z (e'.toFinset.image Subtype.val) → w ∉ P → w = z := by
        intro z e' w hw hwO
        rcases Finset.mem_insert.mp hw with rfl | h
        · rfl
        · rcases Finset.mem_image.mp h with ⟨u, _, rfl⟩
          exact (hwO u.2).elim
      by_cases haP : a ∈ P
      · by_cases hbP : b ∈ P
        · have ha_e₁ := hmemP z₁ hz₁O e₁ a ha₁ haP
          have hb_e₁ := hmemP z₁ hz₁O e₁ b hb₁ hbP
          have ha_e₂ := hmemP z₂ hz₂O e₂ a ha₂ haP
          have hb_e₂ := hmemP z₂ hz₂O e₂ b hb₂ hbP
          have hne_ab : (⟨a, haP⟩ : {v : V // v ∈ P}) ≠ ⟨b, hbP⟩ :=
            fun h => hab (congrArg Subtype.val h)
          have h1eq : e₁ = s(⟨a, haP⟩, ⟨b, hbP⟩) := by
            induction e₁ using Sym2.ind with
            | _ x y =>
              simp only [Sym2.mem_iff] at ha_e₁ hb_e₁
              rcases ha_e₁ with rfl | rfl <;> rcases hb_e₁ with h | h
              · exact (hne_ab h.symm).elim
              · subst h; rfl
              · subst h; exact Sym2.eq_swap
              · exact (hne_ab h.symm).elim
          have h2eq : e₂ = s(⟨a, haP⟩, ⟨b, hbP⟩) := by
            induction e₂ using Sym2.ind with
            | _ x y =>
              simp only [Sym2.mem_iff] at ha_e₂ hb_e₂
              rcases ha_e₂ with rfl | rfl <;> rcases hb_e₂ with h | h
              · exact (hne_ab h.symm).elim
              · subst h; rfl
              · subst h; exact Sym2.eq_swap
              · exact (hne_ab h.symm).elim
          exact hneT (by rw [h1eq, h2eq])
        · have hz1 : b = z₁ := hmemO z₁ e₁ b hb₁ hbP
          have hz2 : b = z₂ := hmemO z₂ e₂ b hb₂ hbP
          subst hz1; subst hz2
          have ha_e₁ := hmemP b hz₁O e₁ a ha₁ haP
          have ha_e₂ := hmemP b hz₁O e₂ a ha₂ haP
          induction e₁ using Sym2.ind with
          | _ x₁ y₁ =>
            induction e₂ using Sym2.ind with
            | _ x₂ y₂ =>
              have he₁₂ : s(x₁, y₁) = s(x₂, y₂) := by
                simp only [Sym2.mem_iff] at ha_e₁ ha_e₂
                rcases ha_e₁ with h1 | h1 <;> rcases ha_e₂ with h2 | h2
                · rw [← h1] at hf₁; rw [← h2] at hf₂
                  rw [← h1, ← h2, hf_prop ⟨a, haP⟩ y₁ y₂ b hf₁ hf₂]
                · rw [← h1] at hf₁; rw [Sym2.eq_swap, ← h2] at hf₂
                  rw [← h1, ← h2, hf_prop ⟨a, haP⟩ y₁ x₂ b hf₁ hf₂]; exact Sym2.eq_swap
                · rw [Sym2.eq_swap, ← h1] at hf₁; rw [← h2] at hf₂
                  rw [← h1, ← h2, hf_prop ⟨a, haP⟩ x₁ y₂ b hf₁ hf₂]; exact Sym2.eq_swap
                · rw [Sym2.eq_swap, ← h1] at hf₁; rw [Sym2.eq_swap, ← h2] at hf₂
                  rw [← h1, ← h2, hf_prop ⟨a, haP⟩ x₁ x₂ b hf₁ hf₂]
              exact hneT (by rw [he₁₂])
      · have hz1 : a = z₁ := hmemO z₁ e₁ a ha₁ haP
        have hz2 : a = z₂ := hmemO z₂ e₂ a ha₂ haP
        subst hz1; subst hz2
        have hbP : b ∈ P := by
          by_contra hbO
          exact hab (hmemO a e₁ b hb₁ hbO).symm
        have hb_e₁ := hmemP a hz₁O e₁ b hb₁ hbP
        have hb_e₂ := hmemP a hz₁O e₂ b hb₂ hbP
        induction e₁ using Sym2.ind with
        | _ x₁ y₁ =>
          induction e₂ using Sym2.ind with
          | _ x₂ y₂ =>
            have he₁₂ : s(x₁, y₁) = s(x₂, y₂) := by
              simp only [Sym2.mem_iff] at hb_e₁ hb_e₂
              rcases hb_e₁ with h1 | h1 <;> rcases hb_e₂ with h2 | h2
              · rw [← h1] at hf₁; rw [← h2] at hf₂
                rw [← h1, ← h2, hf_prop ⟨b, hbP⟩ y₁ y₂ a hf₁ hf₂]
              · rw [← h1] at hf₁; rw [Sym2.eq_swap, ← h2] at hf₂
                rw [← h1, ← h2, hf_prop ⟨b, hbP⟩ y₁ x₂ a hf₁ hf₂]; exact Sym2.eq_swap
              · rw [Sym2.eq_swap, ← h1] at hf₁; rw [← h2] at hf₂
                rw [← h1, ← h2, hf_prop ⟨b, hbP⟩ x₁ y₂ a hf₁ hf₂]; exact Sym2.eq_swap
              · rw [Sym2.eq_swap, ← h1] at hf₁; rw [Sym2.eq_swap, ← h2] at hf₂
                rw [← h1, ← h2, hf_prop ⟨b, hbP⟩ x₁ x₂ a hf₁ hf₂]
            exact hneT (by rw [he₁₂])
  -- Cross disjointness between `𝒯_out` and `𝒯_root`.
  have hcross_edge_disj : ∀ T₁ ∈ 𝒯_out, ∀ T₂ ∈ 𝒯_root,
      Disjoint (cliqueEdgeFinset T₁) (cliqueEdgeFinset T₂) := by
    intro T₁ hT₁ T₂ hT₂
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp hT₁ with ⟨⟨i, e₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp hT₂ with ⟨e₂, h₂, rfl⟩
    obtain ⟨z, _, _, hmk₂, hzO, hall₂, _, _⟩ := hroot_spec e₂ h₂
    rw [mem_cliqueEdgeFinset] at he₁ he₂
    induction e using Sym2.ind with
    | _ a b =>
      rw [edgeInClique_mk] at he₁ he₂
      obtain ⟨hab, ha₁, hb₁⟩ := he₁
      obtain ⟨_, ha₂, hb₂⟩ := he₂
      rw [hmk₂] at ha₂ hb₂
      have hnot_both_P : ¬ (a ∈ P ∧ b ∈ P) := by
        rintro ⟨haP, hbP⟩
        have h1 : a = hostOf i := by
          rcases Finset.mem_insert.mp ha₁ with rfl | h
          · rfl
          · rcases Finset.mem_image.mp h with ⟨u, _, rfl⟩; exact (u.2 haP).elim
        have h2 : b = hostOf i := by
          rcases Finset.mem_insert.mp hb₁ with rfl | h
          · rfl
          · rcases Finset.mem_image.mp h with ⟨u, _, rfl⟩; exact (u.2 hbP).elim
        exact hab (h1.trans h2.symm)
      have hnot_both_O : ¬ (a ∉ P ∧ b ∉ P) := by
        rintro ⟨haO, hbO⟩
        have h1 : a = z := by
          rcases Finset.mem_insert.mp ha₂ with rfl | h
          · rfl
          · rcases Finset.mem_image.mp h with ⟨x, _, rfl⟩; exact (haO x.2).elim
        have h2 : b = z := by
          rcases Finset.mem_insert.mp hb₂ with rfl | h
          · rfl
          · rcases Finset.mem_image.mp h with ⟨x, _, rfl⟩; exact (hbO x.2).elim
        exact hab (h1.trans h2.symm)
      by_cases haP : a ∈ P
      · have hbO : b ∉ P := fun hbP => hnot_both_P ⟨haP, hbP⟩
        have hbz : b = z := by
          rcases Finset.mem_insert.mp hb₂ with rfl | h
          · rfl
          · rcases Finset.mem_image.mp h with ⟨x, _, rfl⟩; exact (hbO x.2).elim
        subst hbz
        have ha_e₂ : ⟨a, haP⟩ ∈ e₂ := by
          rcases Finset.mem_insert.mp ha₂ with rfl | h
          · exact (hzO haP).elim
          · rcases Finset.mem_image.mp h with ⟨x, hx, rfl⟩; exact Sym2.mem_toFinset.mp hx
        exact (hall₂ ⟨a, haP⟩ ha_e₂).2 (Finset.mem_biUnion.mpr
          ⟨mkOutTri i e₁, hT₁, mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hab, ha₁, hb₁⟩)⟩)
      · have hbP : b ∈ P := by by_contra hbO; exact hnot_both_O ⟨haP, hbO⟩
        have haz : a = z := by
          rcases Finset.mem_insert.mp ha₂ with rfl | h
          · rfl
          · rcases Finset.mem_image.mp h with ⟨x, _, rfl⟩; exact (haP x.2).elim
        subst haz
        have hb_e₂ : ⟨b, hbP⟩ ∈ e₂ := by
          rcases Finset.mem_insert.mp hb₂ with rfl | h
          · exact (hab rfl).elim
          · rcases Finset.mem_image.mp h with ⟨x, hx, rfl⟩; exact Sym2.mem_toFinset.mp hx
        have hmem : s(b, a) ∈ cliqueEdgeFinset (mkOutTri i e₁) := by
          rw [Sym2.eq_swap]; exact mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hab, ha₁, hb₁⟩)
        exact (hall₂ ⟨b, hbP⟩ hb_e₂).2 (Finset.mem_biUnion.mpr ⟨mkOutTri i e₁, hT₁, hmem⟩)
  have h𝒯_sets_disj : Disjoint 𝒯_out 𝒯_root := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    have hdisj := hcross_edge_disj T h1 T h2
    have hcard3 : T.card = 3 := by
      rcases Finset.mem_image.mp h1 with ⟨⟨i, e⟩, he, rfl⟩
      exact (hmkOutTri_props i e (Finset.mem_sigma.mp he).2).2.1
    have hpos : 0 < (cliqueEdgeFinset T).card := by
      rw [cliqueEdgeFinset_card, hcard3]; decide
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact Finset.disjoint_left.mp hdisj he he
  -- Step 7: Combine into `𝒯 = 𝒯_out ∪ 𝒯_root` and apply `cpLe_three_add_two_mul_le_of_triangles`.
  let 𝒯 := 𝒯_out ∪ 𝒯_root
  have h𝒯_card : 𝒯.card = retained k₀ + p.choose 2 := by
    rw [Finset.card_union_of_disjoint h𝒯_sets_disj, h𝒯_out_card, h𝒯_root_card]
  have h𝒯_cliques : ∀ T ∈ 𝒯, G.IsClique (T : Set V) := by
    intro T hT
    rcases Finset.mem_union.mp hT with h | h
    · rcases Finset.mem_image.mp h with ⟨⟨i, e⟩, he, rfl⟩
      exact (hmkOutTri_props i e (Finset.mem_sigma.mp he).2).1
    · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩
      obtain ⟨_, _, _, _, _, _, hcl, _⟩ := hroot_spec e he
      exact hcl
  have h𝒯_card3 : ∀ T ∈ 𝒯, T.card = 3 := by
    intro T hT
    rcases Finset.mem_union.mp hT with h | h
    · rcases Finset.mem_image.mp h with ⟨⟨i, e⟩, he, rfl⟩
      exact (hmkOutTri_props i e (Finset.mem_sigma.mp he).2).2.1
    · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩
      obtain ⟨_, _, _, _, _, _, _, hcard⟩ := hroot_spec e he
      exact hcard
  have h𝒯_disj : (𝒯 : Set (Finset V)).PairwiseDisjoint cliqueEdgeFinset := by
    intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_union.mp hT₁ with h1 | h1 <;> rcases Finset.mem_union.mp hT₂ with h2 | h2
    · exact h𝒯_out_disj h1 h2 hne
    · exact hcross_edge_disj T₁ h1 T₂ h2
    · exact (hcross_edge_disj T₂ h2 T₁ h1).symm
    · exact h𝒯_root_disj h1 h2 hne
  have hcp := cpLe_three_add_two_mul_le_of_triangles 𝒯 h𝒯_cliques h𝒯_card3 h𝒯_disj
  rw [h𝒯_card] at hcp
  have hdecomp := edgeFinset_card_root_decomp G hP
  -- Cast everything to `ℝ` and conclude.
  have hcpR : (cpLe G 3 : ℝ) + 2 * (retained k₀ : ℝ) + 2 * (p.choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    exact_mod_cast (show cpLe G 3 + 2 * retained k₀ + 2 * p.choose 2 ≤ G.edgeFinset.card by omega)
  have hdecompR : (G.edgeFinset.card : ℝ) + (A : ℝ) =
      (p.choose 2 : ℝ) + (p * q : ℝ) + (m : ℝ) := by
    exact_mod_cast hdecomp
  have hretR : (retained k₀ : ℝ) + (dropped k₀ : ℝ) = (M_sel : ℝ) := by
    exact_mod_cast hret_add_drop k₀
  have hMselR : (p : ℝ) * (m : ℝ) ≤ (c : ℝ) * (M_sel : ℝ) := by
    exact_mod_cast hScol_avg
  have hdropR : (p : ℝ) * (dropped k₀ : ℝ) ≤ ((w - 1 : ℕ) : ℝ) * (A : ℝ) := by
    exact_mod_cast hdrop_k0
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hc_posR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hMsel_div : (p : ℝ) * (m : ℝ) / (c : ℝ) ≤ (M_sel : ℝ) := (div_le_iff₀ hc_posR).mpr (by linarith)
  have hdrop_div : (dropped k₀ : ℝ) ≤ ((w - 1 : ℕ) : ℝ) * (A : ℝ) / (p : ℝ) :=
    (le_div_iff₀ hp_posR).mpr (by linarith)
  have hf_lower : (p : ℝ) * (m : ℝ) / (c : ℝ) - ((w - 1 : ℕ) : ℝ) * (A : ℝ) / (p : ℝ) ≤
      (retained k₀ : ℝ) := by linarith
  have hfinal_eq :
      (p * q : ℝ) - (p.choose 2 : ℝ) + (m : ℝ) - (A : ℝ) -
        2 * ((p : ℝ) * (m : ℝ) / (c : ℝ) - ((w - 1 : ℕ) : ℝ) * (A : ℝ) / (p : ℝ)) =
      (p * q : ℝ) - (p.choose 2 : ℝ) +
        (1 - 2 * (p : ℝ) / (c : ℝ)) * (m : ℝ) -
        (1 - 2 * ((w - 1 : ℕ) : ℝ) / (p : ℝ)) * (A : ℝ) := by
    ring
  have hc_cast : (c : ℝ) = max (P.card : ℝ) ((outMaxDeg G P : ℝ) + 1) := by
    dsimp [c]; push_cast; rfl
  rw [← hc_cast]
  change (cpLe G 3 : ℝ) ≤ (p * q : ℝ) - (p.choose 2 : ℝ) +
    (1 - 2 * (p : ℝ) / (c : ℝ)) * (m : ℝ) -
    (1 - 2 * ((w - 1 : ℕ) : ℝ) / (p : ℝ)) * (A : ℝ)
  linarith

/-- **Strict Terminal Bound (`cor:strict-terminal-bound` adapted to `39p/20`):**
If `c ≤ 39p/20` and `2(w - 1) ≤ p/2` in `terminal_construction`, then
`cpLe G 3 ≤ p * q - C(p, 2) - m / 39 - A / 2`. -/
lemma strict_terminal_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsChordal G) (P : Finset V) (hP : G.IsClique (P : Set V)) (hp : 1 ≤ P.card)
    (hhost : 2 * maxMissingCol G P +
        4 * ((outEdgeCount G P + max P.card (outMaxDeg G P + 1) - 1) /
          max P.card (outMaxDeg G P + 1)) +
        (P.card - 2) + (P.card + 1) / 2 ≤ (outVerts P).card)
    (hc_le : (max P.card (outMaxDeg G P + 1) : ℝ) ≤ (39 / 20 : ℝ) * (P.card : ℝ))
    (hw_le : 2 * ((outCliqueNum G P - 1 : ℕ) : ℝ) ≤ (P.card : ℝ) / 2) :
    (cpLe G 3 : ℝ) ≤
      (P.card * (outVerts P).card : ℝ) - (P.card.choose 2 : ℝ) -
      (outEdgeCount G P : ℝ) / 39 - (missingIncidences G P : ℝ) / 2 := by
  have hbase := terminal_construction hG P hP hp hhost
  set p : ℝ := (P.card : ℝ)
  set c : ℝ := (max P.card (outMaxDeg G P + 1) : ℝ)
  set m : ℝ := (outEdgeCount G P : ℝ)
  set A : ℝ := (missingIncidences G P : ℝ)
  set w1 : ℝ := ((outCliqueNum G P - 1 : ℕ) : ℝ)
  have hp_pos : 0 < p := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := lt_of_lt_of_le hp_pos (le_max_left _ _)
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  have hA_nonneg : 0 ≤ A := Nat.cast_nonneg _
  have hcoeff_m : 1 - 2 * p / c ≤ -(1 / 39 : ℝ) := by
    have h1 : (40 / 39 : ℝ) ≤ 2 * p / c := by
      rw [le_div_iff₀ hc_pos]; linarith
    linarith
  have hcoeff_A : (1 / 2 : ℝ) ≤ 1 - 2 * w1 / p := by
    have h1 : 2 * w1 / p ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hp_pos]; linarith
    linarith
  have hm_term : (1 - 2 * p / c) * m ≤ -(1 / 39 : ℝ) * m :=
    mul_le_mul_of_nonneg_right hcoeff_m hm_nonneg
  have hA_term : (1 / 2 : ℝ) * A ≤ (1 - 2 * w1 / p) * A :=
    mul_le_mul_of_nonneg_right hcoeff_A hA_nonneg
  linarith

end TerminalConstruction

/-! ### Part 3: Nonadjacency Degree Bound and Strict Root Regularization -/

section Regularization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Nonadjacency Lemma (`lem:nonadjacency`):**
If `u ∈ V(H)` is nonadjacent to some `x ∈ P` in a chordal graph `G`, then
`d_H(u) + 2 ≤ D + w` (i.e. `d_H(u) ≤ D + w - 2`). -/
lemma nonadjacency_deg_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsChordal G) (P : Finset V) (u : {v : V // v ∉ P}) {x : V} (hx : x ∈ P)
    (hnadj : ¬ G.Adj x u.1) :
    (outGraph G P).degree u + 2 ≤ maxMissingCol G P + outCliqueNum G P := by
  classical
  let H := outGraph G P
  let N_u := H.neighborFinset u
  let N_in := N_u.filter (fun v => G.Adj x v.1)
  let N_out := N_u.filter (fun v => ¬ G.Adj x v.1)
  have hdeg_split : H.degree u = N_in.card + N_out.card := by
    rw [← H.card_neighborFinset_eq_degree]
    have hd : Disjoint N_in N_out := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext v
    simp only [Finset.mem_union, Finset.mem_filter, N_in, N_out]; tauto
  -- `insert u N_in` is a clique in `H` since common neighbors of nonadjacent `x, u` form a clique.
  have hcl : (outGraph G P).IsClique (((insert u N_in : Finset _) : Set {v : V // v ∉ P})) := by
    have hux_ne : u.1 ≠ x := fun h => u.2 (h ▸ hx)
    have hux_nadj : ¬ G.Adj u.1 x := fun h => hnadj h.symm
    have hcommon := hG.isClique_commonNeighbors hux_ne hux_nadj
    intro a ha b hb hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter,
      H.mem_neighborFinset, N_in, N_u] at ha hb
    rcases ha with rfl | ⟨hau, hax⟩
    · rcases hb with rfl | ⟨hbu, _⟩
      · exact (hne rfl).elim
      · exact hbu
    · rcases hb with rfl | ⟨hbu, hbx⟩
      · exact hau.symm
      · exact hcommon ⟨hau, hax⟩ ⟨hbu, hbx⟩ (fun h => hne (Subtype.ext h))
  have hu_notin : u ∉ N_in := by
    simp only [Finset.mem_filter, H.mem_neighborFinset, N_in, N_u]
    intro h; exact H.loopless.irrefl u h.1
  have hNin_bound : N_in.card + 1 ≤ outCliqueNum G P := by
    have h := card_le_outCliqueNum G P (insert u N_in) hcl
    rwa [Finset.card_insert_of_notMem hu_notin] at h
  -- `insert u.1 (N_out.image Subtype.val) ⊆ missingCol G P x`.
  have hNout_sub : insert u.1 (N_out.image Subtype.val) ⊆ missingCol G P x := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact Finset.mem_filter.mpr ⟨mem_outVerts.mpr u.2, hnadj⟩
    · rcases Finset.mem_image.mp hv' with ⟨w, hw, rfl⟩
      exact Finset.mem_filter.mpr ⟨mem_outVerts.mpr w.2, (Finset.mem_filter.mp hw).2⟩
  have hu_notout : u.1 ∉ N_out.image Subtype.val := by
    intro h
    rcases Finset.mem_image.mp h with ⟨w, hw, hwu⟩
    have : w = u := Subtype.ext hwu
    subst this
    exact H.loopless.irrefl w ((H.mem_neighborFinset w w).mp (Finset.mem_filter.mp hw).1)
  have hNout_bound : N_out.card + 1 ≤ maxMissingCol G P := by
    calc N_out.card + 1
        = (N_out.image Subtype.val).card + 1 := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective]
      _ = (insert u.1 (N_out.image Subtype.val)).card := by
          rw [Finset.card_insert_of_notMem hu_notout]
      _ ≤ (missingCol G P x).card := Finset.card_le_card hNout_sub
      _ ≤ maxMissingCol G P := missingCol_card_le_maxMissingCol G P hx
  change H.degree u + 2 ≤ maxMissingCol G P + outCliqueNum G P
  omega

/-- Deleting one vertex `u` from `H = outGraph G P` (i.e. promoting `u` into `P`) reduces
`outEdgeCount` by exactly `(outGraph G P).degree u`. -/
lemma outEdgeCount_insert (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (u : {v : V // v ∉ P}) :
    outEdgeCount G (insert u.1 P) + (outGraph G P).degree u = outEdgeCount G P := by
  classical
  let H := outGraph G P
  let H' := outGraph G (insert u.1 P)
  let E_keep := H.edgeFinset.filter (fun e => u ∉ e)
  let E_inc := H.edgeFinset.filter (fun e => u ∈ e)
  have hsplit : E_keep.card + E_inc.card = H.edgeFinset.card := by
    have hd : Disjoint E_keep E_inc := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, E_keep, E_inc]; tauto
  have hkeep_eq : outEdgeCount G (insert u.1 P) = E_keep.card := by
    unfold outEdgeCount
    let lift : {v : V // v ∉ insert u.1 P} → {v : V // v ∉ P} :=
      fun x => ⟨x.1, fun h => x.2 (Finset.mem_insert_of_mem h)⟩
    have hlift_inj : Function.Injective lift :=
      fun a b h => Subtype.ext (congrArg (Subtype.val : {v : V // v ∉ P} → V) h)
    refine Finset.card_bij (fun e _ => e.map lift) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a.1 b.1 := H'.mem_edgeFinset.mp he
        change s(lift a, lift b) ∈ E_keep
        refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hadj, ?_⟩
        simp only [Sym2.mem_iff, not_or]
        exact ⟨fun h => a.2 (by rw [← congrArg Subtype.val h]; exact Finset.mem_insert_self _ _),
               fun h => b.2 (by rw [← congrArg Subtype.val h]; exact Finset.mem_insert_self _ _)⟩
    · intro e₁ _ e₂ _ h; exact Sym2.map.injective hlift_inj h
    · intro e he
      obtain ⟨heH, hunot⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a.1 b.1 := H.mem_edgeFinset.mp heH
        have ha : a.1 ∉ insert u.1 P := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hunot (by simp [Subtype.ext h]), a.2⟩
        have hb : b.1 ∉ insert u.1 P := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hunot (by simp [Subtype.ext h]), b.2⟩
        exact ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), H'.mem_edgeFinset.mpr hadj, by simp [lift]⟩
  have hinc_eq : E_inc.card = H.degree u := by
    rw [← H.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun v _ => s(u, v)) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr ((H.mem_neighborFinset u v).mp hv), by simp⟩
    · intro v₁ _ v₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      obtain ⟨heH, huin⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : H.Adj a b := H.mem_edgeFinset.mp heH
        simp only [Sym2.mem_iff] at huin
        rcases huin with hua | hub
        · rw [← hua] at hadj ⊢
          exact ⟨b, (H.mem_neighborFinset u b).mpr hadj, rfl⟩
        · rw [← hub] at hadj ⊢
          exact ⟨a, (H.mem_neighborFinset u a).mpr hadj.symm, Sym2.eq_swap⟩
  change outEdgeCount G (insert u.1 P) + H.degree u = H.edgeFinset.card
  omega

/-- Missing column of a newly promoted vertex `u` in `insert u.1 P`. -/
lemma missingCol_insert_self (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (u : {v : V // v ∉ P}) :
    (missingCol G (insert u.1 P) u.1).card + (outGraph G P).degree u + 1 = (outVerts P).card := by
  classical
  let H := outGraph G P
  have hsub : outVerts (insert u.1 P) = (outVerts P).erase u.1 := by
    ext v; simp [outVerts]
  have hu_mem : u.1 ∈ outVerts P := mem_outVerts.mpr u.2
  have hcard_out : (outVerts (insert u.1 P)).card + 1 = (outVerts P).card := by
    rw [hsub, Finset.card_erase_add_one hu_mem]
  let adjSet := (outVerts (insert u.1 P)).filter (fun v => G.Adj u.1 v)
  have hsplit : (missingCol G (insert u.1 P) u.1).card + adjSet.card =
      (outVerts (insert u.1 P)).card := by
    have hd : Disjoint (missingCol G (insert u.1 P) u.1) adjSet := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext v
    simp only [Finset.mem_union, Finset.mem_filter, missingCol, adjSet]; tauto
  have hadj_eq : adjSet.card = H.degree u := by
    rw [← H.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      have hadj : G.Adj u.1 w.1 := (H.mem_neighborFinset u w).mp hw
      refine Finset.mem_filter.mpr ⟨mem_outVerts.mpr ?_, hadj⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨hadj.ne.symm, w.2⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro v hv
      obtain ⟨hvO, hadj⟩ := Finset.mem_filter.mp hv
      have hvnotP : v ∉ P := fun h => (mem_outVerts.mp hvO) (Finset.mem_insert_of_mem h)
      exact ⟨⟨v, hvnotP⟩, (H.mem_neighborFinset u ⟨v, hvnotP⟩).mpr hadj, rfl⟩
  change (missingCol G (insert u.1 P) u.1).card + H.degree u + 1 = (outVerts P).card
  omega

set_option maxHeartbeats 800000 in
/-- **Strict Root Regularization (`lem:root-regularization` with promotion threshold `19/10`):**
If `P` is a clique in a chordal graph `G` with `p ≥ 256`, `|q - 2p| ≤ p/64`, and
`m + A ≤ p^2 / 65536`, then `G` contains a clique `P'` satisfying
`cpLe G 3 ≤ p' * q' - C(p', 2) - m' / 39 - A' / 2`. -/
theorem strict_root_regularization {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsChordal G) (P : Finset V) (hP : G.IsClique (P : Set V))
    (hp256 : 256 ≤ P.card)
    (hq_range : |((outVerts P).card : ℝ) - 2 * (P.card : ℝ)| ≤ (P.card : ℝ) / 64)
    (hmA_le : (outEdgeCount G P : ℝ) + (missingIncidences G P : ℝ) ≤
      (P.card : ℝ) ^ 2 / 65536) :
    ∃ P' : Finset V, G.IsClique (P' : Set V) ∧
      (cpLe G 3 : ℝ) ≤
        (P'.card * (outVerts P').card : ℝ) - (P'.card.choose 2 : ℝ) -
        (outEdgeCount G P' : ℝ) / 39 - (missingIncidences G P' : ℝ) / 2 := by
  classical
  let p := P.card
  let q := (outVerts P).card
  let m := outEdgeCount G P
  let A := missingIncidences G P
  have hp_pos : 0 < p := by omega
  have hpR_ge : (256 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp256
  have hq_lo : (127 / 64 : ℝ) * (p : ℝ) ≤ (q : ℝ) := by
    have := (abs_le.mp hq_range).1; linarith
  have hq_hi : (q : ℝ) ≤ (129 / 64 : ℝ) * (p : ℝ) := by
    have := (abs_le.mp hq_range).2; linarith
  -- Step 1: Demote root vertices with missing column `> p / 64`.
  let R := P.filter (fun x => p < 64 * (missingCol G P x).card)
  let P₀ := P \ R
  let r := R.card
  let p₀ := P₀.card
  let q₀ := (outVerts P₀).card
  let m₀ := outEdgeCount G P₀
  let w₀ := outCliqueNum G P₀
  have hR_sub : R ⊆ P := Finset.filter_subset _ _
  have hP₀_sub : P₀ ⊆ P := Finset.sdiff_subset
  have hP₀_cl : G.IsClique (P₀ : Set V) := Set.Pairwise.mono (Finset.coe_subset.mpr hP₀_sub) hP
  have hp₀_eq : p₀ + r = p := by
    change (P \ R).card + R.card = P.card
    exact Finset.card_sdiff_add_card_eq_card hR_sub
  have hq₀_eq : q₀ = q + r := by
    have h1 := card_outVerts P
    have h2 := card_outVerts P₀
    have hple : p ≤ Fintype.card V := Finset.card_le_univ P
    omega
  have hr_nat : r * p ≤ 64 * A := by
    calc r * p = ∑ _x ∈ R, p := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, 64 * (missingCol G P x).card := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have := (Finset.mem_filter.mp hx).2; omega
      _ = 64 * ∑ x ∈ R, (missingCol G P x).card := by rw [← Finset.mul_sum]
      _ ≤ 64 * A := Nat.mul_le_mul_left 64 (Finset.sum_le_sum_of_subset hR_sub)
  have hrR : (r : ℝ) ≤ (p : ℝ) / 1024 := by
    have h1 : (r : ℝ) * (p : ℝ) ≤ 64 * (A : ℝ) := by exact_mod_cast hr_nat
    have hA_le : (A : ℝ) ≤ (p : ℝ) ^ 2 / 65536 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
    nlinarith
  have hp₀R_ge : (1023 / 1024 : ℝ) * (p : ℝ) ≤ (p₀ : ℝ) := by
    have h : (p₀ : ℝ) + (r : ℝ) = (p : ℝ) := by exact_mod_cast hp₀_eq
    linarith
  have hp₀R_99 : (99 / 100 : ℝ) * (p : ℝ) ≤ (p₀ : ℝ) := by linarith
  have hp₀_ge250 : 250 ≤ p₀ := by
    have : (250 : ℝ) ≤ (p₀ : ℝ) := by linarith
    exact_mod_cast this
  have hq₀R_hi : (q₀ : ℝ) ≤ (2065 / 1024 : ℝ) * (p : ℝ) := by
    have h : (q₀ : ℝ) = (q : ℝ) + (r : ℝ) := by exact_mod_cast hq₀_eq
    linarith
  -- Missing columns of `P₀` are bounded by `p / 64` (since `P` is a clique).
  have hD₀_nat : 64 * maxMissingCol G P₀ ≤ p := by
    have hle : ∀ x ∈ P₀, 64 * (missingCol G P₀ x).card ≤ p := by
      intro x hx
      obtain ⟨hxP, hxnotR⟩ := Finset.mem_sdiff.mp hx
      have hsub : missingCol G P₀ x ⊆ missingCol G P x := by
        intro u hu
        obtain ⟨huO₀, hnadj⟩ := Finset.mem_filter.mp hu
        have huO : u ∈ outVerts P := by
          rw [mem_outVerts]
          intro huP
          have hne : x ≠ u := fun h => (mem_outVerts.mp huO₀) (h ▸ hx)
          exact hnadj (hP hxP huP hne)
        exact Finset.mem_filter.mpr ⟨huO, hnadj⟩
      have hcard_le := Finset.card_le_card hsub
      have hnot : ¬ (p < 64 * (missingCol G P x).card) := fun h =>
        hxnotR (Finset.mem_filter.mpr ⟨hxP, h⟩)
      omega
    have hsup : maxMissingCol G P₀ ≤ p / 64 := by
      unfold maxMissingCol
      apply Finset.sup_le
      intro x hx
      have := hle x hx; omega
    omega
  have hD₀R : (maxMissingCol G P₀ : ℝ) ≤ (p : ℝ) / 64 := by
    have : (64 : ℝ) * (maxMissingCol G P₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hD₀_nat
    linarith
  -- Bound `m₀ ≤ m + r * q + C(r, 2) < p^2 / 400`.
  have hm₀_nat : m₀ ≤ m + r * q + r.choose 2 := by
    -- Every edge in `outGraph G P₀` has endpoints in `outVerts P ∪ R`:
    -- either both in `outVerts P` (`≤ m`), one in `R` and one in `outVerts P` (`≤ r * q`),
    -- or both in `R` (`≤ C(r, 2)`).
    let E0 := (outGraph G P₀).edgeFinset
    let E_oo := E0.filter (fun e => ∀ v ∈ e, v.1 ∉ P)
    let E_rr := E0.filter (fun e => ∀ v ∈ e, v.1 ∈ R)
    let E_ro := E0.filter (fun e => (∃ v ∈ e, v.1 ∈ R) ∧ (∃ v ∈ e, v.1 ∉ P))
    have hpart : E0.card ≤ E_oo.card + E_ro.card + E_rr.card := by
      have hsub : E0 ⊆ (E_oo ∪ E_ro) ∪ E_rr := by
        intro e he
        simp only [Finset.mem_union, Finset.mem_filter, E_oo, E_ro, E_rr]
        have hmem_or : ∀ v : {v : V // v ∉ P₀}, v.1 ∈ R ∨ v.1 ∉ P := by
          intro v
          by_cases hvP : v.1 ∈ P
          · left
            by_contra hvR
            exact v.2 (Finset.mem_sdiff.mpr ⟨hvP, hvR⟩)
          · exact Or.inr hvP
        by_cases h1 : ∀ v ∈ e, v.1 ∉ P
        · exact Or.inl (Or.inl ⟨he, h1⟩)
        · push Not at h1
          rcases h1 with ⟨v₁, hv₁, hv₁P⟩
          have hv₁R : v₁.1 ∈ R := (hmem_or v₁).resolve_right (not_not.mpr hv₁P)
          by_cases h2 : ∀ v ∈ e, v.1 ∈ R
          · exact Or.inr ⟨he, h2⟩
          · push Not at h2
            rcases h2 with ⟨v₂, hv₂, hv₂R⟩
            have hv₂O : v₂.1 ∉ P := (hmem_or v₂).resolve_left hv₂R
            exact Or.inl (Or.inr ⟨he, ⟨v₁, hv₁, hv₁R⟩, ⟨v₂, hv₂, hv₂O⟩⟩)
      calc E0.card ≤ ((E_oo ∪ E_ro) ∪ E_rr).card := Finset.card_le_card hsub
        _ ≤ (E_oo ∪ E_ro).card + E_rr.card := Finset.card_union_le _ _
        _ ≤ E_oo.card + E_ro.card + E_rr.card := by
            have := Finset.card_union_le E_oo E_ro; omega
    have hoo_le : E_oo.card ≤ m := by
      unfold m outEdgeCount
      have hcard := Finset.card_le_card_of_injOn
        (s := E_oo)
        (f := fun e : Sym2 {v : V // v ∉ P₀} => e.map Subtype.val)
        (t := (outGraph G P).edgeFinset.image (fun e => e.map Subtype.val))
        ?_ ?_
      · calc E_oo.card ≤ ((outGraph G P).edgeFinset.image (fun e => e.map Subtype.val)).card := hcard
          _ ≤ (outGraph G P).edgeFinset.card := Finset.card_image_le
      · intro e he
        obtain ⟨he0, hall⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a.1 b.1 := (outGraph G P₀).mem_edgeFinset.mp he0
          have ha : a.1 ∉ P := hall a (by simp)
          have hb : b.1 ∉ P := hall b (by simp)
          exact Finset.mem_image.mpr ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩),
            (outGraph G P).mem_edgeFinset.mpr hadj, by simp⟩
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective Subtype.val_injective h
    have hrr_le : E_rr.card ≤ r.choose 2 := by
      rw [← cliqueEdgeFinset_card R]
      refine Finset.card_le_card_of_injOn (fun e => e.map Subtype.val) ?_ ?_
      · intro e he
        obtain ⟨he0, hall⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a.1 b.1 := (outGraph G P₀).mem_edgeFinset.mp he0
          change s(a.1, b.1) ∈ cliqueEdgeFinset R
          rw [mem_cliqueEdgeFinset, edgeInClique_mk]
          exact ⟨hadj.ne, hall a (by simp), hall b (by simp)⟩
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective Subtype.val_injective h
    have hro_le : E_ro.card ≤ r * q := by
      rw [← Finset.card_product]
      -- Inject `E_ro` into `R ×ˢ outVerts P` by picking the unique endpoint in `R` and the one in `outVerts P`.
      have hsub : E_ro.image (fun e => e.map Subtype.val) ⊆
          (R ×ˢ outVerts P).image (fun xu => s(xu.1, xu.2)) := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        obtain ⟨_, ⟨x, hx, hxR⟩, ⟨u, hu, huO⟩⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hx hu
          rcases hx with rfl | rfl <;> rcases hu with rfl | rfl
          · exact (huO (hR_sub hxR)).elim
          · exact Finset.mem_image.mpr ⟨(x.1, u.1), Finset.mem_product.mpr
              ⟨hxR, mem_outVerts.mpr huO⟩, rfl⟩
          · exact Finset.mem_image.mpr ⟨(x.1, u.1), Finset.mem_product.mpr
              ⟨hxR, mem_outVerts.mpr huO⟩, Sym2.eq_swap⟩
          · exact (huO (hR_sub hxR)).elim
      calc E_ro.card
          = (E_ro.image (fun e => e.map Subtype.val)).card := by
            rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
        _ ≤ ((R ×ˢ outVerts P).image (fun xu => s(xu.1, xu.2))).card := Finset.card_le_card hsub
        _ ≤ (R ×ˢ outVerts P).card := Finset.card_image_le
    change E0.card ≤ m + r * q + r.choose 2
    omega
  have hm₀R_lt : (m₀ : ℝ) < (p : ℝ) ^ 2 / 400 := by
    have h1 : (m₀ : ℝ) ≤ (m : ℝ) + (r : ℝ) * (q : ℝ) + (r.choose 2 : ℝ) := by
      exact_mod_cast hm₀_nat
    have hchoose : 2 * (r.choose 2 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : 2 * r.choose 2 ≤ r * r := by
        rw [Nat.choose_two_right]
        have : r * (r - 1) / 2 * 2 ≤ r * (r - 1) := Nat.div_mul_le_self _ _
        have : r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (Nat.sub_le r 1)
        omega
      have : (2 : ℝ) * (r.choose 2 : ℝ) ≤ (r : ℝ) * (r : ℝ) := by exact_mod_cast this
      linarith
    have hm_le : (m : ℝ) ≤ (p : ℝ) ^ 2 / 65536 := by
      have : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
      linarith
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
    have hrq : (r : ℝ) * (q : ℝ) ≤ ((p : ℝ) / 1024) * ((129 / 64 : ℝ) * (p : ℝ)) :=
      mul_le_mul hrR hq_hi hq_nonneg (by positivity)
    have hr2 : (r : ℝ) ^ 2 ≤ ((p : ℝ) / 1024) ^ 2 := by nlinarith
    nlinarith
  have hw₀R_lt : ((w₀ - 1 : ℕ) : ℝ) < (p : ℝ) / 10 := by
    have hch : w₀.choose 2 ≤ m₀ := outCliqueNum_choose_two_le G P₀
    have hsq : (w₀ - 1) * (w₀ - 1) ≤ 2 * m₀ := by
      have h1 : (w₀ - 1) * (w₀ - 1) ≤ w₀ * (w₀ - 1) := Nat.mul_le_mul_right _ (Nat.sub_le w₀ 1)
      have h2 : w₀ * (w₀ - 1) = 2 * w₀.choose 2 := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel']
        exact even_iff_two_dvd.mp (Nat.even_mul_pred_self w₀)
      omega
    have hsqR : ((w₀ - 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (m₀ : ℝ) := by
      have : ((w₀ - 1 : ℕ) : ℝ) * ((w₀ - 1 : ℕ) : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast hsq
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (w₀ - 1)]
  -- Step 2: Fixed defect bound `Dbar = max D₀ (q₀ - (19 / 10) * p₀) < p / 8`.
  let Dbar : ℝ := max (maxMissingCol G P₀ : ℝ) ((q₀ : ℝ) - (19 / 10 : ℝ) * (p₀ : ℝ))
  have hDbar_lt : Dbar < (p : ℝ) / 8 := by
    unfold Dbar
    apply max_lt
    · linarith
    · linarith
  -- Step 3: Promotion loop by strong induction on `(outVerts P_i).card`.
  suffices hloop : ∀ k : ℕ, ∀ P_i : Finset V,
      (outVerts P_i).card = k →
      P₀ ⊆ P_i →
      G.IsClique (P_i : Set V) →
      (maxMissingCol G P_i : ℝ) ≤ Dbar →
      10 * outEdgeCount G P_i + 19 * p₀ * (P_i.card - p₀) ≤ 10 * m₀ →
      ∃ P' : Finset V, G.IsClique (P' : Set V) ∧
        (cpLe G 3 : ℝ) ≤
          (P'.card * (outVerts P').card : ℝ) - (P'.card.choose 2 : ℝ) -
          (outEdgeCount G P' : ℝ) / 39 - (missingIncidences G P' : ℝ) / 2 by
    exact hloop q₀ P₀ rfl (Finset.Subset.refl P₀) hP₀_cl (le_max_left _ _) (by simp [m₀, p₀])
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P_i hk hsub hcl_i hD_i hinv_i
    have hp_i_ge : p₀ ≤ P_i.card := Finset.card_le_card hsub
    have hp_i_pos : 1 ≤ P_i.card := by omega
    have hw_i_le : outCliqueNum G P_i ≤ w₀ := outCliqueNum_mono hsub
    by_cases hprom : ∃ u : {v : V // v ∉ P_i}, 19 * P_i.card ≤ 10 * (outGraph G P_i).degree u
    · -- Promote `u` into `P_i`.
      obtain ⟨u, hu_deg⟩ := hprom
      -- Every vertex of `P_i` is adjacent to `u`, else `nonadjacency_deg_bound` contradicts `hu_deg`.
      have hu_complete : ∀ x ∈ P_i, G.Adj x u.1 := by
        intro x hx
        by_contra hnadj
        have hnb := nonadjacency_deg_bound hG P_i u hx hnadj
        have hnbR : ((outGraph G P_i).degree u : ℝ) + 2 ≤
            (maxMissingCol G P_i : ℝ) + (outCliqueNum G P_i : ℝ) := by exact_mod_cast hnb
        have hwR : (outCliqueNum G P_i : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw_i_le
        have hw1R : (w₀ : ℝ) ≤ ((w₀ - 1 : ℕ) : ℝ) + 1 := by
          have : w₀ ≤ (w₀ - 1) + 1 := by omega
          exact_mod_cast this
        have hdegR : (19 : ℝ) * (P_i.card : ℝ) ≤ 10 * ((outGraph G P_i).degree u : ℝ) := by
          exact_mod_cast hu_deg
        have hpiR : (p₀ : ℝ) ≤ (P_i.card : ℝ) := by exact_mod_cast hp_i_ge
        linarith
      let P_next := insert u.1 P_i
      have hsub_next : P₀ ⊆ P_next := hsub.trans (Finset.subset_insert _ _)
      have hcl_next : G.IsClique (P_next : Set V) := by
        intro a ha b hb hne
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, P_next] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hne rfl).elim
        · exact (hu_complete b hb).symm
        · exact hu_complete a ha
        · exact hcl_i ha hb hne
      have hcard_next : P_next.card = P_i.card + 1 := Finset.card_insert_of_notMem u.2
      have hq_next : (outVerts P_next).card + 1 = k := by
        have h1 := card_outVerts P_i
        have h2 := card_outVerts P_next
        have h3 : 1 ≤ (outVerts P_i).card := Finset.card_pos.mpr ⟨u.1, mem_outVerts.mpr u.2⟩
        have h4 : P_next.card ≤ Fintype.card V := Finset.card_le_univ P_next
        omega
      have hD_next : (maxMissingCol G P_next : ℝ) ≤ Dbar := by
        have hle_all : ∀ x ∈ P_next, ((missingCol G P_next x).card : ℝ) ≤ Dbar := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx_old
          · have hms := missingCol_insert_self G P_i u
            have hmsR : ((missingCol G P_next u.1).card : ℝ) +
                ((outGraph G P_i).degree u : ℝ) + 1 = ((outVerts P_i).card : ℝ) := by
              exact_mod_cast hms
            have hdegR : (19 / 10 : ℝ) * (P_i.card : ℝ) ≤ ((outGraph G P_i).degree u : ℝ) := by
              have : (19 : ℝ) * (P_i.card : ℝ) ≤ 10 * ((outGraph G P_i).degree u : ℝ) := by
                exact_mod_cast hu_deg
              linarith
            have hqi_le : ((outVerts P_i).card : ℝ) ≤ (q₀ : ℝ) := by
              have h1 := card_outVerts P_i
              have h2 := card_outVerts P₀
              exact_mod_cast (show (outVerts P_i).card ≤ q₀ by omega)
            have hpi_geR : (p₀ : ℝ) ≤ (P_i.card : ℝ) := by exact_mod_cast hp_i_ge
            have hDbar2 : (q₀ : ℝ) - (19 / 10 : ℝ) * (p₀ : ℝ) ≤ Dbar := le_max_right _ _
            linarith
          · have hsub_col : missingCol G P_next x ⊆ missingCol G P_i x := by
              intro v hv
              obtain ⟨hvO, hnadj⟩ := Finset.mem_filter.mp hv
              refine Finset.mem_filter.mpr ⟨mem_outVerts.mpr ?_, hnadj⟩
              intro hvP; exact (mem_outVerts.mp hvO) (Finset.mem_insert_of_mem hvP)
            have hle1 : ((missingCol G P_next x).card : ℝ) ≤ ((missingCol G P_i x).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub_col
            have hle2 : ((missingCol G P_i x).card : ℝ) ≤ (maxMissingCol G P_i : ℝ) := by
              exact_mod_cast missingCol_card_le_maxMissingCol G P_i hx_old
            linarith
        by_cases hne : P_next.Nonempty
        · obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image P_next
            (fun y => (missingCol G P_next y).card) hne
          have hsup_eq : maxMissingCol G P_next = (missingCol G P_next x).card := by
            unfold maxMissingCol
            apply le_antisymm
            · exact Finset.sup_le (fun y hy => hxmax y hy)
            · exact Finset.le_sup (f := fun y => (missingCol G P_next y).card) hx
          rw [hsup_eq]
          exact hle_all x hx
        · exfalso; exact hne ⟨u.1, Finset.mem_insert_self _ _⟩
      have hinv_next : 10 * outEdgeCount G P_next + 19 * p₀ * (P_next.card - p₀) ≤ 10 * m₀ := by
        have hedg : outEdgeCount G P_next + (outGraph G P_i).degree u = outEdgeCount G P_i :=
          outEdgeCount_insert G P_i u
        have hstep : 19 * p₀ ≤ 10 * (outGraph G P_i).degree u := by
          have : 19 * p₀ ≤ 19 * P_i.card := Nat.mul_le_mul_left 19 hp_i_ge
          omega
        have hsub_eq : P_next.card - p₀ = (P_i.card - p₀) + 1 := by omega
        rw [hsub_eq, Nat.mul_add, Nat.mul_one]
        omega
      exact ih (outVerts P_next).card (by omega) P_next rfl hsub_next hcl_next hD_next hinv_next
    · -- Termination! Apply `strict_terminal_bound` to `P_i`.
      push Not at hprom
      refine ⟨P_i, hcl_i, strict_terminal_bound hG P_i hcl_i hp_i_pos ?_ ?_ ?_⟩
      · -- Host condition `2 * D' + 4 * t' + (p' - 2) + (p' + 1) / 2 ≤ q'`.
        let h := P_i.card - p₀
        have hh_nat : 19 * p₀ * h ≤ 10 * m₀ := by dsimp only [h]; omega
        have hhR : (h : ℝ) < (p : ℝ) / 700 := by
          have h1 : (19 : ℝ) * (p₀ : ℝ) * (h : ℝ) ≤ 10 * (m₀ : ℝ) := by exact_mod_cast hh_nat
          have hh_nonneg : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hp'_eq : (P_i.card : ℝ) = (p₀ : ℝ) + (h : ℝ) := by
          exact_mod_cast (show P_i.card = p₀ + h by omega)
        have hq'_eq : ((outVerts P_i).card : ℝ) = (q₀ : ℝ) - (h : ℝ) := by
          have h1 := card_outVerts P_i
          have h2 := card_outVerts P₀
          have hle : P_i.card ≤ Fintype.card V := Finset.card_le_univ P_i
          have hnat : (outVerts P_i).card + h = q₀ := by omega
          have hR : ((outVerts P_i).card : ℝ) + (h : ℝ) = (q₀ : ℝ) := by exact_mod_cast hnat
          linarith
        have hm'_le : outEdgeCount G P_i ≤ m₀ := by omega
        let c' := max P_i.card (outMaxDeg G P_i + 1)
        let t' := (outEdgeCount G P_i + c' - 1) / c'
        have hc'_ge : p₀ ≤ c' := le_trans hp_i_ge (le_max_left _ _)
        have ht'_le : (t' : ℝ) < (p : ℝ) / 396 + 1 := by
          have hc'_pos : 0 < c' := by omega
          have hdiv : t' * c' ≤ outEdgeCount G P_i + c' - 1 := Nat.div_mul_le_self _ _
          have hdivR : (t' : ℝ) * (c' : ℝ) ≤ (m₀ : ℝ) + (c' : ℝ) := by
            have : t' * c' ≤ m₀ + c' := by omega
            exact_mod_cast this
          have hc'_geR : (99 / 100 : ℝ) * (p : ℝ) ≤ (c' : ℝ) := by
            have : (p₀ : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'_ge
            linarith
          have ht'_nonneg : (0 : ℝ) ≤ (t' : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hhalf : ((P_i.card - 2 : ℕ) : ℝ) + (((P_i.card + 1) / 2 : ℕ) : ℝ) ≤
            (3 / 2 : ℝ) * (P_i.card : ℝ) := by
          have hnat : 2 * ((P_i.card - 2) + (P_i.card + 1) / 2) ≤ 3 * P_i.card := by omega
          have hR : (2 : ℝ) * (((P_i.card - 2 : ℕ) : ℝ) + (((P_i.card + 1) / 2 : ℕ) : ℝ)) ≤
              3 * (P_i.card : ℝ) := by exact_mod_cast hnat
          linarith
        have hp'_hi : (P_i.card : ℝ) < (1 + 1 / 700 : ℝ) * (p : ℝ) := by
          have : (p₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show p₀ ≤ p by omega)
          linarith
        have hq'_lo : (127 / 64 - 1 / 700 : ℝ) * (p : ℝ) < ((outVerts P_i).card : ℝ) := by
          have : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (show q ≤ q₀ by omega)
          linarith
        have hgoalR :
            ((2 * maxMissingCol G P_i + 4 * t' + (P_i.card - 2) + (P_i.card + 1) / 2 : ℕ) : ℝ) ≤
            ((outVerts P_i).card : ℝ) := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          have h2D : 2 * (maxMissingCol G P_i : ℝ) < (p : ℝ) / 4 := by linarith
          linarith
        exact_mod_cast hgoalR
      · -- `c' ≤ (39 / 20) * p'`.
        have hmaxdeg_nat : 10 * outMaxDeg G P_i ≤ 19 * P_i.card - 1 := by
          have hsup : outMaxDeg G P_i ≤ (19 * P_i.card - 1) / 10 := by
            unfold outMaxDeg
            apply Finset.sup_le
            intro u _
            have hu := hprom u
            omega
          omega
        have hc'_nat : 20 * max P_i.card (outMaxDeg G P_i + 1) ≤ 39 * P_i.card := by
          rcases le_total P_i.card (outMaxDeg G P_i + 1) with hle | hle
          · rw [max_eq_right hle]; omega
          · rw [max_eq_left hle]; omega
        have hc'R : (20 : ℝ) * (max (P_i.card : ℝ) ((outMaxDeg G P_i : ℝ) + 1)) ≤ 39 * (P_i.card : ℝ) := by
          have hcast : ((20 * max P_i.card (outMaxDeg G P_i + 1) : ℕ) : ℝ) ≤ ((39 * P_i.card : ℕ) : ℝ) := by
            exact_mod_cast hc'_nat
          push_cast at hcast
          exact hcast
        linarith
      · -- `2 * (w' - 1) ≤ p' / 2`.
        have hw1_le : ((outCliqueNum G P_i - 1 : ℕ) : ℝ) ≤ ((w₀ - 1 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.sub_le_sub_right hw_i_le 1)
        have hpiR : (p₀ : ℝ) ≤ (P_i.card : ℝ) := by exact_mod_cast hp_i_ge
        linarith

end Regularization

/-! ### Part 4: Edit Distance, Local Root Existence, and Quantitative Local Stability -/

section LocalStability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The quadratic reference ceiling `Q(n) = n(n + 1)/6 + 1/24`. -/
noncomputable def Q (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + 1) / 6 + 1 / 24

/-- The fixed stability radius `ρ = 10^{-12}`. -/
noncomputable def rho : ℝ := 1 / (10 : ℝ) ^ 12

/-- Exact square identity: `Q(n) - (p(n - p) - C(p, 2)) = (6p - 2n - 1)^2 / 24`. -/
lemma Q_sub_split_eq {n p : ℕ} (hpn : p ≤ n) :
    Q n - ((p * (n - p) : ℕ) - (p.choose 2 : ℝ)) =
      (6 * (p : ℝ) - 2 * (n : ℝ) - 1) ^ 2 / 24 := by
  unfold Q
  have hsub : ((n - p : ℕ) : ℝ) = (n : ℝ) - (p : ℝ) := Nat.cast_sub hpn
  have hch : (p.choose 2 : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
    have hnat : 2 * p.choose 2 = p * (p - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact even_iff_two_dvd.mp (Nat.even_mul_pred_self p)
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hR : (2 : ℝ) * (p.choose 2 : ℝ) = (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hp, Nat.cast_one] at hR
      linarith
  rw [Nat.cast_mul, hsub, hch]
  ring

/-- Floor identity: any integer `k ≤ Q(n)` satisfies `k ≤ extremalCp n = ⌊n(n+1)/6⌋`. -/
lemma nat_le_extremalCp_of_le_Q {n k : ℕ} (hk : (k : ℝ) ≤ Q n) :
    k ≤ extremalCp n := by
  unfold Q at hk
  have h6 : (6 * k : ℝ) ≤ (n * (n + 1) : ℝ) + 1 / 4 := by
    linarith
  have hnat : 6 * k ≤ n * (n + 1) := by
    by_contra hgt
    have hge : n * (n + 1) + 1 ≤ 6 * k := by omega
    have hgeR : (n * (n + 1) : ℝ) + 1 ≤ (6 * k : ℝ) := by exact_mod_cast hge
    linarith
  unfold extremalCp
  omega

/-- Edge symmetric difference distance `|E(G₁) △ E(G₂)|` between two graphs on `V`. -/
def editDist (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : ℕ :=
  (G₁.edgeFinset \ G₂.edgeFinset).card + (G₂.edgeFinset \ G₁.edgeFinset).card

lemma editDist_comm (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    editDist G₁ G₂ = editDist G₂ G₁ := by
  unfold editDist; omega

lemma editDist_triangle (G₁ G₂ G₃ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj] :
    editDist G₁ G₃ ≤ editDist G₁ G₂ + editDist G₂ G₃ := by
  unfold editDist
  have h1 : G₁.edgeFinset \ G₃.edgeFinset ⊆
      (G₁.edgeFinset \ G₂.edgeFinset) ∪ (G₂.edgeFinset \ G₃.edgeFinset) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_sdiff] at he ⊢
    tauto
  have h2 : G₃.edgeFinset \ G₁.edgeFinset ⊆
      (G₃.edgeFinset \ G₂.edgeFinset) ∪ (G₂.edgeFinset \ G₁.edgeFinset) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_sdiff] at he ⊢
    tauto
  have hc1 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have hc2 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  omega

/-- Labelled edit distance `distSp G` to the family of complete-split graphs on `V` whose clique
side has size `⌊|V|/3⌋`. -/
noncomputable def distSp (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := by
  classical
  exact sInf { d : ℕ | ∃ A₀ : Finset V, A₀.card = Fintype.card V / 3 ∧
    editDist G (completeSplitGraph A₀) = d }

lemma exists_distSp_minimizer (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A₀ : Finset V, A₀.card = Fintype.card V / 3 ∧
      editDist G (completeSplitGraph A₀) = distSp G := by
  classical
  have hle : Fintype.card V / 3 ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; exact Nat.div_le_self _ _
  obtain ⟨A₀, _, hA₀⟩ := Finset.exists_subset_card_eq hle
  have hne : { d : ℕ | ∃ A : Finset V, A.card = Fintype.card V / 3 ∧
      editDist G (completeSplitGraph A) = d }.Nonempty :=
    ⟨editDist G (completeSplitGraph A₀), A₀, hA₀, rfl⟩
  exact Nat.sInf_mem hne

lemma distSp_le (G : SimpleGraph V) [DecidableRel G.Adj] (A₀ : Finset V)
    (hA₀ : A₀.card = Fintype.card V / 3) :
    distSp G ≤ editDist G (completeSplitGraph A₀) := by
  classical
  exact Nat.sInf_le ⟨A₀, hA₀, rfl⟩

/-- Exact edit distance from `G` to `completeSplitGraph P` when `P` is a clique in `G`:
it equals `m + A`. -/
lemma editDist_completeSplitGraph_root (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Finset V} (hP : G.IsClique (P : Set V)) :
    editDist G (completeSplitGraph P) = outEdgeCount G P + missingIncidences G P := by
  classical
  unfold editDist
  have h1 : (G.edgeFinset \ (completeSplitGraph P).edgeFinset).card = outEdgeCount G P := by
    unfold outEdgeCount
    symm
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u.1 v.1 := (outGraph G P).mem_edgeFinset.mp he
        change s(u.1, v.1) ∈ G.edgeFinset \ (completeSplitGraph P).edgeFinset
        rw [Finset.mem_sdiff, G.mem_edgeFinset, (completeSplitGraph P).mem_edgeFinset]
        refine ⟨hadj, fun h => ?_⟩
        rcases h.2 with hu | hv
        · exact u.2 hu
        · exact v.2 hv
    · intro e₁ _ e₂ _ h; exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      obtain ⟨heG, henotS⟩ := Finset.mem_sdiff.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
        have huO : u ∉ P := fun huP => henotS ((completeSplitGraph P).mem_edgeFinset.mpr
          ⟨hadj.ne, Or.inl huP⟩)
        have hvO : v ∉ P := fun hvP => henotS ((completeSplitGraph P).mem_edgeFinset.mpr
          ⟨hadj.ne, Or.inr hvP⟩)
        exact ⟨s(⟨u, huO⟩, ⟨v, hvO⟩), (outGraph G P).mem_edgeFinset.mpr hadj, by simp⟩
  have h2 : ((completeSplitGraph P).edgeFinset \ G.edgeFinset).card = missingIncidences G P := by
    unfold missingIncidences missingCol
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun xu _ => s(xu.1, xu.2)) ?_ ?_ ?_
    · intro ⟨x, u⟩ hxu
      obtain ⟨hxP, hu⟩ := Finset.mem_sigma.mp hxu
      obtain ⟨huO, hnadj⟩ := Finset.mem_filter.mp hu
      have hne : x ≠ u := fun h => (mem_outVerts.mp huO) (h ▸ hxP)
      rw [Finset.mem_sdiff, (completeSplitGraph P).mem_edgeFinset, G.mem_edgeFinset]
      exact ⟨⟨hne, Or.inl hxP⟩, hnadj⟩
    · intro ⟨x₁, u₁⟩ h₁ ⟨x₂, u₂⟩ h₂ heq
      have hx₁ := (Finset.mem_sigma.mp h₁).1
      have hu₁ := mem_outVerts.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).1
      have hx₂ := (Finset.mem_sigma.mp h₂).1
      have hu₂ := mem_outVerts.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hu₁ hx₂).elim
    · intro e he
      obtain ⟨heS, henotG⟩ := Finset.mem_sdiff.mp he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hne, hor⟩ := (completeSplitGraph P).mem_edgeFinset.mp heS
        have hnadj : ¬ G.Adj u v := fun h => henotG (G.mem_edgeFinset.mpr h)
        rcases hor with huP | hvP
        · have hvO : v ∉ P := fun hvP => hnadj (hP huP hvP hne)
          exact ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨huP, Finset.mem_filter.mpr
            ⟨mem_outVerts.mpr hvO, hnadj⟩⟩, rfl⟩
        · have huO : u ∉ P := fun huP => hnadj (hP huP hvP hne)
          exact ⟨⟨v, u⟩, Finset.mem_sigma.mpr ⟨hvP, Finset.mem_filter.mpr
            ⟨mem_outVerts.mpr huO, fun h => hnadj h.symm⟩⟩, Sym2.eq_swap⟩
  rw [h1, h2]

/-- Changing the clique side between nested sets `P₁ ⊆ P₂` changes at most `(P₂ \ P₁).card * |V|`
edges in the complete-split graph. -/
lemma editDist_completeSplitGraph_of_subset {P₁ P₂ : Finset V} (hsub : P₁ ⊆ P₂) :
    editDist (completeSplitGraph P₁) (completeSplitGraph P₂) ≤
      (P₂.card - P₁.card) * Fintype.card V := by
  classical
  unfold editDist
  have h1 : (completeSplitGraph P₁).edgeFinset \ (completeSplitGraph P₂).edgeFinset = ∅ := by
    ext e
    simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
    induction e using Sym2.ind with
    | _ u v =>
      intro h
      obtain ⟨hne, hor⟩ := (completeSplitGraph P₁).mem_edgeFinset.mp h
      exact (completeSplitGraph P₂).mem_edgeFinset.mpr
        ⟨hne, hor.imp (fun hu => hsub hu) (fun hv => hsub hv)⟩
  rw [h1, Finset.card_empty, zero_add]
  have h2 : (completeSplitGraph P₂).edgeFinset \ (completeSplitGraph P₁).edgeFinset ⊆
      ((P₂ \ P₁) ×ˢ (Finset.univ : Finset V)).image (fun xv => s(xv.1, xv.2)) := by
    intro e he
    obtain ⟨he2, henot1⟩ := Finset.mem_sdiff.mp he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hne, hor⟩ := (completeSplitGraph P₂).mem_edgeFinset.mp he2
      have hu1 : u ∉ P₁ := fun hu => henot1 ((completeSplitGraph P₁).mem_edgeFinset.mpr ⟨hne, Or.inl hu⟩)
      have hv1 : v ∉ P₁ := fun hv => henot1 ((completeSplitGraph P₁).mem_edgeFinset.mpr ⟨hne, Or.inr hv⟩)
      rcases hor with hu2 | hv2
      · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hu2, hu1⟩, Finset.mem_univ v⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hv2, hv1⟩, Finset.mem_univ u⟩, Sym2.eq_swap⟩
  calc ((completeSplitGraph P₂).edgeFinset \ (completeSplitGraph P₁).edgeFinset).card
      ≤ (((P₂ \ P₁) ×ˢ (Finset.univ : Finset V)).image (fun xv => s(xv.1, xv.2))).card :=
        Finset.card_le_card h2
    _ ≤ ((P₂ \ P₁) ×ˢ (Finset.univ : Finset V)).card := Finset.card_image_le
    _ = (P₂ \ P₁).card * Fintype.card V := by rw [Finset.card_product, Finset.card_univ]
    _ = (P₂.card - P₁.card) * Fintype.card V := by rw [Finset.card_sdiff_of_subset hsub]

instance instDecidableRelRewireVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (N : Set V) [DecidablePred (· ∈ N)] :
    DecidableRel (rewireVertex G u N).Adj :=
  fun a b => by
    unfold rewireVertex
    dsimp only
    infer_instance

instance instDecidableRelCopyVertex (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    DecidableRel (copyVertex G u v).Adj := by
  unfold copyVertex
  infer_instance

/-- Single-vertex copy operation changes at most `n - 2` unordered pairs when `u ≠ v` are
nonadjacent. -/
lemma editDist_copyVertex_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    editDist G (copyVertex G u v) ≤ Fintype.card V - 2 := by
  classical
  let changed := (G.edgeFinset \ (copyVertex G u v).edgeFinset) ∪
                 ((copyVertex G u v).edgeFinset \ G.edgeFinset)
  have hdisj : Disjoint (G.edgeFinset \ (copyVertex G u v).edgeFinset)
      ((copyVertex G u v).edgeFinset \ G.edgeFinset) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hed : editDist G (copyVertex G u v) = changed.card :=
    (Finset.card_union_of_disjoint hdisj).symm
  rw [hed]
  let others : Finset V := (Finset.univ.erase u).erase v
  have hsub : changed ⊆ others.image (fun w => s(u, w)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hdiff : ¬ (G.Adj a b ↔ (copyVertex G u v).Adj a b) := by
        rcases Finset.mem_union.mp he with h | h
        · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
          intro hiff
          exact h2 ((copyVertex G u v).mem_edgeFinset.mpr (hiff.mp (G.mem_edgeFinset.mp h1)))
        · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
          intro hiff
          exact h2 (G.mem_edgeFinset.mpr (hiff.mpr ((copyVertex G u v).mem_edgeFinset.mp h1)))
      have hmem_u : a = u ∨ b = u := by
        by_contra hnot
        push Not at hnot
        apply hdiff
        simp [copyVertex, rewireVertex, hnot.1, hnot.2]
      rcases hmem_u with hau | hbu
      · rw [hau] at hdiff ⊢
        have hbu : b ≠ u := by
          intro h; rw [h] at hdiff; apply hdiff; simp
        have hbv : b ≠ v := by
          intro h; rw [h] at hdiff; apply hdiff
          simp [copyVertex, rewireVertex, hnadj]
        exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hbv,
          Finset.mem_erase.mpr ⟨hbu, Finset.mem_univ b⟩⟩, rfl⟩
      · rw [hbu] at hdiff ⊢
        have hau : a ≠ u := by
          intro h; rw [h] at hdiff; apply hdiff; simp
        have hav : a ≠ v := by
          intro h; rw [h] at hdiff; apply hdiff
          simp [copyVertex, rewireVertex, show ¬ G.Adj v u from fun h => hnadj h.symm]
        exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hav,
          Finset.mem_erase.mpr ⟨hau, Finset.mem_univ a⟩⟩, Sym2.eq_swap⟩
  calc changed.card
      ≤ (others.image (fun w => s(u, w))).card := Finset.card_le_card hsub
    _ ≤ others.card := Finset.card_image_le
    _ = Fintype.card V - 2 := by
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ]
        omega

/-- `distSp` changes by at most `n - 2` under a single nonadjacent vertex copy. -/
lemma distSp_copyVertex_diff_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    |(distSp (copyVertex G u v) : ℝ) - (distSp G : ℝ)| ≤ (Fintype.card V - 2 : ℕ) := by
  obtain ⟨A₁, hA₁card, hA₁eq⟩ := exists_distSp_minimizer G
  obtain ⟨A₂, hA₂card, hA₂eq⟩ := exists_distSp_minimizer (copyVertex G u v)
  have hstep := editDist_copyVertex_le G huv hnadj
  have hle1 : distSp (copyVertex G u v) ≤ distSp G + (Fintype.card V - 2) := by
    calc distSp (copyVertex G u v)
        ≤ editDist (copyVertex G u v) (completeSplitGraph A₁) := distSp_le _ A₁ hA₁card
      _ ≤ editDist (copyVertex G u v) G + editDist G (completeSplitGraph A₁) :=
          editDist_triangle _ _ _
      _ = editDist G (copyVertex G u v) + distSp G := by rw [editDist_comm, hA₁eq]
      _ ≤ (Fintype.card V - 2) + distSp G := Nat.add_le_add_right hstep _
      _ = distSp G + (Fintype.card V - 2) := Nat.add_comm _ _
  have hle2 : distSp G ≤ distSp (copyVertex G u v) + (Fintype.card V - 2) := by
    calc distSp G
        ≤ editDist G (completeSplitGraph A₂) := distSp_le _ A₂ hA₂card
      _ ≤ editDist G (copyVertex G u v) + editDist (copyVertex G u v) (completeSplitGraph A₂) :=
          editDist_triangle _ _ _
      _ ≤ (Fintype.card V - 2) + distSp (copyVertex G u v) := by rw [hA₂eq]; omega
      _ = distSp (copyVertex G u v) + (Fintype.card V - 2) := Nat.add_comm _ _
  have h1R : (distSp (copyVertex G u v) : ℝ) ≤ (distSp G : ℝ) + ((Fintype.card V - 2 : ℕ) : ℝ) := by
    exact_mod_cast hle1
  have h2R : (distSp G : ℝ) ≤ (distSp (copyVertex G u v) : ℝ) + ((Fintype.card V - 2 : ℕ) : ℝ) := by
    exact_mod_cast hle2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Local Root Existence (`lem:local-root`):**
If `G` is chordal of order `n ≥ 1000` with `distSp G ≤ ρ n^2`, then `G` contains a clique `P`
satisfying all hypotheses of `strict_root_regularization`. -/
lemma local_root_exists {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsChordal G) (hn : 1000 ≤ Fintype.card V)
    (hdist : (distSp G : ℝ) ≤ rho * (Fintype.card V : ℝ) ^ 2) :
    ∃ P : Finset V, G.IsClique (P : Set V) ∧
      256 ≤ P.card ∧
      |((outVerts P).card : ℝ) - 2 * (P.card : ℝ)| ≤ (P.card : ℝ) / 64 ∧
      (outEdgeCount G P : ℝ) + (missingIncidences G P : ℝ) ≤ (P.card : ℝ) ^ 2 / 65536 := by
  classical
  let n := Fintype.card V
  let a := n / 3
  obtain ⟨A₀, hA₀card, hA₀eq⟩ := exists_distSp_minimizer G
  let GA := G.induce (A₀ : Set V)
  have hGA_ch : IsChordal GA := hG.induce (A₀ : Set V)
  have hGA_card : Fintype.card (A₀ : Set V) = a := by
    simp only [Fintype.card_subtype, Finset.mem_coe, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hA₀card]
    rfl
  -- Pick a maximum clique `P_sub` of `GA` and map it back to `P ⊆ A₀`.
  have hne_cl : (Finset.univ.filter (fun K : Finset (A₀ : Set V) => GA.IsClique (K : Set _))).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨P_sub, hP_sub_mem, hP_sub_max⟩ := Finset.exists_max_image _ Finset.card hne_cl
  have hP_sub_cl : GA.IsClique (P_sub : Set _) := (Finset.mem_filter.mp hP_sub_mem).2
  let P : Finset V := P_sub.image Subtype.val
  have hP_sub : P ⊆ A₀ := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
  have hP_card : P.card = P_sub.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hP_cl : G.IsClique (P : Set V) := by
    intro u hu v hv hne
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    exact hP_sub_cl hx hy (fun h => hne (congrArg Subtype.val h))
  let p := P.card
  let u := a - p
  have hp_le_a : p ≤ a := by
    calc p = P.card := rfl
      _ ≤ A₀.card := Finset.card_le_card hP_sub
      _ = a := hA₀card
  have hp_ge1 : 1 ≤ p := by
    have ha_pos : 0 < a := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A₀.card)
    have hsing : GA.IsClique (({(⟨x, hx⟩ : (A₀ : Set V))} : Finset (A₀ : Set V)) : Set _) := by simp
    have h1 := hP_sub_max {⟨x, hx⟩} (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsing⟩)
    simp only [Finset.card_singleton] at h1
    omega
  have hω_bound : ∀ K : Finset (A₀ : Set V), GA.IsClique (K : Set _) → K.card ≤ p := by
    intro K hK
    have := hP_sub_max K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩)
    omega
  -- Chordal edge bound on `GA`: `e(GA) + C(p, 2) ≤ (p - 1) * a`.
  have hedge_bound := hGA_ch.edgeFinset_card_add_choose_le hp_ge1 (by rw [hGA_card]; exact hp_le_a) hω_bound
  rw [hGA_card] at hedge_bound
  -- Every missing pair in `A₀` belongs to `(completeSplitGraph A₀).edgeFinset \ G.edgeFinset`.
  have hmiss_A₀ : a.choose 2 - GA.edgeFinset.card ≤ editDist G (completeSplitGraph A₀) := by
    have hA₀_edges : (cliqueEdgeFinset A₀ \ G.edgeFinset).card ≤
        ((completeSplitGraph A₀).edgeFinset \ G.edgeFinset).card := by
      apply Finset.card_le_card
      apply Finset.sdiff_subset_sdiff _ (Finset.Subset.refl _)
      intro e he
      rw [mem_cliqueEdgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        rw [edgeInClique_mk] at he
        exact (completeSplitGraph A₀).mem_edgeFinset.mpr ⟨he.1, Or.inl he.2.1⟩
    have hGA_eq : (cliqueEdgeFinset A₀ ∩ G.edgeFinset).card = GA.edgeFinset.card := by
      symm
      refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : G.Adj x.1 y.1 := GA.mem_edgeFinset.mp he
          exact Finset.mem_inter.mpr ⟨mem_cliqueEdgeFinset.mpr
            (edgeInClique_mk.mpr ⟨hadj.ne, x.2, y.2⟩), G.mem_edgeFinset.mpr hadj⟩
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective Subtype.val_injective h
      · intro e he
        obtain ⟨heA, heG⟩ := Finset.mem_inter.mp he
        induction e using Sym2.ind with
        | _ x y =>
          obtain ⟨_, hx, hy⟩ := edgeInClique_mk.mp (mem_cliqueEdgeFinset.mp heA)
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), GA.mem_edgeFinset.mpr (G.mem_edgeFinset.mp heG), by simp⟩
    have hcard_split : (cliqueEdgeFinset A₀ \ G.edgeFinset).card +
        (cliqueEdgeFinset A₀ ∩ G.edgeFinset).card = a.choose 2 := by
      rw [Finset.card_sdiff_add_card_inter, cliqueEdgeFinset_card, hA₀card]
    unfold editDist
    omega
  -- Algebraic identity: `u * (u + 1) ≤ 2 * (a.choose 2 - GA.edgeFinset.card) ≤ 2 * E`.
  have hu_sq_nat : u * u ≤ 2 * distSp G := by
    have hch_a : 2 * a.choose 2 = a * (a - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact even_iff_two_dvd.mp (Nat.even_mul_pred_self a)
    have hch_p : 2 * p.choose 2 = p * (p - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact even_iff_two_dvd.mp (Nat.even_mul_pred_self p)
    have hid : 2 * a.choose 2 + 2 * p.choose 2 = 2 * ((p - 1) * a) + u * (u + 1) := by
      rw [hch_a, hch_p]
      have hu_eq : (u : ℤ) = (a : ℤ) - (p : ℤ) := by dsimp [u]; omega
      zify [hp_ge1, hp_le_a, (show 1 ≤ a by omega)]
      rw [hu_eq]
      ring
    have hE : distSp G = editDist G (completeSplitGraph A₀) := hA₀eq.symm
    have hu_le : u * u ≤ u * (u + 1) := Nat.mul_le_mul_left u (Nat.le_succ u)
    omega
  have hnR : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have huR : (u : ℝ) ≤ (3 / (2 * (10 : ℝ) ^ 6)) * (n : ℝ) := by
    have hsq : (u : ℝ) ^ 2 ≤ 2 * rho * (n : ℝ) ^ 2 := by
      have h1 : (u : ℝ) * (u : ℝ) ≤ 2 * (distSp G : ℝ) := by exact_mod_cast hu_sq_nat
      linarith
    have hu_nonneg : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
    unfold rho at hsq
    nlinarith
  have ha_lo : (n : ℝ) / 3 - 1 ≤ (a : ℝ) := by
    have hnat : n ≤ 3 * a + 2 := by omega
    have hR : (n : ℝ) ≤ 3 * (a : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have ha_hi : (a : ℝ) ≤ (n : ℝ) / 3 := by
    have hnat : 3 * a ≤ n := by omega
    have hR : 3 * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hp_eq : (p : ℝ) = (a : ℝ) - (u : ℝ) := by
    have : (p : ℝ) + (u : ℝ) = (a : ℝ) := by exact_mod_cast (show p + u = a by omega)
    linarith
  have hp_lo : (33 / 100 : ℝ) * (n : ℝ) ≤ (p : ℝ) := by linarith
  have hp256 : 256 ≤ p := by
    have : (256 : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast this
  have hq_eq : ((outVerts P).card : ℝ) = (n : ℝ) - (p : ℝ) := by
    rw [card_outVerts, Nat.cast_sub (Finset.card_le_univ P)]
  have hq_range : |((outVerts P).card : ℝ) - 2 * (p : ℝ)| ≤ (p : ℝ) / 64 := by
    rw [hq_eq]
    apply abs_le.mpr
    constructor <;> linarith
  have hmA_nat : outEdgeCount G P + missingIncidences G P ≤ distSp G + u * n := by
    rw [← editDist_completeSplitGraph_root G hP_cl]
    calc editDist G (completeSplitGraph P)
        ≤ editDist G (completeSplitGraph A₀) +
          editDist (completeSplitGraph A₀) (completeSplitGraph P) := editDist_triangle _ _ _
      _ = distSp G + editDist (completeSplitGraph P) (completeSplitGraph A₀) := by
          rw [hA₀eq, editDist_comm]
      _ ≤ distSp G + (A₀.card - P.card) * Fintype.card V :=
          Nat.add_le_add_left (editDist_completeSplitGraph_of_subset hP_sub) _
      _ = distSp G + u * n := by rw [hA₀card]
  have hmA_le : (outEdgeCount G P : ℝ) + (missingIncidences G P : ℝ) ≤ (p : ℝ) ^ 2 / 65536 := by
    have h1 : (outEdgeCount G P : ℝ) + (missingIncidences G P : ℝ) ≤
        (distSp G : ℝ) + (u : ℝ) * (n : ℝ) := by exact_mod_cast hmA_nat
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hun : (u : ℝ) * (n : ℝ) ≤ (3 / (2 * (10 : ℝ) ^ 6)) * (n : ℝ) ^ 2 := by nlinarith
    unfold rho at hdist
    nlinarith
  exact ⟨P, hP_cl, hp256, hq_range, hmA_le⟩

/-- **Quantitative Local Stability (`lem:local-stability` with constant `39`):**
For any chordal graph `G` of order `n ≥ 1000` with `distSp G ≤ ρ n^2`:
1. `cpLe G 3 ≤ extremalCp n`.
2. For any `Φ_val ≤ (cpLe G 3 : ℝ)`, setting `𝒟 = Q n - Φ_val`, we have `0 ≤ 𝒟` and
   `(distSp G : ℝ) ≤ 39 * 𝒟 + n * √(2 * 𝒟 / 3) + n`. -/
theorem local_stability {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsChordal G) (hn : 1000 ≤ Fintype.card V)
    (hdist : (distSp G : ℝ) ≤ rho * (Fintype.card V : ℝ) ^ 2) :
    cpLe G 3 ≤ extremalCp (Fintype.card V) ∧
    ∀ Φ_val : ℝ, Φ_val ≤ (cpLe G 3 : ℝ) →
      0 ≤ Q (Fintype.card V) - Φ_val ∧
      (distSp G : ℝ) ≤
        39 * (Q (Fintype.card V) - Φ_val) +
        (Fintype.card V : ℝ) * Real.sqrt (2 * (Q (Fintype.card V) - Φ_val) / 3) +
        (Fintype.card V : ℝ) := by
  classical
  let n := Fintype.card V
  obtain ⟨P₀, hP₀cl, hp256, hq_range, hmA_le⟩ := local_root_exists hG hn hdist
  obtain ⟨P', hP'cl, hbound⟩ := strict_root_regularization hG P₀ hP₀cl hp256 hq_range hmA_le
  let p' := P'.card
  let m' := outEdgeCount G P'
  let A' := missingIncidences G P'
  have hp'_le_n : p' ≤ n := Finset.card_le_univ P'
  have hsq := Q_sub_split_eq hp'_le_n
  have hq'_eq : (outVerts P').card = n - p' := card_outVerts P'
  rw [hq'_eq] at hbound
  have hcp_le_Q : (cpLe G 3 : ℝ) ≤ Q n := by
    have hsq_nonneg : 0 ≤ (6 * (p' : ℝ) - 2 * (n : ℝ) - 1) ^ 2 / 24 := by positivity
    have hm'_nonneg : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg _
    have hA'_nonneg : (0 : ℝ) ≤ (A' : ℝ) := Nat.cast_nonneg _
    have hmul : ((p' * (n - p') : ℕ) : ℝ) = (p' : ℝ) * ((n - p' : ℕ) : ℝ) := Nat.cast_mul _ _
    linarith
  refine ⟨nat_le_extremalCp_of_le_Q hcp_le_Q, ?_⟩
  intro Φ_val hΦ
  let 𝒟 : ℝ := Q n - Φ_val
  have h𝒟_ge :
      (6 * (p' : ℝ) - 2 * (n : ℝ) - 1) ^ 2 / 24 + (m' : ℝ) / 39 + (A' : ℝ) / 2 ≤ 𝒟 := by
    have hmul : ((p' * (n - p') : ℕ) : ℝ) = (p' : ℝ) * ((n - p' : ℕ) : ℝ) := Nat.cast_mul _ _
    linarith
  have hsq_nonneg : 0 ≤ (6 * (p' : ℝ) - 2 * (n : ℝ) - 1) ^ 2 / 24 := by positivity
  have hm'_nonneg : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg _
  have hA'_nonneg : (0 : ℝ) ≤ (A' : ℝ) := Nat.cast_nonneg _
  have h𝒟_nonneg : 0 ≤ 𝒟 := by linarith
  have hmA_bound : (m' : ℝ) + (A' : ℝ) ≤ 39 * 𝒟 := by linarith
  have hp'_dev : |(p' : ℝ) - (2 * (n : ℝ) + 1) / 6| ≤ Real.sqrt (2 * 𝒟 / 3) := by
    have hsq_le : ((p' : ℝ) - (2 * (n : ℝ) + 1) / 6) ^ 2 ≤ 2 * 𝒟 / 3 := by
      have : (6 * (p' : ℝ) - 2 * (n : ℝ) - 1) ^ 2 / 24 ≤ 𝒟 := by linarith
      nlinarith
    have hsqrt_le := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs] at hsqrt_le
  -- Bound `distSp G ≤ editDist G S_{P'} + editDist S_{P'} S_{A₀} ≤ (m' + A') + |p' - n/3| * n`.
  have hdist_nat : distSp G ≤ m' + A' + Int.natAbs ((p' : ℤ) - ((n / 3 : ℕ) : ℤ)) * n := by
    by_cases hle : n / 3 ≤ p'
    · obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq (s := P') hle
      have h1 := distSp_le G A₀ hA₀card
      have h2 := editDist_triangle G (completeSplitGraph P') (completeSplitGraph A₀)
      have h3 : editDist G (completeSplitGraph P') = m' + A' :=
        editDist_completeSplitGraph_root G hP'cl
      have h4 : editDist (completeSplitGraph A₀) (completeSplitGraph P') ≤ (p' - n / 3) * n := by
        simpa [hA₀card, p', n] using editDist_completeSplitGraph_of_subset hA₀sub
      rw [editDist_comm (completeSplitGraph P') (completeSplitGraph A₀)] at h2
      have habs : Int.natAbs ((p' : ℤ) - ((n / 3 : ℕ) : ℤ)) = p' - n / 3 := by omega
      rw [habs]
      omega
    · have hlt : p' ≤ n / 3 := by omega
      have hrem : n / 3 - p' ≤ (outVerts P').card := by
        rw [card_outVerts]
        have : n / 3 ≤ n := Nat.div_le_self _ _
        omega
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrem
      let A₀ := P' ∪ B
      have hdisj : Disjoint P' B := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (mem_outVerts.mp (hBsub hx2)) hx1
      have hA₀card : A₀.card = n / 3 := by
        rw [Finset.card_union_of_disjoint hdisj, hBcard]; omega
      have hP'sub : P' ⊆ A₀ := Finset.subset_union_left
      have h1 := distSp_le G A₀ hA₀card
      have h2 := editDist_triangle G (completeSplitGraph P') (completeSplitGraph A₀)
      have h3 : editDist G (completeSplitGraph P') = m' + A' :=
        editDist_completeSplitGraph_root G hP'cl
      have h4 : editDist (completeSplitGraph P') (completeSplitGraph A₀) ≤ (n / 3 - p') * n := by
        simpa [hA₀card, p', n] using editDist_completeSplitGraph_of_subset hP'sub
      have habs : Int.natAbs ((p' : ℤ) - ((n / 3 : ℕ) : ℤ)) = n / 3 - p' := by omega
      rw [habs]
      omega
  have hdist_R : (distSp G : ℝ) ≤ (m' : ℝ) + (A' : ℝ) + |(p' : ℝ) - ((n / 3 : ℕ) : ℝ)| * (n : ℝ) := by
    have h1 : (distSp G : ℝ) ≤ (m' : ℝ) + (A' : ℝ) +
        (Int.natAbs ((p' : ℤ) - ((n / 3 : ℕ) : ℤ)) : ℝ) * (n : ℝ) := by exact_mod_cast hdist_nat
    have habs_eq : (Int.natAbs ((p' : ℤ) - ((n / 3 : ℕ) : ℤ)) : ℝ) =
        |(p' : ℝ) - ((n / 3 : ℕ) : ℝ)| := by
      by_cases hle : n / 3 ≤ p'
      · have hnat : Int.natAbs ((p' : ℤ) - ((n / 3 : ℕ) : ℤ)) = p' - n / 3 := by omega
        rw [hnat, Nat.cast_sub hle, abs_of_nonneg]
        have : ((n / 3 : ℕ) : ℝ) ≤ (p' : ℝ) := by exact_mod_cast hle
        linarith
      · have hlt : p' ≤ n / 3 := by omega
        have hnat : Int.natAbs ((p' : ℤ) - ((n / 3 : ℕ) : ℤ)) = n / 3 - p' := by omega
        rw [hnat, Nat.cast_sub hlt, abs_of_nonpos]
        · ring
        · have : (p' : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hlt
          linarith
    rw [habs_eq] at h1
    exact h1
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
  have htri : |(p' : ℝ) - ((n / 3 : ℕ) : ℝ)| ≤ Real.sqrt (2 * 𝒟 / 3) + 1 := by
    have h := abs_add_le ((p' : ℝ) - (2 * (n : ℝ) + 1) / 6)
      ((2 * (n : ℝ) + 1) / 6 - ((n / 3 : ℕ) : ℝ))
    have heq : ((p' : ℝ) - (2 * (n : ℝ) + 1) / 6) +
        ((2 * (n : ℝ) + 1) / 6 - ((n / 3 : ℕ) : ℝ)) = (p' : ℝ) - ((n / 3 : ℕ) : ℝ) := by ring
    rw [heq] at h
    linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  refine ⟨h𝒟_nonneg, ?_⟩
  nlinarith

end LocalStability

end JSP000098
