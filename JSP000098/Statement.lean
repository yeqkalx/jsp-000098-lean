import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
import Mathlib.Basic.Real.Basic

/-!
# JSP-000098 (Erdős Problem #81): Core Definitions and Statement

Let `G` be a finite simple chordal graph on `n` vertices (no induced/chordless cycle of length
at least 4). Let `cp(G)` denote the minimum number of cliques of `G` whose edge sets partition
`E(G)`.

Erdős, Ordman, and Zalcstein (1993) asked whether every `n`-vertex chordal graph satisfies
`cp(G) ≤ n^2 / 6 + O(n)`, matching the complete-split lower bound `⌊n(n+1)/6⌋`.
-/

namespace JSP000098

open SimpleGraph

/-- A simple graph `G` is chordal if it contains no chordless (induced) cycle of length at least 4. -/
def IsChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → 4 ≤ p.length → ¬ p.IsChordless

/-- A non-diagonal unordered pair `e : Sym2 V` lies in the clique with vertex set `K` if both
endpoints of `e` belong to `K`. -/
def edgeInClique {V : Type*} (e : Sym2 V) (K : Finset V) : Prop :=
  ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ K

/-- `P` is a clique edge partition of `G` if every member of `P` is a clique of `G` and every
edge of `G` lies in a unique member of `P`. -/
def IsCliqueEdgePartition {V : Type*} (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ K ∈ P, G.IsClique (K : Set V)) ∧
  (∀ e ∈ G.edgeSet, ∃! K ∈ P, edgeInClique e K)

/-- `P` is a clique edge partition of `G` whose parts all have cardinality at most `r`. -/
def IsBoundedCliqueEdgePartition {V : Type*} (G : SimpleGraph V) (r : ℕ)
    (P : Finset (Finset V)) : Prop :=
  IsCliqueEdgePartition G P ∧ ∀ K ∈ P, K.card ≤ r

/-- The clique partition number `cp(G)`: minimum cardinality of a clique edge partition of `G`. -/
noncomputable def cp {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ P : Finset (Finset V), IsCliqueEdgePartition G P ∧ P.card = k}

/-- The `r`-bounded clique partition number `cpLe G r`: minimum cardinality of a clique edge
partition of `G` in which every clique has at most `r` vertices. -/
noncomputable def cpLe {V : Type*} (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ P : Finset (Finset V), IsBoundedCliqueEdgePartition G r P ∧ P.card = k}

/-- The exact extremal value `M(n) = ⌊n(n+1)/6⌋`. -/
def extremalCp (n : ℕ) : ℕ := n * (n + 1) / 6

/-! ### Basic properties of `edgeInClique`, `IsCliqueEdgePartition`, `cp`, `cpLe` -/

lemma edgeInClique_mk {V : Type*} {u v : V} {K : Finset V} :
    edgeInClique s(u, v) K ↔ u ≠ v ∧ u ∈ K ∧ v ∈ K := by
  simp [edgeInClique]

lemma edgeInClique_mem_edgeSet {V : Type*} {G : SimpleGraph V} {K : Finset V} {e : Sym2 V}
    (hK : G.IsClique (K : Set V)) (he : edgeInClique e K) : e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeInClique_mk] at he
    exact hK he.2.1 he.2.2 he.1

/-- Two distinct cliques in a clique edge partition share no edges. -/
lemma IsCliqueEdgePartition.edge_disjoint {V : Type*} {G : SimpleGraph V} {P : Finset (Finset V)}
    (hP : IsCliqueEdgePartition G P) {K₁ K₂ : Finset V} (hK₁ : K₁ ∈ P) (hK₂ : K₂ ∈ P)
    (hne : K₁ ≠ K₂) {e : Sym2 V} (he₁ : edgeInClique e K₁) (he₂ : edgeInClique e K₂) : False := by
  have heG : e ∈ G.edgeSet := edgeInClique_mem_edgeSet (hP.1 K₁ hK₁) he₁
  obtain ⟨K, _, huniq⟩ := hP.2 e heG
  exact hne ((huniq K₁ ⟨hK₁, he₁⟩).trans (huniq K₂ ⟨hK₂, he₂⟩).symm)

/-- The trivial partition into `K₂` edges of `G`. -/
noncomputable def edgePartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) :=
  G.edgeFinset.image Sym2.toFinset

lemma edgePartition_isBounded {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r) :
    IsBoundedCliqueEdgePartition G r (edgePartition G) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro K hK
    rcases Finset.mem_image.mp hK with ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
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
    refine ⟨e.toFinset, ⟨Finset.mem_image_of_mem _ heF, hdiag, fun v hv =>
      Sym2.mem_toFinset.mpr hv⟩, ?_⟩
    rintro K ⟨hK, -, hsub⟩
    rcases Finset.mem_image.mp hK with ⟨e', he', rfl⟩
    have hEq : e = e' := by
      induction e using Sym2.ind with
      | _ u v =>
        induction e' using Sym2.ind with
        | _ a b =>
          have huv : u ≠ v := by simpa using hdiag
          have hu : u = a ∨ u = b := by
            have := hsub u (by simp)
            simpa [Sym2.mem_toFinset] using this
          have hv : v = a ∨ v = b := by
            have := hsub v (by simp)
            simpa [Sym2.mem_toFinset] using this
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (huv rfl).elim
    rw [hEq]
  · intro K hK
    rcases Finset.mem_image.mp hK with ⟨e, -, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hcard : s(u, v).toFinset.card ≤ 2 := by
        simpa [Sym2.toFinset_mk_eq] using Finset.card_le_two (a := u) (b := v)
      exact hcard.trans hr

lemma edgePartition_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (edgePartition G).card = G.edgeFinset.card := by
  unfold edgePartition
  rw [Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ hEq
  have h1 : ¬ e₁.IsDiag := G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he₁)
  induction e₁ using Sym2.ind with
  | _ u v =>
    induction e₂ using Sym2.ind with
    | _ a b =>
      have huv : u ≠ v := by simpa using h1
      have hu : u = a ∨ u = b := by
        have : u ∈ s(a, b).toFinset := by rw [← hEq]; simp
        simpa using this
      have hv : v = a ∨ v = b := by
        have : v ∈ s(a, b).toFinset := by rw [← hEq]; simp
        simpa using this
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (huv rfl).elim

lemma exists_cliqueEdgePartition {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ P : Finset (Finset V), IsCliqueEdgePartition G P := by
  classical
  exact ⟨edgePartition G, (edgePartition_isBounded G (le_refl 2)).1⟩

lemma exists_boundedCliqueEdgePartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ P : Finset (Finset V), IsBoundedCliqueEdgePartition G r P := by
  classical
  exact ⟨edgePartition G, edgePartition_isBounded G hr⟩

lemma cp_spec {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ P : Finset (Finset V), IsCliqueEdgePartition G P ∧ P.card = cp G := by
  obtain ⟨P₀, hP₀⟩ := exists_cliqueEdgePartition G
  exact Nat.sInf_mem (s := {k | ∃ P, IsCliqueEdgePartition G P ∧ P.card = k}) ⟨P₀.card, P₀, hP₀, rfl⟩

lemma cpLe_spec {V : Type*} [Fintype V] (G : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r) :
    ∃ P : Finset (Finset V), IsBoundedCliqueEdgePartition G r P ∧ P.card = cpLe G r := by
  obtain ⟨P₀, hP₀⟩ := exists_boundedCliqueEdgePartition G hr
  exact Nat.sInf_mem (s := {k | ∃ P, IsBoundedCliqueEdgePartition G r P ∧ P.card = k})
    ⟨P₀.card, P₀, hP₀, rfl⟩

lemma cp_le_card {V : Type*} {G : SimpleGraph V} {P : Finset (Finset V)}
    (hP : IsCliqueEdgePartition G P) : cp G ≤ P.card :=
  Nat.sInf_le ⟨P, hP, rfl⟩

lemma cpLe_le_card {V : Type*} {G : SimpleGraph V} {r : ℕ} {P : Finset (Finset V)}
    (hP : IsBoundedCliqueEdgePartition G r P) : cpLe G r ≤ P.card :=
  Nat.sInf_le ⟨P, hP, rfl⟩

lemma cp_le_cpLe {V : Type*} [Fintype V] (G : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r) :
    cp G ≤ cpLe G r := by
  obtain ⟨P, hP, hcard⟩ := cpLe_spec G hr
  rw [← hcard]
  exact cp_le_card hP.1

lemma cpLe_mono {V : Type*} [Fintype V] (G : SimpleGraph V) {r₁ r₂ : ℕ}
    (hr₁ : 2 ≤ r₁) (h : r₁ ≤ r₂) : cpLe G r₂ ≤ cpLe G r₁ := by
  obtain ⟨P, ⟨hP, hbd⟩, hcard⟩ := cpLe_spec G hr₁
  rw [← hcard]
  exact cpLe_le_card ⟨hP, fun K hK => (hbd K hK).trans h⟩

lemma cp_le_edgeFinset_card {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cp G ≤ G.edgeFinset.card := by
  classical
  have h1 := cp_le_card (edgePartition_isBounded G (le_refl 2)).1
  rw [edgePartition_card] at h1
  convert h1

lemma IsCliqueEdgePartition.map_iso {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {P : Finset (Finset V)} (hP : IsCliqueEdgePartition G P) :
    IsCliqueEdgePartition H (P.image (fun K => K.map f.toEquiv.toEmbedding)) ∧
      (P.image (fun K => K.map f.toEquiv.toEmbedding)).card = P.card := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨K, hK, rfl⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact f.map_rel_iff.mpr (hP.1 K hK ha hb (fun h => hxy (congrArg f h)))
  · intro ed hed
    induction ed using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := hed
      have hab : G.Adj (f.symm x) (f.symm y) := by
        simpa using f.symm.map_rel_iff.mpr hxy
      obtain ⟨K, ⟨hK, hdiag, hsub⟩, huniq⟩ := hP.2 s(f.symm x, f.symm y) hab
      refine ⟨K.map f.toEquiv.toEmbedding, ⟨Finset.mem_image_of_mem _ hK, ?_, ?_⟩, ?_⟩
      · simpa using hxy.ne
      · intro z hz
        simp only [Sym2.mem_iff] at hz
        rcases hz with hz | hz
        · rw [hz]; exact Finset.mem_map.mpr ⟨f.symm x, hsub (f.symm x) (by simp), by simp⟩
        · rw [hz]; exact Finset.mem_map.mpr ⟨f.symm y, hsub (f.symm y) (by simp), by simp⟩
      · rintro Q ⟨hQ, -, hQsub⟩
        rcases Finset.mem_image.mp hQ with ⟨K', hK', rfl⟩
        have hK'eq : K' = K := huniq K' ⟨hK', hdiag, by
          intro w hw
          simp only [Sym2.mem_iff] at hw
          rcases hw with hw | hw
          · subst hw
            have hx' : x ∈ K'.map f.toEquiv.toEmbedding := hQsub x (by simp)
            rcases Finset.mem_map.mp hx' with ⟨a, ha, hfa⟩
            have ha' : a = f.symm x := by
              have := congrArg f.symm hfa
              simpa using this
            rwa [← ha']
          · subst hw
            have hy' : y ∈ K'.map f.toEquiv.toEmbedding := hQsub y (by simp)
            rcases Finset.mem_map.mp hy' with ⟨b, hb, hfb⟩
            have hb' : b = f.symm y := by
              have := congrArg f.symm hfb
              simpa using this
            rwa [← hb']⟩
        rw [hK'eq]
  · rw [Finset.card_image_of_injective]
    intro K₁ K₂ hEq
    ext a
    have hmem : f a ∈ K₁.map f.toEquiv.toEmbedding ↔ f a ∈ K₂.map f.toEquiv.toEmbedding := by
      simp only [hEq]
    simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk] at hmem
    constructor
    · intro ha
      obtain ⟨b, hb, hfb⟩ := hmem.mp ⟨a, ha, rfl⟩
      rwa [f.injective hfb] at hb
    · intro ha
      obtain ⟨b, hb, hfb⟩ := hmem.mpr ⟨a, ha, rfl⟩
      rwa [f.injective hfb] at hb

lemma cp_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    cp G = cp H := by
  classical
  unfold cp
  congr 1
  ext k
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨hQ, hcard⟩ := hP.map_iso e
    exact ⟨_, hQ, hcard⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨hP, hcard⟩ := hQ.map_iso e.symm
    exact ⟨_, hP, hcard⟩

/-! ### Sanity checks for `IsChordal` and `IsCliqueEdgePartition` -/

/-- Every induced subgraph of a chordal graph is chordal. -/
lemma IsChordal.induce {V : Type*} {G : SimpleGraph V} (hG : IsChordal G) (S : Set V) :
    IsChordal (G.induce S) := by
  intro v p hp hlen hcl
  let f : G.induce S ↪g G := Embedding.induce S
  exact hG (p.map f.toHom) (hp.map f.injective) (by simpa using hlen) (hcl.map f)

/-- Isomorphic graphs preserve chordality. -/
lemma IsChordal.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : IsChordal G) : IsChordal H := by
  intro v p hp hlen hcl
  let f : H ↪g G := e.symm.toEmbedding
  exact hG (p.map f.toHom) (hp.map f.injective) (by simpa using hlen) (hcl.map f)

/-- A chordal graph is equivalent to having no induced embedding of `cycleGraph k` for `k ≥ 4`. -/
theorem isChordal_iff_no_induced_cycleGraph {V : Type*} (G : SimpleGraph V) :
    IsChordal G ↔ ∀ k : ℕ, 4 ≤ k → IsEmpty (cycleGraph k ↪g G) := by
  constructor
  · intro hG k hk
    refine ⟨fun f => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    let c := cycleGraph.cycle m
    have hc_cyc : c.IsCycle := cycleGraph.isCycle_cycle
    have hc_len : 4 ≤ c.length := by rw [cycleGraph.length_cycle]; omega
    have hc_cl : c.IsChordless := by
      rw [Walk.isChordless_iff_forall_mem_edges]
      intro a b _ _ hab
      rw [cycleGraph_adj] at hab
      have hmem_succ : ∀ x : Fin (m + 3), s(x, x + 1) ∈ c.edges := by
        intro x
        have hi : m + 2 - x.val < c.length := by rw [cycleGraph.length_cycle]; omega
        have hidx : m + 2 - x.val < c.edges.length := by rw [Walk.length_edges]; exact hi
        have hstep : s(c.getVert (m + 2 - x.val), c.getVert (m + 2 - x.val + 1)) ∈ c.edges := by
          have hmem := List.getElem_mem hidx
          rwa [Walk.getElem_edges] at hmem
        have hv1 : c.getVert (m + 2 - x.val) = x + 1 := by
          rw [cycleGraph.getVert_cycle (by omega)]
          ext
          simp only [Fin.val_add, Fin.val_one]
          have hsub : m + 3 - (m + 2 - x.val) = x.val + 1 := by omega
          simp only [hsub]
        have hv2 : c.getVert (m + 2 - x.val + 1) = x := by
          rw [cycleGraph.getVert_cycle (by omega)]
          ext
          have hsub : m + 3 - (m + 2 - x.val + 1) = x.val := by omega
          simp only [hsub, Nat.mod_eq_of_lt x.isLt]
        rw [hv1, hv2, Sym2.eq_swap] at hstep
        exact hstep
      rcases hab with h1 | h1
      · have ha : a = b + 1 := by rw [← h1, add_sub_cancel]
        rw [ha, Sym2.eq_swap]; exact hmem_succ b
      · have hb : b = a + 1 := by rw [← h1, add_sub_cancel]
        rw [hb]; exact hmem_succ a
    exact hG (c.map f.toHom) (hc_cyc.map f.injective) (by simpa using hc_len) (hc_cl.map f)
  · intro hno v p hp hlen hcl
    have hkey : ∀ {i j : Fin p.length}, (j - i).val = 1 → G.Adj (p.getVert i) (p.getVert j) := by
      intro i j h
      rcases Nat.lt_or_ge j.val i.val with hij | hij
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)] at h
        have hi : i.val = p.length - 1 := by omega
        have hj : j.val = 0 := by omega
        rw [hi, hj, Walk.getVert_zero]
        exact p.adj_penultimate hp.not_nil
      · have hj : j.val = i.val + 1 := by
          rw [Fin.sub_val_of_le (Fin.le_def.mpr hij)] at h; omega
        rw [hj]
        exact p.adj_getVert_succ (by omega)
    have hinj : Function.Injective (fun i : Fin p.length => p.getVert i.val) := by
      intro i j hij
      have := hp.getVert_injOn' (Set.mem_Iio.mpr i.isLt) (Set.mem_Iio.mpr j.isLt) hij
      exact Fin.ext this
    have hmap_adj : ∀ {i j : Fin p.length},
        G.Adj (p.getVert i) (p.getVert j) ↔ (cycleGraph p.length).Adj i j := by
      intro i j
      constructor
      · intro hadj
        have he : s(p.getVert i, p.getVert j) ∈ p.edges :=
          hcl.mem_edges (p.getVert_mem_support i) (p.getVert_mem_support j) hadj
        rw [List.mem_iff_getElem] at he
        obtain ⟨k, hk, hkeq⟩ := he
        rw [Walk.length_edges] at hk
        rw [Walk.getElem_edges] at hkeq
        have hstep_adj : ∀ a b : Fin p.length,
            p.getVert a = p.getVert k ∧ p.getVert b = p.getVert (k + 1) →
            (cycleGraph p.length).Adj a b := by
          intro a b ⟨ha, hb⟩
          have ha' : a.val = k := hp.getVert_injOn' a.isLt hk ha
          rcases lt_or_eq_of_le (show k + 1 ≤ p.length by omega) with hk1 | hk1
          · have hb' : b.val = k + 1 := hp.getVert_injOn' b.isLt hk1 hb
            rw [cycleGraph_adj']
            right
            rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
          · have hb0 : p.getVert b = p.getVert 0 := by
              rw [hb, hk1, Walk.getVert_length, Walk.getVert_zero]
            have hb' : b.val = 0 := hp.getVert_injOn' b.isLt (Set.mem_Iio.mpr (by omega)) hb0
            rw [cycleGraph_adj']
            right
            have hal : a.val = p.length - 1 := by omega
            have hba : b.val < a.val := by omega
            rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hba)]
            omega
        have hcases : (p.getVert k = p.getVert i ∧ p.getVert (k + 1) = p.getVert j) ∨
            (p.getVert k = p.getVert j ∧ p.getVert (k + 1) = p.getVert i) := by
          simpa [Sym2.eq_iff] using hkeq
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hstep_adj i j ⟨h1.symm, h2.symm⟩
        · exact (hstep_adj j i ⟨h1.symm, h2.symm⟩).symm
      · intro hij
        exact (cycleGraph_adj'.mp hij).elim (fun h => (hkey h).symm) hkey
    exact (hno p.length hlen).false ⟨⟨fun i => p.getVert i.val, hinj⟩, hmap_adj⟩

/-- Any complete graph `⊤` is chordal. -/
lemma isChordal_top {V : Type*} : IsChordal (⊤ : SimpleGraph V) := by
  rw [isChordal_iff_no_induced_cycleGraph]
  intro k hk
  refine ⟨fun f => ?_⟩
  let i0 : Fin k := ⟨0, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have h02 : (⊤ : SimpleGraph V).Adj (f i0) (f i2) :=
    f.injective.ne (by simp [i0, i2, Fin.ext_iff])
  have hcyc : (cycleGraph k).Adj i0 i2 := f.map_adj_iff.mp h02
  rw [cycleGraph_adj'] at hcyc
  have hlt : i0 < i2 := Fin.lt_def.mpr (by simp [i0, i2])
  rcases hcyc with h1 | h1
  · rw [Fin.coe_sub_iff_lt.mpr hlt] at h1
    simp only [i0, i2] at h1
    omega
  · rw [Fin.sub_val_of_le (le_of_lt hlt)] at h1
    simp only [i0, i2] at h1
    omega

/-- Any edgeless graph `⊥` is chordal. -/
lemma isChordal_bot {V : Type*} : IsChordal (⊥ : SimpleGraph V) := by
  intro v p hp _ _
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj _ => exact hadj

/-- `C₄` is not chordal. -/
lemma not_isChordal_cycleGraph_four : ¬ IsChordal (cycleGraph 4) := by
  rw [isChordal_iff_no_induced_cycleGraph]
  intro h
  exact (h 4 (le_refl 4)).false Embedding.refl

/-- For any edgeless graph `⊥`, `cp(⊥) = 0`. -/
lemma cp_bot {V : Type*} : cp (⊥ : SimpleGraph V) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine cp_le_card (P := ∅) ⟨by simp, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v => exact False.elim he

/-- For any complete graph `⊤`, `cp(⊤) ≤ 1`. -/
lemma cp_top_le_one {V : Type*} [Fintype V] : cp (⊤ : SimpleGraph V) ≤ 1 := by
  have hP : IsCliqueEdgePartition (⊤ : SimpleGraph V) {Finset.univ} := by
    refine ⟨?_, ?_⟩
    · intro K hK
      rw [Finset.mem_singleton.mp hK]
      intro a _ b _ hab
      exact hab
    · intro e he
      refine ⟨Finset.univ, ⟨Finset.mem_singleton_self _, ?_, ?_⟩, ?_⟩
      · exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet he
      · intro v _; exact Finset.mem_univ v
      · intro K hK; exact Finset.mem_singleton.mp hK.1
  simpa using cp_le_card hP

end JSP000098
