import JSP000098.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

universe u

/-!
# Chordal Graph Fundamentals

This module establishes the foundational structural properties of finite chordal graphs:
1. Common neighbors of two nonadjacent vertices form a clique.
2. Rewiring a vertex to a clique preserves chordality.
3. Minimal vertex separators in chordal graphs are cliques.
4. Dirac's theorem: every noncomplete finite chordal graph has two nonadjacent simplicial vertices.
5. Existence of a perfect elimination ordering (PEO) ending in any prescribed clique `P`.
6. The chordal edge bound `e(G) + C(p, 2) ≤ (p - 1) * a` when `ω(G) ≤ p`.
7. Terminal characterization: a finite chordal graph in which any two nonadjacent simplicial
   vertices share the same open neighborhood is a complete-split graph.
-/

namespace JSP000098

open SimpleGraph

/-- A vertex `v` is simplicial in `G` if its open neighborhood is a clique. -/
def IsSimplicial {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  G.IsClique (G.neighborSet v)

/-- The complete-split graph on `V` with clique side `K : Finset V`: two distinct vertices are
adjacent iff at least one of them lies in `K`. -/
def completeSplitGraph {V : Type*} (K : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (u ∈ K ∨ v ∈ K)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance completeSplitGraph_decidableRel {V : Type*} [DecidableEq V] (K : Finset V) :
    DecidableRel (completeSplitGraph K).Adj := fun _ _ => by
  unfold completeSplitGraph
  infer_instance

lemma completeSplitGraph_adj {V : Type*} {K : Finset V} {u v : V} :
    (completeSplitGraph K).Adj u v ↔ u ≠ v ∧ (u ∈ K ∨ v ∈ K) := Iff.rfl

/-- Replacing vertex `u`'s open neighborhood by `N` (assuming `u ∉ N`). -/
def rewireVertex {V : Type*} (G : SimpleGraph V) (u : V) (N : Set V) : SimpleGraph V where
  Adj x y :=
    (x = u ∧ y ∈ N ∧ y ≠ u) ∨ (y = u ∧ x ∈ N ∧ x ≠ u) ∨ (x ≠ u ∧ y ≠ u ∧ G.Adj x y)
  symm := ⟨by
    intro x y h
    rcases h with ⟨rfl, hyN, hyu⟩ | ⟨rfl, hxN, hxu⟩ | ⟨hxu, hyu, hadj⟩
    · exact Or.inr (Or.inl ⟨rfl, hyN, hyu⟩)
    · exact Or.inl ⟨rfl, hxN, hxu⟩
    · exact Or.inr (Or.inr ⟨hyu, hxu, hadj.symm⟩)⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨rfl, _, hne⟩ | ⟨rfl, _, hne⟩ | ⟨_, _, hadj⟩
    · exact hne rfl
    · exact hne rfl
    · exact G.loopless.irrefl x hadj⟩

/-- Copying vertex `v`'s open neighborhood onto a nonadjacent vertex `u`. -/
def copyVertex {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  rewireVertex G u (G.neighborSet v)

/-! ### Common neighbors and rewiring -/

/-- In a chordal graph, the common neighbors of two nonadjacent distinct vertices form a clique. -/
lemma IsChordal.isClique_commonNeighbors {V : Type*} {G : SimpleGraph V} (hG : IsChordal G)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.IsClique (G.neighborSet u ∩ G.neighborSet v) := by
  intro y₁ hy₁ y₂ hy₂ hyne
  by_contra hy_nadj
  have huy₁ : G.Adj u y₁ := hy₁.1
  have hvy₁ : G.Adj v y₁ := hy₁.2
  have huy₂ : G.Adj u y₂ := hy₂.1
  have hvy₂ : G.Adj v y₂ := hy₂.2
  let f : Fin 4 → V
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => y₁
    | ⟨2, _⟩ => v
    | ⟨3, _⟩ => y₂
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact (huy₁.ne hab).elim
    · exact (huv hab).elim
    · exact (huy₂.ne hab).elim
    · exact (huy₁.ne hab.symm).elim
    · exact (hvy₁.ne hab.symm).elim
    · exact (hyne hab).elim
    · exact (huv hab.symm).elim
    · exact (hvy₁.ne hab).elim
    · exact (hvy₂.ne hab).elim
    · exact (huy₂.ne hab.symm).elim
    · exact (hyne hab.symm).elim
    · exact (hvy₂.ne hab.symm).elim
  have hmap : ∀ {a b : Fin 4}, G.Adj (f a) (f b) ↔ (cycleGraph 4).Adj a b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [f, cycleGraph_adj, huy₁, huy₁.symm, hvy₁, hvy₁.symm, huy₂, huy₂.symm, hvy₂, hvy₂.symm,
        hnadj, show ¬ G.Adj v u from fun h => hnadj h.symm,
        hy_nadj, show ¬ G.Adj y₂ y₁ from fun h => hy_nadj h.symm] <;>
      decide
  exact ((isChordal_iff_no_induced_cycleGraph G).mp hG 4 (le_refl 4)).false ⟨⟨f, hinj⟩, hmap⟩

/-- Rewiring a vertex `u` so that its new neighborhood `N` is a clique in `G` (with `u ∉ N`)
preserves chordality. -/
lemma IsChordal.rewireVertex {V : Type*} {G : SimpleGraph V} (hG : IsChordal G)
    {u : V} {N : Set V} (_huN : u ∉ N) (hN : G.IsClique N) :
    IsChordal (rewireVertex G u N) := by
  rw [isChordal_iff_no_induced_cycleGraph]
  intro k hk
  refine ⟨fun f => ?_⟩
  by_cases hmem : ∃ i : Fin k, f i = u
  · obtain ⟨i, hi⟩ := hmem
    have : NeZero k := ⟨by omega⟩
    let iPrev : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    let iNext : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hadj_prev : (cycleGraph k).Adj i iPrev := by
      rw [cycleGraph_adj']
      left
      by_cases hi0 : i.val = 0
      · have hp : iPrev.val = k - 1 := by
          simp only [iPrev, hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hlt : i < iPrev := Fin.lt_def.mpr (by omega)
        rw [Fin.coe_sub_iff_lt.mpr hlt]; omega
      · have hp : iPrev.val = i.val - 1 := by
          simp only [iPrev]
          have : i.val + k - 1 = (i.val - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    have hadj_next : (cycleGraph k).Adj i iNext := by
      rw [cycleGraph_adj']
      right
      by_cases hil : i.val + 1 = k
      · have hn : iNext.val = 0 := by simp [iNext, hil]
        have hlt : iNext < i := Fin.lt_def.mpr (by omega)
        rw [Fin.coe_sub_iff_lt.mpr hlt]; omega
      · have hn : iNext.val = i.val + 1 := by
          simp only [iNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    have hprev_N : f iPrev ∈ N ∧ f iPrev ≠ u := by
      have h := f.map_adj_iff.mpr hadj_prev
      rw [hi] at h
      rcases h with ⟨_, h1, h2⟩ | ⟨hEq, _, h2⟩ | ⟨hEq, _, _⟩
      · exact ⟨h1, h2⟩
      · exact (h2 rfl).elim
      · exact (hEq rfl).elim
    have hnext_N : f iNext ∈ N ∧ f iNext ≠ u := by
      have h := f.map_adj_iff.mpr hadj_next
      rw [hi] at h
      rcases h with ⟨_, h1, h2⟩ | ⟨hEq, _, h2⟩ | ⟨hEq, _, _⟩
      · exact ⟨h1, h2⟩
      · exact (h2 rfl).elim
      · exact (hEq rfl).elim
    have hne_idx : iPrev ≠ iNext := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [iPrev, iNext] at hval
      have h1 : (i.val + 1) % k = (i.val + k - 1) % k := hval.symm
      by_cases h0 : i.val = 0
      · rw [h0] at h1; simp only [zero_add] at h1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      · by_cases hl : i.val + 1 = k
        · rw [hl, Nat.mod_self] at h1
          have : i.val + k - 1 = (i.val - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1
          have : i.val + k - 1 = (i.val - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hne_f : f iPrev ≠ f iNext := f.injective.ne hne_idx
    have hadj_G : G.Adj (f iPrev) (f iNext) := hN hprev_N.1 hnext_N.1 hne_f
    have hadj_R : (JSP000098.rewireVertex G u N).Adj (f iPrev) (f iNext) :=
      Or.inr (Or.inr ⟨hprev_N.2, hnext_N.2, hadj_G⟩)
    have hadj_C : (cycleGraph k).Adj iPrev iNext := f.map_adj_iff.mp hadj_R
    rw [cycleGraph_adj'] at hadj_C
    have hdiff1 : (iNext - iPrev).val = 2 := by
      have hEq : iNext = iPrev + ⟨2, by omega⟩ := by
        ext
        simp only [Fin.val_add, iNext, iPrev]
        rw [Nat.mod_add_mod]
        have : i.val + k - 1 + 2 = (i.val + 1) + k := by omega
        rw [this, Nat.add_mod_right]
      rw [hEq, add_sub_cancel_left]
    have hdiff2 : (iPrev - iNext).val = k - 2 := by
      have hEq : iPrev = iNext + ⟨k - 2, by omega⟩ := by
        ext
        simp only [Fin.val_add, iNext, iPrev]
        rw [Nat.mod_add_mod]
        have : i.val + 1 + (k - 2) = i.val + k - 1 := by omega
        rw [this]
      rw [hEq, add_sub_cancel_left]
    rcases hadj_C with h1 | h1 <;> omega
  · push Not at hmem
    have hg : cycleGraph k ↪g G :=
      ⟨f.toEmbedding, fun {a b} => by
        have h := f.map_adj_iff (v := a) (w := b)
        have ha : f a ≠ u := hmem a
        have hb : f b ≠ u := hmem b
        constructor
        · intro hadj; exact h.mp (Or.inr (Or.inr ⟨ha, hb, hadj⟩))
        · intro hadj
          rcases h.mpr hadj with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1⟩
          · exact (ha h1).elim
          · exact (hb h1).elim
          · exact h1⟩
    exact ((isChordal_iff_no_induced_cycleGraph G).mp hG k hk).false hg

/-- Copying a simplicial vertex `v` onto a nonadjacent vertex `u` preserves chordality. -/
lemma IsChordal.copyVertex {V : Type*} {G : SimpleGraph V} (hG : IsChordal G)
    {u v : V} (hnadj : ¬ G.Adj u v) (hv : IsSimplicial G v) :
    IsChordal (copyVertex G u v) :=
  hG.rewireVertex (fun h => hnadj h.symm) hv

/-- Complete-split graphs are always chordal. -/
lemma isChordal_completeSplitGraph {V : Type*} (K : Finset V) :
    IsChordal (completeSplitGraph K) := by
  rw [isChordal_iff_no_induced_cycleGraph]
  intro k hk
  refine ⟨fun f => ?_⟩
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  let i3 : Fin k := ⟨3, by omega⟩
  have hadj01 : (cycleGraph k).Adj i0 i1 := by
    rw [cycleGraph_adj']; right
    rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp [i0, i1]))]; simp [i0, i1]
  have hnadj02 : ¬ (cycleGraph k).Adj i0 i2 := by
    rw [cycleGraph_adj']
    intro h
    have hlt : i0 < i2 := Fin.lt_def.mpr (by simp [i0, i2])
    rcases h with h1 | h1
    · rw [Fin.coe_sub_iff_lt.mpr hlt] at h1; simp [i0, i2] at h1; omega
    · rw [Fin.sub_val_of_le (le_of_lt hlt)] at h1; simp [i0, i2] at h1
  have h01 : f i0 ∈ K ∨ f i1 ∈ K := (f.map_adj_iff.mpr hadj01).2
  have h02_not : ¬ (f i0 ∈ K ∨ f i2 ∈ K) := by
    intro h
    exact hnadj02 (f.map_adj_iff.mp ⟨f.injective.ne (by simp [i0, i2, Fin.ext_iff]), h⟩)
  have hf0 : f i0 ∉ K := fun h => h02_not (Or.inl h)
  have hf1 : f i1 ∈ K := h01.resolve_left hf0
  have hnadj13 : ¬ (cycleGraph k).Adj i1 i3 := by
    rw [cycleGraph_adj']
    intro h
    have hlt : i1 < i3 := Fin.lt_def.mpr (by simp [i1, i3])
    rcases h with h1 | h1
    · rw [Fin.coe_sub_iff_lt.mpr hlt] at h1; simp [i1, i3] at h1; omega
    · rw [Fin.sub_val_of_le (le_of_lt hlt)] at h1; simp [i1, i3] at h1
  exact hnadj13 (f.map_adj_iff.mp ⟨f.injective.ne (by simp [i1, i3, Fin.ext_iff]), Or.inl hf1⟩)

/-! ### Minimal separators and Dirac's theorem -/

/-- A subset `S` separates `u` and `v` in `G` if `u, v ∉ S` and `u, v` are not reachable in `G - S`. -/
def IsSeparator {V : Type*} (G : SimpleGraph V) (u v : V) (S : Finset V) : Prop :=
  ∃ (hu : u ∉ S) (hv : v ∉ S),
    ¬ (G.induce ((S : Set V)ᶜ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

/-- A shortest walk between two vertices in a graph is a chordless path. -/
lemma isPath_and_isChordless_of_shortest_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hmin : ∀ q : G.Walk u v, p.length ≤ q.length) :
    p.IsPath ∧ p.IsChordless := by
  classical
  have hp_path : p.IsPath :=
    p.bypass_eq_self_iff_isPath.mp (p.length_le_bypass_length_iff.mp (hmin p.bypass))
  refine ⟨hp_path, ?_⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb hab
  obtain ⟨i, hi_eq, hi⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨j, hj_eq, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  subst hi_eq hj_eq
  have hsym : ∀ {i j : ℕ}, i ≤ j → j ≤ p.length →
      G.Adj (p.getVert i) (p.getVert j) → s(p.getVert i, p.getVert j) ∈ p.edges := by
    intro i j hij hjlen hadj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact (G.loopless.irrefl _ hadj).elim
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc | hgt
    · rw [← hsucc]
      have hidx : i < p.edges.length := by rw [Walk.length_edges]; omega
      have hmem := List.getElem_mem hidx
      rwa [Walk.getElem_edges] at hmem
    · exfalso
      let p1 : G.Walk u (p.getVert i) := p.takeUntil (p.getVert i) (p.getVert_mem_support i)
      let p2 : G.Walk (p.getVert j) v := p.dropUntil (p.getVert j) (p.getVert_mem_support j)
      have hp1_len : p1.length = i := by
        have hspec := p.take_spec (p.getVert_mem_support i)
        have h1 : p.getVert p1.length = p.getVert i := by
          have := Walk.getVert_append p1 (p.dropUntil (p.getVert i) (p.getVert_mem_support i))
            p1.length
          rw [hspec] at this
          simpa using this
        have hle1 : p1.length ≤ p.length := by
          have := congrArg Walk.length hspec
          simp only [Walk.length_append] at this
          change (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).length ≤ p.length
          omega
        exact hp_path.getVert_injOn (Set.mem_Iic.mpr hle1) (Set.mem_Iic.mpr (by omega)) h1
      have hp2_len : p2.length = p.length - j := by
        have hspec := p.take_spec (p.getVert_mem_support j)
        have ht_len : (p.takeUntil (p.getVert j) (p.getVert_mem_support j)).length = j := by
          have h1 : p.getVert (p.takeUntil (p.getVert j) (p.getVert_mem_support j)).length =
              p.getVert j := by
            have := Walk.getVert_append (p.takeUntil (p.getVert j) (p.getVert_mem_support j))
              p2 (p.takeUntil (p.getVert j) (p.getVert_mem_support j)).length
            rw [hspec] at this
            simpa using this
          have hle2 : (p.takeUntil (p.getVert j) (p.getVert_mem_support j)).length ≤ p.length := by
            have := congrArg Walk.length hspec
            rw [Walk.length_append] at this; omega
          exact hp_path.getVert_injOn (Set.mem_Iic.mpr hle2) (Set.mem_Iic.mpr hjlen) h1
        have hlen_eq := congrArg Walk.length hspec
        simp only [Walk.length_append, ht_len] at hlen_eq
        change (p.dropUntil (p.getVert j) (p.getVert_mem_support j)).length = p.length - j
        omega
      let q : G.Walk u v := p1.append (Walk.cons hadj p2)
      have hqlen : q.length = i + 1 + (p.length - j) := by
        simp only [q, Walk.length_append, Walk.length_cons, hp1_len, hp2_len]
        omega
      have := hmin q
      omega
  rcases le_total i j with hij | hji
  · exact hsym hij hj hab
  · rw [Sym2.eq_swap]; exact hsym hji hi hab.symm

/-- Existence of a shortest walk whenever two vertices are reachable. -/
lemma exists_shortest_walk {V : Type*} {G : SimpleGraph V} {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, ∀ q : G.Walk u v, p.length ≤ q.length := by
  classical
  have hex : ∃ n : ℕ, ∃ p : G.Walk u v, p.length = n := by
    obtain ⟨p⟩ := hr; exact ⟨p.length, p, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  exact ⟨p, fun q => hp.symm ▸ Nat.find_min' hex ⟨q, rfl⟩⟩

/-- Every minimal vertex separator in a finite chordal graph is a clique. -/
lemma IsChordal.isClique_minimal_separator {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : IsChordal G) {u v : V}
    {S : Finset V} (hS : IsSeparator G u v S)
    (hmin : ∀ S' : Finset V, S' ⊂ S → ¬ IsSeparator G u v S') :
    G.IsClique (S : Set V) := by
  classical
  obtain ⟨huS_not, hvS_not, hnotreach⟩ := hS
  let Sc : Set V := (S : Set V)ᶜ
  let H := G.induce Sc
  have huS : u ∈ Sc := huS_not
  have hvS : v ∈ Sc := hvS_not
  let Cu : Set V := {w | ∃ hw : w ∈ Sc, H.Reachable ⟨u, huS⟩ ⟨w, hw⟩}
  let Cv : Set V := {w | ∃ hw : w ∈ Sc, H.Reachable ⟨v, hvS⟩ ⟨w, hw⟩}
  have hCu_sub : Cu ⊆ Sc := fun _ ⟨hw, _⟩ => hw
  have hCv_sub : Cv ⊆ Sc := fun _ ⟨hw, _⟩ => hw
  have hdisj : Disjoint Cu Cv := by
    rw [Set.disjoint_left]
    intro w ⟨_, hru⟩ ⟨_, hrv⟩
    exact hnotreach (hru.trans hrv.symm)
  have hno_edge : ∀ a ∈ Cu, ∀ b ∈ Cv, ¬ G.Adj a b := by
    intro a ⟨ha, hru⟩ b ⟨hb, hrv⟩ hab
    have hrab : H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := Adj.reachable hab
    exact hnotreach ((hru.trans hrab).trans hrv.symm)
  have hfirst_hit : ∀ (x : V) (hx : x ∈ S) (C : Set V)
      (_hC_sub : C ⊆ Sc)
      (hC_closed : ∀ a ∈ C, ∀ c ∈ Sc, G.Adj a c → c ∈ C),
      let Sxc : Set V := ((S.erase x : Finset V) : Set V)ᶜ
      ∀ {a b : Sxc} (q : (G.induce Sxc).Walk a b),
      a.1 ∈ C → (⟨x, by simp [Sxc]⟩ : Sxc) ∈ q.support →
      ∃ z ∈ C, G.Adj x z := by
    intro x hx C hC_sub hC_closed Sxc a b q
    induction q with
    | @nil a =>
      intro haC hmem
      simp only [Walk.support_nil, List.mem_singleton] at hmem
      have hax : a.1 = x := congrArg Subtype.val hmem.symm
      have ha_notS : a.1 ∉ S := hC_sub haC
      exact absurd (hax ▸ hx) ha_notS
    | @cons a c b hac q ih =>
      intro haC hmem
      by_cases hcx : c.1 = x
      · exact ⟨a.1, haC, by rw [← hcx]; exact hac.symm⟩
      · have hcS : c.1 ∈ Sc := by
          have hc' : c.1 ∉ S.erase x := c.2
          intro hmemS; exact hc' (Finset.mem_erase.mpr ⟨hcx, hmemS⟩)
        have hcC : c.1 ∈ C := hC_closed a.1 haC c.1 hcS hac
        have hax : a.1 ≠ x := fun h => absurd (h ▸ hx) (hC_sub haC)
        have hmem' : (⟨x, by simp [Sxc]⟩ : Sxc) ∈ q.support := by
          rw [Walk.support_cons, List.mem_cons] at hmem
          exact hmem.resolve_left (fun h => hax (congrArg Subtype.val h.symm))
        exact ih hcC hmem'
  have hex_nbr : ∀ x ∈ S, (∃ a ∈ Cu, G.Adj x a) ∧ (∃ b ∈ Cv, G.Adj x b) := by
    intro x hx
    let Sxc : Set V := ((S.erase x : Finset V) : Set V)ᶜ
    have hnot : ¬ IsSeparator G u v (S.erase x) := hmin (S.erase x) (Finset.erase_ssubset hx)
    have hu' : u ∉ S.erase x := fun h => huS_not (Finset.mem_of_mem_erase h)
    have hv' : v ∉ S.erase x := fun h => hvS_not (Finset.mem_of_mem_erase h)
    have hreach : (G.induce Sxc).Reachable ⟨u, hu'⟩ ⟨v, hv'⟩ := by
      by_contra hn; exact hnot ⟨hu', hv', hn⟩
    obtain ⟨w⟩ := hreach
    have hx_sub : x ∈ Sxc := by simp [Sxc]
    have hx_mem : (⟨x, hx_sub⟩ : Sxc) ∈ w.support := by
      by_contra hnx
      have hlift : ∀ {a b : Sxc} (q : (G.induce Sxc).Walk a b),
          ⟨x, hx_sub⟩ ∉ q.support →
          ∀ (ha : a.1 ∈ Sc) (hb : b.1 ∈ Sc),
          H.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro _ ha hb; exact Reachable.refl _
        | @cons a c b hac q ih =>
          intro hnotx ha hb
          have hc_ne : c.1 ≠ x := fun h => hnotx (by
            rw [Walk.support_cons]; right
            have : c = ⟨x, hx_sub⟩ := Subtype.ext h
            rw [← this]; exact Walk.start_mem_support q)
          have hc_notS : c.1 ∈ Sc := by
            have hc' : c.1 ∉ S.erase x := c.2
            intro hmem; exact hc' (Finset.mem_erase.mpr ⟨hc_ne, hmem⟩)
          have hnotx_q : ⟨x, hx_sub⟩ ∉ q.support := fun h =>
            hnotx (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h)
          exact (Adj.reachable (G := H) (u := ⟨a.1, ha⟩) (v := ⟨c.1, hc_notS⟩) hac).trans
            (ih hnotx_q hc_notS hb)
      exact hnotreach (hlift w hnx huS hvS)
    have hCu_closed : ∀ a ∈ Cu, ∀ c ∈ Sc, G.Adj a c → c ∈ Cu := by
      intro a ⟨ha, hru⟩ c hc hac
      exact ⟨hc, hru.trans (Adj.reachable (G := H) (u := ⟨a, ha⟩) (v := ⟨c, hc⟩) hac)⟩
    have hCv_closed : ∀ a ∈ Cv, ∀ c ∈ Sc, G.Adj a c → c ∈ Cv := by
      intro a ⟨ha, hrv⟩ c hc hac
      exact ⟨hc, hrv.trans (Adj.reachable (G := H) (u := ⟨a, ha⟩) (v := ⟨c, hc⟩) hac)⟩
    refine ⟨hfirst_hit x hx Cu hCu_sub hCu_closed w ⟨huS, Reachable.refl _⟩ hx_mem,
      hfirst_hit x hx Cv hCv_sub hCv_closed w.reverse ⟨hvS, Reachable.refl _⟩
        (by simpa using hx_mem)⟩
  intro x hx y hy hxy
  by_contra hnadj_xy
  obtain ⟨⟨a₁, ha₁, hxa₁⟩, ⟨b₁, hb₁, hxb₁⟩⟩ := hex_nbr x hx
  obtain ⟨⟨a₂, ha₂, hya₂⟩, ⟨b₂, hb₂, hyb₂⟩⟩ := hex_nbr y hy
  let Tu : Set V := Cu ∪ {x, y}
  let Tv : Set V := Cv ∪ {x, y}
  let Gu := G.induce Tu
  let Gv := G.induce Tv
  have hxTu : x ∈ Tu := Or.inr (Or.inl rfl)
  have hyTu : y ∈ Tu := Or.inr (Or.inr rfl)
  have hxTv : x ∈ Tv := Or.inr (Or.inl rfl)
  have hyTv : y ∈ Tv := Or.inr (Or.inr rfl)
  have hreach_u : Gu.Reachable ⟨x, hxTu⟩ ⟨y, hyTu⟩ := by
    have hlift_H : ∀ {z₁ z₂ : Sc} (q : H.Walk z₁ z₂)
        (hz₁ : z₁.1 ∈ Cu) (hz₂ : z₂.1 ∈ Cu),
        Gu.Reachable ⟨z₁.1, Or.inl hz₁⟩ ⟨z₂.1, Or.inl hz₂⟩ := by
      intro z₁ z₂ q
      induction q with
      | nil => intro _ _; exact Reachable.refl _
      | @cons z₁ z₃ z₂ h13 q ih =>
        intro hz₁ hz₂
        obtain ⟨_, hr₁⟩ := hz₁
        have hz₃ : z₃.1 ∈ Cu := ⟨z₃.2, hr₁.trans (Adj.reachable (G := H) h13)⟩
        exact (Adj.reachable (G := Gu) (u := ⟨z₁.1, Or.inl ⟨_, hr₁⟩⟩)
          (v := ⟨z₃.1, Or.inl hz₃⟩) h13).trans (ih hz₃ hz₂)
    obtain ⟨ha₁S, hra₁⟩ := ha₁
    obtain ⟨ha₂S, hra₂⟩ := ha₂
    obtain ⟨qa⟩ := hra₁.symm.trans hra₂
    have hr_a : Gu.Reachable ⟨a₁, Or.inl ⟨ha₁S, hra₁⟩⟩ ⟨a₂, Or.inl ⟨ha₂S, hra₂⟩⟩ :=
      hlift_H qa ⟨ha₁S, hra₁⟩ ⟨ha₂S, hra₂⟩
    exact ((Adj.reachable (G := Gu) (u := ⟨x, hxTu⟩) (v := ⟨a₁, Or.inl ⟨ha₁S, hra₁⟩⟩) hxa₁).trans
      hr_a).trans
      (Adj.reachable (G := Gu) (u := ⟨a₂, Or.inl ⟨ha₂S, hra₂⟩⟩) (v := ⟨y, hyTu⟩) hya₂.symm)
  have hreach_v : Gv.Reachable ⟨y, hyTv⟩ ⟨x, hxTv⟩ := by
    have hlift_H : ∀ {z₁ z₂ : Sc} (q : H.Walk z₁ z₂)
        (hz₁ : z₁.1 ∈ Cv) (hz₂ : z₂.1 ∈ Cv),
        Gv.Reachable ⟨z₁.1, Or.inl hz₁⟩ ⟨z₂.1, Or.inl hz₂⟩ := by
      intro z₁ z₂ q
      induction q with
      | nil => intro _ _; exact Reachable.refl _
      | @cons z₁ z₃ z₂ h13 q ih =>
        intro hz₁ hz₂
        obtain ⟨_, hr₁⟩ := hz₁
        have hz₃ : z₃.1 ∈ Cv := ⟨z₃.2, hr₁.trans (Adj.reachable (G := H) h13)⟩
        exact (Adj.reachable (G := Gv) (u := ⟨z₁.1, Or.inl ⟨_, hr₁⟩⟩)
          (v := ⟨z₃.1, Or.inl hz₃⟩) h13).trans (ih hz₃ hz₂)
    obtain ⟨hb₁S, hrb₁⟩ := hb₁
    obtain ⟨hb₂S, hrb₂⟩ := hb₂
    obtain ⟨qb⟩ := hrb₂.symm.trans hrb₁
    have hr_b : Gv.Reachable ⟨b₂, Or.inl ⟨hb₂S, hrb₂⟩⟩ ⟨b₁, Or.inl ⟨hb₁S, hrb₁⟩⟩ :=
      hlift_H qb ⟨hb₂S, hrb₂⟩ ⟨hb₁S, hrb₁⟩
    exact ((Adj.reachable (G := Gv) (u := ⟨y, hyTv⟩) (v := ⟨b₂, Or.inl ⟨hb₂S, hrb₂⟩⟩) hyb₂).trans
      hr_b).trans
      (Adj.reachable (G := Gv) (u := ⟨b₁, Or.inl ⟨hb₁S, hrb₁⟩⟩) (v := ⟨x, hxTv⟩) hxb₁.symm)
  obtain ⟨p₁, hp₁_min⟩ := exists_shortest_walk hreach_u
  obtain ⟨p₂, hp₂_min⟩ := exists_shortest_walk hreach_v
  obtain ⟨hp₁_path, hp₁_cl⟩ := isPath_and_isChordless_of_shortest_walk hp₁_min
  obtain ⟨hp₂_path, hp₂_cl⟩ := isPath_and_isChordless_of_shortest_walk hp₂_min
  let f₁ : Gu ↪g G := Embedding.induce Tu
  let f₂ : Gv ↪g G := Embedding.induce Tv
  let q₁ : G.Walk x y := p₁.map f₁.toHom
  let q₂ : G.Walk y x := p₂.map f₂.toHom
  have hq₁_path : q₁.IsPath := hp₁_path.map f₁.injective
  have hq₂_path : q₂.IsPath := hp₂_path.map f₂.injective
  have hq₁_cl : q₁.IsChordless := hp₁_cl.map f₁
  have hq₂_cl : q₂.IsChordless := hp₂_cl.map f₂
  have hq₁_len : 2 ≤ q₁.length := by
    by_contra hlt
    have hle : q₁.length ≤ 1 := by omega
    cases hq : q₁ with
    | nil => exact hxy rfl
    | cons hadj rest =>
      cases rest with
      | nil => exact hnadj_xy hadj
      | cons _ _ => rw [hq] at hle; simp only [Walk.length_cons] at hle; omega
  have hq₂_len : 2 ≤ q₂.length := by
    by_contra hlt
    have hle : q₂.length ≤ 1 := by omega
    cases hq : q₂ with
    | nil => exact hxy rfl
    | cons hadj rest =>
      cases rest with
      | nil => exact hnadj_xy hadj.symm
      | cons _ _ => rw [hq] at hle; simp only [Walk.length_cons] at hle; omega
  let c : G.Walk x x := q₁.append q₂
  have hc_len : 4 ≤ c.length := by simp only [c, Walk.length_append]; omega
  have hq₁_sup : ∀ z ∈ q₁.support, z ∈ Tu := by
    intro z hz
    have hz' : z ∈ (p₁.map f₁.toHom).support := hz
    rw [Walk.support_map, List.mem_map] at hz'
    obtain ⟨w, _, rfl⟩ := hz'
    exact w.2
  have hq₂_sup : ∀ z ∈ q₂.support, z ∈ Tv := by
    intro z hz
    have hz' : z ∈ (p₂.map f₂.toHom).support := hz
    rw [Walk.support_map, List.mem_map] at hz'
    obtain ⟨w, _, rfl⟩ := hz'
    exact w.2
  have hsup_cons : ∀ {a b : V} (w : G.Walk a b), w.support = a :: w.support.tail := by
    intro a b w; cases w <;> rfl
  have hq₁_tail_sub : ∀ z ∈ q₁.support.tail, z ∈ Cu ∨ z = y := by
    intro z hz
    have hmem : z ∈ q₁.support := List.mem_of_mem_tail hz
    have hzx : z ≠ x := by
      intro rfl
      have hnd := hq₁_path.support_nodup
      rw [hsup_cons q₁, List.nodup_cons] at hnd
      exact hnd.1 hz
    rcases hq₁_sup z hmem with hCu | rfl | rfl
    · exact Or.inl hCu
    · exact (hzx rfl).elim
    · exact Or.inr rfl
  have hq₂_tail_sub : ∀ z ∈ q₂.support.tail, z ∈ Cv ∨ z = x := by
    intro z hz
    have hmem : z ∈ q₂.support := List.mem_of_mem_tail hz
    have hzy : z ≠ y := by
      intro rfl
      have hnd := hq₂_path.support_nodup
      rw [hsup_cons q₂, List.nodup_cons] at hnd
      exact hnd.1 hz
    rcases hq₂_sup z hmem with hCv | rfl | rfl
    · exact Or.inl hCv
    · exact Or.inr rfl
    · exact (hzy rfl).elim
  have hc_tail_nd : c.support.tail.Nodup := by
    have hsup : c.support.tail = q₁.support.tail ++ q₂.support.tail := by
      have h1 : c.support = q₁.support ++ q₂.support.tail := Walk.support_append q₁ q₂
      rw [h1]
      conv_lhs => rw [hsup_cons q₁, List.cons_append, List.tail_cons]
    rw [hsup, List.nodup_append]
    refine ⟨hq₁_path.support_nodup.tail, hq₂_path.support_nodup.tail, ?_⟩
    intro z hz₁ w hw₂ heq
    subst heq
    rcases hq₁_tail_sub z hz₁ with hCu | rfl <;> rcases hq₂_tail_sub z hw₂ with hCv | rfl
    · exact Set.disjoint_left.mp hdisj hCu hCv
    · exact (hCu_sub hCu) hx
    · exact (hCv_sub hCv) hy
    · exact hxy rfl
  have hc_cyc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def]
    have hne : ¬ c.Nil := fun h => by rw [h.eq_nil] at hc_len; simp at hc_len
    rwa [Walk.support_tail_of_not_nil c hne]
  have hc_cl : c.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro a b ha hb hab
    have hcsup_eq : ∀ z, z ∈ c.support → z ∈ q₁.support ∨ z ∈ q₂.support := by
      intro z hz
      simp only [c, Walk.support_append, List.mem_append] at hz
      rcases hz with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_of_mem_tail h2)
    have hcedges : ∀ e, e ∈ q₁.edges ∨ e ∈ q₂.edges → e ∈ c.edges := by
      intro e he
      simp only [c, Walk.edges_append, List.mem_append]
      exact he
    rcases hcsup_eq a ha with ha1 | ha2 <;> rcases hcsup_eq b hb with hb1 | hb2
    · exact hcedges _ (Or.inl (hq₁_cl.mem_edges ha1 hb1 hab))
    · by_cases ha_xy : a = x ∨ a = y
      · have ha2' : a ∈ q₂.support := by
          rcases ha_xy with rfl | rfl
          · exact Walk.end_mem_support q₂
          · exact Walk.start_mem_support q₂
        exact hcedges _ (Or.inr (hq₂_cl.mem_edges ha2' hb2 hab))
      · by_cases hb_xy : b = x ∨ b = y
        · have hb1' : b ∈ q₁.support := by
            rcases hb_xy with rfl | rfl
            · exact Walk.start_mem_support q₁
            · exact Walk.end_mem_support q₁
          exact hcedges _ (Or.inl (hq₁_cl.mem_edges ha1 hb1' hab))
        · push Not at ha_xy hb_xy
          have haCu : a ∈ Cu := by
            rcases hq₁_sup a ha1 with h | rfl | rfl
            · exact h
            · exact (ha_xy.1 rfl).elim
            · exact (ha_xy.2 rfl).elim
          have hbCv : b ∈ Cv := by
            rcases hq₂_sup b hb2 with h | rfl | rfl
            · exact h
            · exact (hb_xy.1 rfl).elim
            · exact (hb_xy.2 rfl).elim
          exact (hno_edge a haCu b hbCv hab).elim
    · by_cases hb_xy : b = x ∨ b = y
      · have hb2' : b ∈ q₂.support := by
          rcases hb_xy with rfl | rfl
          · exact Walk.end_mem_support q₂
          · exact Walk.start_mem_support q₂
        exact hcedges _ (Or.inr (hq₂_cl.mem_edges ha2 hb2' hab))
      · by_cases ha_xy : a = x ∨ a = y
        · have ha1' : a ∈ q₁.support := by
            rcases ha_xy with rfl | rfl
            · exact Walk.start_mem_support q₁
            · exact Walk.end_mem_support q₁
          exact hcedges _ (Or.inl (hq₁_cl.mem_edges ha1' hb1 hab))
        · push Not at ha_xy hb_xy
          have haCv : a ∈ Cv := by
            rcases hq₂_sup a ha2 with h | rfl | rfl
            · exact h
            · exact (ha_xy.1 rfl).elim
            · exact (ha_xy.2 rfl).elim
          have hbCu : b ∈ Cu := by
            rcases hq₁_sup b hb1 with h | rfl | rfl
            · exact h
            · exact (hb_xy.1 rfl).elim
            · exact (hb_xy.2 rfl).elim
          exact (hno_edge b hbCu a haCv hab.symm).elim
    · exact hcedges _ (Or.inr (hq₂_cl.mem_edges ha2 hb2 hab))
  exact hG c hc_cyc hc_len hc_cl

/-- Dirac's Theorem (1961): Every finite noncomplete chordal graph has two distinct nonadjacent
simplicial vertices. -/
theorem IsChordal.exists_two_nonadj_simplicial {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : IsChordal G)
    (hnoncomp : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) :
    ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b ∧ IsSimplicial G a ∧ IsSimplicial G b := by
  classical
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → IsChordal H → (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v) →
      ∃ a b : W, a ≠ b ∧ ¬ H.Adj a b ∧ IsSimplicial H a ∧ IsSimplicial H b by
    exact h (Fintype.card V) G rfl hG hnoncomp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard hH ⟨u, v, huv, hnadj⟩
    classical
    let S₀ : Finset W := (Finset.univ.erase u).erase v
    have hS₀_sep : IsSeparator H u v S₀ := by
      have hu₀ : u ∉ S₀ := by simp [S₀, huv]
      have hv₀ : v ∉ S₀ := by simp [S₀]
      refine ⟨hu₀, hv₀, ?_⟩
      rintro ⟨w⟩
      cases w with
      | nil => exact huv rfl
      | @cons _ c _ hac _ =>
        have hc : c.1 = u ∨ c.1 = v := by
          have hc' : c.1 ∉ S₀ := c.2
          simp only [S₀, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hc'
          by_cases hcv : c.1 = v
          · exact Or.inr hcv
          · exact Or.inl (hc' hcv)
        have hac' : H.Adj u c.1 := hac
        rcases hc with hcu | hcv
        · rw [hcu] at hac'; exact H.loopless.irrefl u hac'
        · rw [hcv] at hac'; exact hnadj hac'
    have hex_sep : ∃ k : ℕ, ∃ S : Finset W, IsSeparator H u v S ∧ S.card = k :=
      ⟨S₀.card, S₀, hS₀_sep, rfl⟩
    obtain ⟨S, hS_sep, hS_card⟩ := Nat.find_spec hex_sep
    have hS_min : ∀ S' : Finset W, S' ⊂ S → ¬ IsSeparator H u v S' := by
      intro S' hss hsep'
      have hlt : S'.card < S.card := Finset.card_lt_card hss
      have hle : Nat.find hex_sep ≤ S'.card := Nat.find_min' hex_sep ⟨S', hsep', rfl⟩
      omega
    have hS_clique : H.IsClique (S : Set W) := hH.isClique_minimal_separator hS_sep hS_min
    obtain ⟨huS, hvS, hnotreach⟩ := hS_sep
    let HS := H.induce ((S : Set W)ᶜ)
    let Cu : Finset W := Finset.univ.filter (fun w => ∃ hw : w ∉ S, HS.Reachable ⟨u, huS⟩ ⟨w, hw⟩)
    let Cv : Finset W := Finset.univ.filter (fun w => ∃ hw : w ∉ S, HS.Reachable ⟨v, hvS⟩ ⟨w, hw⟩)
    have huCu : u ∈ Cu := by simp [Cu, huS]
    have hvCv : v ∈ Cv := by simp [Cv, hvS]
    have hCuS : Disjoint Cu S := by
      rw [Finset.disjoint_left]
      intro w hwCu hwS
      simp only [Cu, Finset.mem_filter, Finset.mem_univ, true_and] at hwCu
      exact hwCu.1 hwS
    have hCvS : Disjoint Cv S := by
      rw [Finset.disjoint_left]
      intro w hwCv hwS
      simp only [Cv, Finset.mem_filter, Finset.mem_univ, true_and] at hwCv
      exact hwCv.1 hwS
    have hCuCv : Disjoint Cu Cv := by
      rw [Finset.disjoint_left]
      intro w hwCu hwCv
      simp only [Cu, Cv, Finset.mem_filter, Finset.mem_univ, true_and] at hwCu hwCv
      exact hnotreach (hwCu.2.trans hwCv.2.symm)
    have hCu_nbr : ∀ a ∈ Cu, ∀ z : W, H.Adj a z → z ∈ Cu ∪ S := by
      intro a ha z haz
      by_cases hzS : z ∈ S
      · exact Finset.mem_union_right _ hzS
      · apply Finset.mem_union_left
        simp only [Cu, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ⟨hzS, ha.2.trans (Adj.reachable (G := HS) (u := ⟨a, ha.1⟩) (v := ⟨z, hzS⟩) haz)⟩
    have hCv_nbr : ∀ b ∈ Cv, ∀ z : W, H.Adj b z → z ∈ Cv ∪ S := by
      intro b hb z hbz
      by_cases hzS : z ∈ S
      · exact Finset.mem_union_right _ hzS
      · apply Finset.mem_union_left
        simp only [Cv, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact ⟨hzS, hb.2.trans (Adj.reachable (G := HS) (u := ⟨b, hb.1⟩) (v := ⟨z, hzS⟩) hbz)⟩
    have hfind : ∀ (C : Finset W) (other : W), C.Nonempty → Disjoint C S →
        other ∉ C ∪ S → (∀ a ∈ C, ∀ z : W, H.Adj a z → z ∈ C ∪ S) →
        ∃ a ∈ C, IsSimplicial H a := by
      intro C other hCne hCS hother hCnbr
      let T : Finset W := C ∪ S
      let HT := H.induce (T : Set W)
      have hT_card : Fintype.card (T : Set W) < n := by
        have hcoe : Fintype.card (T : Set W) = T.card := by simp
        rw [hcoe, ← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ T, fun h => hother (by
            change other ∈ T; rw [h]; exact Finset.mem_univ other)⟩)
      have hHT_chordal : IsChordal HT := hH.induce (T : Set W)
      by_cases hcomp : ∀ x y : (T : Set W), x ≠ y → HT.Adj x y
      · obtain ⟨a, haC⟩ := hCne
        refine ⟨a, haC, fun z₁ hz₁ z₂ hz₂ hz12 => ?_⟩
        exact hcomp ⟨z₁, hCnbr a haC z₁ hz₁⟩ ⟨z₂, hCnbr a haC z₂ hz₂⟩
          (fun h => hz12 (congrArg Subtype.val h))
      · push Not at hcomp
        obtain ⟨x, y, hxy, hxnadj⟩ := hcomp
        obtain ⟨a, b, hab, hnab, hsa, hsb⟩ :=
          ih (Fintype.card (T : Set W)) hT_card HT rfl hHT_chordal ⟨x, y, hxy, hxnadj⟩
        have ha_or_b : a.1 ∈ C ∨ b.1 ∈ C := by
          by_contra hnot
          push Not at hnot
          have haS : a.1 ∈ S := (Finset.mem_union.mp a.2).resolve_left hnot.1
          have hbS : b.1 ∈ S := (Finset.mem_union.mp b.2).resolve_left hnot.2
          exact hnab (hS_clique haS hbS (fun h => hab (Subtype.ext h)))
        have hsimp_lift : ∀ c : (T : Set W), c.1 ∈ C → IsSimplicial HT c → IsSimplicial H c.1 := by
          intro c hcC hsc z₁ hz₁ z₂ hz₂ hz12
          exact hsc (x := ⟨z₁, hCnbr c.1 hcC z₁ hz₁⟩) hz₁ (y := ⟨z₂, hCnbr c.1 hcC z₂ hz₂⟩) hz₂
            (fun h => hz12 (congrArg Subtype.val h))
        rcases ha_or_b with haC | hbC
        · exact ⟨a.1, haC, hsimp_lift a haC hsa⟩
        · exact ⟨b.1, hbC, hsimp_lift b hbC hsb⟩
    have hv_not_CuS : v ∉ Cu ∪ S := by
      rw [Finset.mem_union]; push Not
      exact ⟨fun h => Finset.disjoint_left.mp hCuCv h hvCv, hvS⟩
    have hu_not_CvS : u ∉ Cv ∪ S := by
      rw [Finset.mem_union]; push Not
      exact ⟨fun h => Finset.disjoint_left.mp hCuCv huCu h, huS⟩
    obtain ⟨a, haCu, hsa⟩ := hfind Cu v ⟨u, huCu⟩ hCuS hv_not_CuS hCu_nbr
    obtain ⟨b, hbCv, hsb⟩ := hfind Cv u ⟨v, hvCv⟩ hCvS hu_not_CvS hCv_nbr
    have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hCuCv haCu (h ▸ hbCv)
    have hab_nadj : ¬ H.Adj a b := fun hadj => by
      have hbCuS := hCu_nbr a haCu b hadj
      rcases Finset.mem_union.mp hbCuS with hbCu | hbS
      · exact Finset.disjoint_left.mp hCuCv hbCu hbCv
      · exact Finset.disjoint_left.mp hCvS hbCv hbS
    exact ⟨a, b, hab_ne, hab_nadj, hsa, hsb⟩

/-- Every nonempty finite chordal graph has a simplicial vertex outside any proper clique `P`. -/
lemma IsChordal.exists_simplicial_outside_clique {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsChordal G) {P : Finset V} (hP : G.IsClique (P : Set V))
    (hne : ∃ u : V, u ∉ P) :
    ∃ u : V, u ∉ P ∧ IsSimplicial G u := by
  by_cases hcomp : ∀ x y : V, x ≠ y → G.Adj x y
  · obtain ⟨u, hu⟩ := hne
    exact ⟨u, hu, fun x _ y _ hxy => hcomp x y hxy⟩
  · push Not at hcomp
    obtain ⟨a, b, hab, hnab, hsa, hsb⟩ := hG.exists_two_nonadj_simplicial hcomp
    by_cases ha : a ∈ P
    · have hb : b ∉ P := fun hb => hnab (hP ha hb hab)
      exact ⟨b, hb, hsb⟩
    · exact ⟨a, ha, hsa⟩

/-! ### Perfect elimination ordering ending in a clique `P` -/

/-- A perfect elimination ordering of `G` given as a bijection `ord : V ≃ Fin (Fintype.card V)`:
for every vertex `v`, its later neighbors form a clique in `G`. -/
def IsPEO {V : Type*} [Fintype V] (G : SimpleGraph V) (ord : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ v : V, G.IsClique {w : V | G.Adj v w ∧ ord v < ord w}

/-- Every finite chordal graph admits a PEO whose final vertices are precisely a given clique `P`. -/
theorem IsChordal.exists_peo_ending_in_clique {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : IsChordal G) (P : Finset V) (hP : G.IsClique (P : Set V)) :
    ∃ ord : V ≃ Fin (Fintype.card V),
      IsPEO G ord ∧ ∀ u x : V, u ∉ P → x ∈ P → ord u < ord x := by
  classical
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → IsChordal H → ∀ Q : Finset W, H.IsClique (Q : Set W) →
      ∃ ord : W ≃ Fin n,
        (∀ v : W, H.IsClique {w : W | H.Adj v w ∧ ord v < ord w}) ∧
        (∀ u x : W, u ∉ Q → x ∈ Q → ord u < ord x) by
    obtain ⟨ord, hpeo, hend⟩ := h (Fintype.card V) G rfl hG P hP
    exact ⟨ord, hpeo, hend⟩
  intro n
  induction n with
  | zero =>
    intro W _ H hcard _ Q _
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty W (Fin 0), fun v => isEmptyElim v, fun u => isEmptyElim u⟩
  | succ n ih =>
    intro W _ H hcard hH Q hQ
    classical
    have hex_v0 : ∃ v₀ : W, IsSimplicial H v₀ ∧ ((∃ u : W, u ∉ Q) → v₀ ∉ Q) := by
      by_cases hne : ∃ u : W, u ∉ Q
      · obtain ⟨v₀, hv₀Q, hv₀s⟩ := hH.exists_simplicial_outside_clique hQ hne
        exact ⟨v₀, hv₀s, fun _ => hv₀Q⟩
      · have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨v₀⟩ := ‹Nonempty W›
        push Not at hne
        exact ⟨v₀, fun a _ b _ hab => hQ (hne a) (hne b) hab, fun h => by
          obtain ⟨u, hu⟩ := h; exact (hu (hne u)).elim⟩
    obtain ⟨v₀, hv₀s, hv₀_out⟩ := hex_v0
    let W' := {w : W // w ≠ v₀}
    let H' := H.induce {w : W | w ≠ v₀}
    have hcard' : Fintype.card W' = n := by
      have := Fintype.card_subtype_compl (fun w : W => w = v₀)
      simp only [Fintype.card_unique, hcard] at this
      simpa [W'] using this
    let Q' : Finset W' := Finset.univ.filter (fun w : W' => w.1 ∈ Q)
    have hQ' : H'.IsClique (Q' : Set W') := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Q', Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hQ ha hb (fun h => hab (Subtype.ext h))
    obtain ⟨ord', hpeo', hend'⟩ := ih H' hcard' (hH.induce _) Q' hQ'
    let toFun : W → Fin (n + 1) := fun w =>
      if hw : w = v₀ then 0 else (ord' ⟨w, hw⟩).succ
    let invFun : Fin (n + 1) → W := fun i =>
      if hi : i = 0 then v₀ else (ord'.symm (i.pred hi)).1
    have hleft : Function.LeftInverse invFun toFun := by
      intro w
      by_cases hw : w = v₀
      · subst hw; simp [toFun, invFun]
      · simp [toFun, invFun, hw, Fin.succ_ne_zero]
    have hright : Function.RightInverse invFun toFun := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp [toFun, invFun]
      · simp only [invFun, hi, ↓reduceDIte, toFun]
        have hne : (ord'.symm (i.pred hi)).1 ≠ v₀ := (ord'.symm (i.pred hi)).2
        simp [hne]
    let ord : W ≃ Fin (n + 1) := ⟨toFun, invFun, hleft, hright⟩
    refine ⟨ord, ?_, ?_⟩
    · intro v a ha b hb hab
      by_cases hv : v = v₀
      · subst hv
        exact hv₀s ha.1 hb.1 hab
      · have ha_ne : a ≠ v₀ := by
          intro hav
          have : ord a = 0 := by simp [ord, toFun, hav]
          have hlt := ha.2
          rw [this] at hlt
          exact Nat.not_lt_zero _ hlt
        have hb_ne : b ≠ v₀ := by
          intro hbv
          have : ord b = 0 := by simp [ord, toFun, hbv]
          have hlt := hb.2
          rw [this] at hlt
          exact Nat.not_lt_zero _ hlt
        have ha' : H'.Adj ⟨v, hv⟩ ⟨a, ha_ne⟩ ∧ ord' ⟨v, hv⟩ < ord' ⟨a, ha_ne⟩ := by
          refine ⟨ha.1, ?_⟩
          have hlt := ha.2
          simp only [ord, Equiv.coe_fn_mk, toFun, hv, ha_ne, ↓reduceDIte] at hlt
          exact Fin.succ_lt_succ_iff.mp hlt
        have hb' : H'.Adj ⟨v, hv⟩ ⟨b, hb_ne⟩ ∧ ord' ⟨v, hv⟩ < ord' ⟨b, hb_ne⟩ := by
          refine ⟨hb.1, ?_⟩
          have hlt := hb.2
          simp only [ord, Equiv.coe_fn_mk, toFun, hv, hb_ne, ↓reduceDIte] at hlt
          exact Fin.succ_lt_succ_iff.mp hlt
        exact hpeo' ⟨v, hv⟩ ha' hb' (fun h => hab (congrArg Subtype.val h))
    · intro u x huQ hxQ
      have hv₀_notQ : v₀ ∉ Q := hv₀_out ⟨u, huQ⟩
      have hx_ne : x ≠ v₀ := fun h => hv₀_notQ (h ▸ hxQ)
      by_cases hu_eq : u = v₀
      · subst hu_eq
        simp only [ord, Equiv.coe_fn_mk, toFun, ↓reduceDIte, hx_ne]
        exact Fin.succ_pos _
      · simp only [ord, Equiv.coe_fn_mk, toFun, hu_eq, hx_ne, ↓reduceDIte]
        rw [Fin.succ_lt_succ_iff]
        exact hend' ⟨u, hu_eq⟩ ⟨x, hx_ne⟩ (by simp [Q', huQ]) (by simp [Q', hxQ])

/-! ### Chordal edge bound -/

/-- A finite chordal graph on `a` vertices with all cliques of size at most `p` (where `1 ≤ p ≤ a`)
has at most `(p - 1) * a - C(p, 2)` edges, stated without truncated subtraction as
`e(G) + C(p, 2) ≤ (p - 1) * a`. -/
theorem IsChordal.edgeFinset_card_add_choose_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsChordal G)
    {p : ℕ} (hp1 : 1 ≤ p) (hpa : p ≤ Fintype.card V)
    (hω : ∀ K : Finset V, G.IsClique (K : Set V) → K.card ≤ p) :
    G.edgeFinset.card + p.choose 2 ≤ (p - 1) * Fintype.card V := by
  classical
  let a := Fintype.card V
  obtain ⟨ord, hpeo, _⟩ := hG.exists_peo_ending_in_clique ∅ (by simp)
  let later (v : V) : Finset V := Finset.univ.filter (fun w => G.Adj v w ∧ ord v < ord w)
  have hsum_edges : G.edgeFinset.card = ∑ v : V, (later v).card := by
    let pairs : Finset (Σ _ : V, V) := Finset.univ.sigma later
    have hcard_pairs : pairs.card = ∑ v : V, (later v).card := Finset.card_sigma _ _
    rw [← hcard_pairs]
    symm
    refine Finset.card_bij (fun (pw : Σ _ : V, V) _ => s(pw.1, pw.2)) ?_ ?_ ?_
    · intro pw hpw
      simp only [pairs, Finset.mem_sigma, Finset.mem_univ, true_and, later, Finset.mem_filter] at hpw
      exact G.mem_edgeFinset.mpr hpw.1
    · intro pw₁ hpw₁ pw₂ hpw₂ heq
      simp only [pairs, Finset.mem_sigma, Finset.mem_univ, true_and, later, Finset.mem_filter]
        at hpw₁ hpw₂
      have hcases : (pw₁.1 = pw₂.1 ∧ pw₁.2 = pw₂.2) ∨ (pw₁.1 = pw₂.2 ∧ pw₁.2 = pw₂.1) := by
        simpa [Sym2.eq_iff] using heq
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases pw₁; cases pw₂; simp only at h1 h2; subst h1; subst h2; rfl
      · exfalso
        have hlt1 : ord pw₁.1 < ord pw₁.2 := hpw₁.2
        have hlt2 : ord pw₂.1 < ord pw₂.2 := hpw₂.2
        rw [h1, h2] at hlt1
        exact lt_asymm hlt1 hlt2
    · intro e he
      have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := heG
        rcases lt_or_gt_of_ne (ord.injective.ne hxy.ne) with hlt | hgt
        · refine ⟨⟨x, y⟩, ?_, rfl⟩
          simp [pairs, later, hxy, hlt]
        · refine ⟨⟨y, x⟩, ?_, Sym2.eq_swap⟩
          simp [pairs, later, hxy.symm, hgt]
  have hbound_v : ∀ v : V, (later v).card ≤ min (p - 1) (a - 1 - (ord v).val) := by
    intro v
    apply le_min
    · have hcl : G.IsClique ((insert v (later v) : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, later,
          Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · exact hy.1
        · exact hx.1.symm
        · exact hpeo v hx hy hxy
      have hv_not : v ∉ later v := by simp [later]
      have hcard_ins : (insert v (later v)).card = (later v).card + 1 :=
        Finset.card_insert_of_notMem hv_not
      have hle := hω (insert v (later v)) hcl
      omega
    · have hsub : later v ⊆ Finset.univ.filter (fun w => (ord v).val < (ord w).val) := by
        intro w hw
        simp only [later, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.2
      have hcard_gt : (Finset.univ.filter (fun w : V => (ord v).val < (ord w).val)).card =
          a - 1 - (ord v).val := by
        have hbij : (Finset.univ.filter (fun w : V => (ord v).val < (ord w).val)).card =
            (Finset.univ.filter (fun i : Fin a => (ord v).val < i.val)).card := by
          refine Finset.card_bij (fun w _ => ord w) ?_ ?_ ?_
          · intro w hw; simp at hw ⊢; exact hw
          · intro w₁ _ w₂ _ h; exact ord.injective h
          · intro i hi; simp at hi
            exact ⟨ord.symm i, by simp [hi], by simp⟩
        rw [hbij]
        have hbij2 : (Finset.univ.filter (fun i : Fin a => (ord v).val < i.val)).card =
            (Finset.Ico ((ord v).val + 1) a).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_Ico]
            exact ⟨by omega, i.isLt⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            exact ⟨⟨k, hk.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk.1, rfl⟩
        rw [hbij2, Nat.card_Ico]
        omega
      exact (Finset.card_le_card hsub).trans hcard_gt.le
  have hsum_le : ∑ v : V, (later v).card ≤ ∑ i : Fin a, min (p - 1) (a - 1 - i.val) := by
    calc ∑ v : V, (later v).card
        ≤ ∑ v : V, min (p - 1) (a - 1 - (ord v).val) := Finset.sum_le_sum (fun v _ => hbound_v v)
      _ = ∑ i : Fin a, min (p - 1) (a - 1 - i.val) :=
          Fintype.sum_equiv ord _ _ (fun _ => rfl)
  have hreindex : ∑ i : Fin a, min (p - 1) (a - 1 - i.val) =
      ∑ k ∈ Finset.range a, min (p - 1) k := by
    rw [← Fin.sum_univ_eq_sum_range]
    let revFin : Fin a → Fin a := fun i => ⟨a - 1 - i.val, by have := i.isLt; omega⟩
    have hrev_inv : Function.Involutive revFin := by
      intro i
      ext
      simp only [revFin]
      have := i.isLt
      omega
    refine Fintype.sum_equiv hrev_inv.toPerm _ _ (fun _ => rfl)
  have hsplit : ∑ k ∈ Finset.range a, min (p - 1) k + p.choose 2 = (p - 1) * a := by
    have h1 : ∑ k ∈ Finset.range a, min (p - 1) k =
        (∑ k ∈ Finset.range p, min (p - 1) k) + (∑ k ∈ Finset.Ico p a, min (p - 1) k) := by
      have hunion : Finset.range p ∪ Finset.Ico p a = Finset.range a := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range p) (Finset.Ico p a) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [← hunion, Finset.sum_union hdisj]
    have hlow : ∑ k ∈ Finset.range p, min (p - 1) k = p.choose 2 := by
      have hcongr : ∑ k ∈ Finset.range p, min (p - 1) k = ∑ k ∈ Finset.range p, k := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Finset.mem_range] at hk
        exact Nat.min_eq_right (by omega)
      rw [hcongr]
      have hsum_id : ∀ m : ℕ, ∑ k ∈ Finset.range m, k = m.choose 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      exact hsum_id p
    have hhigh : ∑ k ∈ Finset.Ico p a, min (p - 1) k = (a - p) * (p - 1) := by
      have hcongr : ∑ k ∈ Finset.Ico p a, min (p - 1) k = ∑ _k ∈ Finset.Ico p a, (p - 1) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Finset.mem_Ico] at hk
        exact Nat.min_eq_left (by omega)
      rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    rw [h1, hlow, hhigh]
    have h2choose : 2 * p.choose 2 = p * (p - 1) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ p * (p - 1) := by
        rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by
            have : 2 * m + 1 - 1 = 2 * m := by omega
            rw [this]; ring⟩
      exact Nat.mul_div_cancel' heven
    have hmul : (a - p) * (p - 1) + p * (p - 1) = a * (p - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hpa]
    have hcomm : a * (p - 1) = (p - 1) * a := Nat.mul_comm _ _
    omega
  rw [hsum_edges]
  have hle_final : ∑ v : V, (later v).card ≤ ∑ k ∈ Finset.range a, min (p - 1) k :=
    hsum_le.trans_eq hreindex
  change ∑ v : V, (later v).card + p.choose 2 ≤ (p - 1) * a
  omega

/-! ### Terminal characterization (complete-split graphs) -/

/-- Terminal characterization: if `G` is a finite chordal graph such that every two nonadjacent
simplicial vertices have the same open neighborhood, then `G` is a complete-split graph. -/
theorem IsChordal.isCompleteSplit_of_simplicial_eq_neighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsChordal G)
    (hterm : ∀ u v : V, u ≠ v → ¬ G.Adj u v → IsSimplicial G u → IsSimplicial G v →
      G.neighborSet u = G.neighborSet v) :
    ∃ K : Finset V, G = completeSplitGraph K := by
  classical
  by_cases hcomp : ∀ x y : V, x ≠ y → G.Adj x y
  · refine ⟨Finset.univ, ?_⟩
    ext x y
    simp only [completeSplitGraph_adj, Finset.mem_univ, or_self, and_true]
    exact ⟨fun h => h.ne, fun h => hcomp x y h⟩
  push Not at hcomp
  obtain ⟨u₀, v₀, hu₀v₀, hnadj₀, hsu₀, hsv₀⟩ := hG.exists_two_nonadj_simplicial hcomp
  let K : Finset V := Finset.univ.filter (fun x => G.Adj u₀ x)
  have hK_eq : (K : Set V) = G.neighborSet u₀ := by
    ext x; simp [K, SimpleGraph.mem_neighborSet]
  have hK_clique : G.IsClique (K : Set V) := hK_eq.symm ▸ hsu₀
  have hindep : ∀ x y : V, x ∉ K → y ∉ K → ¬ G.Adj x y := by
    intro x y hxK hyK hxy
    let Kc : Set V := (K : Set V)ᶜ
    let GI := G.induce Kc
    let C : Finset V := Finset.univ.filter (fun w => ∃ hw : w ∈ Kc, GI.Reachable ⟨x, hxK⟩ ⟨w, hw⟩)
    have hxC : x ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxK, Reachable.refl _⟩
    have hyC : y ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hyK, Adj.reachable (G := GI) (u := ⟨x, hxK⟩) (v := ⟨y, hyK⟩) hxy⟩
    have hC_out : ∀ w ∈ C, w ∉ K := by
      intro w hw; simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hw; exact hw.1
    have hC_has_nbr : ∀ w ∈ C, ∃ z ∈ C, G.Adj w z := by
      intro w hw
      by_cases hwx : w = x
      · exact ⟨y, hyC, hwx ▸ hxy⟩
      · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨hwK, ⟨p⟩⟩ := hw
        have hstep : ∀ {a b : Kc} (q : GI.Walk a b), a.1 ≠ b.1 →
            ∃ z : Kc, GI.Adj a z ∧ GI.Reachable z b := by
          intro a b q hne
          cases q with
          | nil => exact (hne rfl).elim
          | @cons _ z _ haz q' => exact ⟨z, haz, ⟨q'⟩⟩
        obtain ⟨z, hwz, hrz⟩ := hstep p.reverse hwx
        have hzC : z.1 ∈ C := by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨z.2, hrz.symm⟩
        exact ⟨z.1, hzC, hwz⟩
    have hC_nbr : ∀ w ∈ C, ∀ z : V, G.Adj w z → z ∈ C ∪ K := by
      intro w hw z hwz
      by_cases hzK : z ∈ K
      · exact Finset.mem_union_right _ hzK
      · apply Finset.mem_union_left
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        obtain ⟨hwK, hrw⟩ := hw
        exact ⟨hzK, hrw.trans (Adj.reachable (G := GI) (u := ⟨w, hwK⟩) (v := ⟨z, hzK⟩) hwz)⟩
    let T : Finset V := C ∪ K
    let HT := G.induce (T : Set V)
    have hHT_chordal : IsChordal HT := hG.induce (T : Set V)
    have hex_w : ∃ w ∈ C, IsSimplicial G w := by
      by_cases hTcomp : ∀ a b : (T : Set V), a ≠ b → HT.Adj a b
      · refine ⟨x, hxC, fun z₁ hz₁ z₂ hz₂ hz12 => ?_⟩
        exact hTcomp ⟨z₁, hC_nbr x hxC z₁ hz₁⟩ ⟨z₂, hC_nbr x hxC z₂ hz₂⟩
          (fun h => hz12 (congrArg Subtype.val h))
      · push Not at hTcomp
        obtain ⟨a, b, hab, hnab, hsa, hsb⟩ := hHT_chordal.exists_two_nonadj_simplicial hTcomp
        have hor : a.1 ∈ C ∨ b.1 ∈ C := by
          by_contra hnot; push Not at hnot
          have haK : a.1 ∈ K := (Finset.mem_union.mp a.2).resolve_left hnot.1
          have hbK : b.1 ∈ K := (Finset.mem_union.mp b.2).resolve_left hnot.2
          exact hnab (hK_clique haK hbK (fun h => hab (Subtype.ext h)))
        have hlift : ∀ c : (T : Set V), c.1 ∈ C → IsSimplicial HT c → IsSimplicial G c.1 := by
          intro c hcC hsc z₁ hz₁ z₂ hz₂ hz12
          exact hsc (x := ⟨z₁, hC_nbr c.1 hcC z₁ hz₁⟩) hz₁ (y := ⟨z₂, hC_nbr c.1 hcC z₂ hz₂⟩) hz₂
            (fun h => hz12 (congrArg Subtype.val h))
        rcases hor with haC | hbC
        · exact ⟨a.1, haC, hlift a haC hsa⟩
        · exact ⟨b.1, hbC, hlift b hbC hsb⟩
    obtain ⟨w, hwC, hsw⟩ := hex_w
    obtain ⟨z, hzC, hwz⟩ := hC_has_nbr w hwC
    have hw_notK : w ∉ K := hC_out w hwC
    have hwu₀_nadj : ¬ G.Adj w u₀ := fun h => hw_notK (by simp [K, h.symm])
    have hwu₀_ne : w ≠ u₀ := fun h => by
      have : z ∈ K := by simp [K, h ▸ hwz]
      exact hC_out z hzC this
    have hneq := hterm w u₀ hwu₀_ne hwu₀_nadj hsw hsu₀
    have hz_in_Nu₀ : z ∈ G.neighborSet u₀ := hneq ▸ hwz
    exact hC_out z hzC (by simpa [K] using hz_in_Nu₀)
  have hnbr_out : ∀ w : V, w ∉ K → G.neighborSet w = (K : Set V) := by
    intro w hwK
    by_cases hwu₀ : w = u₀
    · subst hwu₀; exact hK_eq.symm
    · have hsw : IsSimplicial G w := by
        intro z₁ hz₁ z₂ hz₂ hz12
        have hz₁K : z₁ ∈ K := by by_contra h; exact hindep w z₁ hwK h hz₁
        have hz₂K : z₂ ∈ K := by by_contra h; exact hindep w z₂ hwK h hz₂
        exact hK_clique hz₁K hz₂K hz12
      have hwnadj : ¬ G.Adj w u₀ := fun h => hwK (by simp [K, h.symm])
      rw [hterm w u₀ hwu₀ hwnadj hsw hsu₀, hK_eq]
  refine ⟨K, ?_⟩
  ext a b
  rw [completeSplitGraph_adj]
  constructor
  · intro hab
    refine ⟨hab.ne, ?_⟩
    by_contra hnot; push Not at hnot
    exact hindep a b hnot.1 hnot.2 hab
  · rintro ⟨hne, haK | hbK⟩
    · by_cases hbK : b ∈ K
      · exact hK_clique haK hbK hne
      · have : a ∈ G.neighborSet b := by rw [hnbr_out b hbK]; exact haK
        exact this.symm
    · by_cases haK : a ∈ K
      · exact hK_clique haK hbK hne
      · have : b ∈ G.neighborSet a := by rw [hnbr_out a haK]; exact hbK
        exact this

end JSP000098
