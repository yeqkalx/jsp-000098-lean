import JSP000098.LowerBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Unconditional Edge-Coloring and List Edge-Coloring Tools

This module proves from scratch (with zero external hypotheses):
1. **Two-color component structure** (`maxDeg_le_two_component`): in any finite simple graph where
   every vertex has degree ≤ 2 (such as the union of two color classes in a proper edge-coloring),
   every connected component containing a vertex of degree ≤ 1 is a simple path; hence it has at
   most two vertices of degree ≤ 1, and in a proper 2-edge-coloring its two color-class sizes
   differ by at most 1.
2. **Vizing's Edge-Coloring Theorem** (`exists_proper_edgeColoring_vizing`): every finite simple
   graph `H` has a proper edge-coloring with at most `Δ(H) + 1` colors (Misra–Gries fan + Kempe
   chain proof).
3. **Balanced Edge-Coloring Theorem** (`exists_balanced_edgeColoring`): given `c ≥ Δ(H) + 1`,
   `H` admits a proper `c`-edge-coloring whose color classes all have size at most `⌈e(H) / c⌉`
   (in fact, differing in size by at most 1).
4. **Bondy–Boppana–Siegel Kernel Lemma** + **Gale–Shapley inductive kernel proof** →
   **Galvin's List Edge-Coloring Theorem for `K_{a, b}`** (`a ≤ b`, list size `≥ b`).
5. **List Edge-Coloring of `K_p`** (`exists_listEdgeColoring_complete`): if every edge of `K_p`
   has a list of size at least `(p - 2) + (p + 1) / 2` (in particular, `≥ 3p / 2` for `p ≥ 1`),
   then `K_p` admits a proper list edge-coloring.
-/

namespace JSP000098

open SimpleGraph

/-! ### Part 1: Partial proper edge-colorings and Kempe-chain component structure -/

/-- A partial proper `c`-edge-coloring of `H`: assigns `some γ` only to edges of `H`, with
distinct colors on incident edges. -/
def IsPartialProper {V : Type*} (H : SimpleGraph V) (c : ℕ)
    (col : Sym2 V → Option (Fin c)) : Prop :=
  (∀ e, col e ≠ none → e ∈ H.edgeSet) ∧
  (∀ u v₁ v₂ γ, col s(u, v₁) = some γ → col s(u, v₂) = some γ → v₁ = v₂)

/-- Color `γ` is free (unused) at vertex `u` under partial coloring `col`. -/
def IsFree {V : Type*} {c : ℕ} (col : Sym2 V → Option (Fin c)) (u : V) (γ : Fin c) : Prop :=
  ∀ w : V, col s(u, w) ≠ some γ

/-- A total proper `c`-edge-coloring of `H` (every edge of `H` is colored). -/
def IsProperEdgeColoring {V : Type*} (H : SimpleGraph V) (c : ℕ)
    (col : Sym2 V → Option (Fin c)) : Prop :=
  IsPartialProper H c col ∧ ∀ e ∈ H.edgeSet, col e ≠ none

lemma IsPartialProper.adj_of_eq_some {V : Type*} {H : SimpleGraph V} {c : ℕ}
    {col : Sym2 V → Option (Fin c)} (hcol : IsPartialProper H c col)
    {u v : V} {γ : Fin c} (h : col s(u, v) = some γ) : H.Adj u v :=
  hcol.1 s(u, v) (by simp [h])

lemma IsPartialProper.exists_free {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : ℕ}
    {col : Sym2 V → Option (Fin c)} (hcol : IsPartialProper H c col)
    (hc : ∀ v : V, H.degree v < c) (u : V) :
    ∃ γ : Fin c, IsFree col u γ := by
  classical
  let used : Finset (Fin c) :=
    (H.neighborFinset u).biUnion (fun w => (col s(u, w)).toFinset)
  have hcard : used.card ≤ H.degree u := by
    calc used.card
        ≤ ∑ w ∈ H.neighborFinset u, ((col s(u, w)).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ H.neighborFinset u, 1 := by
          refine Finset.sum_le_sum (fun w _ => ?_)
          cases col s(u, w)
          · simp
          · simp
      _ = H.degree u := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree]
  have hlt : used.card < (Finset.univ : Finset (Fin c)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt hcard (hc u)
  obtain ⟨γ, _, hγ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨γ, fun w hw => hγ_not ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨w, (H.mem_neighborFinset u w).mpr (hcol.adj_of_eq_some hw), by simp [hw]⟩

/-- The 2-color subgraph `G_{a, b}` of edges colored `a` or `b`. -/
def twoColorGraph {V : Type*} {c : ℕ} (H : SimpleGraph V) (col : Sym2 V → Option (Fin c))
    (a b : Fin c) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ (col s(u, v) = some a ∨ col s(u, v) = some b)
  symm := ⟨fun u v ⟨hadj, hc⟩ => ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ => H.loopless.irrefl u hadj⟩

lemma twoColorGraph_adj_iff {V : Type*} {c : ℕ} {H : SimpleGraph V}
    {col : Sym2 V → Option (Fin c)} (hcol : IsPartialProper H c col) {a b : Fin c} {u v : V} :
    (twoColorGraph H col a b).Adj u v ↔ col s(u, v) = some a ∨ col s(u, v) = some b := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h <;> exact hcol.adj_of_eq_some h

/-- Swap colors `a` and `b` on an `Option (Fin c)`. -/
def swapOpt {c : ℕ} (a b : Fin c) : Option (Fin c) → Option (Fin c)
  | some γ => if γ = a then some b else if γ = b then some a else some γ
  | none => none

lemma swapOpt_a {c : ℕ} (a b : Fin c) : swapOpt a b (some a) = some b := by
  simp [swapOpt]

lemma swapOpt_b {c : ℕ} {a b : Fin c} (hab : a ≠ b) : swapOpt a b (some b) = some a := by
  simp [swapOpt, hab.symm]

lemma swapOpt_other {c : ℕ} {a b γ : Fin c} (ha : γ ≠ a) (hb : γ ≠ b) :
    swapOpt a b (some γ) = some γ := by
  simp [swapOpt, ha, hb]

lemma swapOpt_eq_some_iff {c : ℕ} {a b γ : Fin c} (hab : a ≠ b) (o : Option (Fin c)) :
    swapOpt a b o = some γ ↔
      (γ = b ∧ o = some a) ∨ (γ = a ∧ o = some b) ∨ (γ ≠ a ∧ γ ≠ b ∧ o = some γ) := by
  cases o with
  | none => simp [swapOpt]
  | some δ =>
    by_cases h1 : δ = a
    · subst h1
      rw [swapOpt_a]
      constructor
      · intro h; exact Or.inl ⟨(Option.some.inj h).symm, rfl⟩
      · rintro (⟨rfl, _⟩ | ⟨_, h⟩ | ⟨h, _, h3⟩)
        · rfl
        · exact (hab (Option.some.inj h)).elim
        · exact (h (Option.some.inj h3).symm).elim
    · by_cases h2 : δ = b
      · subst h2
        rw [swapOpt_b hab]
        constructor
        · intro h; exact Or.inr (Or.inl ⟨(Option.some.inj h).symm, rfl⟩)
        · rintro (⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h, h3⟩)
          · exact (h1 (Option.some.inj h)).elim
          · rfl
          · exact (h (Option.some.inj h3).symm).elim
      · rw [swapOpt_other h1 h2]
        constructor
        · intro h; cases h; exact Or.inr (Or.inr ⟨h1, h2, rfl⟩)
        · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩)
          · exact (h1 (Option.some.inj h)).elim
          · exact (h2 (Option.some.inj h)).elim
          · exact h

/-- Kempe swap of colors `a` and `b` on the connected component of `x` in `twoColorGraph H col a b`. -/
noncomputable def kempeSwap {V : Type*} {c : ℕ} (H : SimpleGraph V) (col : Sym2 V → Option (Fin c))
    (a b : Fin c) (x : V) (e : Sym2 V) : Option (Fin c) := by
  classical
  exact if ∃ u ∈ e, (twoColorGraph H col a b).Reachable x u then swapOpt a b (col e) else col e

/-- In a Kempe swap on component `comp(x)`, for any edge `s(u, v)` with color `a` or `b`,
`u ∈ comp(x) ↔ v ∈ comp(x)`. -/
lemma reachable_iff_of_twoColor {V : Type*} {c : ℕ} {H : SimpleGraph V}
    {col : Sym2 V → Option (Fin c)} (hcol : IsPartialProper H c col) {a b : Fin c} {x u v : V}
    (h : col s(u, v) = some a ∨ col s(u, v) = some b) :
    (twoColorGraph H col a b).Reachable x u ↔ (twoColorGraph H col a b).Reachable x v := by
  have hadj : (twoColorGraph H col a b).Adj u v := (twoColorGraph_adj_iff hcol).mpr h
  exact ⟨fun hr => hr.trans hadj.reachable, fun hr => hr.trans hadj.symm.reachable⟩

/-- Kempe swap preserves partial properness and the exact set of colored edges. -/
lemma kempeSwap_isPartialProper {V : Type*} {c : ℕ} {H : SimpleGraph V}
    {col : Sym2 V → Option (Fin c)} (hcol : IsPartialProper H c col)
    {a b : Fin c} (hab : a ≠ b) (x : V) :
    IsPartialProper H c (kempeSwap H col a b x) ∧
    (∀ e, (kempeSwap H col a b x e = none) ↔ (col e = none)) := by
  classical
  have hnone : ∀ e, (kempeSwap H col a b x e = none) ↔ (col e = none) := by
    intro e
    unfold kempeSwap
    split_ifs with h
    · cases col e with
      | none => simp [swapOpt]
      | some δ => simp only [swapOpt]; split_ifs <;> simp
    · rfl
  refine ⟨⟨fun e he => hcol.1 e (fun h => he ((hnone e).mpr h)), ?_⟩, hnone⟩
  intro u v₁ v₂ γ h1 h2
  have hchar : ∀ v : V, kempeSwap H col a b x s(u, v) = some γ ↔
      if (twoColorGraph H col a b).Reachable x u then swapOpt a b (col s(u, v)) = some γ
      else col s(u, v) = some γ := by
    intro v
    unfold kempeSwap
    by_cases hru : (twoColorGraph H col a b).Reachable x u
    · have hex : ∃ w ∈ s(u, v), (twoColorGraph H col a b).Reachable x w := ⟨u, by simp, hru⟩
      simp only [hru, hex, ↓reduceIte]
    · simp only [hru, ↓reduceIte]
      by_cases hex : ∃ w ∈ s(u, v), (twoColorGraph H col a b).Reachable x w
      · simp only [hex, ↓reduceIte]
        have hnotab : col s(u, v) ≠ some a ∧ col s(u, v) ≠ some b := by
          rcases hex with ⟨w, hw, hrw⟩
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact (hru hrw).elim
          · constructor <;> intro h
            · exact hru ((reachable_iff_of_twoColor hcol (Or.inl h)).mpr hrw)
            · exact hru ((reachable_iff_of_twoColor hcol (Or.inr h)).mpr hrw)
        cases hcv : col s(u, v) with
        | none => simp [swapOpt]
        | some δ =>
          have hda : δ ≠ a := fun h => hnotab.1 (by simp [hcv, h])
          have hdb : δ ≠ b := fun h => hnotab.2 (by simp [hcv, h])
          simp [swapOpt_other hda hdb]
      · simp only [hex, ↓reduceIte]
  rw [hchar v₁] at h1
  rw [hchar v₂] at h2
  by_cases hru : (twoColorGraph H col a b).Reachable x u
  · simp only [hru, ↓reduceIte] at h1 h2
    rw [swapOpt_eq_some_iff hab] at h1 h2
    rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨ha, hb, h1⟩ <;>
    rcases h2 with ⟨h2e, h2⟩ | ⟨h2e, h2⟩ | ⟨ha2, hb2, h2⟩
    · exact hcol.2 u v₁ v₂ a h1 h2
    · exact (hab h2e.symm).elim
    · exact (hb2 rfl).elim
    · exact (hab h2e).elim
    · exact hcol.2 u v₁ v₂ b h1 h2
    · exact (ha2 rfl).elim
    · exact (hb h2e).elim
    · exact (ha h2e).elim
    · exact hcol.2 u v₁ v₂ γ h1 h2
  · simp only [hru, ↓reduceIte] at h1 h2
    exact hcol.2 u v₁ v₂ γ h1 h2

/-- Characterization of `IsFree` after `kempeSwap`. -/
lemma kempeSwap_isFree_iff {V : Type*} {c : ℕ} {H : SimpleGraph V}
    {col : Sym2 V → Option (Fin c)} (hcol : IsPartialProper H c col)
    {a b : Fin c} (hab : a ≠ b) (x u : V) :
    (∀ γ, γ ≠ a → γ ≠ b → (IsFree (kempeSwap H col a b x) u γ ↔ IsFree col u γ)) ∧
    ((twoColorGraph H col a b).Reachable x u →
      (IsFree (kempeSwap H col a b x) u a ↔ IsFree col u b) ∧
      (IsFree (kempeSwap H col a b x) u b ↔ IsFree col u a)) ∧
    (¬ (twoColorGraph H col a b).Reachable x u →
      ∀ γ, IsFree (kempeSwap H col a b x) u γ ↔ IsFree col u γ) := by
  classical
  have hchar : ∀ v γ, kempeSwap H col a b x s(u, v) = some γ ↔
      if (twoColorGraph H col a b).Reachable x u then swapOpt a b (col s(u, v)) = some γ
      else col s(u, v) = some γ := by
    intro v γ
    unfold kempeSwap
    by_cases hru : (twoColorGraph H col a b).Reachable x u
    · have hex : ∃ w ∈ s(u, v), (twoColorGraph H col a b).Reachable x w := ⟨u, by simp, hru⟩
      simp only [hru, hex, ↓reduceIte]
    · simp only [hru, ↓reduceIte]
      by_cases hex : ∃ w ∈ s(u, v), (twoColorGraph H col a b).Reachable x w
      · simp only [hex, ↓reduceIte]
        have hnotab : col s(u, v) ≠ some a ∧ col s(u, v) ≠ some b := by
          rcases hex with ⟨w, hw, hrw⟩
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact (hru hrw).elim
          · constructor <;> intro h
            · exact hru ((reachable_iff_of_twoColor hcol (Or.inl h)).mpr hrw)
            · exact hru ((reachable_iff_of_twoColor hcol (Or.inr h)).mpr hrw)
        cases hcv : col s(u, v) with
        | none => simp [swapOpt]
        | some δ =>
          have hda : δ ≠ a := fun h => hnotab.1 (by simp [hcv, h])
          have hdb : δ ≠ b := fun h => hnotab.2 (by simp [hcv, h])
          simp [swapOpt_other hda hdb]
      · simp only [hex, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · intro γ hga hgb
    unfold IsFree
    refine forall_congr' (fun v => not_congr ?_)
    rw [hchar v γ]
    split_ifs
    · rw [swapOpt_eq_some_iff hab]; simp [hga, hgb]
    · rfl
  · intro hru
    constructor
    · unfold IsFree
      refine forall_congr' (fun v => not_congr ?_)
      rw [hchar v a]; simp only [hru, ↓reduceIte, swapOpt_eq_some_iff hab, hab, false_and,
        true_and, ne_eq, not_true_eq_false, false_or, or_false]
    · unfold IsFree
      refine forall_congr' (fun v => not_congr ?_)
      rw [hchar v b]; simp [hru, swapOpt_eq_some_iff hab, hab.symm]
  · intro hnru γ
    unfold IsFree
    refine forall_congr' (fun v => not_congr ?_)
    rw [hchar v γ]; simp [hnru]

/-- **Two-color component structure lemma:**
Let `col` be a partial proper `c`-edge-coloring of `H`, and `a ≠ b : Fin c`.
If `x` has color `a` free (`IsFree col x a`), then the connected component `comp(x)` of `x` in
`G_{a, b}` contains AT MOST ONE vertex `y ≠ x` that is missing `a` or `b`! -/
lemma twoColor_at_most_one_other_endpoint {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {c : ℕ} {col : Sym2 V → Option (Fin c)}
    (hcol : IsPartialProper H c col) {a b : Fin c} (_hab : a ≠ b)
    {x y₁ y₂ : V} (hx_free : IsFree col x a)
    (hy₁_ne : y₁ ≠ x) (hy₂_ne : y₂ ≠ x) (hy₁₂ : y₁ ≠ y₂)
    (hy₁_free : IsFree col y₁ a ∨ IsFree col y₁ b)
    (hy₂_free : IsFree col y₂ a ∨ IsFree col y₂ b)
    (hr₁ : (twoColorGraph H col a b).Reachable x y₁)
    (hr₂ : (twoColorGraph H col a b).Reachable x y₂) : False := by
  let G := twoColorGraph H col a b
  -- Every vertex `v` in `G` has at most 2 neighbors (at most one `a`-neighbor and one `b`-neighbor),
  -- and any vertex with `a` or `b` free has at most 1 neighbor!
  have hdeg1_free : ∀ u v₁ v₂ : V, (IsFree col u a ∨ IsFree col u b) →
      G.Adj u v₁ → G.Adj u v₂ → v₁ = v₂ := by
    intro u v₁ v₂ hfree h1 h2
    rw [twoColorGraph_adj_iff hcol] at h1 h2
    rcases hfree with hfa | hfb
    · exact hcol.2 u v₁ v₂ b (h1.resolve_left (hfa v₁)) (h2.resolve_left (hfa v₂))
    · exact hcol.2 u v₁ v₂ a (h1.resolve_right (hfb v₁)) (h2.resolve_right (hfb v₂))
  have hdeg2 : ∀ u v₁ v₂ v₃ : V, G.Adj u v₁ → G.Adj u v₂ → G.Adj u v₃ →
      v₁ = v₂ ∨ v₁ = v₃ ∨ v₂ = v₃ := by
    intro u v₁ v₂ v₃ h1 h2 h3
    rw [twoColorGraph_adj_iff hcol] at h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact Or.inl (hcol.2 u v₁ v₂ a h1 h2)
    · exact Or.inl (hcol.2 u v₁ v₂ a h1 h2)
    · exact Or.inr (Or.inl (hcol.2 u v₁ v₃ a h1 h3))
    · exact Or.inr (Or.inr (hcol.2 u v₂ v₃ b h2 h3))
    · exact Or.inr (Or.inr (hcol.2 u v₂ v₃ a h2 h3))
    · exact Or.inr (Or.inl (hcol.2 u v₁ v₃ b h1 h3))
    · exact Or.inl (hcol.2 u v₁ v₂ b h1 h2)
    · exact Or.inl (hcol.2 u v₁ v₂ b h1 h2)
  -- Take simple paths `p₁ : G.Walk x y₁` and `p₂ : G.Walk x y₂` (via `.toPath`).
  obtain ⟨w₁⟩ := hr₁
  obtain ⟨w₂⟩ := hr₂
  let p₁ := w₁.bypass
  let p₂ := w₂.bypass
  have hp₁ : p₁.IsPath := w₁.bypass_isPath
  have hp₂ : p₂.IsPath := w₂.bypass_isPath
  -- Prove by induction on `k` that for ALL `k ≤ min p₁.length p₂.length`,
  -- `p₁.getVert k = p₂.getVert k`!
  have hprefix : ∀ k : ℕ, k ≤ p₁.length → k ≤ p₂.length → p₁.getVert k = p₂.getVert k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hk2
      cases k with
      | zero => simp [p₁, p₂]
      | succ k =>
        cases k with
        | zero =>
          -- `p₁.getVert 1` and `p₂.getVert 1` are both neighbors of `x` in `G`, and `x` has deg ≤ 1!
          have h1 : G.Adj x (p₁.getVert 1) := by
            simpa using p₁.adj_getVert_succ (by omega : 0 < p₁.length)
          have h2 : G.Adj x (p₂.getVert 1) := by
            simpa using p₂.adj_getVert_succ (by omega : 0 < p₂.length)
          exact hdeg1_free x _ _ (Or.inl hx_free) h1 h2
        | succ m =>
          have hcur : p₁.getVert (m + 1) = p₂.getVert (m + 1) :=
            ih (m + 1) (by omega) (by omega) (by omega)
          have hprev : p₁.getVert m = p₂.getVert m :=
            ih m (by omega) (by omega) (by omega)
          have hadj_prev : G.Adj (p₁.getVert (m + 1)) (p₁.getVert m) :=
            (p₁.adj_getVert_succ (by omega : m < p₁.length)).symm
          have hadj1 : G.Adj (p₁.getVert (m + 1)) (p₁.getVert (m + 2)) :=
            p₁.adj_getVert_succ (by omega : m + 1 < p₁.length)
          have hadj2 : G.Adj (p₁.getVert (m + 1)) (p₂.getVert (m + 2)) :=
            hcur ▸ p₂.adj_getVert_succ (by omega : m + 1 < p₂.length)
          rcases hdeg2 (p₁.getVert (m + 1)) (p₁.getVert m) (p₁.getVert (m + 2)) (p₂.getVert (m + 2))
              hadj_prev hadj1 hadj2 with h_eq | h_eq | h_eq
          · exfalso
            have := hp₁.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hk1) h_eq
            omega
          · exfalso
            rw [hprev] at h_eq
            have := hp₂.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hk2) h_eq
            omega
          · exact h_eq
  -- Now compare `p₁.length` and `p₂.length`!
  rcases lt_trichotomy p₁.length p₂.length with hlt | heq | hgt
  · -- `p₁.length < p₂.length`: then `y₁ = p₁.getVert p₁.length = p₂.getVert p₁.length` has TWO
    -- distinct neighbors `p₂.getVert (p₁.length - 1)` and `p₂.getVert (p₁.length + 1)` on `p₂`,
    -- contradicting `hy₁_free` (since `p₁.length ≥ 1` because `y₁ ≠ x`)!
    have hpos : 1 ≤ p₁.length := by
      by_contra h0
      have hz : p₁.length = 0 := by omega
      have : x = y₁ := by
        have h := Walk.getVert_length p₁; rw [hz, Walk.getVert_zero] at h; exact h
      exact hy₁_ne this.symm
    have hy1_eq : p₂.getVert p₁.length = y₁ := by
      rw [← hprefix p₁.length (le_refl _) (by omega), Walk.getVert_length]
    have ha1 : G.Adj y₁ (p₂.getVert (p₁.length - 1)) := by
      have h := p₂.adj_getVert_succ (by omega : p₁.length - 1 < p₂.length)
      have hs : p₁.length - 1 + 1 = p₁.length := by omega
      rw [hs, hy1_eq] at h; exact h.symm
    have ha2 : G.Adj y₁ (p₂.getVert (p₁.length + 1)) := by
      have h := p₂.adj_getVert_succ (by omega : p₁.length < p₂.length)
      rwa [hy1_eq] at h
    have hEq := hdeg1_free y₁ _ _ hy₁_free ha1 ha2
    have := hp₂.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hEq
    omega
  · have hEq := hprefix p₁.length (le_refl _) heq.le
    rw [Walk.getVert_length, heq, Walk.getVert_length] at hEq
    exact hy₁₂ hEq
  · have hpos : 1 ≤ p₂.length := by
      by_contra h0
      have hz : p₂.length = 0 := by omega
      have : x = y₂ := by
        have h := Walk.getVert_length p₂; rw [hz, Walk.getVert_zero] at h; exact h
      exact hy₂_ne this.symm
    have hy2_eq : p₁.getVert p₂.length = y₂ := by
      rw [hprefix p₂.length (by omega) (le_refl _), Walk.getVert_length]
    have ha1 : G.Adj y₂ (p₁.getVert (p₂.length - 1)) := by
      have h := p₁.adj_getVert_succ (by omega : p₂.length - 1 < p₁.length)
      have hs : p₂.length - 1 + 1 = p₂.length := by omega
      rw [hs, hy2_eq] at h; exact h.symm
    have ha2 : G.Adj y₂ (p₁.getVert (p₂.length + 1)) := by
      have h := p₁.adj_getVert_succ (by omega : p₂.length < p₁.length)
      rwa [hy2_eq] at h
    have hEq := hdeg1_free y₂ _ _ hy₂_free ha1 ha2
    have := hp₁.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hEq
    omega

/-- In a proper 2-color subgraph `G_{a, b}` (`a ≠ b`), every connected component `C` has
`|E_a(C)|` and `|E_b(C)|` differing by at most `1`!
(Proof: `2 |E_a(C)| = #{v ∈ C | v has an a-edge} ≤ |C|`, and `2 |E_b(C)| = #{v ∈ C | v has a b-edge}`.
If `|E_a(C)| ≥ |E_b(C)| + 2`, then at least 4 vertices of `C` miss `b`, wait — at least 3 vertices
of `C` have an `a`-edge and NO `b`-edge! Pick one as `x`, then the other two contradict
`twoColor_at_most_one_other_endpoint`!!) -/
lemma twoColor_component_balance {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {c : ℕ} {col : Sym2 V → Option (Fin c)}
    (hcol : IsPartialProper H c col) {a b : Fin c} (hab : a ≠ b) (x₀ : V)
    (C : Finset V) (hC : ∀ v : V, v ∈ C ↔ (twoColorGraph H col a b).Reachable x₀ v) :
    (((cliqueEdgeFinset C).filter (fun e => col e = some a)).card : ℤ) -
    (((cliqueEdgeFinset C).filter (fun e => col e = some b)).card : ℤ) ≤ 1 := by
  classical
  let G := twoColorGraph H col a b
  let Ea : Finset (Sym2 V) := (cliqueEdgeFinset C).filter (fun e => col e = some a)
  let Eb : Finset (Sym2 V) := (cliqueEdgeFinset C).filter (fun e => col e = some b)
  have hdouble : ∀ γ : Fin c, (γ = a ∨ γ = b) →
      2 * ((cliqueEdgeFinset C).filter (fun e => col e = some γ)).card =
        (C.filter (fun v => ¬ IsFree col v γ)).card := by
    intro γ hγ
    let Eγ := (cliqueEdgeFinset C).filter (fun e => col e = some γ)
    let Vγ := C.filter (fun v => ¬ IsFree col v γ)
    let pairs := Eγ.biUnion (fun e => e.toFinset.image (fun v => (e, v)))
    have hp1 : pairs.card = 2 * Eγ.card := by
      rw [Finset.card_biUnion]
      · have heach : ∀ e ∈ Eγ, (e.toFinset.image (fun v => (e, v))).card = 2 := by
          intro e he
          have he' := (Finset.mem_filter.mp he).1
          rw [mem_cliqueEdgeFinset] at he'
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          induction e using Sym2.ind with
          | _ u v =>
            rw [edgeInClique_mk] at he'
            simpa [Sym2.toFinset_mk_eq] using Finset.card_pair he'.1
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro e₁ _ e₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    have hp2 : pairs.card = Vγ.card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro ⟨e, v⟩ hp
        rcases Finset.mem_biUnion.mp hp with ⟨e', he', hp'⟩
        rcases Finset.mem_image.mp hp' with ⟨v', hv', heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨heC, hecol⟩ := Finset.mem_filter.mp he'
        rw [mem_cliqueEdgeFinset] at heC
        have hvC : v' ∈ C := heC.2 v' (Sym2.mem_toFinset.mp hv')
        refine Finset.mem_filter.mpr ⟨hvC, ?_⟩
        intro hfree
        induction e' using Sym2.ind with
        | _ u w =>
          have hmem : v' = u ∨ v' = w := by simpa [Sym2.mem_toFinset] using hv'
          rcases hmem with rfl | rfl
          · exact hfree w hecol
          · exact hfree u (by rwa [Sym2.eq_swap])
      · intro ⟨e₁, v₁⟩ hp₁ ⟨e₂, v₂⟩ hp₂ hveq
        dsimp only at hveq; subst hveq
        rcases Finset.mem_biUnion.mp hp₁ with ⟨e₁', he₁', h1⟩
        rcases Finset.mem_image.mp h1 with ⟨v₁', hv₁, heq₁⟩
        obtain ⟨he1_eq, hv1_eq⟩ := Prod.mk.inj heq₁
        subst he1_eq
        rcases Finset.mem_biUnion.mp hp₂ with ⟨e₂', he₂', h2⟩
        rcases Finset.mem_image.mp h2 with ⟨v₂', hv₂, heq₂⟩
        obtain ⟨he2_eq, hv2_eq⟩ := Prod.mk.inj heq₂
        subst he2_eq
        have hc₁ := (Finset.mem_filter.mp he₁').2
        have hc₂ := (Finset.mem_filter.mp he₂').2
        congr 1
        induction e₁' using Sym2.ind with
        | _ u₁ w₁ =>
          induction e₂' using Sym2.ind with
          | _ u₂ w₂ =>
            have h1' : v₁ = u₁ ∨ v₁ = w₁ := by rw [← hv1_eq]; simpa [Sym2.mem_toFinset] using hv₁
            have h2' : v₁ = u₂ ∨ v₁ = w₂ := by rw [← hv2_eq]; simpa [Sym2.mem_toFinset] using hv₂
            rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
            · rw [hcol.2 v₁ w₁ w₂ γ hc₁ hc₂]
            · rw [Sym2.eq_swap] at hc₂; rw [hcol.2 v₁ w₁ u₂ γ hc₁ hc₂, Sym2.eq_swap]
            · rw [Sym2.eq_swap] at hc₁; rw [hcol.2 v₁ u₁ w₂ γ hc₁ hc₂, Sym2.eq_swap]
            · rw [Sym2.eq_swap] at hc₁ hc₂; rw [hcol.2 v₁ u₁ u₂ γ hc₁ hc₂]
      · intro v hv
        obtain ⟨hvC, hnotfree⟩ := Finset.mem_filter.mp hv
        unfold IsFree at hnotfree; push Not at hnotfree
        obtain ⟨w, hvw⟩ := hnotfree
        have hadjG : G.Adj v w := (twoColorGraph_adj_iff hcol).mpr (by
          rcases hγ with rfl | rfl
          · exact Or.inl hvw
          · exact Or.inr hvw)
        have hwC : w ∈ C := (hC w).mpr (((hC v).mp hvC).trans hadjG.reachable)
        have heE : s(v, w) ∈ Eγ := Finset.mem_filter.mpr
          ⟨mem_cliqueEdgeFinset.mpr (edgeInClique_mk.mpr ⟨hadjG.ne, hvC, hwC⟩), hvw⟩
        refine ⟨(s(v, w), v), Finset.mem_biUnion.mpr ⟨s(v, w), heE,
          Finset.mem_image.mpr ⟨v, by simp, rfl⟩⟩, rfl⟩
    change 2 * Eγ.card = Vγ.card
    omega
  have hda := hdouble a (Or.inl rfl)
  have hdb := hdouble b (Or.inr rfl)
  by_contra hgt
  have hdiff : (C.filter (fun v => ¬ IsFree col v a)).card ≥
      (C.filter (fun v => ¬ IsFree col v b)).card + 4 := by omega
  let MissB := C.filter (fun v => IsFree col v b)
  have hC_split : (C.filter (fun v => ¬ IsFree col v b)).card + MissB.card = C.card := by
    have hdisj : Disjoint (C.filter (fun v => ¬ IsFree col v b)) MissB := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : C.filter (fun v => ¬ IsFree col v b) ∪ MissB = C := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, MissB]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have ha_le_C : (C.filter (fun v => ¬ IsFree col v a)).card ≤ C.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hMissB_ge : 4 ≤ MissB.card := by omega
  obtain ⟨x, hxM, hcard3⟩ : ∃ x ∈ MissB, 3 ≤ (MissB.erase x).card := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < MissB.card)
    exact ⟨x, hx, by rw [Finset.card_erase_of_mem hx]; omega⟩
  obtain ⟨y₁, hy₁M, hcard2⟩ : ∃ y₁ ∈ MissB.erase x, 2 ≤ ((MissB.erase x).erase y₁).card := by
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (MissB.erase x).card)
    exact ⟨y₁, hy₁, by rw [Finset.card_erase_of_mem hy₁]; omega⟩
  obtain ⟨y₂, hy₂M⟩ := Finset.card_pos.mp (by omega : 0 < ((MissB.erase x).erase y₁).card)
  have hxC : x ∈ C := (Finset.mem_filter.mp hxM).1
  have hxf : IsFree col x b := (Finset.mem_filter.mp hxM).2
  have hy₁_ne : y₁ ≠ x := (Finset.mem_erase.mp hy₁M).1
  have hy₁M' : y₁ ∈ MissB := (Finset.mem_erase.mp hy₁M).2
  have hy₁C : y₁ ∈ C := (Finset.mem_filter.mp hy₁M').1
  have hy₁f : IsFree col y₁ b := (Finset.mem_filter.mp hy₁M').2
  have hy₂_ne1 : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂M).1
  have hy₂_ne : y₂ ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₂M).2).1
  have hy₂M' : y₂ ∈ MissB := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₂M).2).2
  have hy₂C : y₂ ∈ C := (Finset.mem_filter.mp hy₂M').1
  have hy₂f : IsFree col y₂ b := (Finset.mem_filter.mp hy₂M').2
  have hr₁ : (twoColorGraph H col b a).Reachable x y₁ := by
    have hcomm : twoColorGraph H col b a = G := by
      ext u v; simp only [twoColorGraph, G, or_comm]
    rw [hcomm]
    exact ((hC x).mp hxC).symm.trans ((hC y₁).mp hy₁C)
  have hr₂ : (twoColorGraph H col b a).Reachable x y₂ := by
    have hcomm : twoColorGraph H col b a = G := by
      ext u v; simp only [twoColorGraph, G, or_comm]
    rw [hcomm]
    exact ((hC x).mp hxC).symm.trans ((hC y₂).mp hy₂C)
  exact twoColor_at_most_one_other_endpoint hcol hab.symm hxf hy₁_ne hy₂_ne hy₂_ne1.symm
    (Or.inl hy₁f) (Or.inl hy₂f) hr₁ hr₂

/-! ### Part 2: Vizing's Edge-Coloring Theorem -/

/-- A Vizing fan at vertex `x` under partial coloring `col` is a nonempty nodup list of neighbors
`F = [y₀, y₁, ..., y_k]` of `x` such that `s(x, y₀)` is uncolored and for each `1 ≤ i ≤ k`,
`s(x, y_i)` has a color `γ_i` that is free at `y_{i-1}`. -/
def IsVizingFan {V : Type*} {c : ℕ} (H : SimpleGraph V) (col : Sym2 V → Option (Fin c))
    (x : V) (F : List V) : Prop :=
  F.Nodup ∧
  (∀ y ∈ F, H.Adj x y) ∧
  (∃ hne : F ≠ [], col s(x, F.head hne) = none) ∧
  (∀ i : ℕ, (hi : i + 1 < F.length) →
    ∃ γ : Fin c, col s(x, F[i + 1]) = some γ ∧ IsFree col F[i] γ)

/-- Shifting a Vizing fan `F = [y₀, ..., y_k]` and coloring `s(x, y_k)` with a color `d`
that is free at both `x` and `y_k` yields a valid partial proper coloring with one extra
colored edge. -/
lemma shift_vizingFan {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : ℕ}
    {col : Sym2 V → Option (Fin c)} (hcol : IsPartialProper H c col)
    {x : V} {F : List V} (hF : IsVizingFan H col x F)
    {d : Fin c} (hdx : IsFree col x d) (hdk : IsFree col (F.getLast hF.2.2.1.1) d) :
    ∃ col' : Sym2 V → Option (Fin c),
      IsPartialProper H c col' ∧
      (H.edgeFinset.filter (fun e => col' e ≠ none)).card =
        (H.edgeFinset.filter (fun e => col e ≠ none)).card + 1 := by
  classical
  -- Prove by induction on `F.length` (taking off the last step when `F.length ≥ 2`)!
  -- Wait: induction on `F` by reversing / removing the head? Even simpler:
  -- Induct on `n = F.length` (generalizing `col` and `F`)!
  suffices h : ∀ n : ℕ, ∀ (col : Sym2 V → Option (Fin c)), IsPartialProper H c col →
      ∀ (F : List V) (hF : IsVizingFan H col x F), F.length = n →
      ∀ (d : Fin c), IsFree col x d → IsFree col (F.getLast hF.2.2.1.1) d →
      ∃ col' : Sym2 V → Option (Fin c),
        IsPartialProper H c col' ∧
        (H.edgeFinset.filter (fun e => col' e ≠ none)).card =
          (H.edgeFinset.filter (fun e => col e ≠ none)).card + 1 by
    exact h F.length col hcol F hF rfl d hdx hdk
  intro n
  induction n with
  | zero =>
    intro _ _ F hF hlen
    exact (hF.2.2.1.1 (List.eq_nil_of_length_eq_zero hlen)).elim
  | succ m ih =>
    intro col hcol F hF hlen d hdx hdk
    cases m with
    | zero =>
      -- `F = [y₀]`: directly color `s(x, y₀)` with `d`!
      have hne : F ≠ [] := hF.2.2.1.1
      let y₀ := F.head hne
      have hlast : F.getLast hne = y₀ := by
        cases F with
        | nil => exact (hne rfl).elim
        | cons a l =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
          subst hl; rfl
      have hdy₀ : IsFree col y₀ d := hlast ▸ hdk
      have hxy₀ : H.Adj x y₀ := hF.2.1 y₀ (List.head_mem hne)
      have hnone : col s(x, y₀) = none := hF.2.2.1.2
      let col' : Sym2 V → Option (Fin c) := fun e => if e = s(x, y₀) then some d else col e
      refine ⟨col', ⟨?_, ?_⟩, ?_⟩
      · intro e he
        by_cases h : e = s(x, y₀)
        · subst h; exact hxy₀
        · simp only [col', h, ↓reduceIte] at he; exact hcol.1 e he
      · intro u v₁ v₂ γ h1 h2
        by_cases he1 : s(u, v₁) = s(x, y₀) <;> by_cases he2 : s(u, v₂) = s(x, y₀)
        · have hcases1 : (u = x ∧ v₁ = y₀) ∨ (u = y₀ ∧ v₁ = x) := by simpa [Sym2.eq_iff] using he1
          have hcases2 : (u = x ∧ v₂ = y₀) ∨ (u = y₀ ∧ v₂ = x) := by simpa [Sym2.eq_iff] using he2
          rcases hcases1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcases2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
          · rfl
          · exact (hxy₀.ne h).elim
          · exact (hxy₀.ne h.symm).elim
          · rfl
        · simp only [col', he1, he2, ↓reduceIte, Option.some.injEq] at h1 h2
          subst h1
          have hcases1 : (u = x ∧ v₁ = y₀) ∨ (u = y₀ ∧ v₁ = x) := by simpa [Sym2.eq_iff] using he1
          rcases hcases1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hdx v₂ h2).elim
          · exact (hdy₀ v₂ h2).elim
        · simp only [col', he1, he2, ↓reduceIte, Option.some.injEq] at h1 h2
          subst h2
          have hcases2 : (u = x ∧ v₂ = y₀) ∨ (u = y₀ ∧ v₂ = x) := by simpa [Sym2.eq_iff] using he2
          rcases hcases2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hdx v₁ h1).elim
          · exact (hdy₀ v₁ h1).elim
        · simp only [col', he1, he2, ↓reduceIte] at h1 h2
          exact hcol.2 u v₁ v₂ γ h1 h2
      · have hfilt : H.edgeFinset.filter (fun e => col' e ≠ none) =
            insert s(x, y₀) (H.edgeFinset.filter (fun e => col e ≠ none)) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert, SimpleGraph.mem_edgeFinset]
          by_cases h : e = s(x, y₀)
          · subst h; simp [col', hxy₀]
          · simp [col', h]
        rw [hfilt, Finset.card_insert_of_notMem]
        simp [hnone]
    | succ k =>
      -- `F` has length `k + 2 ≥ 2`. Let `y_last = F[k+1]`, `y_prev = F[k]`.
      -- `s(x, y_last)` currently has color `γ` which is free at `y_prev`.
      -- Recolor `s(x, y_last)` to `d` (free at `x` and `y_last`)!
      -- Then `γ` becomes free at `x` (and is already free at `y_prev`), while `F.dropLast`
      -- is still a valid Vizing fan of length `k + 1`! Apply `ih` to `(col1, F.dropLast, γ)`!
      -- Wait: recoloring `s(x, y_last)` from `some γ` to `some d` keeps the EXACT SAME colored count!
      have hne : F ≠ [] := hF.2.2.1.1
      have hlt_k1 : k + 1 < F.length := by omega
      obtain ⟨γ, hγ_col, hγ_free⟩ := hF.2.2.2 k hlt_k1
      let yLast := F[k + 1]
      let yPrev := F[k]
      have hlast_eq : F.getLast hne = yLast := by
        rw [List.getLast_eq_getElem]
        congr 1; omega
      have hdyLast : IsFree col yLast d := hlast_eq ▸ hdk
      have hxyLast : H.Adj x yLast := hF.2.1 yLast (List.getElem_mem _)
      have hγ_ne_d : γ ≠ d := fun h => hdx yLast (h ▸ hγ_col)
      let col1 : Sym2 V → Option (Fin c) := fun e => if e = s(x, yLast) then some d else col e
      have hcol1_prop : IsPartialProper H c col1 := by
        refine ⟨fun e he => ?_, fun u v₁ v₂ δ h1 h2 => ?_⟩
        · by_cases h : e = s(x, yLast)
          · subst h; exact hxyLast
          · simp only [col1, h, ↓reduceIte] at he; exact hcol.1 e he
        · by_cases he1 : s(u, v₁) = s(x, yLast) <;> by_cases he2 : s(u, v₂) = s(x, yLast)
          · have hc1 : (u = x ∧ v₁ = yLast) ∨ (u = yLast ∧ v₁ = x) := by simpa [Sym2.eq_iff] using he1
            have hc2 : (u = x ∧ v₂ = yLast) ∨ (u = yLast ∧ v₂ = x) := by simpa [Sym2.eq_iff] using he2
            rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
            · rfl
            · exact (hxyLast.ne h).elim
            · exact (hxyLast.ne h.symm).elim
            · rfl
          · simp only [col1, he1, he2, ↓reduceIte, Option.some.injEq] at h1 h2
            subst h1
            have hc1 : (u = x ∧ v₁ = yLast) ∨ (u = yLast ∧ v₁ = x) := by simpa [Sym2.eq_iff] using he1
            rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hdx v₂ h2).elim
            · exact (hdyLast v₂ h2).elim
          · simp only [col1, he1, he2, ↓reduceIte, Option.some.injEq] at h1 h2
            subst h2
            have hc2 : (u = x ∧ v₂ = yLast) ∨ (u = yLast ∧ v₂ = x) := by simpa [Sym2.eq_iff] using he2
            rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hdx v₁ h1).elim
            · exact (hdyLast v₁ h1).elim
          · simp only [col1, he1, he2, ↓reduceIte] at h1 h2
            exact hcol.2 u v₁ v₂ δ h1 h2
      have hcol1_cnt : (H.edgeFinset.filter (fun e => col1 e ≠ none)).card =
          (H.edgeFinset.filter (fun e => col e ≠ none)).card := by
        congr 1; ext e
        simp only [Finset.mem_filter]
        by_cases h : e = s(x, yLast)
        · subst h; simp only [col1, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
            and_true, iff_self_and]; intro _; simp [yLast, hγ_col]
        · simp [col1, h]
      -- Now `γ` is free at `x` under `col1`, and free at `yPrev` under `col1`.
      have hγx1 : IsFree col1 x γ := by
        intro w hw
        by_cases he : s(x, w) = s(x, yLast)
        · simp only [col1, he, ↓reduceIte, Option.some.injEq] at hw
          exact hγ_ne_d hw.symm
        · simp only [col1, he, ↓reduceIte] at hw
          have hwy : w = yLast := hcol.2 x w yLast γ hw hγ_col
          exact he (by rw [hwy])
      have hγprev1 : IsFree col1 yPrev γ := by
        intro w hw
        by_cases he : s(yPrev, w) = s(x, yLast)
        · simp only [col1, he, ↓reduceIte, Option.some.injEq] at hw
          exact hγ_ne_d hw.symm
        · simp only [col1, he, ↓reduceIte] at hw
          exact hγ_free w hw
      -- And `F' = F.dropLast` is a valid Vizing fan of length `k + 1` under `col1`!
      let F' := F.dropLast
      have hF'_len : F'.length = k + 1 := by simp [F', hlen]
      have hF'_ne : F' ≠ [] := by intro h; rw [h] at hF'_len; simp at hF'_len
      have hF'_get : ∀ i (hi : i < F'.length), F'[i] = F[i]'(by omega) := fun i hi =>
        List.getElem_dropLast hi
      have hF'_last : F'.getLast hF'_ne = yPrev := by
        rw [List.getLast_eq_getElem, hF'_get]
        congr 1; omega
      have hF'_valid : IsVizingFan H col1 x F' := by
        refine ⟨hF.1.sublist (List.dropLast_sublist F),
          fun y hy => hF.2.1 y ((List.dropLast_sublist F).subset hy),
          ⟨hF'_ne, ?_⟩, ?_⟩
        · have hhead : F'.head hF'_ne = F.head hne := by
            rw [List.head_eq_getElem, List.head_eq_getElem, hF'_get]
          rw [hhead]
          have hne_e : s(x, F.head hne) ≠ s(x, yLast) := by
            intro heq
            have : col s(x, F.head hne) = some γ := heq ▸ hγ_col
            rw [hF.2.2.1.2] at this; cases this
          simp only [col1, hne_e, ↓reduceIte]
          exact hF.2.2.1.2
        · intro i hi
          have hiF : i + 1 < F.length := by omega
          obtain ⟨δ, hδ_col, hδ_free⟩ := hF.2.2.2 i hiF
          have hne_idx : F[i + 1] ≠ yLast := by
            intro heq
            have := (List.nodup_iff_injective_getElem.mp hF.1)
              (a₁ := ⟨i + 1, hiF⟩) (a₂ := ⟨k + 1, hlt_k1⟩) heq
            simp only [Fin.mk.injEq] at this; omega
          have hne_e : s(x, F[i + 1]) ≠ s(x, yLast) := by
            intro heq
            have hc : (x = x ∧ F[i + 1] = yLast) ∨ (x = yLast ∧ F[i + 1] = x) := by
              simpa [Sym2.eq_iff] using heq
            rcases hc with ⟨_, h⟩ | ⟨h, _⟩
            · exact hne_idx h
            · exact hxyLast.ne h
          have hδ_ne_d : δ ≠ d := fun h => hdx F[i + 1] (h ▸ hδ_col)
          refine ⟨δ, ?_, ?_⟩
          · rw [hF'_get (i + 1) hi]; simp only [col1, hne_e, ↓reduceIte]; exact hδ_col
          · rw [hF'_get i (by omega)]
            intro w hw
            by_cases he : s(F[i], w) = s(x, yLast)
            · simp only [col1, he, ↓reduceIte, Option.some.injEq] at hw
              exact hδ_ne_d hw.symm
            · simp only [col1, he, ↓reduceIte] at hw
              exact hδ_free w hw
      obtain ⟨col', hcol', hcnt'⟩ := ih col1 hcol1_prop F' hF'_valid hF'_len γ hγx1 (hF'_last ▸ hγprev1)
      exact ⟨col', hcol', hcnt'.trans (congrArg (· + 1) hcol1_cnt)⟩

/-- Vizing augmentation step: if `e₀ ∈ H.edgeSet` is uncolored under a partial proper coloring
with `c > Δ(H)` colors, there exists a partial proper coloring with strictly more colored edges. -/
lemma vizing_augment {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : ℕ}
    (hc : ∀ v : V, H.degree v < c)
    {col : Sym2 V → Option (Fin c)} (hcol : IsPartialProper H c col)
    {x y₀ : V} (hxy₀ : H.Adj x y₀) (huncol : col s(x, y₀) = none) :
    ∃ col' : Sym2 V → Option (Fin c),
      IsPartialProper H c col' ∧
      (H.edgeFinset.filter (fun e => col' e ≠ none)).card =
        (H.edgeFinset.filter (fun e => col e ≠ none)).card + 1 := by
  classical
  -- Choose a Vizing fan `F` at `x` of maximum length (bounded above by `Fintype.card V`).
  have hex_fan : ∃ F : List V, IsVizingFan H col x F := by
    refine ⟨[y₀], List.nodup_singleton y₀, ?_, ⟨by simp, by simpa using huncol⟩, ?_⟩
    · intro y hy; rw [List.mem_singleton.mp hy]; exact hxy₀
    · intro i hi; simp at hi
  have hlen_le : ∀ F : List V, IsVizingFan H col x F → F.length ≤ Fintype.card V :=
    fun F hF => hF.1.length_le_card
  -- Pick `F` maximizing `F.length` using `Nat.find` on `Fintype.card V - F.length`.
  have hex_gap : ∃ g : ℕ, ∃ F : List V, IsVizingFan H col x F ∧ Fintype.card V - F.length = g := by
    obtain ⟨F, hF⟩ := hex_fan
    exact ⟨Fintype.card V - F.length, F, hF, rfl⟩
  obtain ⟨F, hF, hF_gap⟩ := Nat.find_spec hex_gap
  have hF_max : ∀ F' : List V, IsVizingFan H col x F' → F'.length ≤ F.length := by
    intro F' hF'
    have hle := Nat.find_min' hex_gap ⟨F', hF', rfl⟩
    have hb1 := hlen_le F hF
    have hb2 := hlen_le F' hF'
    omega
  have hF_ne : F ≠ [] := hF.2.2.1.1
  let yLast := F.getLast hF_ne
  obtain ⟨cx, hcx⟩ := hcol.exists_free hc x
  obtain ⟨d, hdyLast⟩ := hcol.exists_free hc yLast
  -- Subcase 1: `d` is free at `x` → shift `F` and color `s(x, yLast)` with `d`!
  by_cases hdx : IsFree col x d
  · exact shift_vizingFan hcol hF hdx hdyLast
  -- Subcase 2: `d` is NOT free at `x`, so some neighbor `w` of `x` has `col s(x, w) = some d`.
  have hcx_ne_d : cx ≠ d := fun h => hdx (h ▸ hcx)
  unfold IsFree at hdx; push Not at hdx
  obtain ⟨w, hxw_col⟩ := hdx
  have hxw_adj : H.Adj x w := hcol.adj_of_eq_some hxw_col
  -- `w` MUST belong to `F` (otherwise `F ++ [w]` is a strictly longer Vizing fan!).
  have hw_mem : w ∈ F := by
    by_contra hw_not
    let F' := F ++ [w]
    have hF'_valid : IsVizingFan H col x F' := by
      refine ⟨List.nodup_append.mpr ⟨hF.1, List.nodup_singleton w, fun a ha b hb heq =>
        hw_not (by rw [← List.mem_singleton.mp hb, ← heq]; exact ha)⟩,
        fun y hy => by
          rcases List.mem_append.mp hy with h | h
          · exact hF.2.1 y h
          · rw [List.mem_singleton.mp h]; exact hxw_adj,
        ⟨by simp [F'], ?_⟩, ?_⟩
      · have hhead : F'.head (by simp [F']) = F.head hF_ne := List.head_append_of_ne_nil hF_ne
        rw [hhead]; exact hF.2.2.1.2
      · intro i hi
        simp only [F', List.length_append, List.length_singleton] at hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
          exact hF.2.2.2 i hlt
        · have hi_last : i = F.length - 1 := by omega
          have h1 : F'[i + 1] = w := by
            have : i + 1 = F.length := by omega
            simp only [F', this, List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_singleton]
          have h0 : F'[i] = yLast := by
            rw [List.getElem_append_left (by omega : i < F.length)]
            simp only [yLast, List.getLast_eq_getElem, hi_last]
          rw [h1, h0]
          exact ⟨d, hxw_col, hdyLast⟩
    have hle := hF_max F' hF'_valid
    simp only [F', List.length_append, List.length_singleton] at hle
    omega
  -- Find index `j` with `F[j] = w`. Note `1 ≤ j` (since `F[0]` is uncolored) and `j < F.length - 1`
  -- (since `d` is free at `yLast`, so `w ≠ yLast`).
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hw_mem
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    subst hj0
    have hhead : F[0] = F.head hF_ne := (List.head_eq_getElem hF_ne).symm
    rw [hhead] at hj_eq
    rw [← hj_eq, hF.2.2.1.2] at hxw_col
    cases hxw_col
  have hj_lt_last : j + 1 < F.length := by
    by_contra hge
    have hj_last : j = F.length - 1 := by omega
    have hw_last : w = yLast := by
      rw [← hj_eq]; simp only [yLast, List.getLast_eq_getElem, hj_last]
    exact hdyLast x (by rw [← hw_last, Sym2.eq_swap]; exact hxw_col)
  -- Consider the Kempe swap of `(cx, d)` on `comp(x)`.
  let col1 := kempeSwap H col cx d x
  obtain ⟨hcol1_prop, hcol1_none⟩ := kempeSwap_isPartialProper hcol hcx_ne_d x
  have hcol1_cnt : (H.edgeFinset.filter (fun e => col1 e ≠ none)).card =
      (H.edgeFinset.filter (fun e => col e ≠ none)).card := by
    congr 1; ext e
    simp only [Finset.mem_filter, ne_eq]
    exact and_congr_right (fun _ => not_congr (hcol1_none e))
  have hfree1 := kempeSwap_isFree_iff hcol hcx_ne_d x
  have hdx1 : IsFree col1 x d := ((hfree1 x).2.1 (Reachable.refl _)).2.mpr hcx
  have hdj_prev : IsFree col F[j - 1] d := by
    have hlt' : (j - 1) + 1 < F.length := by omega
    obtain ⟨γ, hγc, hγf⟩ := hF.2.2.2 (j - 1) hlt'
    have hj_idx : (j - 1) + 1 = j := by omega
    simp only [hj_idx, hj_eq] at hγc
    rw [hxw_col, Option.some.injEq] at hγc
    exact hγc ▸ hγf
  have hother_step : ∀ i : ℕ, (hi : i + 1 < F.length) → i + 1 ≠ j →
      ∃ γ : Fin c, col1 s(x, F[i + 1]) = some γ ∧ IsFree col1 F[i] γ := by
    intro i hi hne_j
    obtain ⟨γ, hγc, hγf⟩ := hF.2.2.2 i hi
    have hγ_ne_cx : γ ≠ cx := fun h => hcx F[i + 1] (h ▸ hγc)
    have hγ_ne_d : γ ≠ d := by
      intro hgd
      have hFeq : F[i + 1] = w := hcol.2 x F[i + 1] w d (hgd ▸ hγc) hxw_col
      rw [← hj_eq] at hFeq
      have := (List.nodup_iff_injective_getElem.mp hF.1)
        (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨j, hj_lt⟩) hFeq
      simp only [Fin.mk.injEq] at this
      exact hne_j this
    refine ⟨γ, ?_, ((hfree1 F[i]).1 γ hγ_ne_cx hγ_ne_d).mpr hγf⟩
    unfold col1 kempeSwap
    split_ifs
    · rw [hγc, swapOpt_other hγ_ne_cx hγ_ne_d]
    · exact hγc
  -- Case split on whether `F[j - 1]` is reachable from `x` in `twoColorGraph H col cx d`!
  by_cases hr_prev : (twoColorGraph H col cx d).Reachable x F[j - 1]
  · -- Case 2b: `F[j - 1] ∈ comp(x)`!
    -- Then `yLast ∉ comp(x)` by `twoColor_at_most_one_other_endpoint`!
    have hr_last : ¬ (twoColorGraph H col cx d).Reachable x yLast := by
      intro hrl
      have hne_px : F[j - 1] ≠ x := (hF.2.1 _ (List.getElem_mem _)).ne.symm
      have hne_lx : yLast ≠ x := (hF.2.1 _ (List.getLast_mem hF_ne)).ne.symm
      have hne_pl : F[j - 1] ≠ yLast := by
        intro heq
        simp only [yLast, List.getLast_eq_getElem] at heq
        have := (List.nodup_iff_injective_getElem.mp hF.1)
          (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨F.length - 1, by omega⟩) heq
        simp only [Fin.mk.injEq] at this; omega
      exact twoColor_at_most_one_other_endpoint hcol hcx_ne_d hcx hne_px hne_lx hne_pl
        (Or.inr hdj_prev) (Or.inr hdyLast) hr_prev hrl
    -- Under `col1`, `d` is free at `yLast`, `cx` is free at `F[j - 1]`, and `col1 s(x, w) = some cx`!
    have hdyLast1 : IsFree col1 yLast d := ((hfree1 yLast).2.2 hr_last d).mpr hdyLast
    have hcx_prev1 : IsFree col1 F[j - 1] cx := ((hfree1 F[j - 1]).2.1 hr_prev).1.mpr hdj_prev
    have hxw_col1 : col1 s(x, w) = some cx := by
      unfold col1 kempeSwap
      have hex : ∃ u ∈ s(x, w), (twoColorGraph H col cx d).Reachable x u := ⟨x, by simp, Reachable.refl _⟩
      simp only [hex, ↓reduceIte, hxw_col, swapOpt_b hcx_ne_d]
    have hF_valid1 : IsVizingFan H col1 x F := by
      refine ⟨hF.1, hF.2.1, ⟨hF_ne, (hcol1_none _).mpr hF.2.2.1.2⟩, fun i hi => ?_⟩
      by_cases hij : i + 1 = j
      · have hi_eq : i = j - 1 := by omega
        refine ⟨cx, ?_, ?_⟩
        · simp only [hij, hj_eq]; exact hxw_col1
        · simp only [hi_eq]; exact hcx_prev1
      · exact hother_step i hi hij
    obtain ⟨col', hcol', hcnt'⟩ := shift_vizingFan hcol1_prop hF_valid1 hdx1 hdyLast1
    exact ⟨col', hcol', hcnt'.trans (congrArg (· + 1) hcol1_cnt)⟩
  · -- Case 2a: `F[j - 1] ∉ comp(x)`!
    -- Truncate to `F' = F.take j` (ending at `F[j - 1]`!), where `d` is free at both `x` and `F[j - 1]`!
    let F' := F.take j
    have hF'_len : F'.length = j := List.length_take_of_le (by omega)
    have hF'_ne : F' ≠ [] := by intro h; rw [h] at hF'_len; simp at hF'_len; omega
    have hF'_last : F'.getLast hF'_ne = F[j - 1] := by
      rw [List.getLast_eq_getElem, List.getElem_take]
      congr 1; omega
    have hdj_prev1 : IsFree col1 F[j - 1] d := ((hfree1 F[j - 1]).2.2 hr_prev d).mpr hdj_prev
    have hF'_valid1 : IsVizingFan H col1 x F' := by
      refine ⟨hF.1.sublist (List.take_sublist j F),
        fun y hy => hF.2.1 y ((List.take_sublist j F).subset hy),
        ⟨hF'_ne, ?_⟩, fun i hi => ?_⟩
      · have hhead : F'.head hF'_ne = F.head hF_ne := by
          rw [List.head_eq_getElem, List.head_eq_getElem, List.getElem_take]
        rw [hhead]
        exact (hcol1_none _).mpr hF.2.2.1.2
      · rw [List.getElem_take, List.getElem_take]
        exact hother_step i (by omega) (by omega)
    obtain ⟨col', hcol', hcnt'⟩ :=
      shift_vizingFan hcol1_prop hF'_valid1 hdx1 (hF'_last ▸ hdj_prev1)
    exact ⟨col', hcol', hcnt'.trans (congrArg (· + 1) hcol1_cnt)⟩

/-- **Vizing's Edge-Coloring Theorem (1964):**
Every finite simple graph `H` admits a proper edge-coloring with `c` colors whenever `Δ(H) < c`. -/
theorem exists_proper_edgeColoring_vizing {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {c : ℕ} (hc : ∀ v : V, H.degree v < c) :
    ∃ col : Sym2 V → Option (Fin c), IsProperEdgeColoring H c col := by
  classical
  -- Prove by strong induction on `H.edgeFinset.card - coloredCount col` starting from the empty coloring.
  suffices h : ∀ k : ℕ, ∀ col : Sym2 V → Option (Fin c), IsPartialProper H c col →
      H.edgeFinset.card - (H.edgeFinset.filter (fun e => col e ≠ none)).card = k →
      ∃ col' : Sym2 V → Option (Fin c), IsProperEdgeColoring H c col' by
    have hempty : IsPartialProper H c (fun _ => none) := ⟨by simp, by simp⟩
    exact h _ (fun _ => none) hempty rfl
  intro k
  induction k with
  | zero =>
    intro col hcol hk
    refine ⟨col, hcol, fun e he => ?_⟩
    have hsub : H.edgeFinset.filter (fun e => col e ≠ none) ⊆ H.edgeFinset :=
      Finset.filter_subset _ _
    have hle : (H.edgeFinset.filter (fun e => col e ≠ none)).card ≤ H.edgeFinset.card :=
      Finset.card_le_card hsub
    have heq_card : (H.edgeFinset.filter (fun e => col e ≠ none)).card = H.edgeFinset.card := by omega
    have heq_set := Finset.eq_of_subset_of_card_le hsub heq_card.ge
    have hmem : e ∈ H.edgeFinset.filter (fun e => col e ≠ none) :=
      heq_set.symm ▸ (H.mem_edgeFinset.mpr he)
    exact (Finset.mem_filter.mp hmem).2
  | succ k ih =>
    intro col hcol hk
    -- Some edge `e ∈ H.edgeFinset` is uncolored!
    have hlt : (H.edgeFinset.filter (fun e => col e ≠ none)).card < H.edgeFinset.card := by
      have hle := Finset.card_le_card (Finset.filter_subset (fun e => col e ≠ none) H.edgeFinset)
      omega
    obtain ⟨e, heF, he_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have huncol : col e = none := by
      by_contra hne
      exact he_not (Finset.mem_filter.mpr ⟨heF, hne⟩)
    have heG : e ∈ H.edgeSet := H.mem_edgeFinset.mp heF
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨col', hcol', hcnt'⟩ := vizing_augment hc hcol heG huncol
      exact ih col' hcol' (by omega)

/-! ### Part 3: Balanced proper edge-coloring (class sizes differ by at most 1) -/

/-- **Balanced Vizing Edge-Coloring:**
Whenever `c > Δ(H)` (and `c > 0`), `H` has a proper `c`-edge-coloring in which any two color
classes differ in size by at most `1`, so every color class has size at most `⌈e(H) / c⌉`. -/
theorem exists_balanced_edgeColoring {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {c : ℕ} (hc : ∀ v : V, H.degree v < c) :
    ∃ col : Sym2 V → Option (Fin c),
      IsProperEdgeColoring H c col ∧
      ∀ a b : Fin c,
        (H.edgeFinset.filter (fun e => col e = some a)).card ≤
        (H.edgeFinset.filter (fun e => col e = some b)).card + 1 := by
  classical
  let classCard (col : Sym2 V → Option (Fin c)) (γ : Fin c) : ℕ :=
    (H.edgeFinset.filter (fun e => col e = some γ)).card
  let energy (col : Sym2 V → Option (Fin c)) : ℕ :=
    ∑ γ : Fin c, (classCard col γ) ^ 2
  obtain ⟨col₀, hcol₀⟩ := exists_proper_edgeColoring_vizing H hc
  have hex : ∃ E : ℕ, ∃ col : Sym2 V → Option (Fin c), IsProperEdgeColoring H c col ∧ energy col = E :=
    ⟨energy col₀, col₀, hcol₀, rfl⟩
  obtain ⟨col, hcol, henergy⟩ := Nat.find_spec hex
  refine ⟨col, hcol, fun a b => ?_⟩
  by_contra hgt
  have hdiff : classCard col a ≥ classCard col b + 2 := by
    dsimp only [classCard]; omega
  have hab : a ≠ b := by rintro rfl; omega
  -- Partition `V` into connected components of `G = twoColorGraph H col a b`.
  -- Some component `C(x₀)` must have strictly more `a`-edges than `b`-edges!
  let G := twoColorGraph H col a b
  let compOf (v : V) : Finset V := Finset.univ.filter (fun w => G.Reachable v w)
  let comps : Finset (Finset V) := Finset.univ.image compOf
  have hcomp_part : ∀ v ∈ Finset.univ, ∃ C ∈ comps, v ∈ C := fun v _ =>
    ⟨compOf v, Finset.mem_image_of_mem _ (Finset.mem_univ v), by simp [compOf]⟩
  have hcomp_disj : (comps : Set (Finset V)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨v₂, _, rfl⟩
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    apply hne
    ext z
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hr => (hw₂.trans hw₁.symm).trans hr, fun hr => (hw₁.trans hw₂.symm).trans hr⟩
  -- Every `a`-edge or `b`-edge lies in `cliqueEdgeFinset C` for a unique `C ∈ comps`!
  have hsum_color : ∀ γ : Fin c, (γ = a ∨ γ = b) →
      classCard col γ =
        ∑ C ∈ comps, ((cliqueEdgeFinset C).filter (fun e => col e = some γ)).card := by
    intro γ hγ
    dsimp only [classCard]
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_biUnion, mem_cliqueEdgeFinset,
        SimpleGraph.mem_edgeFinset]
      constructor
      · intro ⟨heG, heγ⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadjG : G.Adj u v := (twoColorGraph_adj_iff hcol.1).mpr (by
            rcases hγ with rfl | rfl
            · exact Or.inl heγ
            · exact Or.inr heγ)
          refine ⟨compOf u, Finset.mem_image_of_mem _ (Finset.mem_univ u), ?_, heγ⟩
          rw [edgeInClique_mk]
          exact ⟨hadjG.ne, by simp [compOf], by simp [compOf, hadjG.reachable]⟩
      · rintro ⟨C, _, heC, heγ⟩
        exact ⟨hcol.1.1 e (by simp [heγ]), heγ⟩
    · intro C₁ hC₁ C₂ hC₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      have h1 := mem_cliqueEdgeFinset.mp (Finset.mem_filter.mp he₁).1
      have h2 := mem_cliqueEdgeFinset.mp (Finset.mem_filter.mp he₂).1
      induction e using Sym2.ind with
      | _ u v =>
        rw [edgeInClique_mk] at h1 h2
        exact Finset.disjoint_left.mp (hcomp_disj hC₁ hC₂ hne) h1.2.1 h2.2.1
  have hsa := hsum_color a (Or.inl rfl)
  have hsb := hsum_color b (Or.inr rfl)
  -- Since `∑ C, |Ea(C)| > ∑ C, |Eb(C)|`, some `C₀ ∈ comps` has `|Ea(C₀)| > |Eb(C₀)|`.
  have hex_C : ∃ C₀ ∈ comps,
      ((cliqueEdgeFinset C₀).filter (fun e => col e = some b)).card <
      ((cliqueEdgeFinset C₀).filter (fun e => col e = some a)).card := by
    by_contra hnot; push Not at hnot
    have hle : classCard col a ≤ classCard col b := by
      rw [hsa, hsb]; exact Finset.sum_le_sum hnot
    omega
  obtain ⟨C₀, hC₀_mem, hC₀_lt⟩ := hex_C
  rcases Finset.mem_image.mp hC₀_mem with ⟨x₀, _, rfl⟩
  -- By `twoColor_component_balance`, `|Ea(compOf x₀)| ≤ |Eb(compOf x₀)| + 1`, so equality holds!
  have hbal := twoColor_component_balance hcol.1 hab x₀ (compOf x₀) (fun v => by simp [compOf, G])
  have hC₀_eq : ((cliqueEdgeFinset (compOf x₀)).filter (fun e => col e = some a)).card =
      ((cliqueEdgeFinset (compOf x₀)).filter (fun e => col e = some b)).card + 1 := by
    omega
  let col' := kempeSwap H col a b x₀
  obtain ⟨hcol'_part, hcol'_none⟩ := kempeSwap_isPartialProper hcol.1 hab x₀
  have hcol'_prop : IsProperEdgeColoring H c col' :=
    ⟨hcol'_part, fun e he h => hcol.2 e he ((hcol'_none e).mp h)⟩
  have hcard_other : ∀ γ : Fin c, γ ≠ a → γ ≠ b → classCard col' γ = classCard col γ := by
    intro γ hga hgb
    dsimp only [classCard]
    congr 1; ext e
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    unfold col' kempeSwap
    split_ifs
    · rw [swapOpt_eq_some_iff hab]; simp [hga, hgb]
    · rfl
  have hswap_split : ∀ (γ₁ γ₂ : Fin c), (γ₁ = a ∧ γ₂ = b) ∨ (γ₁ = b ∧ γ₂ = a) →
      classCard col' γ₁ =
        ((cliqueEdgeFinset (compOf x₀)).filter (fun e => col e = some γ₂)).card +
        (H.edgeFinset.filter (fun e => col e = some γ₁ ∧ e ∉ cliqueEdgeFinset (compOf x₀))).card := by
    intro γ₁ γ₂ hγs
    have hdisj : Disjoint
        ((cliqueEdgeFinset (compOf x₀)).filter (fun e => col e = some γ₂))
        (H.edgeFinset.filter (fun e => col e = some γ₁ ∧ e ∉ cliqueEdgeFinset (compOf x₀))) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).1
    dsimp only [classCard]
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    induction e using Sym2.ind with
    | _ u v =>
      have hmem_comp : s(u, v) ∈ cliqueEdgeFinset (compOf x₀) ↔
          u ≠ v ∧ G.Reachable x₀ u ∧ G.Reachable x₀ v := by
        rw [mem_cliqueEdgeFinset, edgeInClique_mk]; simp [compOf]
      constructor
      · rintro ⟨heF, hecol'⟩
        have heG : H.Adj u v := H.mem_edgeFinset.mp heF
        unfold col' kempeSwap at hecol'
        by_cases hex : ∃ w ∈ s(u, v), (twoColorGraph H col a b).Reachable x₀ w
        · simp only [hex, ↓reduceIte] at hecol'
          rw [swapOpt_eq_some_iff hab] at hecol'
          have hcol2 : col s(u, v) = some γ₂ := by
            rcases hγs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hecol' with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _, _⟩
              · exact (hab h).elim
              · exact h
              · exact (h rfl).elim
            · rcases hecol' with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
              · exact h
              · exact (hab h.symm).elim
              · exact (h rfl).elim
          have hreach_both : G.Reachable x₀ u ∧ G.Reachable x₀ v := by
            have hcol_ab : col s(u, v) = some a ∨ col s(u, v) = some b := by
              rcases hγs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr hcol2
              · exact Or.inl hcol2
            have hiff := reachable_iff_of_twoColor hcol.1 hcol_ab (x := x₀)
            rcases hex with ⟨w, hw, hrw⟩
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact ⟨hrw, hiff.mp hrw⟩
            · exact ⟨hiff.mpr hrw, hrw⟩
          exact Or.inl ⟨hmem_comp.mpr ⟨heG.ne, hreach_both⟩, hcol2⟩
        · simp only [hex, ↓reduceIte] at hecol'
          have hnot_in : s(u, v) ∉ cliqueEdgeFinset (compOf x₀) := by
            rw [hmem_comp]; intro h; exact hex ⟨u, by simp, h.2.1⟩
          exact Or.inr ⟨heF, hecol', hnot_in⟩
      · rintro (⟨hcomp, hcol2⟩ | ⟨heF, hcol1, hnot_in⟩)
        · obtain ⟨hne, hru, _⟩ := hmem_comp.mp hcomp
          have heG : s(u, v) ∈ H.edgeSet := hcol.1.1 s(u, v) (by simp [hcol2])
          refine ⟨H.mem_edgeFinset.mpr heG, ?_⟩
          unfold col' kempeSwap
          have hex : ∃ w ∈ s(u, v), (twoColorGraph H col a b).Reachable x₀ w := ⟨u, by simp, hru⟩
          simp only [hex, ↓reduceIte, hcol2]
          rcases hγs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact swapOpt_b hab
          · exact swapOpt_a _ _
        · refine ⟨heF, ?_⟩
          have hnot_ex : ¬ ∃ w ∈ s(u, v), (twoColorGraph H col a b).Reachable x₀ w := by
            rintro ⟨w, hw, hrw⟩
            have hcol_ab : col s(u, v) = some a ∨ col s(u, v) = some b := by
              rcases hγs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl hcol1
              · exact Or.inr hcol1
            have hiff := reachable_iff_of_twoColor hcol.1 hcol_ab (x := x₀)
            have heG : H.Adj u v := H.mem_edgeFinset.mp heF
            simp only [Sym2.mem_iff] at hw
            apply hnot_in
            rw [hmem_comp]
            rcases hw with rfl | rfl
            · exact ⟨heG.ne, hrw, hiff.mp hrw⟩
            · exact ⟨heG.ne, hiff.mpr hrw, hrw⟩
          unfold col' kempeSwap
          simp only [hnot_ex, ↓reduceIte, hcol1]
  have horig_split : ∀ γ : Fin c,
      classCard col γ =
        ((cliqueEdgeFinset (compOf x₀)).filter (fun e => col e = some γ)).card +
        (H.edgeFinset.filter (fun e => col e = some γ ∧ e ∉ cliqueEdgeFinset (compOf x₀))).card := by
    intro γ
    have hdisj : Disjoint
        ((cliqueEdgeFinset (compOf x₀)).filter (fun e => col e = some γ))
        (H.edgeFinset.filter (fun e => col e = some γ ∧ e ∉ cliqueEdgeFinset (compOf x₀))) := by
      rw [Finset.disjoint_left]
      intro e h1 h2; exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).1
    dsimp only [classCard]
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro ⟨heF, heγ⟩
      by_cases hc : e ∈ cliqueEdgeFinset (compOf x₀)
      · exact Or.inl ⟨hc, heγ⟩
      · exact Or.inr ⟨heF, heγ, hc⟩
    · rintro (⟨_, heγ⟩ | ⟨heF, heγ, _⟩)
      · exact ⟨H.mem_edgeFinset.mpr (hcol.1.1 e (by simp [heγ])), heγ⟩
      · exact ⟨heF, heγ⟩
  have hca' : classCard col' a + 1 = classCard col a := by
    have h1 := hswap_split a b (Or.inl ⟨rfl, rfl⟩)
    have h2 := horig_split a
    omega
  have hcb' : classCard col' b = classCard col b + 1 := by
    have h1 := hswap_split b a (Or.inr ⟨rfl, rfl⟩)
    have h2 := horig_split b
    omega
  -- Compute `energy col' < energy col`, contradicting minimality of `energy col`!
  have henergy_lt : energy col' < energy col := by
    unfold energy
    have hsplit_sum : ∀ f : Fin c → ℕ,
        ∑ γ : Fin c, f γ = f a + f b + ∑ γ ∈ (Finset.univ.erase a).erase b, f γ := by
      intro f
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ hb_mem, add_assoc]
    rw [hsplit_sum (fun γ => (classCard col' γ) ^ 2), hsplit_sum (fun γ => (classCard col γ) ^ 2)]
    have hrest : ∑ γ ∈ (Finset.univ.erase a).erase b, (classCard col' γ) ^ 2 =
        ∑ γ ∈ (Finset.univ.erase a).erase b, (classCard col γ) ^ 2 := by
      refine Finset.sum_congr rfl (fun γ hγ => ?_)
      have hgb : γ ≠ b := (Finset.mem_erase.mp hγ).1
      have hga : γ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hγ).2).1
      rw [hcard_other γ hga hgb]
    rw [hrest]
    nlinarith
  have hmin := Nat.find_min' hex ⟨col', hcol'_prop, rfl⟩
  omega

/-- Immediate consequence: in a balanced `c`-edge-coloring, every color class has cardinality
at most `(H.edgeFinset.card + c - 1) / c` (i.e. `⌈e(H) / c⌉`), and the `p` largest classes
(for `p ≤ c`) contain at least `p * e(H) / c` edges. -/
lemma balanced_class_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : ℕ} (hc_pos : 0 < c)
    {col : Sym2 V → Option (Fin c)} (hcol : IsProperEdgeColoring H c col)
    (hbal : ∀ a b : Fin c,
      (H.edgeFinset.filter (fun e => col e = some a)).card ≤
      (H.edgeFinset.filter (fun e => col e = some b)).card + 1) (γ : Fin c) :
    (H.edgeFinset.filter (fun e => col e = some γ)).card ≤ (H.edgeFinset.card + c - 1) / c := by
  classical
  let s (δ : Fin c) := (H.edgeFinset.filter (fun e => col e = some δ)).card
  have hsum : ∑ δ : Fin c, s δ = H.edgeFinset.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, h, _⟩; exact h
      · intro he
        have hne : col e ≠ none := hcol.2 e (H.mem_edgeFinset.mp he)
        obtain ⟨δ, hδ⟩ := Option.ne_none_iff_exists'.mp hne
        exact ⟨δ, he, hδ⟩
    · intro δ₁ _ δ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      exact hne (Option.some.inj (hc1.symm.trans hc2))
  -- `c * s γ ≤ ∑ δ, (s δ + 1) - 1 = e(H) + c - 1`!
  have hle : c * s γ ≤ H.edgeFinset.card + c - 1 := by
    have h1 : ∑ δ : Fin c, s γ ≤ ∑ δ : Fin c, (if δ = γ then s γ else s δ + 1) := by
      refine Finset.sum_le_sum (fun δ _ => ?_)
      split_ifs with h
      · exact le_refl _
      · exact hbal γ δ
    have h2 : ∑ δ : Fin c, (if δ = γ then s γ else s δ + 1) =
        (∑ δ : Fin c, s δ) + (c - 1) := by
      have hterm : ∀ δ : Fin c, (if δ = γ then s γ else s δ + 1) =
          s δ + (if δ = γ then 0 else 1) := fun δ => by split_ifs with h <;> simp [h]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      have hcount : ∑ δ : Fin c, (if δ = γ then (0 : ℕ) else 1) =
          ((Finset.univ : Finset (Fin c)).erase γ).card := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ γ)]
        have hcongr : ∑ δ ∈ (Finset.univ : Finset (Fin c)).erase γ, (if δ = γ then (0 : ℕ) else 1) =
            ∑ _δ ∈ (Finset.univ : Finset (Fin c)).erase γ, 1 :=
          Finset.sum_congr rfl (fun δ hδ => by simp [(Finset.mem_erase.mp hδ).1])
        rw [hcongr]; simp
      rw [hcount, Finset.card_erase_of_mem (Finset.mem_univ γ), Finset.card_univ, Fintype.card_fin]
    have h3 : ∑ _δ : Fin c, s γ = c * s γ := by simp
    omega
  exact (Nat.le_div_iff_mul_le hc_pos).mpr (by rw [mul_comm]; exact hle)

/-! ### Part 4: Bondy–Boppana–Siegel Kernel Lemma & Galvin's Theorem for `K_{a, b}` -/

/-- A kernel of a vertex subset `S` in a digraph `D` is an independent subset `K ⊆ S` such that
every `u ∈ S \ K` has an out-neighbor in `K`. -/
def IsKernel {E : Type*} (D : E → E → Prop) (S K : Finset E) : Prop :=
  K ⊆ S ∧
  (∀ u ∈ K, ∀ v ∈ K, ¬ D u v) ∧
  (∀ u ∈ S, u ∉ K → ∃ v ∈ K, D u v)

/-- **Bondy–Boppana–Siegel Kernel Lemma:**
If every subset of `E` has a kernel in `D`, and every vertex `u` has list size strictly larger
than its out-degree in `D`, then there is a proper list-coloring of the underlying graph of `D`. -/
theorem exists_listColoring_of_kernelPerfect {E α : Type*} [Fintype E] [DecidableEq E] [DecidableEq α]
    (D : E → E → Prop) [DecidableRel D]
    (hkp : ∀ S : Finset E, ∃ K : Finset E, IsKernel D S K)
    (L : E → Finset α)
    (hL : ∀ u : E, (Finset.univ.filter (fun v => D u v)).card < (L u).card) :
    ∃ f : E → α, (∀ u : E, f u ∈ L u) ∧ (∀ u v : E, D u v → f u ≠ f v) := by
  classical
  by_cases hE : IsEmpty E
  · exact ⟨isEmptyElim, fun u => isEmptyElim u, fun u => isEmptyElim u⟩
  rw [not_isEmpty_iff] at hE
  obtain ⟨e₀⟩ := hE
  obtain ⟨α₀, _⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt (hL e₀))
  suffices h : ∀ n : ℕ, ∀ (A : Finset E) (L : E → Finset α), A.card = n →
      (∀ u ∈ A, (A.filter (fun v => D u v)).card < (L u).card) →
      ∃ f : E → α, (∀ u ∈ A, f u ∈ L u) ∧ (∀ u ∈ A, ∀ v ∈ A, D u v → f u ≠ f v) by
    obtain ⟨f, hfL, hfD⟩ := h (Finset.univ : Finset E).card Finset.univ L rfl (fun u _ => hL u)
    exact ⟨f, fun u => hfL u (Finset.mem_univ u),
      fun u v huv => hfD u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A L hcard hLA
    rcases A.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · exact ⟨fun _ => α₀, by simp, by simp⟩
    obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt (hLA u₀ hu₀))
    let S : Finset E := A.filter (fun u => γ ∈ L u)
    have hu₀S : u₀ ∈ S := Finset.mem_filter.mpr ⟨hu₀, hγ⟩
    obtain ⟨K, hKS, hKind, hKdom⟩ := hkp S
    have hK_ne : K.Nonempty := by
      by_contra hK_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hK_empty
      subst hK_empty
      obtain ⟨v, hv, _⟩ := hKdom u₀ hu₀S (by simp)
      exact Finset.notMem_empty v hv
    have hKA : K ⊆ A := hKS.trans (Finset.filter_subset _ _)
    let A' : Finset E := A \ K
    let L' : E → Finset α := fun u => (L u).erase γ
    have hA'_lt : A'.card < n := by
      rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hKA]
      have hpos : 0 < K.card := Finset.card_pos.mpr hK_ne
      have hle : K.card ≤ A.card := Finset.card_le_card hKA
      omega
    have hLA' : ∀ u ∈ A', (A'.filter (fun v => D u v)).card < (L' u).card := by
      intro u huA'
      obtain ⟨huA, huK⟩ := Finset.mem_sdiff.mp huA'
      have hsub : A'.filter (fun v => D u v) ⊆ A.filter (fun v => D u v) :=
        Finset.filter_subset_filter _ Finset.sdiff_subset
      by_cases hγu : γ ∈ L u
      · have huS : u ∈ S := Finset.mem_filter.mpr ⟨huA, hγu⟩
        obtain ⟨v, hvK, huv⟩ := hKdom u huS huK
        have hv_in : v ∈ A.filter (fun w => D u w) := Finset.mem_filter.mpr ⟨hKA hvK, huv⟩
        have hv_not : v ∉ A'.filter (fun w => D u w) := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hvK
        have hlt_deg : (A'.filter (fun w => D u w)).card < (A.filter (fun w => D u w)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun h => hv_not (h ▸ hv_in)⟩)
        have hL'_card : (L' u).card + 1 = (L u).card := by
          dsimp only [L']; rw [Finset.card_erase_add_one hγu]
        have := hLA u huA
        omega
      · have hL'_eq : L' u = L u := Finset.erase_eq_of_notMem hγu
        rw [hL'_eq]
        exact (Finset.card_le_card hsub).trans_lt (hLA u huA)
    obtain ⟨f', hf'L, hf'D⟩ := ih A'.card hA'_lt A' L' rfl hLA'
    let f : E → α := fun u => if u ∈ K then γ else f' u
    refine ⟨f, fun u huA => ?_, fun u huA v hvA huv => ?_⟩
    · by_cases huK : u ∈ K
      · simp only [f, huK, ↓reduceIte]
        exact (Finset.mem_filter.mp (hKS huK)).2
      · simp only [f, huK, ↓reduceIte]
        exact Finset.mem_of_mem_erase (hf'L u (Finset.mem_sdiff.mpr ⟨huA, huK⟩))
    · by_cases huK : u ∈ K <;> by_cases hvK : v ∈ K
      · exact (hKind u huK v hvK huv).elim
      · simp only [f, huK, hvK, ↓reduceIte]
        intro h
        have hvL' := hf'L v (Finset.mem_sdiff.mpr ⟨hvA, hvK⟩)
        exact (Finset.mem_erase.mp hvL').1 h.symm
      · simp only [f, huK, hvK, ↓reduceIte]
        intro h
        have huL' := hf'L u (Finset.mem_sdiff.mpr ⟨huA, huK⟩)
        exact (Finset.mem_erase.mp huL').1 h
      · simp only [f, huK, hvK, ↓reduceIte]
        exact hf'D u (Finset.mem_sdiff.mpr ⟨huA, huK⟩) v (Finset.mem_sdiff.mpr ⟨hvA, hvK⟩) huv

/-- Galvin's canonical orientation `D` on the edges `Fin a × Fin b` of `K_{a, b}` (for `a ≤ b`),
derived from the explicit proper `b`-edge-coloring `c(i, j) = (i + j) % b`. -/
def galvinOrient (a b : ℕ) (e₁ e₂ : Fin a × Fin b) : Prop :=
  (e₁.1 = e₂.1 ∧ (e₁.1.val + e₁.2.val) % b < (e₂.1.val + e₂.2.val) % b) ∨
  (e₁.2 = e₂.2 ∧ (e₂.1.val + e₂.2.val) % b < (e₁.1.val + e₁.2.val) % b)

instance galvinOrient_decidable (a b : ℕ) : DecidableRel (galvinOrient a b) := fun _ _ => by
  unfold galvinOrient; infer_instance

/-- **Gale–Shapley Stable Matching / Kernel Existence (inductive proof):**
Every subset `S` of edges of `K_{a, b}` (`a ≤ b`) has a kernel in `galvinOrient a b`. -/
theorem galvinOrient_has_kernel {a b : ℕ} (hab : a ≤ b) (S : Finset (Fin a × Fin b)) :
    ∃ K : Finset (Fin a × Fin b), IsKernel (galvinOrient a b) S K := by
  classical
  have hmod_cancel : ∀ x y z : ℕ, y < b → z < b → (x + y) % b = (x + z) % b → y = z := by
    intro x y z hy hz h
    have h1' : (x % b + y) % b = (x % b + z) % b := by simpa [Nat.add_mod] using h
    have hx : x % b < b := Nat.mod_lt x (by omega)
    rcases lt_or_ge (x % b + y) b with hlt1 | hge1 <;>
    rcases lt_or_ge (x % b + z) b with hlt2 | hge2
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1'; omega
    · rw [Nat.mod_eq_of_lt hlt1] at h1'
      have : (x % b + z) % b = x % b + z - b := by
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
      rw [this] at h1'; omega
    · rw [Nat.mod_eq_of_lt hlt2] at h1'
      have : (x % b + y) % b = x % b + y - b := by
        rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
      rw [this] at h1'; omega
    · have hb' : (x % b + y) % b = x % b + y - b := by
        rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
      have hc' : (x % b + z) % b = x % b + z - b := by
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
      rw [hb', hc'] at h1'; omega
  have hcol_row_inj : ∀ i : Fin a, ∀ j₁ j₂ : Fin b,
      (i.val + j₁.val) % b = (i.val + j₂.val) % b → j₁ = j₂ := fun i j₁ j₂ h =>
    Fin.ext (hmod_cancel i.val j₁.val j₂.val j₁.isLt j₂.isLt h)
  have hcol_col_inj : ∀ j : Fin b, ∀ i₁ i₂ : Fin a,
      (i₁.val + j.val) % b = (i₂.val + j.val) % b → i₁ = i₂ := fun j i₁ i₂ h =>
    Fin.ext (hmod_cancel j.val i₁.val i₂.val (i₁.isLt.trans_le hab) (i₂.isLt.trans_le hab)
      (by simpa [Nat.add_comm] using h))
  suffices h : ∀ n : ℕ, ∀ S : Finset (Fin a × Fin b), S.card = n →
      ∃ K : Finset (Fin a × Fin b), IsKernel (galvinOrient a b) S K by
    exact h S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard
    rcases S.eq_empty_or_nonempty with rfl | _
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    let isRowBest (e : Fin a × Fin b) : Prop :=
      e ∈ S ∧ ∀ j' : Fin b, (e.1, j') ∈ S → (e.1.val + j'.val) % b ≤ (e.1.val + e.2.val) % b
    let M : Finset (Fin a × Fin b) := S.filter isRowBest
    have hrow_exists : ∀ e ∈ S, ∃ j : Fin b, (e.1, j) ∈ M := by
      intro e he
      let row := S.filter (fun p => p.1 = e.1)
      have hne : row.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      obtain ⟨p, hp_row, hp_max⟩ :=
        Finset.exists_max_image row (fun p => (p.1.val + p.2.val) % b) hne
      obtain ⟨hpS, hpe1⟩ := Finset.mem_filter.mp hp_row
      refine ⟨p.2, Finset.mem_filter.mpr ⟨by rwa [← hpe1], by rwa [← hpe1], fun j' hj' => ?_⟩⟩
      have hmem : (e.1, j') ∈ row := Finset.mem_filter.mpr ⟨hj', rfl⟩
      have hle := hp_max (e.1, j') hmem
      rwa [hpe1] at hle
    by_cases hcoll : ∃ e₁ ∈ M, ∃ e₂ ∈ M, e₁ ≠ e₂ ∧ e₁.2 = e₂.2
    · obtain ⟨e₁, he₁M, e₂, he₂M, hne, hcol_eq⟩ := hcoll
      have hi_ne : e₁.1 ≠ e₂.1 := fun h => hne (Prod.ext h hcol_eq)
      have hval_ne : (e₁.1.val + e₁.2.val) % b ≠ (e₂.1.val + e₂.2.val) % b := fun h =>
        hi_ne (hcol_col_inj e₁.2 e₁.1 e₂.1 (by rw [← hcol_eq] at h; exact h))
      have hordered : ∃ best worse : Fin a × Fin b,
          best ∈ M ∧ worse ∈ M ∧ best.2 = worse.2 ∧
          (best.1.val + best.2.val) % b < (worse.1.val + worse.2.val) % b := by
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact ⟨e₁, e₂, he₁M, he₂M, hcol_eq, hlt⟩
        · exact ⟨e₂, e₁, he₂M, he₁M, hcol_eq.symm, hgt⟩
      obtain ⟨best, worse, hbestM, hworseM, hbw_col, hbw_lt⟩ := hordered
      have hworseS : worse ∈ S := (Finset.mem_filter.mp hworseM).1
      have hbestS : best ∈ S := (Finset.mem_filter.mp hbestM).1
      have hbest_max : ∀ j' : Fin b, (best.1, j') ∈ S →
          (best.1.val + j'.val) % b ≤ (best.1.val + best.2.val) % b :=
        (Finset.mem_filter.mp hbestM).2.2
      have hne_bw : best ≠ worse := fun h => by rw [h] at hbw_lt; exact lt_irrefl _ hbw_lt
      let S' := S.erase worse
      have hS'_lt : S'.card < n := by
        rw [← hcard, Finset.card_erase_of_mem hworseS]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨worse, hworseS⟩
        omega
      obtain ⟨K, hKS', hKind, hKdom⟩ := ih S'.card hS'_lt S' rfl
      refine ⟨K, hKS'.trans (Finset.erase_subset _ _), hKind, fun u huS huK => ?_⟩
      by_cases huw : u = worse
      · subst huw
        by_cases hbestK : best ∈ K
        · exact ⟨best, hbestK, Or.inr ⟨hbw_col.symm, hbw_lt⟩⟩
        · have hbestS' : best ∈ S' := Finset.mem_erase.mpr ⟨hne_bw, hbestS⟩
          obtain ⟨v, hvK, hbv⟩ := hKdom best hbestS' hbestK
          rcases hbv with ⟨hrow_eq, hlt_v⟩ | ⟨hcol_v, hlt_v⟩
          · exfalso
            have hvS : v ∈ S := Finset.mem_of_mem_erase (hKS' hvK)
            have hvS' : (best.1, v.2) ∈ S := by rwa [hrow_eq]
            have hle := hbest_max v.2 hvS'
            rw [← hrow_eq] at hlt_v
            omega
          · exact ⟨v, hvK, Or.inr ⟨hbw_col.symm.trans hcol_v, hlt_v.trans hbw_lt⟩⟩
      · exact hKdom u (Finset.mem_erase.mpr ⟨huw, huS⟩) huK
    · push Not at hcoll
      refine ⟨M, Finset.filter_subset _ _, fun u huM v hvM huv => ?_, fun u huS huM => ?_⟩
      · rcases huv with ⟨hrow_eq, hlt⟩ | ⟨hcol_eq, hlt⟩
        · have hvS : v ∈ S := (Finset.mem_filter.mp hvM).1
          have hle := (Finset.mem_filter.mp huM).2.2 v.2 (by rwa [hrow_eq])
          rw [← hrow_eq] at hlt; omega
        · have hne : u ≠ v := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
          exact hcoll u huM v hvM hne hcol_eq
      · obtain ⟨j, hjM⟩ := hrow_exists u huS
        have hle := (Finset.mem_filter.mp hjM).2.2 u.2 huS
        have hne_j : u.2 ≠ j := fun h => huM (by
          have : (u.1, j) = u := Prod.ext rfl h.symm
          rwa [← this])
        have hne_val : (u.1.val + u.2.val) % b ≠ (u.1.val + j.val) % b := fun h =>
          hne_j (hcol_row_inj u.1 u.2 j h)
        exact ⟨(u.1, j), hjM, Or.inl ⟨rfl, lt_of_le_of_ne hle hne_val⟩⟩

/-- **Galvin's List Edge-Coloring Theorem for `K_{a, b}` (`a ≤ b`):**
If every edge `(i, j) ∈ Fin a × Fin b` has a list of at least `b` colors, then `K_{a, b}`
admits a proper list edge-coloring. -/
theorem exists_listEdgeColoring_completeBipartite {α : Type*} [DecidableEq α]
    {a b : ℕ} (hab : a ≤ b) (L : Fin a × Fin b → Finset α)
    (hL : ∀ e : Fin a × Fin b, b ≤ (L e).card) :
    ∃ f : Fin a × Fin b → α,
      (∀ e, f e ∈ L e) ∧
      (∀ i : Fin a, ∀ j₁ j₂ : Fin b, j₁ ≠ j₂ → f (i, j₁) ≠ f (i, j₂)) ∧
      (∀ i₁ i₂ : Fin a, ∀ j : Fin b, i₁ ≠ i₂ → f (i₁, j) ≠ f (i₂, j)) := by
  classical
  have hmod_cancel : ∀ x y z : ℕ, y < b → z < b → (x + y) % b = (x + z) % b → y = z := by
    intro x y z hy hz h
    have h1' : (x % b + y) % b = (x % b + z) % b := by simpa [Nat.add_mod] using h
    have hx : x % b < b := Nat.mod_lt x (by omega)
    rcases lt_or_ge (x % b + y) b with hlt1 | hge1 <;>
    rcases lt_or_ge (x % b + z) b with hlt2 | hge2
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1'; omega
    · rw [Nat.mod_eq_of_lt hlt1] at h1'
      have : (x % b + z) % b = x % b + z - b := by
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
      rw [this] at h1'; omega
    · rw [Nat.mod_eq_of_lt hlt2] at h1'
      have : (x % b + y) % b = x % b + y - b := by
        rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
      rw [this] at h1'; omega
    · have hb' : (x % b + y) % b = x % b + y - b := by
        rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
      have hc' : (x % b + z) % b = x % b + z - b := by
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
      rw [hb', hc'] at h1'; omega
  have hout : ∀ e : Fin a × Fin b,
      (Finset.univ.filter (fun e' => galvinOrient a b e e')).card < (L e).card := by
    intro ⟨i, j⟩
    have hb_pos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    let c₀ := (i.val + j.val) % b
    have hc₀_lt : c₀ < b := Nat.mod_lt _ hb_pos
    let R := Finset.univ.filter (fun e' : Fin a × Fin b =>
      i = e'.1 ∧ c₀ < (e'.1.val + e'.2.val) % b)
    let C := Finset.univ.filter (fun e' : Fin a × Fin b =>
      j = e'.2 ∧ (e'.1.val + e'.2.val) % b < c₀)
    have hsub : Finset.univ.filter (fun e' => galvinOrient a b (i, j) e') ⊆ R ∪ C := by
      intro e' he'
      have he'' : galvinOrient a b (i, j) e' := (Finset.mem_filter.mp he').2
      rcases he'' with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hR_le : R.card ≤ b - 1 - c₀ := by
      have hcard_img : (R.image (fun e' => (e'.1.val + e'.2.val) % b)).card = R.card := by
        rw [Finset.card_image_of_injOn]
        intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_coe, R, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        have h1 : e₁.1 = e₂.1 := he₁.1.symm.trans he₂.1
        have heq' : (i.val + e₁.2.val) % b = (i.val + e₂.2.val) % b := by
          dsimp only at heq; rw [← he₁.1, ← he₂.1] at heq; exact heq
        have h2 : e₁.2 = e₂.2 := Fin.ext (hmod_cancel i.val e₁.2.val e₂.2.val e₁.2.isLt e₂.2.isLt heq')
        exact Prod.ext h1 h2
      have hsub_Ico : R.image (fun e' => (e'.1.val + e'.2.val) % b) ⊆ Finset.Ico (c₀ + 1) b := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨e', he', rfl⟩
        have hlt := (Finset.mem_filter.mp he').2.2
        exact Finset.mem_Ico.mpr ⟨by omega, Nat.mod_lt _ hb_pos⟩
      calc R.card = (R.image (fun e' => (e'.1.val + e'.2.val) % b)).card := hcard_img.symm
        _ ≤ (Finset.Ico (c₀ + 1) b).card := Finset.card_le_card hsub_Ico
        _ = b - 1 - c₀ := by rw [Nat.card_Ico]; omega
    have hC_le : C.card ≤ c₀ := by
      have hcard_img : (C.image (fun e' => (e'.1.val + e'.2.val) % b)).card = C.card := by
        rw [Finset.card_image_of_injOn]
        intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        have h2 : e₁.2 = e₂.2 := he₁.1.symm.trans he₂.1
        have heq' : (j.val + e₁.1.val) % b = (j.val + e₂.1.val) % b := by
          dsimp only at heq; rw [← he₁.1, ← he₂.1] at heq; simpa [Nat.add_comm] using heq
        have h1 : e₁.1 = e₂.1 := Fin.ext (hmod_cancel j.val e₁.1.val e₂.1.val
          (e₁.1.isLt.trans_le hab) (e₂.1.isLt.trans_le hab) heq')
        exact Prod.ext h1 h2
      have hsub_rng : C.image (fun e' => (e'.1.val + e'.2.val) % b) ⊆ Finset.range c₀ := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨e', he', rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp he').2.2
      calc C.card = (C.image (fun e' => (e'.1.val + e'.2.val) % b)).card := hcard_img.symm
        _ ≤ (Finset.range c₀).card := Finset.card_le_card hsub_rng
        _ = c₀ := Finset.card_range c₀
    have hdeg_le : (Finset.univ.filter (fun e' => galvinOrient a b (i, j) e')).card ≤ b - 1 := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le R C)
      omega
    have hLb := hL (i, j)
    omega
  obtain ⟨f, hfL, hfD⟩ :=
    exists_listColoring_of_kernelPerfect (galvinOrient a b) (galvinOrient_has_kernel hab) L hout
  refine ⟨f, hfL, ?_, ?_⟩
  · intro i j₁ j₂ hne
    have hval_ne : (i.val + j₁.val) % b ≠ (i.val + j₂.val) % b := fun h =>
      hne (Fin.ext (hmod_cancel i.val j₁.val j₂.val j₁.isLt j₂.isLt h))
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hfD (i, j₁) (i, j₂) (Or.inl ⟨rfl, hlt⟩)
    · exact (hfD (i, j₂) (i, j₁) (Or.inl ⟨rfl, hgt⟩)).symm
  · intro i₁ i₂ j hne
    have hval_ne : (i₁.val + j.val) % b ≠ (i₂.val + j.val) % b := fun h =>
      hne (Fin.ext (hmod_cancel j.val i₁.val i₂.val (i₁.isLt.trans_le hab) (i₂.isLt.trans_le hab)
        (by simpa [Nat.add_comm] using h)))
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact (hfD (i₂, j) (i₁, j) (Or.inr ⟨rfl, hlt⟩)).symm
    · exact hfD (i₁, j) (i₂, j) (Or.inr ⟨rfl, hgt⟩)

/-! ### Part 5: Greedy + Galvin List Edge-Coloring of `K_p` -/

/-- Greedy list edge-coloring of a complete graph `K_m`: if every edge has a list of size at
least `2 * (m - 2) + 1`, then `K_m` admits a proper list edge-coloring. -/
lemma exists_listEdgeColoring_complete_greedy {P α : Type*} [Fintype P] [DecidableEq P] [DecidableEq α]
    (L : Sym2 P → Finset α)
    (hL : ∀ x y : P, x ≠ y → 2 * (Fintype.card P - 2) + 1 ≤ (L s(x, y)).card) :
    ∃ f : Sym2 P → Option α,
      (∀ x y : P, x ≠ y → ∃ γ ∈ L s(x, y), f s(x, y) = some γ) ∧
      (∀ x y₁ y₂ : P, ∀ γ : α, f s(x, y₁) = some γ → f s(x, y₂) = some γ → y₁ = y₂) := by
  classical
  let allEdges : Finset (Sym2 P) := (⊤ : SimpleGraph P).edgeFinset
  have hrec : ∀ E : Finset (Sym2 P), E ⊆ allEdges →
      ∃ f : Sym2 P → Option α,
        (∀ e, f e ≠ none → e ∈ E) ∧
        (∀ e ∈ E, ∃ γ ∈ L e, f e = some γ) ∧
        (∀ x y₁ y₂ : P, ∀ γ : α, f s(x, y₁) = some γ → f s(x, y₂) = some γ → y₁ = y₂) := by
    intro E
    induction E using Finset.induction_on with
    | empty => intro _; exact ⟨fun _ => none, by simp, by simp, by simp⟩
    | @insert e E' he' ih =>
      intro hsub
      obtain ⟨f', hf'dom, hf'L, hf'P⟩ := ih ((Finset.subset_insert _ _).trans hsub)
      have he_top : e ∈ (⊤ : SimpleGraph P).edgeSet :=
        (⊤ : SimpleGraph P).mem_edgeFinset.mp (hsub (Finset.mem_insert_self e E'))
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := he_top
        let usedU : Finset α :=
          ((Finset.univ.erase u).erase v).biUnion (fun w => (f' s(u, w)).toFinset)
        let usedV : Finset α :=
          ((Finset.univ.erase v).erase u).biUnion (fun w => (f' s(v, w)).toFinset)
        have hcardU : usedU.card ≤ Fintype.card P - 2 := by
          calc usedU.card
              ≤ ∑ w ∈ (Finset.univ.erase u).erase v, ((f' s(u, w)).toFinset).card :=
                  Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ (Finset.univ.erase u).erase v, 1 :=
                  Finset.sum_le_sum (fun w _ => by cases f' s(u, w) <;> simp)
            _ = ((Finset.univ.erase u).erase v).card := by simp
            _ = Fintype.card P - 2 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
        have hcardV : usedV.card ≤ Fintype.card P - 2 := by
          calc usedV.card
              ≤ ∑ w ∈ (Finset.univ.erase v).erase u, ((f' s(v, w)).toFinset).card :=
                  Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ (Finset.univ.erase v).erase u, 1 :=
                  Finset.sum_le_sum (fun w _ => by cases f' s(v, w) <;> simp)
            _ = ((Finset.univ.erase v).erase u).card := by simp
            _ = Fintype.card P - 2 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩),
                    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
        have hused_lt : (usedU ∪ usedV).card < (L s(u, v)).card := by
          have h1 := (Finset.card_union_le usedU usedV).trans (Nat.add_le_add hcardU hcardV)
          have h2 := hL u v huv
          omega
        obtain ⟨γ, hγL, hγ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        let f : Sym2 P → Option α := fun ed => if ed = s(u, v) then some γ else f' ed
        refine ⟨f, fun ed hed => ?_, fun ed hed => ?_, fun x y₁ y₂ δ h1 h2 => ?_⟩
        · by_cases heq : ed = s(u, v)
          · subst heq; exact Finset.mem_insert_self _ _
          · simp only [f, heq, ↓reduceIte] at hed
            exact Finset.mem_insert_of_mem (hf'dom ed hed)
        · rcases Finset.mem_insert.mp hed with rfl | hed'
          · exact ⟨γ, hγL, by simp [f]⟩
          · have hne_e : ed ≠ s(u, v) := fun h => he' (h ▸ hed')
            simp only [f, hne_e, ↓reduceIte]
            exact hf'L ed hed'
        · by_cases he1 : s(x, y₁) = s(u, v) <;> by_cases he2 : s(x, y₂) = s(u, v)
          · have hc1 : (x = u ∧ y₁ = v) ∨ (x = v ∧ y₁ = u) := by simpa [Sym2.eq_iff] using he1
            have hc2 : (x = u ∧ y₂ = v) ∨ (x = v ∧ y₂ = u) := by simpa [Sym2.eq_iff] using he2
            rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
            · rfl
            · exact (huv h).elim
            · exact (huv h.symm).elim
            · rfl
          · exfalso
            simp only [f, he1, he2, ↓reduceIte, Option.some.injEq] at h1 h2
            subst h1
            have h2mem : s(x, y₂) ∈ E' := hf'dom _ (by simp [h2])
            have hxy2 : x ≠ y₂ :=
              (⊤ : SimpleGraph P).mem_edgeFinset.mp (hsub (Finset.mem_insert_of_mem h2mem))
            have hc1 : (x = u ∧ y₁ = v) ∨ (x = v ∧ y₁ = u) := by simpa [Sym2.eq_iff] using he1
            apply hγ_not
            rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · apply Finset.mem_union_left
              have hy2y1 : y₂ ≠ y₁ := fun h => he2 (by rw [h])
              exact Finset.mem_biUnion.mpr ⟨y₂, Finset.mem_erase.mpr
                ⟨hy2y1, Finset.mem_erase.mpr ⟨hxy2.symm, Finset.mem_univ _⟩⟩, by simp [h2]⟩
            · apply Finset.mem_union_right
              have hy2y1 : y₂ ≠ y₁ := fun h => he2 (by rw [h, Sym2.eq_swap])
              exact Finset.mem_biUnion.mpr ⟨y₂, Finset.mem_erase.mpr
                ⟨hy2y1, Finset.mem_erase.mpr ⟨hxy2.symm, Finset.mem_univ _⟩⟩, by simp [h2]⟩
          · exfalso
            simp only [f, he1, he2, ↓reduceIte, Option.some.injEq] at h1 h2
            subst h2
            have h1mem : s(x, y₁) ∈ E' := hf'dom _ (by simp [h1])
            have hxy1 : x ≠ y₁ :=
              (⊤ : SimpleGraph P).mem_edgeFinset.mp (hsub (Finset.mem_insert_of_mem h1mem))
            have hc2 : (x = u ∧ y₂ = v) ∨ (x = v ∧ y₂ = u) := by simpa [Sym2.eq_iff] using he2
            apply hγ_not
            rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · apply Finset.mem_union_left
              have hy1y2 : y₁ ≠ y₂ := fun h => he1 (by rw [h])
              exact Finset.mem_biUnion.mpr ⟨y₁, Finset.mem_erase.mpr
                ⟨hy1y2, Finset.mem_erase.mpr ⟨hxy1.symm, Finset.mem_univ _⟩⟩, by simp [h1]⟩
            · apply Finset.mem_union_right
              have hy1y2 : y₁ ≠ y₂ := fun h => he1 (by rw [h, Sym2.eq_swap])
              exact Finset.mem_biUnion.mpr ⟨y₁, Finset.mem_erase.mpr
                ⟨hy1y2, Finset.mem_erase.mpr ⟨hxy1.symm, Finset.mem_univ _⟩⟩, by simp [h1]⟩
          · simp only [f, he1, he2, ↓reduceIte] at h1 h2
            exact hf'P x y₁ y₂ δ h1 h2
  obtain ⟨f, _, hfL, hfP⟩ := hrec allEdges (Finset.Subset.refl _)
  exact ⟨f, fun x y hxy => hfL s(x, y) ((⊤ : SimpleGraph P).mem_edgeFinset.mpr hxy), hfP⟩

/-- **List Edge-Coloring of `K_p` via Greedy + Galvin (replacing Häggkvist–Janssen):**
If every edge `s(x, y)` (`x ≠ y`) of the complete graph on `P` (`p = Fintype.card P`) has a list
`L s(x, y)` of size at least `(p - 2) + (p + 1) / 2`, then `K_p` admits a proper list edge-coloring. -/
theorem exists_listEdgeColoring_complete {P α : Type*} [Fintype P] [DecidableEq P] [DecidableEq α]
    (L : Sym2 P → Finset α)
    (hL : ∀ x y : P, x ≠ y → (Fintype.card P - 2) + (Fintype.card P + 1) / 2 ≤ (L s(x, y)).card) :
    ∃ f : Sym2 P → Option α,
      (∀ x y : P, x ≠ y → ∃ γ ∈ L s(x, y), f s(x, y) = some γ) ∧
      (∀ x y₁ y₂ : P, ∀ γ : α, f s(x, y₁) = some γ → f s(x, y₂) = some γ → y₁ = y₂) := by
  classical
  let p := Fintype.card P
  let eP : P ≃ Fin p := Fintype.equivFin P
  let a := p / 2
  let b := p - a
  have hab : a ≤ b := by omega
  have hab_sum : a + b = p := by omega
  have hb_eq : b = (p + 1) / 2 := by omega
  -- Embed `Fin a` and `Fin b` into `P` as the two halves `P₁` and `P₂`.
  let emb1 : Fin a ↪ P :=
    ⟨fun i => eP.symm ⟨i.val, by omega⟩, fun i j h => by
      have hfin : (⟨i.val, by omega⟩ : Fin p) = ⟨j.val, by omega⟩ := eP.symm.injective h
      exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) hfin)⟩
  let emb2 : Fin b ↪ P :=
    ⟨fun j => eP.symm ⟨a + j.val, by omega⟩, fun i j h => by
      have hfin : (⟨a + i.val, by omega⟩ : Fin p) = ⟨a + j.val, by omega⟩ := eP.symm.injective h
      have hv : a + i.val = a + j.val := congrArg (Fin.val : Fin p → ℕ) hfin
      exact Fin.ext (by omega)⟩
  have hemb_disj : ∀ (i : Fin a) (j : Fin b), emb1 i ≠ emb2 j := by
    intro i j h
    have := congrArg Fin.val (eP.symm.injective h)
    simp only at this
    omega
  -- Step 1: Greedily color `K_{Fin a}` and `K_{Fin b}`.
  let L1 : Sym2 (Fin a) → Finset α := fun e => L (e.map emb1)
  let L2 : Sym2 (Fin b) → Finset α := fun e => L (e.map emb2)
  have hL1 : ∀ x y : Fin a, x ≠ y → 2 * (Fintype.card (Fin a) - 2) + 1 ≤ (L1 s(x, y)).card := by
    intro x y hxy
    rw [Fintype.card_fin]
    have hne : emb1 x ≠ emb1 y := emb1.injective.ne hxy
    have h := hL (emb1 x) (emb1 y) hne
    have hpa : 2 ≤ a := by
      have := x.isLt; have := y.isLt
      by_contra hlt; exact hxy (Fin.ext (by omega))
    simpa [L1] using le_trans (by omega : 2 * (a - 2) + 1 ≤ (p - 2) + (p + 1) / 2) h
  have hL2 : ∀ x y : Fin b, x ≠ y → 2 * (Fintype.card (Fin b) - 2) + 1 ≤ (L2 s(x, y)).card := by
    intro x y hxy
    rw [Fintype.card_fin]
    have hne : emb2 x ≠ emb2 y := emb2.injective.ne hxy
    have h := hL (emb2 x) (emb2 y) hne
    have hpb : 2 ≤ b := by
      have := x.isLt; have := y.isLt
      by_contra hlt; exact hxy (Fin.ext (by omega))
    simpa [L2] using le_trans (by omega : 2 * (b - 2) + 1 ≤ (p - 2) + (p + 1) / 2) h
  obtain ⟨f1, hf1L, hf1P⟩ := exists_listEdgeColoring_complete_greedy L1 hL1
  obtain ⟨f2, hf2L, hf2P⟩ := exists_listEdgeColoring_complete_greedy L2 hL2
  -- Step 2: Build reduced lists `L_bip (i, j)` for `K_{a, b}` by removing colors used at `i` in `f1`
  -- and at `j` in `f2`.
  let used1 (i : Fin a) : Finset α := (Finset.univ.erase i).biUnion (fun i' => (f1 s(i, i')).toFinset)
  let used2 (j : Fin b) : Finset α := (Finset.univ.erase j).biUnion (fun j' => (f2 s(j, j')).toFinset)
  have hcard_u1 : ∀ i : Fin a, (used1 i).card ≤ a - 1 := by
    intro i
    calc (used1 i).card
        ≤ ∑ i' ∈ Finset.univ.erase i, ((f1 s(i, i')).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _i' ∈ Finset.univ.erase i, 1 :=
            Finset.sum_le_sum (fun i' _ => by cases f1 s(i, i') <;> simp)
      _ = (Finset.univ.erase i).card := by simp
      _ = a - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hcard_u2 : ∀ j : Fin b, (used2 j).card ≤ b - 1 := by
    intro j
    calc (used2 j).card
        ≤ ∑ j' ∈ Finset.univ.erase j, ((f2 s(j, j')).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _j' ∈ Finset.univ.erase j, 1 :=
            Finset.sum_le_sum (fun j' _ => by cases f2 s(j, j') <;> simp)
      _ = (Finset.univ.erase j).card := by simp
      _ = b - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  let Lbip : Fin a × Fin b → Finset α := fun ⟨i, j⟩ => (L s(emb1 i, emb2 j)) \ (used1 i ∪ used2 j)
  have hLbip : ∀ e : Fin a × Fin b, b ≤ (Lbip e).card := by
    intro ⟨i, j⟩
    have ha_pos : 1 ≤ a := by have := i.isLt; omega
    have hb_pos : 1 ≤ b := by have := j.isLt; omega
    have horig := hL (emb1 i) (emb2 j) (hemb_disj i j)
    have hrem : (used1 i ∪ used2 j).card ≤ p - 2 := by
      have h1 := (Finset.card_union_le (used1 i) (used2 j)).trans
        (Nat.add_le_add (hcard_u1 i) (hcard_u2 j))
      omega
    have hsd : (L s(emb1 i, emb2 j)).card - (used1 i ∪ used2 j).card ≤ (Lbip (i, j)).card :=
      Finset.le_card_sdiff _ _
    omega
  obtain ⟨fbip, hfbipL, hfbipRow, hfbipCol⟩ :=
    exists_listEdgeColoring_completeBipartite hab Lbip hLbip
  -- Step 3: Combine `f1`, `f2`, and `fbip` into a proper list edge-coloring `f` of `K_P`!
  let side (x : P) : Fin a ⊕ Fin b :=
    if h : (eP x).val < a then Sum.inl ⟨(eP x).val, h⟩
    else Sum.inr ⟨(eP x).val - a, by have := (eP x).isLt; omega⟩
  have hside_spec : ∀ x : P, (∃ i : Fin a, side x = Sum.inl i ∧ emb1 i = x) ∨
      (∃ j : Fin b, side x = Sum.inr j ∧ emb2 j = x) := by
    intro x
    by_cases h : (eP x).val < a
    · left
      refine ⟨⟨(eP x).val, h⟩, by simp [side, h], ?_⟩
      change eP.symm ⟨(eP x).val, _⟩ = x
      have heq : (⟨(eP x).val, by omega⟩ : Fin p) = eP x := Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply]
    · right
      refine ⟨⟨(eP x).val - a, by have := (eP x).isLt; omega⟩, by simp [side, h], ?_⟩
      change eP.symm ⟨a + ((eP x).val - a), _⟩ = x
      have heq : (⟨a + ((eP x).val - a), by have := (eP x).isLt; omega⟩ : Fin p) = eP x := by
        ext; dsimp only; omega
      rw [heq, Equiv.symm_apply_apply]
  let pairCol (x y : P) : Option α :=
    match side x, side y with
    | Sum.inl i₁, Sum.inl i₂ => if i₁ = i₂ then none else f1 s(i₁, i₂)
    | Sum.inr j₁, Sum.inr j₂ => if j₁ = j₂ then none else f2 s(j₁, j₂)
    | Sum.inl i, Sum.inr j => some (fbip (i, j))
    | Sum.inr j, Sum.inl i => some (fbip (i, j))
  have hpairCol_symm : ∀ x y : P, pairCol x y = pairCol y x := by
    intro x y
    unfold pairCol
    cases side x <;> cases side y <;> simp [eq_comm, Sym2.eq_swap]
  let f : Sym2 P → Option α := Sym2.lift ⟨pairCol, hpairCol_symm⟩
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    simp only [f, Sym2.lift_mk, pairCol]
    rcases hside_spec x with ⟨i₁, hx, rfl⟩ | ⟨j₁, hx, rfl⟩ <;>
    rcases hside_spec y with ⟨i₂, hy, rfl⟩ | ⟨j₂, hy, rfl⟩
    · rw [hx, hy]
      have hne : i₁ ≠ i₂ := fun h => hxy (congrArg emb1 h)
      simp only [hne, ↓reduceIte]
      obtain ⟨γ, hγL, hγf⟩ := hf1L i₁ i₂ hne
      exact ⟨γ, by simpa [L1] using hγL, hγf⟩
    · rw [hx, hy]
      exact ⟨fbip (i₁, j₂), (Finset.mem_sdiff.mp (hfbipL (i₁, j₂))).1, rfl⟩
    · rw [hx, hy]
      have hL_eq : L s(emb1 i₂, emb2 j₁) = L s(emb2 j₁, emb1 i₂) := by rw [Sym2.eq_swap]
      exact ⟨fbip (i₂, j₁), hL_eq ▸ (Finset.mem_sdiff.mp (hfbipL (i₂, j₁))).1, rfl⟩
    · rw [hx, hy]
      have hne : j₁ ≠ j₂ := fun h => hxy (congrArg emb2 h)
      simp only [hne, ↓reduceIte]
      obtain ⟨γ, hγL, hγf⟩ := hf2L j₁ j₂ hne
      exact ⟨γ, by simpa [L2] using hγL, hγf⟩
  · intro x y₁ y₂ γ h1 h2
    simp only [f, Sym2.lift_mk, pairCol] at h1 h2
    rcases hside_spec x with ⟨i, hx, rfl⟩ | ⟨j, hx, rfl⟩
    · rcases hside_spec y₁ with ⟨i₁, hy₁, rfl⟩ | ⟨j₁, hy₁, rfl⟩ <;>
      rcases hside_spec y₂ with ⟨i₂, hy₂, rfl⟩ | ⟨j₂, hy₂, rfl⟩
      · rw [hx, hy₁] at h1; rw [hx, hy₂] at h2
        dsimp only at h1 h2
        by_cases he1 : i = i₁
        · simp [he1] at h1
        simp only [he1, ↓reduceIte] at h1
        by_cases he2 : i = i₂
        · simp [he2] at h2
        simp only [he2, ↓reduceIte] at h2
        exact congrArg emb1 (hf1P i i₁ i₂ γ h1 h2)
      · exfalso
        rw [hx, hy₁] at h1; rw [hx, hy₂] at h2
        dsimp only at h1 h2
        by_cases he1 : i = i₁
        · simp [he1] at h1
        simp only [he1, ↓reduceIte] at h1
        have hγ_eq : fbip (i, j₂) = γ := Option.some.inj h2
        have hnot := (Finset.mem_sdiff.mp (hfbipL (i, j₂))).2
        apply hnot; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_erase.mpr ⟨Ne.symm he1, Finset.mem_univ _⟩,
          by simp [h1, hγ_eq]⟩
      · exfalso
        rw [hx, hy₁] at h1; rw [hx, hy₂] at h2
        dsimp only at h1 h2
        by_cases he2 : i = i₂
        · simp [he2] at h2
        simp only [he2, ↓reduceIte] at h2
        have hγ_eq : fbip (i, j₁) = γ := Option.some.inj h1
        have hnot := (Finset.mem_sdiff.mp (hfbipL (i, j₁))).2
        apply hnot; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_erase.mpr ⟨Ne.symm he2, Finset.mem_univ _⟩,
          by simp [h2, hγ_eq]⟩
      · rw [hx, hy₁] at h1; rw [hx, hy₂] at h2
        dsimp only at h1 h2
        have heq := (Option.some.inj h1).trans (Option.some.inj h2).symm
        by_contra hne
        exact hfbipRow i j₁ j₂ (fun h => hne (congrArg emb2 h)) heq
    · rcases hside_spec y₁ with ⟨i₁, hy₁, rfl⟩ | ⟨j₁, hy₁, rfl⟩ <;>
      rcases hside_spec y₂ with ⟨i₂, hy₂, rfl⟩ | ⟨j₂, hy₂, rfl⟩
      · rw [hx, hy₁] at h1; rw [hx, hy₂] at h2
        dsimp only at h1 h2
        have heq := (Option.some.inj h1).trans (Option.some.inj h2).symm
        by_contra hne
        exact hfbipCol i₁ i₂ j (fun h => hne (congrArg emb1 h)) heq
      · exfalso
        rw [hx, hy₁] at h1; rw [hx, hy₂] at h2
        dsimp only at h1 h2
        by_cases he2 : j = j₂
        · simp [he2] at h2
        simp only [he2, ↓reduceIte] at h2
        have hγ_eq : fbip (i₁, j) = γ := Option.some.inj h1
        have hnot := (Finset.mem_sdiff.mp (hfbipL (i₁, j))).2
        apply hnot; apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_erase.mpr ⟨Ne.symm he2, Finset.mem_univ _⟩,
          by simp [h2, hγ_eq]⟩
      · exfalso
        rw [hx, hy₁] at h1; rw [hx, hy₂] at h2
        dsimp only at h1 h2
        by_cases he1 : j = j₁
        · simp [he1] at h1
        simp only [he1, ↓reduceIte] at h1
        have hγ_eq : fbip (i₂, j) = γ := Option.some.inj h2
        have hnot := (Finset.mem_sdiff.mp (hfbipL (i₂, j))).2
        apply hnot; apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_erase.mpr ⟨Ne.symm he1, Finset.mem_univ _⟩,
          by simp [h1, hγ_eq]⟩
      · rw [hx, hy₁] at h1; rw [hx, hy₂] at h2
        dsimp only at h1 h2
        by_cases he1 : j = j₁
        · simp [he1] at h1
        simp only [he1, ↓reduceIte] at h1
        by_cases he2 : j = j₂
        · simp [he2] at h2
        simp only [he2, ↓reduceIte] at h2
        exact congrArg emb2 (hf2P j j₁ j₂ γ h1 h2)

end JSP000098
