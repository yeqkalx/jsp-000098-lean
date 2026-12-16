import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Basic.Real.Basic
import JSP000098.Main
import JSP000098.LowerBound

/-!
# Independent Intended-Statement Semantic Bridge for JSP-000098 (Erdős Problem #81)

This audit harness file is NOT part of the submitted Commit A; it independently defines
chordality (via Mathlib's `SimpleGraph.cycleGraph k ↪g G` for `k ≥ 4`) and clique edge-partitions
(via Mathlib's `SimpleGraph.IsClique` and unique membership of adjacent vertex pairs, without
using `JSP000098.edgeInClique` or `Sym2`), and bridges them to the submitted theorems:
- `JSP000098.erdos_81_upper`
- `JSP000098.erdos_81_lower`
- `JSP000098.erdos_81_eventual_exact`
-/

namespace JSP000098.AuditBridge

/-- Independent definition of chordality directly from Mathlib's `SimpleGraph.cycleGraph`:
no induced copy of `C_k` for any `k ≥ 4`. -/
def IntendedChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)

/-- Independent definition of a clique edge-partition directly on vertex pairs:
every block in `P` is a clique in `G`, and every edge `G.Adj u v` is contained in a unique
block `K ∈ P`. -/
def IntendedCliqueEdgePartition {V : Type*} (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ K ∈ P, G.IsClique (K : Set V)) ∧
  (∀ u v : V, G.Adj u v → ∃! K : Finset V, K ∈ P ∧ u ∈ K ∧ v ∈ K)

private lemma intendedChordal_iff {V : Type*} (G : SimpleGraph V) :
    IntendedChordal G ↔ JSP000098.IsChordal G :=
  (JSP000098.isChordal_iff_no_induced_cycleGraph G).symm

private lemma intendedCliqueEdgePartition_iff {V : Type*} (G : SimpleGraph V)
    (P : Finset (Finset V)) :
    IntendedCliqueEdgePartition G P ↔ JSP000098.IsCliqueEdgePartition G P := by
  constructor
  · rintro ⟨hclq, huniq⟩
    refine ⟨hclq, fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      obtain ⟨K, ⟨hKP, huK, hvK⟩, hKuniq⟩ := huniq u v huv
      refine ⟨K, ⟨hKP, JSP000098.edgeInClique_mk.mpr ⟨huv.ne, huK, hvK⟩⟩, ?_⟩
      rintro K' ⟨hK'P, hK'e⟩
      obtain ⟨_, huK', hvK'⟩ := JSP000098.edgeInClique_mk.mp hK'e
      exact hKuniq K' ⟨hK'P, huK', hvK'⟩
  · rintro ⟨hclq, huniq⟩
    refine ⟨hclq, fun u v huv => ?_⟩
    obtain ⟨K, ⟨hKP, hKe⟩, hKuniq⟩ := huniq s(u, v) huv
    obtain ⟨_, huK, hvK⟩ := JSP000098.edgeInClique_mk.mp hKe
    refine ⟨K, ⟨hKP, huK, hvK⟩, ?_⟩
    rintro K' ⟨hK'P, huK', hvK'⟩
    exact hKuniq K' ⟨hK'P, JSP000098.edgeInClique_mk.mpr ⟨huv.ne, huK', hvK'⟩⟩

/-- Independent bridge for Erdős Problem #81 (upper bound for ALL `n : ℕ`). -/
theorem intended_erdos_81_upper :
    ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IntendedChordal G →
      ∃ P : Finset (Finset (Fin n)), IntendedCliqueEdgePartition G P ∧
        (P.card : ℝ) ≤ (n : ℝ) ^ 2 / 6 + C * n := by
  obtain ⟨C, hC⟩ := JSP000098.erdos_81_upper
  refine ⟨C, fun n G hG => ?_⟩
  obtain ⟨P, hP, hcard⟩ := hC n G ((intendedChordal_iff G).mp hG)
  exact ⟨P, (intendedCliqueEdgePartition_iff G P).mpr hP, hcard⟩

/-- Independent bridge for the sharp matching lower bound (for ALL `n : ℕ`). -/
theorem intended_erdos_81_lower :
    ∀ n : ℕ, ∃ G : SimpleGraph (Fin n), IntendedChordal G ∧
      ∀ P : Finset (Finset (Fin n)), IntendedCliqueEdgePartition G P →
        (n * (n + 1) / 6 : ℕ) ≤ P.card ∧
        (n : ℝ) ^ 2 / 6 - 1 / 3 ≤ (P.card : ℝ) := by
  intro n
  obtain ⟨G, hG, hlb⟩ := JSP000098.erdos_81_lower n
  refine ⟨G, (intendedChordal_iff G).mpr hG, fun P hP => ?_⟩
  obtain ⟨h1, h2⟩ := hlb P ((intendedCliqueEdgePartition_iff G P).mp hP)
  exact ⟨Nat.cast_le.mp h1, h2⟩

/-- Independent bridge for the eventual exact extremal theorem (`max cp(G) = ⌊n(n+1)/6⌋`). -/
theorem intended_erdos_81_eventual_exact :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ G : SimpleGraph (Fin n), IntendedChordal G →
        ∃ P : Finset (Finset (Fin n)), IntendedCliqueEdgePartition G P ∧
          P.card ≤ n * (n + 1) / 6) ∧
      (∃ G : SimpleGraph (Fin n), IntendedChordal G ∧
        ∀ P : Finset (Finset (Fin n)), IntendedCliqueEdgePartition G P →
          n * (n + 1) / 6 ≤ P.card) := by
  obtain ⟨N, hN⟩ := JSP000098.erdos_81_eventual_exact
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hup, G₀, hG₀, hcp₀⟩ := hN n hn
  refine ⟨fun G hG => ?_, G₀, (intendedChordal_iff G₀).mpr hG₀, fun P hP => ?_⟩
  · obtain ⟨P, hP, hcard⟩ := JSP000098.cp_spec G
    exact ⟨P, (intendedCliqueEdgePartition_iff G P).mpr hP, hcard ▸ hup G ((intendedChordal_iff G).mp hG)⟩
  · have hle := JSP000098.cp_le_card ((intendedCliqueEdgePartition_iff G₀ P).mp hP)
    rw [hcp₀] at hle
    exact hle

end JSP000098.AuditBridge
