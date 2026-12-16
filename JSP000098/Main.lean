import JSP000098.Statement
import JSP000098.ChordalBasic
import JSP000098.LowerBound
import JSP000098.LocalStability
import JSP000098.MixedPacking
import JSP000098.PackingTransfer

/-!
# Main Unconditional Theorems for JSP-000098 (Erdős Problem #81)

This module assembles the complete, unconditional formal proofs of:

1. **`JSP000098.erdos_81_eventual_upper`**:
   For all sufficiently large `n`, every `n`-vertex chordal graph satisfies
   `cp G ≤ extremalCp n = ⌊n(n+1)/6⌋`.
2. **`JSP000098.erdos_81_eventual_exact`**:
   For all sufficiently large `n`, the maximum clique-partition number over `n`-vertex chordal
   graphs is attained and equals `extremalCp n = ⌊n(n+1)/6⌋`.
3. **`JSP000098.erdos_81_upper`** (Exact statement of Erdős Problem #81 for ALL `n : ℕ`):
   `∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsChordal G →`
   `  ∃ P : Finset (Finset (Fin n)), IsCliqueEdgePartition G P ∧ (P.card : ℝ) ≤ (n : ℝ) ^ 2 / 6 + C * n`.

Together with **`JSP000098.erdos_81_lower`** (proved in `JSP000098.LowerBound`), all target
theorems are 100% unconditional, taking zero external hypothesis structures and depending only
on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace JSP000098

open SimpleGraph

/-- **Eventual Exact Upper Bound:**
There exists `N : ℕ` such that for every `n ≥ N` and every chordal graph `G` on `Fin n`,
`cp G ≤ extremalCp n = ⌊n(n+1)/6⌋`. -/
theorem erdos_81_eventual_upper :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), IsChordal G →
      cp G ≤ extremalCp n := by
  have heta2 : 0 < eta / 2 := by unfold eta; positivity
  obtain ⟨T, hT⟩ := packing_transfer (eta / 2) heta2
  refine ⟨max (10 ^ 32) T, fun n hn G hG => ?_⟩
  classical
  have hn32 : 10 ^ 32 ≤ n := (le_max_left _ _).trans hn
  have hnT : T ≤ n := (le_max_right _ _).trans hn
  by_cases hPhi : (n : ℝ) ^ 2 / 6 - eta * (n : ℝ) ^ 2 ≤ Phi G
  · -- Near-extremal regime: global stability + local stability near complete-split graphs.
    have hdist_lt : (distSp G : ℝ) < rho * (Fintype.card (Fin n) : ℝ) ^ 2 / 2 :=
      global_stability hG (by simpa using hn32) (by simpa using hPhi)
    have hrho0 : 0 < rho := by unfold rho; positivity
    have hdist : (distSp G : ℝ) ≤ rho * (Fintype.card (Fin n) : ℝ) ^ 2 := by
      have hnn : 0 ≤ rho * (Fintype.card (Fin n) : ℝ) ^ 2 := by positivity
      linarith
    have hloc : cpLe G 3 ≤ extremalCp (Fintype.card (Fin n)) :=
      (local_stability hG (by simpa using (show 1000 ≤ n by omega)) hdist).1
    have hloc' : cpLe G 3 ≤ extremalCp n := by simpa using hloc
    exact (cp_le_cpLe G (by omega : 2 ≤ 3)).trans hloc'
  · -- Far-from-extremal regime: uniform `{K_3, K_4}` packing transfer beats `n^2 / 6 - (eta/2) n^2`.
    push Not at hPhi
    have hpt := hT G (by simpa using hnT)
    simp only [Fintype.card_fin] at hpt
    have haddR : (cpLe G 4 : ℝ) + (W4 G : ℝ) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast cpLe_four_add_W4 G
    have hcp4_lt : (cpLe G 4 : ℝ) < (n : ℝ) ^ 2 / 6 - (eta / 2) * (n : ℝ) ^ 2 := by
      unfold Phi at hPhi
      linarith
    have hext_ge : (n : ℝ) ^ 2 / 6 - 1 ≤ (extremalCp n : ℝ) := by
      unfold extremalCp
      have hdiv : n * (n + 1) = 6 * (n * (n + 1) / 6) + n * (n + 1) % 6 :=
        (Nat.div_add_mod (n * (n + 1)) 6).symm
      have hmod : n * (n + 1) % 6 ≤ 6 := (Nat.mod_lt _ (by decide)).le
      have hnat : n * n ≤ 6 * (n * (n + 1) / 6) + 6 := by nlinarith
      have hcast : (n : ℝ) * (n : ℝ) ≤ 6 * ((n * (n + 1) / 6 : ℕ) : ℝ) + 6 := by
        exact_mod_cast hnat
      linarith [sq (n : ℝ)]
    have heta_big : (1 : ℝ) ≤ (eta / 2) * (n : ℝ) ^ 2 := by
      have hnR : ((10 : ℝ) ^ 32) ≤ (n : ℝ) := by exact_mod_cast hn32
      have hsq : ((10 : ℝ) ^ 32) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hnR 2
      have hval : (1 : ℝ) ≤ (eta / 2) * ((10 : ℝ) ^ 32) ^ 2 := by
        unfold eta; norm_num
      exact hval.trans (mul_le_mul_of_nonneg_left hsq heta2.le)
    have hcp4_leR : (cpLe G 4 : ℝ) ≤ (extremalCp n : ℝ) := by linarith
    have hcp4_le : cpLe G 4 ≤ extremalCp n := Nat.cast_le.mp hcp4_leR
    exact (cp_le_cpLe G (by omega : 2 ≤ 4)).trans hcp4_le

/-- **Eventual Exact Extremal Theorem:**
For all sufficiently large `n`, every `n`-vertex chordal graph satisfies `cp G ≤ ⌊n(n+1)/6⌋`,
and this bound is attained by a chordal graph on `Fin n`. -/
theorem erdos_81_eventual_exact :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ G : SimpleGraph (Fin n), IsChordal G → cp G ≤ extremalCp n) ∧
      (∃ G : SimpleGraph (Fin n), IsChordal G ∧ cp G = extremalCp n) := by
  obtain ⟨N, hN⟩ := erdos_81_eventual_upper
  exact ⟨N, fun n hn => ⟨hN n hn, exists_chordal_cp_eq_extremalCp n⟩⟩

/-- **Main Theorem (Erdős Problem #81 / JSP-000098):**
There exists a universal constant `C : ℝ` such that for ALL `n : ℕ` (including `n = 0, 1, 2, 3`,
edgeless graphs, and disconnected graphs) and EVERY chordal graph `G` on `Fin n`, there exists a
clique edge-partition `P` of `G` with `P.card ≤ n^2 / 6 + C * n`. -/
theorem erdos_81_upper :
    ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsChordal G →
      ∃ P : Finset (Finset (Fin n)), IsCliqueEdgePartition G P ∧
        (P.card : ℝ) ≤ (n : ℝ) ^ 2 / 6 + C * n := by
  obtain ⟨N, hN⟩ := erdos_81_eventual_upper
  refine ⟨(N : ℝ) + 1, fun n G hG => ?_⟩
  obtain ⟨P, hP, hcard⟩ := cp_spec G
  refine ⟨P, hP, ?_⟩
  rw [hcard]
  by_cases hn : N ≤ n
  · have hcp : cp G ≤ extremalCp n := hN n hn G hG
    have hext : (extremalCp n : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) / 6 := by
      unfold extremalCp
      have hmul : 6 * (n * (n + 1) / 6) ≤ n * (n + 1) := Nat.mul_div_le _ 6
      have hcast : 6 * ((n * (n + 1) / 6 : ℕ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by
        exact_mod_cast hmul
      linarith
    have hcpR : (cp G : ℝ) ≤ (extremalCp n : ℝ) := by exact_mod_cast hcp
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  · push Not at hn
    classical
    have hcp_e : cp G ≤ G.edgeFinset.card := cp_le_edgeFinset_card G
    have he_le : G.edgeFinset.card ≤ n * n := by
      calc G.edgeFinset.card ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
        _ = (n + 1).choose 2 := by rw [Sym2.card, Fintype.card_fin]
        _ = (n + 1) * n / 2 := Nat.choose_two_right (n + 1)
        _ ≤ n * n := by
          rcases n with _ | n'
          · simp
          · exact Nat.div_le_of_le_mul (by nlinarith)
    have hcpR : (cp G : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hcp_e.trans he_le
    have hn_lt : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.le
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

end JSP000098
