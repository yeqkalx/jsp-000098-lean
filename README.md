# Unconditional Lean 4 Formalization of JSP-000098 (Erdős Problem #81)

A clean-room, 100% unconditional Lean 4 + Mathlib formal proof of **JSP-000098** (**Erdős Problem #81**):

> Every chordal graph $G$ on $n$ vertices can be edge-partitioned into at most $\frac{n^2}{6} + O(n)$ cliques, and in fact $\max\{\mathrm{cp}(G) : |V(G)| = n,\ G\text{ chordal}\} = \lfloor n(n+1)/6 \rfloor$ for all sufficiently large $n$.

## Target Theorems

All target theorems live in namespace `JSP000098`, take **zero external hypothesis structures**, contain **zero `sorry` / `admit` / custom axioms / `native_decide`**, and depend solely on Lean's standard foundational axioms `{propext, Classical.choice, Quot.sound}`:

1. **`JSP000098.erdos_81_upper`** ([`JSP000098/Main.lean`](JSP000098/Main.lean)):
   ```lean
   theorem erdos_81_upper :
       ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IsChordal G →
         ∃ P : Finset (Finset (Fin n)), IsCliqueEdgePartition G P ∧
           (P.card : ℝ) ≤ (n : ℝ) ^ 2 / 6 + C * n
   ```
   Holds for **all** `n : ℕ` (including `n = 0, 1, 2, 3`, edgeless graphs, and disconnected graphs).
2. **`JSP000098.erdos_81_lower`** ([`JSP000098/LowerBound.lean`](JSP000098/LowerBound.lean)):
   ```lean
   theorem erdos_81_lower (n : ℕ) :
       ∃ G : SimpleGraph (Fin n), IsChordal G ∧
         ∀ P : Finset (Finset (Fin n)), IsCliqueEdgePartition G P →
           (extremalCp n : ℝ) ≤ (P.card : ℝ) ∧
           (n : ℝ) ^ 2 / 6 - 1 / 3 ≤ (P.card : ℝ)
   ```
   Sharp matching lower bound via complete split graphs for all `n : ℕ`.
3. **`JSP000098.erdos_81_eventual_exact`** ([`JSP000098/Main.lean`](JSP000098/Main.lean)):
   ```lean
   theorem erdos_81_eventual_exact :
       ∃ N : ℕ, ∀ n ≥ N,
         (∀ G : SimpleGraph (Fin n), IsChordal G → cp G ≤ extremalCp n) ∧
         (∃ G : SimpleGraph (Fin n), IsChordal G ∧ cp G = extremalCp n)
   ```

## Module Overview

Every deep combinatorial, graph-theoretic, probabilistic, and regularity tool used in the proof is proved unconditionally from pinned Mathlib (`v4.37.0`):

- [`JSP000098/Statement.lean`](JSP000098/Statement.lean): Faithful definitions of `IsChordal` (no chordless cycle of length $\ge 4$, proved equivalent to having no induced `cycleGraph k` for $k \ge 4$), `IsCliqueEdgePartition`, `cp`, `cpLe`, and `extremalCp`.
- [`JSP000098/ChordalBasic.lean`](JSP000098/ChordalBasic.lean): Dirac's theorem (existence of simplicial vertices and perfect elimination orderings), complete split graphs, and vertex copying preserving chordality.
- [`JSP000098/LowerBound.lean`](JSP000098/LowerBound.lean): Exact clique-partition number of complete split graphs and `erdos_81_lower`.
- [`JSP000098/EdgeColoring.lean`](JSP000098/EdgeColoring.lean): Unconditional proofs of Vizing's theorem, balanced edge-coloring, Bondy–Boppana–Siegel kernel lemma, Galvin's list edge-coloring of $K_{a,b}$, and complete-graph list edge-coloring ($K_n$).
- [`JSP000098/LocalStability.lean`](JSP000098/LocalStability.lean): Root regularization and local stability (`cpLe G 3 ≤ extremalCp n`) near complete split graphs.
- [`JSP000098/MixedPacking.lean`](JSP000098/MixedPacking.lean): Fractional $\{K_3, K_4\}$ packing LP strong duality (via Hahn–Banach), vertex-copy inequality, fine monotone symmetrization to complete split graphs, and global stability.
- [`JSP000098/HypergraphMatching.lean`](JSP000098/HypergraphMatching.lean): Finite-product Hoeffding inequality and an unconditional second-moment Pippenger hypergraph matching theorem.
- [`JSP000098/RegularPacking.lean`](JSP000098/RegularPacking.lean): Deterministic regular bipartite edge-splitting and uniform regular $K_3$- and $K_4$-packing theorems.
- [`JSP000098/StrongRegularity.lean`](JSP000098/StrongRegularity.lean): Unconditional two-level (strong) Szemerédi regularity lemma, edge-deletion stability for `W4Frac`, energy variance bound, and mutually orthogonal Latin squares for odd order.
- [`JSP000098/PackingTransfer.lean`](JSP000098/PackingTransfer.lean): Unconditional uniform $\{K_3, K_4\}$ fractional-to-integral packing transfer (`W4Frac G - W4 G ≤ ε * n^2`).
- [`JSP000098/Main.lean`](JSP000098/Main.lean): Final assembly of `erdos_81_eventual_upper`, `erdos_81_eventual_exact`, and `erdos_81_upper`.
- [`JSP000098/AxiomCheck.lean`](JSP000098/AxiomCheck.lean): Standalone `#check` and `#print axioms` audit script.

## Reproduction

Pinned toolchain and dependencies:
- Lean toolchain: `leanprover/lean4:v4.37.0` ([`lean-toolchain`](lean-toolchain))
- Mathlib: `v4.37.0` (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, pinned in [`lake-manifest.json`](lake-manifest.json))

```bash
# 1. Fetch prebuilt Mathlib cache (optional, speeds up build)
lake exe cache get

# 2. Full project build
lake build

# 3. Explicit target module checks
lake build +JSP000098.Main +JSP000098.LowerBound
lake env lean JSP000098/Main.lean

# 4. Exact type and axiom audit
lake env lean JSP000098/AxiomCheck.lean
```

## References & Attribution

- **Original problem:** P. Erdős, E. T. Ordman, and Y. Zalcstein, *"Clique partitions of chordal graphs"*, Combinatorics, Probability and Computing 2 (1993), 409–415; P. Erdős (1995); [Erdős Problem #81](https://www.erdosproblems.com/81).
- **Mathematical proof architecture:** Proposed 2026 solution by Morluto and N0zoM1z0 (`N0zoM1z0/erdos-81`, manuscript `manuscript/main.tex`).
- **Lean 4 formalization:** Clean-room, self-contained unconditional Lean 4 formalization written from scratch in this repository, eliminating all external unproved theorem hypotheses (proving Vizing's theorem, list edge-coloring, strong regularity, Pippenger hypergraph matching, and uniform $\{K_3, K_4\}$ packing transfer unconditionally from Mathlib).
