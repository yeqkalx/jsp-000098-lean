# Lean Verification Report — JSP-000098 (Erdős Problem #81)

## Verdict

- **Overall verdict:** **Verification passed**
- **Verification timestamp (UTC):** `2026-12-16T11:04:16Z`
- **Checked repository:** `https://github.com/yeqkalx/jsp-000098-lean`
- **Checked branch:** `main`
- **Checked commit (Commit A):** `95c2c8767bd04938adb3dbd8855e9e76aa8760e6` (detached checkout of unmodified proof source)
- **Toolchain:** `leanprover/lean4:v4.37.0` (`Lean version 4.37.0`, `Lake version 5.0.0-src+8ace68f`)
- **Pinned Mathlib:** `v4.37.0` (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, pinned in `lake-manifest.json`)
- **Compiler options:** `autoImplicit = false`, `relaxedAutoImplicit = false` (`lakefile.toml`)

## Checked Targets and Statement Correspondence

All three target theorems are **100% unconditional** (zero external hypothesis structures or unproved axiom inputs) and cover all `n : ℕ`:

| Target ID | Declaration | Location | Coverage | Axioms |
|---|---|---|---|---|
| `erdos_81_upper` | `JSP000098.erdos_81_upper` | `JSP000098/Main.lean:99` | Full (`∀ n : ℕ, ∀ G chordal, cp(G) ≤ n²/6 + C·n`) | `[propext, Classical.choice, Quot.sound]` |
| `erdos_81_lower` | `JSP000098.erdos_81_lower` | `JSP000098/LowerBound.lean:1061` | Full (`∀ n : ℕ`, matching complete-split lower bound `≥ ⌊n(n+1)/6⌋ ≥ n²/6 - 1/3`) | `[propext, Classical.choice, Quot.sound]` |
| `erdos_81_eventual_exact` | `JSP000098.erdos_81_eventual_exact` | `JSP000098/Main.lean:88` | Full (`∃ N, ∀ n ≥ N, max cp(G) = ⌊n(n+1)/6⌋`) | `[propext, Classical.choice, Quot.sound]` |
| `bridge_upper` | `JSP000098.AuditBridge.intended_erdos_81_upper` | `verification/audit/AuditBridge.lean` | Independent `cycleGraph`-embedding chordality & unique-pair partition bridge | `[propext, Classical.choice, Quot.sound]` |
| `bridge_lower` | `JSP000098.AuditBridge.intended_erdos_81_lower` | `verification/audit/AuditBridge.lean` | Independent bridge for `erdos_81_lower` | `[propext, Classical.choice, Quot.sound]` |
| `bridge_eventual_exact` | `JSP000098.AuditBridge.intended_erdos_81_eventual_exact` | `verification/audit/AuditBridge.lean` | Independent bridge for `erdos_81_eventual_exact` | `[propext, Classical.choice, Quot.sound]` |

## Verification Steps & Results

| Step | Command / Check | Outcome | Evidence |
|---|---|---|---|
| Clean build | `lake build` on detached checkout of `95c2c8767bd04938adb3dbd8855e9e76aa8760e6` with zero prebuilt `JSP000098` `.olean`s | **Exit 0** (`252.06s`, 5019 jobs) | `verification/logs/clean-build-summary.txt` |
| Explicit targets & direct files | `lake build +JSP000098.Main +JSP000098.LowerBound`, `lake env lean JSP000098/Main.lean`, `lake env lean JSP000098/LowerBound.lean` | **Exit 0** | — |
| Axiom audit | `lake env lean JSP000098/AxiomCheck.lean` | **Exit 0** (`[propext, Classical.choice, Quot.sound]` only) | `verification/logs/axiom-check.txt` |
| Kernel replay | `lake env leanchecker JSP000098.Main JSP000098.LowerBound` & `lake env leanchecker --fresh JSP000098.Main` | **Exit 0** | `verification/logs/leanchecker.txt`, `verification/logs/leanchecker-fresh.txt` |
| `skills/lean-verify` `audit.py` | `audit.py preflight`, `audit.py prepare`, `audit.py run --timeout 300` | **Exit 0** (`mechanical_status: "standard_axioms_only"`, `inputs_stable: true`) | `verification/audit/preflight-result.json`, `verification/audit/check-result.json`, `verification/logs/Audit0000-output.txt`–`Audit0005-output.txt` |
| Bridge kernel replay | `lake env leanchecker JSP000098.AuditBridge` | **Exit 0** | `verification/logs/leanchecker-bridge.txt` |

## Limitations & Trust Boundary

- Executed on host macOS detached checkout rather than inside a container/VM.
- Kernel replay used the official Lean `v4.37.0` `leanchecker --fresh`; no independent non-Lean external typechecker was run.
- `verification/` was added in Commit B without modifying any proof source file from Commit A (`95c2c8767bd04938adb3dbd8855e9e76aa8760e6`).
