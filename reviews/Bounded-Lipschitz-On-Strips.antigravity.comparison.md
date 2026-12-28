# Fidelity Audit Comparison: Bounded-Lipschitz-On-Strips

Rechecked on 13 December 2026; the statement is unchanged. (The earlier editorial note in Fidelity about w(t, x) = t^2 has been corrected.)

- **Note:** `Bounded-Lipschitz-On-Strips` (`vault/PDEBase/HamiltonJacobi/Bounded-Lipschitz-On-Strips.md`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips`
- **Spec file:** `lean/PDEBase/Spec/HamiltonJacobi/HomogenizationRate.lean` (lines 30–33)
- **Fingerprint:** `3ad3ae7a5644a53e239b2f32375cee490e0a370722e2783b422ad873fdfc4a9f`
- **Source:** `literature/books/Tran2021/chapter-periodic.tex`, Theorem 4.7 (`Homogenization for Cauchy problem - classical setting`, lines 430–447), Theorem 4.37 (`thm:CDI rate`, lines 2386–2416), Theorem 4.40 (`thm:CDI rate improvement`, lines 2618–2629), and `literature/books/Tran2021/chapter1-HJ.tex` (line 1091, comparison on `BUC(ℝⁿ × [0, T])`); `docs/SPEC_CHANGES.md` (13 December 2026); `Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenization.lean` (`homogenization_cauchy`, lines 108–110).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

## Premises from source

In `literature/books/Tran2021/chapter-periodic.tex` (Theorems 4.7, 4.37, 4.40) and `chapter1-HJ.tex` (line 1091), given `u₀ ∈ BUC(ℝⁿ) ∩ Lip(ℝⁿ)` and a periodic coercive Hamiltonian `H`, the unique viscosity solutions `u^ε` and `ū` of the Cauchy homogenization and effective problems satisfy a priori derivative bounds `|u_t| + |Du| ≤ C` (`chapter-periodic.tex:2410–2415`) and therefore lie in `BUC(ℝⁿ × [0, T]) ∩ Lip(ℝⁿ × [0, T])` on every finite-time strip `[0, T] × ℝⁿ` (`T > 0`), with sup-bound `M` and Lipschitz constant `L` allowed to depend on `T`. This matches the exact predicate expanded in `homogenization_cauchy` (`Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenization.lean`, lines 108–110) and named `IsBoundedLipschitzOnStrips` per `docs/SPEC_CHANGES.md` (13 December 2026).

## Binder-by-binder and hypothesis comparison

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Spatial dimension `n` of `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`). |
| `(w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)` | source | Space-time function `w(t, x)` totalized on `ℝ × ℝⁿ` and evaluated on strips `[0, T] × ℝⁿ` (`docs/SPEC_CHANGES.md`, 13 December 2026). |

## Definition verdicts

1. **Body:**
   `IsBoundedLipschitzOnStrips w` expands (`HomogenizationRate.lean` lines 30–33) to:
   `∀ T : ℝ, ∃ M L : ℝ, ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))), |w z| ≤ M ∧ ∀ z' ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))), |w z - w z'| ≤ L * dist z z'`.
   - For `T < 0`, `Icc (0 : ℝ) T = ∅`, so the strip is empty and the condition holds vacuously; hence `∀ T : ℝ` is mathematically equivalent to `∀ T ≥ 0` (and to `∀ T > 0`, since taking `T = 1` already covers `T = 0`).
   - For `T ≥ 0`, the strip `[0, T] × ℝⁿ` is nonempty, forcing `M ≥ 0` (from `|w z| ≤ M`) and `L ≥ 0` (whenever two distinct points exist, or `L = 0` when `T = 0, n = 0` gives a singleton).
   - Matches lines 108–110 of `Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenization.lean` identically.

2. **Carrier / type:**
   `{n : ℕ} (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop`. Uses the library-wide space-time convention `(t, x) : ℝ × EuclideanSpace ℝ (Fin n)` matching `IsViscositySolution` and `homogenization_cauchy` (reversed relative to Tran's `(x, t)`, explicitly documented in `## Statement`), and a total function on `ℝ × ℝⁿ` instead of a dependent domain `[0, ∞) × ℝⁿ`.

3. **Well-definedness independent of representatives:**
   - **Behavior for `t < 0`:** Completely invariant under changing `w(t, x)` on `(-∞, 0) × ℝⁿ`, since only points `z ∈ [0, T] × ℝⁿ` with `0 ≤ z.1` are ever evaluated.
   - **Choice of product metric:** Completely invariant under replacing Mathlib's `Prod` metric `max |t₁ - t₂| ‖x₁ - x₂‖` by Euclidean or `ℓ¹` product metrics on `ℝ × ℝⁿ`, since all three are bi-Lipschitz equivalent (rescaling `L` by at most `√2` or `2`).

4. **Exact characterization vs consistency:**
   Under standard PDE regularity on strips, `IsBoundedLipschitzOnStrips` characterizes `⋂_{T > 0} (BUC(ℝⁿ × [0, T]) ∩ Lip(ℝⁿ × [0, T]))` exactly: every Lipschitz function on `[0, T] × ℝⁿ` is uniformly continuous there, so bounded + Lipschitz on `[0, T] × ℝⁿ` is both necessary (by Tran's global `L^∞` Lipschitz bounds lines 2410–2415 and bounded initial data `u₀`) and sufficient (placing `u^ε`, `ū` in `BUC(ℝⁿ × [0, T])` for comparison-principle uniqueness and supporting all rate proofs in Sections 4.7 and 6.4).

5. **Dependence on arbitrary choices / junk values:**
   None: there is no `Classical.choose`, no derivative, no integral, no division, and no `EReal.toReal`.

## Vacuity, source-vs-note, readability, and coherence

- **Vacuity check:** Satisfiable (take `w = 0`, or any constant function, or `w(t, x) = t + sin ‖x‖` which is bounded on every `[0, T] × ℝⁿ` by `T + 1` and globally Lipschitz). Not always true: `w(t, x) = Real.sqrt (max t 0)` fails Lipschitzness on `[0, 1] × ℝⁿ` for every `n : ℕ`, and `w(t, x) = ‖x‖` fails boundedness on `[0, 1] × ℝⁿ` when `n ≥ 1`.
- **Source vs note:** `vault/PDEBase/HamiltonJacobi/Bounded-Lipschitz-On-Strips.md` (`## Statement`, `## Behaviour`, `## Fidelity`) accurately matches the Lean definition, explicitly explains the `(t, x)` coordinate convention, the maximum product distance `d`, and the `T < 0` emptiness.
  *(The earlier editorial note regarding `w(t, x) = t^2` has been resolved: `## Fidelity` line 30 now uses `w(t, x) = √|t|` as the non-Lipschitz example on `[0, T] × ℝⁿ` and notes that `w(t, x) = t^2` lies in the class with constants growing with `T`.)*
- **Readability:** Clean, concise, and faithful to standard mathematical usage.
- **Coherence:** `python3 tools/mfg.py coherence` passed (`1517 notes, 0 problems`; no mechanical warnings).

Verdict: PASS
