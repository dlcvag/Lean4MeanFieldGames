# Fidelity audit: `Periodic-Functions-Almost-Periodic`

Verdict: PASS

- **Note:** `vault/AnalysisBase/FunctionalAnalysis/Periodic-Functions-Almost-Periodic.md`
- **Lean declarations:** `AnalysisBase.FunctionalAnalysis.isAlmostPeriodic_of_periodic_scale`, `AnalysisBase.FunctionalAnalysis.isAlmostPeriodic_of_isPeriodic`, `AnalysisBase.FunctionalAnalysis.isAlmostPeriodic_sum_of_periodic_scale` (`Challenges/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean:25-53`, proved in `lean/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean:182-251`)
- **Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.AlmostPeriodic` (`Challenges/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter-almostperiodic.tex`, Example 5.2 (lines 69–91; Definition 5.1 lines 58–65)
- **Fingerprint:** `b77f77fb866a39a08b0488adf780c1f8b15361b291388e64a2ffb8dda33d9486`

## Premises from the source (before reading Lean)

In Tran (2021), Chapter 5 (`chapter-almostperiodic.tex`):
- **Definition 5.1 (lines 58–65):** $f \in \mathrm{BUC}(\mathbb{R}^n)$ is *almost periodic* if the family of translates $\{f(\cdot + z) : z \in \mathbb{R}^n\}$ is relatively compact in $\mathrm{BUC}(\mathbb{R}^n)$.
- **Example 5.2 (lines 69–91):**
  1. (Lines 72–82): If $V \in \mathrm{BUC}(\mathbb{R}^n)$ is $\mathbb{Z}^n$-periodic, then $V$ is almost periodic.
  2. (Lines 84–90): If $V(y) = V_1(y) + \cdots + V_k(y)$ where each $V_i$ (in $\mathrm{BUC}(\mathbb{R}^n)$, automatic for continuous periodic functions) is $(s_i \mathbb{Z})^n$-periodic for some $s_i > 0$, then $V$ is almost periodic.

## Binder and hypothesis table

Every binder and hypothesis across `isAlmostPeriodic_of_periodic_scale`, `isAlmostPeriodic_of_isPeriodic`, and `isAlmostPeriodic_sum_of_periodic_scale`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` (all three) | `standing` | Ambient dimension $n$ of $\mathbb{R}^n$ (lines 72, 86); also valid at $n = 0$. |
| `isAlmostPeriodic_of_periodic_scale`: `{s : ℝ}`, `(hs : 0 < s)` | `source` | Positive period $s > 0$ (Example 5.2(2), line 88; generalizes $s = 1$ of Example 5.2(1)). |
| `isAlmostPeriodic_of_periodic_scale` & `isAlmostPeriodic_of_isPeriodic`: `{V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ}` | `source` | Bounded continuous function $V$ on $\mathbb{R}^n$ (part of $V \in \mathrm{BUC}(\mathbb{R}^n)$, line 72). |
| `isAlmostPeriodic_of_periodic_scale` & `isAlmostPeriodic_of_isPeriodic`: `(huc : UniformContinuous V)` | `source` | Uniform continuity of $V$ (completing $V \in \mathrm{BUC}(\mathbb{R}^n)$, line 72). |
| `isAlmostPeriodic_of_periodic_scale`: `(hper : ∀ (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)), V (x + WithLp.toLp 2 (fun i => s * (k i : ℝ))) = V x)` | `source` | $(s\mathbb{Z})^n$-periodicity of $V$ (line 88). |
| `isAlmostPeriodic_of_isPeriodic`: `(hper : AnalysisBase.Domains.IsPeriodic (V : EuclideanSpace ℝ (Fin n) → ℝ))` | `source` | $\mathbb{Z}^n$-periodicity of $V$ (line 72). |
| `isAlmostPeriodic_sum_of_periodic_scale`: `{ι : Type*}` | `typing` | Index type of the finite sum (generalizing $\{1, \dots, k\}$ in lines 86–88). |
| `isAlmostPeriodic_sum_of_periodic_scale`: `(s : Finset ι)` | `source` | Finite index set of summands (lines 84–88; empty `s` yields $0$, which is almost periodic). |
| `isAlmostPeriodic_sum_of_periodic_scale`: `{V : ι → EuclideanSpace ℝ (Fin n) →ᵇ ℝ}` | `source` | Summand functions $V_i$, bounded and continuous on $\mathbb{R}^n$ (lines 86–88; boundedness is automatic for continuous periodic functions). |
| `isAlmostPeriodic_sum_of_periodic_scale`: `{scale : ι → ℝ}`, `(hpos : ∀ i ∈ s, 0 < scale i)` | `source` | Positive periods $s_i > 0$ (line 88). |
| `isAlmostPeriodic_sum_of_periodic_scale`: `(huc : ∀ i ∈ s, UniformContinuous (V i))` | `standing` | Uniform continuity of each $V_i \in \mathrm{BUC}(\mathbb{R}^n)$ (implicit in Definition 5.1's $\mathrm{BUC}(\mathbb{R}^n)$ setting and automatic for continuous $(s_i \mathbb{Z})^n$-periodic functions). |
| `isAlmostPeriodic_sum_of_periodic_scale`: `(hper : ∀ i ∈ s, ∀ (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)), V i (x + WithLp.toLp 2 (fun j => scale i * (k j : ℝ))) = V i x)` | `source` | $(s_i\mathbb{Z})^n$-periodicity of each summand $V_i$ (line 88). |

## Constants and witness dependencies

- None of the three conclusions introduces existential constants or witnesses; each directly asserts `IsAlmostPeriodic`.

## Comparison checks

- **Source against note:** Faithful. Matches Tran (2021) Example 5.2(1)–(2) (`chapter-almostperiodic.tex`, lines 69–91), with part 1 factoring out the arbitrary period $s > 0$ used for each summand of part 3. Note transparently documents that `V i` being bounded and uniformly continuous matches the $\mathrm{BUC}(\mathbb{R}^n)$ setting of Definition 5.1 and is automatic for continuous periodic functions. Minor non-blocking note on Proof idea / Fidelity: the note describes the Lean proof as avoiding sequences, whereas `lean/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean:187-226` proves `isAlmostPeriodic_of_periodic_scale` via `isAlmostPeriodic_iff_seq` and `hK_compact.tendsto_subseq`; the statements themselves match the book exactly.
- **Note against Lean:** Exact match across `vault/AnalysisBase/FunctionalAnalysis/Periodic-Functions-Almost-Periodic.md`, `Challenges/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean:25-53`, and `lean/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean:182-251`.
- **Vacuity and junk values:** Non-vacuous and non-trivial: $V \equiv 0$ and $V(x) = \cos(2\pi x_0)$ satisfy the hypotheses (also at $n = 0$ and empty `s`), while bounded uniformly continuous non-almost-periodic functions (e.g. a bump vanishing at infinity) show the conclusion is non-trivial. No derivatives, integrals, infima, suprema, or divisions appear.
- **Readability and weak targets:** Clear, faithful statements directly formalizing Example 5.2.
- **Challenge configuration:** All three declarations are listed in `Challenges/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.json` with standard `permitted_axioms`.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports 0 problems across the repository (`1193 notes, 0 problems`) and no zero-argument `Prop` definitions in the statement's closure.
