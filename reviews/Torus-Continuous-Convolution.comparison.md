# Fidelity Comparison: `Torus-Continuous-Convolution`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Proposition 4.19 (pp. 106–107: convolution of a compactly supported continuous function with a locally integrable function exists everywhere and is continuous), adapted to the compact torus $\mathbb{T}^d$ with normalized Haar measure $\mu_{\mathbb{T}^d}$ per Decision D1 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, exponent $1 \le p \le \infty$, a continuous kernel $\kappa : \mathbb{T}^d \to \mathbb{R}$, and an $L^p$ class $u \in L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})$:
  - **Conclusion**: The convolution $(\kappa * u)(x) = \int_{\mathbb{T}^d} \kappa(a) \, u(x - a) \, d\mu_{\mathbb{T}^d}(a)$ exists (is integrable) at every $x \in \mathbb{T}^d$ (`ConvolutionExists`), and the function $\kappa * u : \mathbb{T}^d \to \mathbb{R}$ is continuous (`Continuous`).

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Torus dimension $d$. |
| `{p : ENNReal}` | `source` | Lebesgue exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Hypothesis $1 \le p \le \infty$. |
| `{κ : UnitAddTorus (Fin d) → ℝ}` | `source` | Continuous convolution kernel on $\mathbb{T}^d$. |
| `(hκ : Continuous κ)` | `source` | Continuity of $\kappa$ on the compact torus $\mathbb{T}^d$. |
| `(u : Lp ℝ p (torusMeasure d))` | `source` | Input function class $u \in L^p(\mathbb{T}^d)$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal conjunction (`ConvolutionExists ... ∧ Continuous ...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Domains.torusMeasure`: normalized Haar probability measure on `UnitAddTorus (Fin d)`, previously audited and verified (`Torus-Measure`).
  - `MeasureTheory.ConvolutionExists`, `MeasureTheory.convolution`, `ContinuousLinearMap.lsmul`, `MeasureTheory.Lp`, `Continuous`: standard Mathlib definitions.
- **Vacuity & junk-value check**: The first conjunct `ConvolutionExists κ (↑↑u) (ContinuousLinearMap.lsmul ℝ ℝ) (torusMeasure d)` explicitly proves that the Bochner integral defining `(κ ⋆ u) x` is integrable at every $x \in \mathbb{T}^d$, preventing any non-integrable junk value `0`.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/TorusDensity.lean` has the identical signature for `continuous_convolution`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-Continuous-Convolution`.
