# Fidelity Comparison: `Torus-Smooth-Convolution`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Proposition 4.20 (p. 107: convolution of a $C^k_c$ or $C^\infty_c$ kernel with a locally integrable function is $C^k$ or $C^\infty$), adapted to the compact $d$-torus $\mathbb{T}^d$ with normalized Haar measure $\mu_{\mathbb{T}^d}$ and smooth $\mathbb{Z}^d$-periodic kernels per Decision D1 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, exponent $1 \le p \le \infty$, a smooth $\mathbb{Z}^d$-periodic kernel $\varphi : \mathbb{R}^d \to \mathbb{R}$, and an $L^p$ class $u \in L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})$:
  - **Conclusion**: The Euclidean lift $x \mapsto (\varphi * u)(q(x))$ of the torus convolution $\varphi * u$ is $C^\infty$ on $\mathbb{R}^d$ (`ContDiff ℝ ⊤`).

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Torus dimension $d$. |
| `{p : ENNReal}` | `source` | Lebesgue exponent $p \in [1, \infty]$. |
| `[Fact (1 ≤ p)]` | `source` | Hypothesis $1 \le p \le \infty$. |
| `(φ : SmoothPeriodic d)` | `ruled` | Smooth $\mathbb{Z}^d$-periodic kernel on $\mathbb{R}^d$; ruled in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` (Decision D1). |
| `SmoothPeriodic.toFun : EuclideanSpace ℝ (Fin d) → ℝ` | `source` | Underlying function on $\mathbb{R}^d$. |
| `SmoothPeriodic.smooth : ContDiff ℝ ∞ toFun` | `source` | $C^\infty$ regularity of $\varphi$. |
| `SmoothPeriodic.periodic : IsPeriodic toFun` | `source` | $\mathbb{Z}^d$-periodicity of $\varphi$. |
| `(u : Lp ℝ p (torusMeasure d))` | `source` | Input function class $u \in L^p(\mathbb{T}^d)$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal statement (`ContDiff ℝ ↑⊤ ...`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Domains.SmoothPeriodic`, `SmoothPeriodic.toTorus`: previously audited and verified (`Smooth-Periodic-Function`).
  - `AnalysisBase.Domains.torusMeasure`, `AnalysisBase.Domains.torusQuotient`: previously audited and verified (`Torus-Measure`).
  - `MeasureTheory.convolution`, `ContinuousLinearMap.lsmul`, `MeasureTheory.Lp`, `ContDiff`: standard Mathlib definitions.
- **Vacuity & junk-value check**: Since $\varphi.\text{toTorus}$ is continuous on the compact torus (`continuous_toTorus`), `continuous_convolution` guarantees that the convolution $(\varphi.\text{toTorus} \star u)(y)$ exists (is integrable) at every $y \in \mathbb{T}^d$, so the Bochner integral inside `convolution` never defaults to `0` by non-integrability.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/TorusDensity.lean` has the identical signature for `contDiff_convolution_lift`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-Smooth-Convolution`.
