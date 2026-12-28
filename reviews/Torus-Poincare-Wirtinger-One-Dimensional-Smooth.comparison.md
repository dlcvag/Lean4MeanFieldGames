# Fidelity Comparison: `Torus-Poincare-Wirtinger-One-Dimensional-Smooth`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Section 8.6, Comment 1(i), p. 233 ($\|u - \bar{u}\|_{L^\infty(0, 1)} \le \|u'\|_{L^1(0, 1)}$, hence $\|u - \bar{u}\|_{L^p(0, 1)} \le \|u'\|_{L^p(0, 1)}$ for all $1 \le p \le \infty$), adapted to smooth $1$-periodic functions on the $1$-torus $\mathbb{T}^1$ per Decision D1 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For exponent $1 \le p \le \infty$ and a smooth $1$-periodic function $\varphi : \mathbb{R} \to \mathbb{R}$ descended to $\mathbb{T}^1$ with mean $\bar{\varphi} = \int_{\mathbb{T}^1} \varphi \, d\mu_{\mathbb{T}^1}$:
  - **Conclusion**:
    $$\|\varphi - \bar{\varphi}\|_{L^p(\mathbb{T}^1, \mu_{\mathbb{T}^1})} \le \|\varphi'\|_{L^p(\mathbb{T}^1, \mu_{\mathbb{T}^1})}.$$

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(φ : SmoothPeriodic 1)` | `ruled` | Smooth $1$-periodic function on $\mathbb{R}$; ruled in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` (Decision D1). |
| `SmoothPeriodic.toFun : EuclideanSpace ℝ (Fin 1) → ℝ` | `source` | Underlying function on $\mathbb{R}$. |
| `SmoothPeriodic.smooth : ContDiff ℝ ∞ toFun` | `source` | $C^\infty$ regularity of $\varphi$. |
| `SmoothPeriodic.periodic : IsPeriodic toFun` | `source` | $1$-periodicity of $\varphi$. |
| `{p : ENNReal}` | `source` | Lebesgue exponent $p \in [1, \infty]$. |
| `(hp : 1 ≤ p)` | `source` | Hypothesis $1 \le p \le \infty$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal inequality (`≤`) with sharp constant $1$.
- **Definitions in closure**:
  - `AnalysisBase.Domains.SmoothPeriodic`, `SmoothPeriodic.toTorus`, `SmoothPeriodic.derivToTorus`: previously audited and verified (`Smooth-Periodic-Function`).
  - `AnalysisBase.Domains.torusMeasure`: previously audited and verified (`Torus-Measure`).
  - `MeasureTheory.eLpNorm`: standard Mathlib definition.
- **Vacuity & junk-value check**: Since $\varphi$ is smooth and periodic, $\varphi.\text{toTorus}$ is bounded and measurable on the probability space $\mathbb{T}^1$, hence integrable, so $\int_{\mathbb{T}^1} \varphi.\text{toTorus} \, d\mu_{\mathbb{T}^1}$ is a genuine integral (not a non-integrable junk value `0`). Likewise `derivToTorus 0` uses `fderiv` on a $C^\infty$ function, which is differentiable everywhere.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/TorusPoincare.lean` has the identical signature for `smooth_poincare_one`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-Poincare-Wirtinger-One-Dimensional-Smooth`.
