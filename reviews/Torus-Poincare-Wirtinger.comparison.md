# Fidelity Comparison: `Torus-Poincare-Wirtinger`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Evans2010`, Section 5.8.1, Theorem 1, pp. 290–291 (proof for $1 \le p < \infty$), and `@Brezis2011`, Section 9.8, Comment 3(A), pp. 312–313 (Poincaré–Wirtinger inequality), specialized to smooth $\mathbb{Z}^d$-periodic functions on the $d$-torus $\mathbb{T}^d$ with explicit constant $d$ for $1 \le p < \infty$.
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, finite exponent $1 \le p < \infty$, and a smooth $\mathbb{Z}^d$-periodic function $\varphi : \mathbb{R}^d \to \mathbb{R}$ descended to $\mathbb{T}^d$ with mean $\bar{\varphi} = \int_{\mathbb{T}^d} \varphi \, d\mu_{\mathbb{T}^d}$:
  - **Conclusion**:
    $$\|\varphi - \bar{\varphi}\|_{L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})} \le d \sum_{i=1}^d \|D_i \varphi\|_{L^p(\mathbb{T}^d, \mu_{\mathbb{T}^d})}.$$

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Torus dimension $d$. |
| `(φ : SmoothPeriodic d)` | `ruled` | Smooth $\mathbb{Z}^d$-periodic function on $\mathbb{R}^d$; ruled in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` (Decision D1). |
| `SmoothPeriodic.toFun : EuclideanSpace ℝ (Fin d) → ℝ` | `source` | Underlying function on $\mathbb{R}^d$. |
| `SmoothPeriodic.smooth : ContDiff ℝ ∞ toFun` | `source` | $C^\infty$ regularity of $\varphi$. |
| `SmoothPeriodic.periodic : IsPeriodic toFun` | `source` | $\mathbb{Z}^d$-periodicity of $\varphi$. |
| `{p : ENNReal}` | `source` | Lebesgue exponent $p$. |
| `(hp : 1 ≤ p)` | `source` | Lower bound $1 \le p$. |
| `(hp_top : p ≠ ⊤)` | `source` | Finite exponent $p < \infty$ in the $L^p$ Poincaré inequality (`@Evans2010`, §5.8.1, Theorem 1 proof, pp. 290–291). |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal inequality (`≤`) with explicit constant `↑d` depending only on the dimension $d$.
- **Definitions in closure**:
  - `AnalysisBase.Domains.SmoothPeriodic`, `SmoothPeriodic.toTorus`, `SmoothPeriodic.derivToTorus`: previously audited and verified (`Smooth-Periodic-Function`).
  - `AnalysisBase.Domains.torusMeasure`: previously audited and verified (`Torus-Measure`).
  - `MeasureTheory.eLpNorm`: standard Mathlib definition.
- **Vacuity & junk-value check**: Since $\varphi$ is smooth and periodic, $\varphi.\text{toTorus}$ is bounded and measurable on the probability space $\mathbb{T}^d$, hence integrable, so $\int_{\mathbb{T}^d} \varphi.\text{toTorus} \, d\mu_{\mathbb{T}^d}$ is a genuine integral (not a non-integrable junk value `0`). Likewise `derivToTorus i` uses `fderiv` on a $C^\infty$ function, which is differentiable everywhere.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/TorusPoincare.lean` has the identical signature for `smooth_poincare`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Torus-Poincare-Wirtinger`.
