# Fidelity Audit: Torus-Poincare-Wirtinger

**Note:** `vault/AnalysisBase/Sobolev/Torus-Poincare-Wirtinger.md`
**Lean:** `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare`
**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusPoincare`
**Auditor:** `antigravity` (`antigravity-audit-1`)
**Fingerprint:** `f56d950a6522ebd6f85bc5ffdb9f99efe2d031dbf34cf72a911cae251c494a63`

Rechecked on 3 December 2026 after the merge of main (6f870e65); the statement is unchanged.

## 1. Premises First (from the source)

**Sources:** Evans, *Partial Differential Equations* (2nd ed., 2010), §5.8.1, Theorem 1, p. 290; Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), §9.8, Comment 3(A), pp. 312–313.

- **Standing assumptions and quantifiers in the sources:**
  - A bounded, connected, open set $U \subset \mathbb{R}^d$ with $C^1$ boundary (or, in the periodic analogue, the $d$-dimensional unit torus $\mathbb{T}^d$ with normalized Haar measure $\mu_d$).
  - Exponent $1 \le p \le \infty$.
  - Function $u \in W^{1,p}(U)$ (here restricted as a stepping stone to smooth periodic functions $\varphi \in C^\infty(\mathbb{T}^d)$).
- **Conclusion in the sources:** There exists a constant $C$ depending only on the domain and $p$ (here explicit $C = d$ independent of $p$) such that $\|u - \bar{u}\|_{L^p} \le C \|Du\|_{L^p}$, where $\bar{u}$ is the mean of $u$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d \ge 0$ (at $d = 0$, $\mathbb{T}^0$ is a singleton, $\varphi - \bar\varphi = 0$, and $0 \le 0$). |
| `(φ : SmoothPeriodic d)` — field `toFun : EuclideanSpace ℝ (Fin d) → ℝ` | `source` | Real-valued function on $\mathbb{R}^d$. |
| `(φ : SmoothPeriodic d)` — field `smooth : ContDiff ℝ ∞ toFun` | `ruled` | Stepping-stone restriction to smooth functions instead of $W^{1,p}(\mathbb{T}^d)$; allowed by `plan.md` section 7 ("A stepping stone may be approved", decided 22 November 2026), as the title, Statement, and Fidelity all state the smooth restriction explicitly. |
| `(φ : SmoothPeriodic d)` — field `periodic : IsPeriodic toFun` | `ruled` | Periodic domain encoding on the hybrid torus; allowed by `plan.md` section 14 ("Torus trial", adopted 3 November 2026) and `docs/SPEC_CHANGES.md` (3 November 2026). |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p$. |
| `(hp : 1 ≤ p)` | `source` | Full range $1 \le p \le \infty$, matching Evans/Brezis and `plan.md` section 14 ("Endpoints") / `docs/SPEC_CHANGES.md` (30 November 2026). |

## 3. Constants and Witnesses

The conclusion uses the explicit constant `d` (cast to `ℝ≥0∞`), which depends only on the dimension `d` and not on `φ` or `p`. This is strictly stronger than the sources' unspecified constant depending on the domain and $p$.

For $p = \infty$ and $d \ge 1$, telescoping along the $d$ coordinates gives $|\varphi(x) - \varphi(y)| \le \sum_{i=1}^d \|\partial_i \varphi\|_{L^\infty(\mathbb{T}^d)}$, and averaging over $y \in \mathbb{T}^d$ gives $\|\varphi - \bar{\varphi}\|_{L^\infty} \le \sum_{i=1}^d \|\partial_i \varphi\|_{L^\infty} \le d \sum_{i=1}^d \|\partial_i \varphi\|_{L^\infty}$; for $d = 0$, both sides vanish.

## 4. Detailed Comparison

- **Source against note:** The note explicitly states that this is the periodic smooth specialization of Evans §5.8.1 Theorem 1 and Brezis §9.8 Comment 3(A) for all $1 \le p \le \infty$ with the explicit constant $d$. All three requirements of the 22 November 2026 stepping-stone ruling in `plan.md` section 7 are met (title and Statement name the restriction, Statement is true as written, and Fidelity explains what the sources prove and what is deferred).
- **Note against Lean:** Every binder, norm (`eLpNorm`), mean (`∫ y, φ.toTorus y ∂torusMeasure d`), partial derivative (`φ.derivToTorus i`), and constant (`↑d`) matches the Statement.
- **Vacuity:** Non-vacuous; witnessed by `d = 1`, `φ = const 0`, `p = 2`.
- **Junk values:** `φ` is smooth and periodic, so `φ.toTorus` is continuous on the compact probability space $\mathbb{T}^d$, hence integrable; the mean integral is a genuine Bochner integral. `eLpNorm` is valued in `ℝ≥0∞` and `φ.derivToTorus i` is evaluated on a globally smooth function, so `fderiv` never returns a junk value.
- **Definitions:** `SmoothPeriodic`, `torusMeasure`, `toTorus`, and `derivToTorus` in `AnalysisBase.Spec.Domains.Torus` match their docstrings and the adopted hybrid torus model.
- **Readability:** Clear and standard mathematical statement.
- **Weak targets:** Explicitly scoped as the smooth periodic stepping stone (not claiming to prove the full $W^{1,p}$ version).
- **Known traps:** All endpoints ($p = 1$, $p = \infty$, $d = 0$) are included and valid.
- **Mechanical warnings (`mfg.py coherence`):** None for `Torus-Poincare-Wirtinger`.

Verdict: PASS
