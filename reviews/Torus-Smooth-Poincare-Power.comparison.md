# Fidelity Comparison: `Torus-Smooth-Poincare-Power`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Evans2010` (§5.8.1, Theorem 1 proof, pp. 290–291) and `@Brezis2011` (§9.8, Comment 3(A), pp. 312–313), adapted to smooth 1-periodic functions on the $d$-dimensional unit torus $\mathbb{T}^d$:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$.
  - Exponent $q \in \mathbb{R}$ satisfying $1 \le q < \infty$.
  - Smooth 1-periodic test function $\varphi \in C^\infty(\mathbb{T}^d)$ (`SmoothPeriodic d`), with torus mean $\bar{\varphi} = \int_{\mathbb{T}^d} \varphi(y) \, d\mu_d(y)$.
- **Conclusion:**
  The $q$-th power integral of $\varphi - \bar{\varphi}$ on $\mathbb{T}^d$ is controlled by the sum of the $q$-th power integrals of the coordinate partial derivatives $\partial_i \varphi$, with explicit convexity/telescoping constant $d^{q-1}$:
  $$\int_{\mathbb{T}^d} |\varphi(x) - \bar{\varphi}|^q \, d\mu_d(x) \le d^{q-1} \sum_{i=1}^d \int_{\mathbb{T}^d} |\partial_i \varphi(x)|^q \, d\mu_d(x).$$

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `(φ : SmoothPeriodic d)` | `ruled` | Smooth 1-periodic function on $\mathbb{R}^d$ representing an element of $C^\infty(\mathbb{T}^d)$, per owner decision D2 in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`. |
| `φ.toFun : (Fin d → ℝ) → ℝ` | `source` | Underlying function $\varphi : \mathbb{R}^d \to \mathbb{R}$ of the smooth periodic datum. |
| `φ.smooth : ContDiff ℝ ∞ φ.toFun` | `source` | Smoothness ($C^\infty$) of $\varphi$. |
| `φ.periodic : IsUnitPeriodic d φ.toFun` | `source` | Unit periodicity $\varphi(x + e_i) = \varphi(x)$ for all $x \in \mathbb{R}^d$ and $i \in \mathrm{Fin}\,d$. |
| `{q : ℝ}` | `source` | Real integrability exponent $q$. |
| `(hq : 1 ≤ q)` | `source` | Standard Poincaré exponent condition $1 \le q < \infty$. |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states the $L^q$-power Poincaré–Wirtinger inequality on $\mathbb{T}^d$ with explicit constant $d^{q-1}$ obtained by telescoping $\varphi(x) - \varphi(y)$ across the $d$ coordinates, applying convexity of $t \mapsto t^q$ to the $d$-term sum, and using the 1D Poincaré estimate along each coordinate line. The note explicitly documents that Evans and Brezis give an unspecified constant $C(d,q)$ on general bounded domains, whereas the unit torus yields the explicit constant $d^{q-1}$ (and notes the $d = 0$ degenerate case where both sides are $0$).
- **Note vs. Lean / Challenge:** The theorem `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_power` in `lean/AnalysisBase/Sobolev/TorusPoincare.lean` matches the challenge declaration in `Challenges/AnalysisBase/Sobolev/TorusPoincare.lean` token-for-token and matches the mathematical formula in the note.
- **Constants and Witnesses:** There are no existential witnesses; the explicit constant $(d : \mathbb{R}_{\ge 0\infty})^{q-1}$ depends only on the dimension $d$ and exponent $q$, matching the source.
- **Vacuity, Junk Values, and Definitions:**
  - `φ.toTorus` is continuous on the compact space `UnitAddTorus (Fin d)` equipped with the probability measure `torusMeasure d`, so `∫ y, φ.toTorus y ∂torusMeasure d` is well-defined and never hits Bochner-integral junk.
  - Both sides are lower Lebesgue integrals (`∫⁻`) of continuous functions raised to the real power $q \ge 1$, so no integrability junk occurs.
  - In `SmoothPeriodic.derivToTorus i`, `fderiv ℝ φ.toFun x (Pi.single i 1)` is evaluated on a smooth function (`φ.smooth`), never hitting `fderiv` junk.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `smooth_poincare_power`.
