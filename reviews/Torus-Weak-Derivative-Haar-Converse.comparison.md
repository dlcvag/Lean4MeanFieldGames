# Fidelity Comparison: `Torus-Weak-Derivative-Haar-Converse`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@Evans2010` (§5.2.1, Definition, p. 256), adapted to the periodic torus $\mathbb{T}^d$:

- **Quantifiers and Variables:**
  - Spatial dimension $d \in \mathbb{N}$ and coordinate index $i \in \mathrm{Fin}\,d$.
  - Functions $f, g : \mathbb{T}^d \to \mathbb{R}$.
- **Hypotheses:**
  - $f \in L^1(\mathbb{T}^d)$ (`Integrable f (torusMeasure d)`).
  - $g \in L^1(\mathbb{T}^d)$ (`Integrable g (torusMeasure d)`).
  - For every smooth 1-periodic test function $\varphi \in C^\infty(\mathbb{T}^d)$ (`SmoothPeriodic d`), the integration-by-parts identity with respect to normalized Haar measure $\mu_d$ holds:
    $$\int_{\mathbb{T}^d} g(x) \varphi(x) \, d\mu_d(x) = -\int_{\mathbb{T}^d} f(x) \partial_i \varphi(x) \, d\mu_d(x).$$
- **Conclusion:**
  $g$ is the $i$-th weak partial derivative of $f$ on $\mathbb{T}^d$ (`HasWeakDeriv i f g`).

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension of the unit torus $\mathbb{T}^d$. |
| `{i : Fin d}` | `source` | Spatial coordinate index. |
| `{f : UnitAddTorus (Fin d) → ℝ}` | `source` | Function on $\mathbb{T}^d$. |
| `{g : UnitAddTorus (Fin d) → ℝ}` | `source` | Candidate weak partial derivative on $\mathbb{T}^d$. |
| `(hf : Integrable f (torusMeasure d))` | `source` | Integrability of $f$ on $\mathbb{T}^d$. |
| `(hg : Integrable g (torusMeasure d))` | `source` | Integrability of $g$ on $\mathbb{T}^d$. |
| `(h : ∀ φ : SmoothPeriodic d, ∫ x, g x * φ.toTorus x ∂torusMeasure d = -∫ x, f x * φ.derivToTorus i x ∂torusMeasure d)` | `ruled` | Integration-by-parts identity against all smooth 1-periodic test functions on $\mathbb{T}^d$, per owner decision D2 in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`. |
| `φ.toFun : (Fin d → ℝ) → ℝ` | `source` | Underlying function $\varphi : \mathbb{R}^d \to \mathbb{R}$ of the smooth periodic test. |
| `φ.smooth : ContDiff ℝ ∞ φ.toFun` | `source` | Smoothness ($C^\infty$) of $\varphi$. |
| `φ.periodic : IsUnitPeriodic d φ.toFun` | `source` | Unit periodicity $\varphi(x + e_j) = \varphi(x)$ for all $x \in \mathbb{R}^d$ and $j \in \mathrm{Fin}\,d$. |

## 3. Source vs. Note and Note vs. Lean

- **Source vs. Note:** The note states that if integrable torus functions $f, g : \mathbb{T}^d \to \mathbb{R}$ satisfy the Haar integration-by-parts identity against every smooth periodic test $\varphi$, then $g$ is the $i$-th weak derivative of $f$ (`HasWeakDeriv i f g`). The note accurately cites `@Evans2010`, §5.2.1 (p. 256), and notes that this is the converse of `HasWeakDeriv.integral_eq`, bridging the intrinsic Haar integral on $\mathbb{T}^d$ with the cell integral in the definition of `HasWeakDeriv`.
- **Note vs. Lean / Challenge:** The theorem `AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_integral_eq` in `lean/AnalysisBase/Sobolev/Torus.lean` matches the challenge declaration in `Challenges/AnalysisBase/Sobolev/Torus.lean` token-for-token and matches the mathematical statement in the note.
- **Constants and Witnesses:** There are no existential constants or witnesses.
- **Vacuity, Junk Values, and Definitions:**
  - Because `hf : Integrable f (torusMeasure d)` and `hg : Integrable g (torusMeasure d)` hold and `φ.toTorus` and `φ.derivToTorus i` are continuous and bounded on the compact torus $\mathbb{T}^d$, both products $g \cdot \varphi$ and $f \cdot \partial_i \varphi$ are Bochner integrable with respect to `torusMeasure d`, so neither integral in `h` can hit Bochner-integral junk.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure of `hasWeakDeriv_of_integral_eq`.
