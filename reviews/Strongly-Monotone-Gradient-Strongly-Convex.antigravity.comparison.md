Verdict: PASS
Rechecked on 20 December 2026; commit `3c06efa9` added the required `project-lemma` no-printed-source disclosure to `## Fidelity` (`plan.md` section 7, 22 November 2026 ruling), resolving the previous objection. Statements and Lean are unchanged.

## Source reconstruction (`project-lemma`)

No printed source is cited (`sources: []`), and `## Fidelity` now states plainly that the note is a project lemma with no printed source (`plan.md` section 7, 22 November 2026 ruling). Mathematically and formally, both statements are sound.

## Proof sketch

1. **Banach / Fréchet-derivative version (`strongConvexOn_of_strongMonotone_fderiv`):** Using $Q(w) = \lVert w \rVert^2$ (homogeneous of degree $2$ for all real scalars $s$), the monotonicity hypothesis gives `f z + D z (w - z) + c / 2 * ‖w - z‖^2 ≤ f w` for all $z, w \in G$ by the tangent quadratic bound (valid for every $c \in \mathbb{R}$, including $c \le 0$). For any $z_1, z_2 \in G$ and $a, b \ge 0$ with $a + b = 1$, letting $z = a z_1 + b z_2$, taking the $a, b$-convex combination of this bound at $(z, z_1)$ and $(z, z_2)$ cancels the linear derivative terms ($a(z_1 - z) + b(z_2 - z) = 0$) and yields
$$f(a z_1 + b z_2) \le a f(z_1) + b f(z_2) - \frac{c}{2} a b \lVert z_1 - z_2 \rVert^2,$$
which together with convexity of `univ` is Mathlib's `StrongConvexOn univ c f`.
2. **Hilbert / gradient version (`strongConvexOn_of_strongMonotone_gradient`):** Under `InnerProductSpace ℝ E` and `CompleteSpace E`, `HasGradientAt f (gf z) z` equates `gf z` with the Riesz dual of `D z`, reducing directly to the Fréchet-derivative case.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/Convex/Strongly-Monotone-Gradient-Strongly-Convex.md`):** States that global $c$-strong monotonicity of the derivative or gradient implies $c$-strong convexity (`StrongConvexOn univ c f`), for any $c \in \mathbb{R}$.
- **Challenge (`Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean:57-61,107-111`):** Declares `AnalysisBase.Convex.strongConvexOn_of_strongMonotone_fderiv` and `AnalysisBase.Convex.strongConvexOn_of_strongMonotone_gradient`.
- **Match:** Note and Lean statements match mathematically, and `## Fidelity` now satisfies the `project-lemma` no-printed-source disclosure rule.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $G = E = \mathbb{R}$, $f(x) = \frac{1}{2} x^2$, $D(x)(h) = x h$, $gf(x) = x$, $c = 1$ (and similarly $f(x) = -\frac{1}{2} x^2$ for $c = -1$).
- **Junk values:** Global `HasFDerivAt` / `HasGradientAt` rules out `fderiv` junk outside differentiability.
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{G : Type*}` | typing | Underlying normed space carrier in `strongConvexOn_of_strongMonotone_fderiv`. |
| `[NormedAddCommGroup G]` | typing | Normed additive group structure on `G`. |
| `[NormedSpace ℝ G]` | typing | Real normed vector space structure on `G`. |
| `{f : G → ℝ}` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | Objective function in the Banach/Fréchet-derivative version. |
| `{D : G → StrongDual ℝ G}` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | Derivative field of `f`. |
| `{c : ℝ}` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | Strong monotonicity and strong convexity constant (may be positive, zero, or negative). |
| `(hD : ∀ z, HasFDerivAt f (D z) z)` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | Global Fréchet differentiability of `f` with derivative `D`. |
| `(hmono : ∀ z₁ z₂, c * \lVert z₁ - z₂ \rVert ^ 2 ≤ (D z₁ - D z₂) (z₁ - z₂))` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | `c`-strong monotonicity of `D`. |
| `{E : Type*}` | typing | Underlying Hilbert space carrier in `strongConvexOn_of_strongMonotone_gradient`. |
| `[NormedAddCommGroup E]` | typing | Normed additive group structure on `E`. |
| `[InnerProductSpace ℝ E]` | typing | Real inner product structure on `E`. |
| `[CompleteSpace E]` | typing | Completeness of `E` needed for Riesz representation in `HasGradientAt`. |
| `{f : E → ℝ}` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | Objective function in the Hilbert/gradient version. |
| `{gf : E → E}` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | Gradient vector field of `f`. |
| `{c : ℝ}` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | Strong monotonicity and strong convexity constant in the gradient version. |
| `(hgrad : ∀ z, HasGradientAt f (gf z) z)` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | Global gradient differentiability of `f` with gradient `gf`. |
| `(hmono : ∀ z₁ z₂, c * \lVert z₁ - z₂ \rVert ^ 2 ≤ ⟪gf z₁ - gf z₂, z₁ - z₂⟫_ℝ)` | ruled (plan.md section 7, 22 Nov 2026; project-lemma) | `c`-strong monotonicity of the gradient `gf`. |

## Fidelity section check

`## Fidelity` now opens with the plain `project-lemma` no-printed-source disclosure and accurately documents Mathlib's `StrongConvexOn`, the sign of `c`, and the global domain.

## Verdict

PASS. Both theorems faithfully state the standard strong-monotonicity implies strong-convexity results with the required `project-lemma` disclosure.
