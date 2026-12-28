Verdict: PASS

## Source reconstruction (`project-lemma`)

`Strongly-Monotone-Derivative-Tangent-Bound` (`vault/AnalysisBase/Convex/Strongly-Monotone-Derivative-Tangent-Bound.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

1. **General $Q$-homogeneous version (`tangent_quad_le_of_strongMonotone`):** Fix $x, y \in G$, put $h = y - x$, and define on $[0, 1]$ the real function
$$\varphi(t) = f(x + t h) - f(x) - t\, D(x)(h) - \frac{c}{2} t^2 Q(h).$$
Since $f$ is Fréchet differentiable everywhere with derivative $D$, $\varphi$ is continuous on $[0, 1]$ and differentiable on $[0, 1]$ with derivative
$$\varphi'(t) = (D(x + t h) - D(x))(h) - c t Q(h).$$
At $t = 0$, $\varphi'(0) = 0$. For $t \in (0, 1]$, linearity of $D(x + th) - D(x)$ and `hQ t h (le_of_lt ht)` ($Q(t h) = t^2 Q(h)$) give
$$t\, \varphi'(t) = (D(x + t h) - D(x))(t h) - c\, Q(t h) \ge 0,$$
where the last inequality applies `hmono (x + t • h) x`. Since $t > 0$, $\varphi'(t) \ge 0$ for all $t \in (0, 1]$ (and hence for all $t \in [0, 1]$, without requiring continuity of $D$). By the mean value theorem (`Convex.monotoneOn_of_deriv_nonneg`), $\varphi(0) \le \varphi(1)$, i.e., $0 \le f(y) - f(x) - D(x)(y - x) - \frac{c}{2} Q(y - x)$.
2. **Product second-coordinate version (`tangent_quad_le_of_strongMonotone_snd`):** Apply `tangent_quad_le_of_strongMonotone` on $G = E \times F$ with $Q(w) = \lVert w.2 \rVert^2$, which satisfies $Q(s \cdot w) = s^2 Q(w)$ for $s \ge 0$ (indeed for all $s \in \mathbb{R}$).
3. **Hilbert gradient version (`tangent_quad_le_of_strongMonotone_gradient`):** Under `InnerProductSpace ℝ E` and `CompleteSpace E`, `HasGradientAt f (gf z) z` equates $D(z) w = \langle gf(z), w \rangle_{\mathbb{R}}$ via `InnerProductSpace.toDual`, so `tangent_quad_le_of_strongMonotone` with $Q(w) = \lVert w \rVert^2$ yields the gradient inequality.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/Convex/Strongly-Monotone-Derivative-Tangent-Bound.md`):** States the lower quadratic tangent bound $f(x) + Df(x)(y - x) + \frac{c}{2} Q(y - x) \le f(y)$ from $Q$-monotonicity, together with the $E \times F$ second-coordinate specialization and the Hilbert gradient specialization.
- **Challenge (`Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean:23-28,73-77,100-104`):** Declares `tangent_quad_le_of_strongMonotone`, `tangent_quad_le_of_strongMonotone_snd`, and `tangent_quad_le_of_strongMonotone_gradient`.
- **Match:** Exact match between note and all three challenge declarations.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $G = E = F = \mathbb{R}$, $f(z) = \frac{1}{2} z^2$, $D(z)(h) = z h$, $Q(w) = w^2$, $c = 1$; also holds for $c \le 0$.
- **Junk values:** Global `HasFDerivAt` / `HasGradientAt` hypotheses exclude `fderiv` junk outside differentiability, and no division or cutoff appears.
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{G : Type*}` | typing | Normed space carrier in `tangent_quad_le_of_strongMonotone`. |
| `[NormedAddCommGroup G]` | typing | Normed additive group structure on `G`. |
| `[NormedSpace ℝ G]` | typing | Real normed space structure on `G`. |
| `{f : G → ℝ}` | ruled (plan.md section 7) | Scalar objective function for `tangent_quad_le_of_strongMonotone`. |
| `{D : G → StrongDual ℝ G}` | ruled (plan.md section 7) | Continuous linear derivative field for `f`. |
| `{c : ℝ}` | ruled (plan.md section 7) | Monotonicity modulus in `tangent_quad_le_of_strongMonotone`. |
| `{Q : G → ℝ}` | ruled (plan.md section 7) | Homogeneous degree-2 quadratic term in `tangent_quad_le_of_strongMonotone`. |
| `(hQ : ∀ (s : ℝ) (w : G), 0 ≤ s → Q (s • w) = s ^ 2 * Q w)` | ruled (plan.md section 7) | Positive homogeneity of degree 2 on `Q`. |
| `(hD : ∀ z, HasFDerivAt f (D z) z)` | ruled (plan.md section 7) | Global Fréchet differentiability of `f` with derivative `D`. |
| `(hmono : ∀ z₁ z₂, c * Q (z₁ - z₂) ≤ (D z₁ - D z₂) (z₁ - z₂))` | ruled (plan.md section 7) | $Q$-strong monotonicity of `D`. |
| `(x y : G)` | ruled (plan.md section 7) | Base point and target point in `tangent_quad_le_of_strongMonotone`. |
| `{E F : Type*}` | typing | Product factor carriers in `tangent_quad_le_of_strongMonotone_snd`. |
| `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]` | typing | Real normed space structures on `E`. |
| `[NormedAddCommGroup F]`, `[NormedSpace ℝ F]` | typing | Real normed space structures on `F`. |
| `{L : E × F → ℝ}` | ruled (plan.md section 7) | Product objective function in `tangent_quad_le_of_strongMonotone_snd`. |
| `{D : E × F → StrongDual ℝ (E × F)}` | ruled (plan.md section 7) | Derivative field of `L`. |
| `{c : ℝ}` | ruled (plan.md section 7) | Second-component monotonicity constant in `tangent_quad_le_of_strongMonotone_snd`. |
| `(hD : ∀ z, HasFDerivAt L (D z) z)` | ruled (plan.md section 7) | Global Fréchet differentiability of `L`. |
| `(hmono : ∀ z₁ z₂ : E × F, c * \lVert z₁.2 - z₂.2 \rVert ^ 2 ≤ (D z₁ - D z₂) (z₁ - z₂))` | ruled (plan.md section 7) | Strong monotonicity in the second coordinate. |
| `(z w : E × F)` | ruled (plan.md section 7) | Base and target pairs in `E × F`. |
| `{E : Type*}` | typing | Hilbert space carrier in `tangent_quad_le_of_strongMonotone_gradient`. |
| `[NormedAddCommGroup E]`, `[InnerProductSpace ℝ E]`, `[CompleteSpace E]` | typing | Real Hilbert space structures for `HasGradientAt`. |
| `{f : E → ℝ}`, `{gf : E → E}`, `{c : ℝ}` | ruled (plan.md section 7) | Function, gradient field, and monotonicity constant in gradient corollary. |
| `(hgrad : ∀ z, HasGradientAt f (gf z) z)` | ruled (plan.md section 7) | Global gradient differentiability of `f`. |
| `(hmono : ∀ z₁ z₂, c * \lVert z₁ - z₂ \rVert ^ 2 ≤ ⟪gf z₁ - gf z₂, z₁ - z₂⟫_ℝ)` | ruled (plan.md section 7) | Strong monotonicity of gradient `gf`. |
| `(x y : E)` | ruled (plan.md section 7) | Base point and target point in `tangent_quad_le_of_strongMonotone_gradient`. |
