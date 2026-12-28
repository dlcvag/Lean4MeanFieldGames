Verdict: PASS

## Source reconstruction (`project-lemma`)

`Lipschitz-Gradient-Descent-Lemma` (`vault/AnalysisBase/Convex/Lipschitz-Gradient-Descent-Lemma.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

1. **Banach / Fréchet-derivative version (`abs_sub_tangent_le_of_lipschitz`):** Fix $x, y \in G$ and set $h = y - x$. Define $\varphi(t) = f(x + t h) - t\, D(x)(h)$ for $t \in [0, 1]$. Since `hD` gives global Fréchet differentiability of $f$ with derivative $D$, $\varphi$ is differentiable on $\mathbb{R}$ with $\varphi'(t) = (D(x + t h) - D(x))(h)$. Because $D$ is $L$-Lipschitz (`hlip`), $z \mapsto D(z)$ is continuous, so $\varphi'$ is continuous and integrable on $[0, 1]$, and for $t \in [0, 1]$,
$$\lvert \varphi'(t) \rvert \le \lVert D(x + t h) - D(x) \rVert \lVert h \rVert \le L t \lVert h \rVert^2.$$
By the fundamental theorem of calculus,
$$\lvert f(y) - f(x) - D(x)(y - x) \rvert = \lvert \varphi(1) - \varphi(0) \rvert = \left\lvert \int_0^1 \varphi'(t)\, dt \right\rvert \le \int_0^1 L t \lVert h \rVert^2\, dt = \frac{L}{2} \lVert y - x \rVert^2.$$
2. **Hilbert / gradient version (`abs_sub_inner_le_of_lipschitz_gradient`):** Under `InnerProductSpace ℝ E` and `CompleteSpace E`, `HasGradientAt f (gf z) z` is `HasFDerivAt f ((InnerProductSpace.toDual ℝ E) (gf z)) z`, and `toDual` is an isometry, so the gradient Lipschitz bound transfers directly to the operator norm of the Fréchet derivative difference.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/Convex/Lipschitz-Gradient-Descent-Lemma.md`):** States the quadratic tangent approximation bound $\lvert f(y) - f(x) - Df(x)(y - x) \rvert \le \frac{L}{2} \lVert y - x \rVert^2$ for an $L$-Lipschitz derivative (in a real normed space) and gradient (in a real Hilbert space).
- **Challenge (`Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean:32-36,115-119`):** Declares `AnalysisBase.Convex.abs_sub_tangent_le_of_lipschitz` and `AnalysisBase.Convex.abs_sub_inner_le_of_lipschitz_gradient`.
- **Match:** Exact correspondence between note and challenge statements.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $G = E = \mathbb{R}$, $f(z) = \frac{1}{2} z^2$, $D(z)(h) = z h$, $gf(z) = z$, $L = 1$.
- **Junk values:** Global `HasFDerivAt` / `HasGradientAt` avoids `fderiv` junk outside differentiability; nonnegativity of $L$ is forced whenever $D$ is nontrivial (and for $y = x$ both sides are $0$).
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{G : Type*}` | typing | Underlying vector space carrier in `abs_sub_tangent_le_of_lipschitz`. |
| `[NormedAddCommGroup G]` | typing | Normed additive group structure on `G`. |
| `[NormedSpace ℝ G]` | typing | Real normed space structure on `G`. |
| `{f : G → ℝ}` | ruled (plan.md section 7) | Scalar objective function in the `project-lemma` descent lemma. |
| `{D : G → StrongDual ℝ G}` | ruled (plan.md section 7) | Continuous linear derivative field. |
| `{L : ℝ}` | ruled (plan.md section 7) | Lipschitz constant for `D` or `gf`. |
| `(hD : ∀ z, HasFDerivAt f (D z) z)` | ruled (plan.md section 7) | Global Fréchet differentiability of `f` with derivative `D`. |
| `(hlip : ∀ z₁ z₂, \lVert D z₁ - D z₂ \rVert ≤ L * \lVert z₁ - z₂ \rVert)` | ruled (plan.md section 7) | $L$-Lipschitz continuity of `D`. |
| `(x y : G)` | ruled (plan.md section 7) | Expansion point `x` and evaluation point `y`. |
| `{E : Type*}` | typing | Underlying space carrier in `abs_sub_inner_le_of_lipschitz_gradient`. |
| `[NormedAddCommGroup E]` | typing | Normed additive group structure on `E`. |
| `[InnerProductSpace ℝ E]` | typing | Real inner product structure required for gradients. |
| `[CompleteSpace E]` | typing | Completeness of `E` needed for Riesz representation (`toDual`). |
| `{gf : E → E}` | ruled (plan.md section 7) | Gradient vector field of `f`. |
| `(hgrad : ∀ z, HasGradientAt f (gf z) z)` | ruled (plan.md section 7) | Global gradient differentiability of `f` with gradient `gf`. |
| `(hlip : ∀ z₁ z₂, \lVert gf z₁ - gf z₂ \rVert ≤ L * \lVert z₁ - z₂ \rVert)` | ruled (plan.md section 7) | $L$-Lipschitz continuity of `gf`. |
| `(x y : E)` | ruled (plan.md section 7) | Expansion point `x` and evaluation point `y`. |
