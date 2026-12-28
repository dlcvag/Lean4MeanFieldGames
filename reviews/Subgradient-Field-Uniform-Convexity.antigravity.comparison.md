Verdict: PASS

## Source reconstruction (`project-lemma`)

`Subgradient-Field-Uniform-Convexity` (`vault/AnalysisBase/Convex/Subgradient-Field-Uniform-Convexity.md`) carries `sources: []` and the tag `project-lemma`. Its `## Fidelity` section states plainly that it is a project lemma with no printed source (`plan.md` section 7, 22 November 2026 ruling).

## Proof sketch

1. **General subgradient midpoint inequality (`uniform_convex_of_subgradient`):** Set $z = a \cdot z_1 + b \cdot z_2$ with $a, b \ge 0$ and $a + b = 1$. Since $b = 1 - a$, we have $z_1 - z = b \cdot (z_1 - z_2)$ and $z_2 - z = (-a) \cdot (z_1 - z_2)$. Multiply `hsub z z₁` by $a \ge 0$ and `hsub z z₂` by $b \ge 0$ and add:
   - By linearity of $g(z)$, $a\, g(z)(z_1 - z) + b\, g(z)(z_2 - z) = g(z)\bigl((ab - ba) \cdot (z_1 - z_2)\bigr) = 0$.
   - Using full real homogeneity `hQ` at $s = b$ and $s = -a$ (including the negative scalar $-a$),
     $$a Q(z_1 - z) + b Q(z_2 - z) = (a b^2 + b (-a)^2) Q(z_1 - z_2) = ab(b + a) Q(z_1 - z_2) = ab Q(z_1 - z_2).$$
   Thus $f(a \cdot z_1 + b \cdot z_2) + \frac{c}{2} a b Q(z_1 - z_2) \le a f(z_1) + b f(z_2)$.
2. **Convexity from linear subgradient field (`convexOn_of_subgradient`):** Apply `uniform_convex_of_subgradient` with $c = 0$ and $Q = 0$ on the convex set `Set.univ`.
3. **Product second-coordinate strong convexity (`uniform_convex_snd_of_strongMonotone`):** By `tangent_quad_le_of_strongMonotone_snd`, `L` satisfies the quadratic subgradient inequality with $g(z) = (D(z) : E \times F \to_{\mathbb{R}} \mathbb{R})$ and $Q(w) = \lVert w.2 \rVert^2$ (which satisfies `Q (s • w) = s ^ 2 * Q w` for all $s \in \mathbb{R}$). Applying `uniform_convex_of_subgradient` yields the claim.

## Statement comparison (note vs. Lean challenge)

- **Note (`vault/AnalysisBase/Convex/Subgradient-Field-Uniform-Convexity.md`):** States the two-point uniform convexity inequality from a $Q$-quadratic subgradient field, the convexity corollary when $c = 0$, and the product second-coordinate specialization under derivative strong monotonicity.
- **Challenge (`Challenges/AnalysisBase/Convex/GradientQuadraticBounds.lean:42-52,82-87`):** Declares `uniform_convex_of_subgradient`, `convexOn_of_subgradient`, and `uniform_convex_snd_of_strongMonotone`.
- **Match:** Exact correspondence across all three declarations.

## Vacuity, junk values, and coherence

- **Non-vacuity:** Witness $G = \mathbb{R}$, $f(x) = x^2$, $g(x)(h) = 2xh$, $c = 2$, $Q(w) = w^2$; also $E = F = \mathbb{R}$, $L(u, v) = v^2$, $c = 2$.
- **Junk values:** Global `HasFDerivAt` avoids `fderiv` junk values, and full real homogeneity in `hQ` cleanly covers $-a \le 0$.
- **Coherence:** No coherence warnings reported.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{G : Type*}` | typing | Normed space carrier in `uniform_convex_of_subgradient` and `convexOn_of_subgradient`. |
| `[NormedAddCommGroup G]` | typing | Normed additive group structure on `G`. |
| `[NormedSpace ℝ G]` | typing | Real normed vector space structure on `G`. |
| `{f : G → ℝ}` | ruled (plan.md section 7) | Scalar objective function in subgradient theorems. |
| `{g : G → G →ₗ[ℝ] ℝ}` | ruled (plan.md section 7) | Linear subgradient functional field in `uniform_convex_of_subgradient` and `convexOn_of_subgradient`. |
| `{c : ℝ}` | ruled (plan.md section 7) | Quadratic modulus in `uniform_convex_of_subgradient`. |
| `{Q : G → ℝ}` | ruled (plan.md section 7) | Homogeneous degree-2 functional in `uniform_convex_of_subgradient`. |
| `(hQ : ∀ (s : ℝ) (w : G), Q (s • w) = s ^ 2 * Q w)` | ruled (plan.md section 7) | Full real homogeneity of degree 2 needed for both `b` and `-a`. |
| `(hsub : ∀ z w, f z + g z (w - z) + c / 2 * Q (w - z) ≤ f w)` | ruled (plan.md section 7) | Quadratic subgradient lower bound in `uniform_convex_of_subgradient`. |
| `(hsub : ∀ z w, f z + g z (w - z) ≤ f w)` | ruled (plan.md section 7) | Linear subgradient lower bound in `convexOn_of_subgradient`. |
| `{a b : ℝ}` | ruled (plan.md section 7) | Convex combination weights in `uniform_convex_of_subgradient`. |
| `(ha : 0 ≤ a)` | ruled (plan.md section 7) | Nonnegativity of first weight. |
| `(hb : 0 ≤ b)` | ruled (plan.md section 7) | Nonnegativity of second weight. |
| `(hab : a + b = 1)` | ruled (plan.md section 7) | Partition-of-unity weight normalization. |
| `(z₁ z₂ : G)` | ruled (plan.md section 7) | Segment endpoints in `G`. |
| `{E F : Type*}` | typing | Product factor carriers in `uniform_convex_snd_of_strongMonotone`. |
| `[NormedAddCommGroup E]` | typing | Normed additive group structure on `E`. |
| `[NormedSpace ℝ E]` | typing | Real normed space structure on `E`. |
| `[NormedAddCommGroup F]` | typing | Normed additive group structure on `F`. |
| `[NormedSpace ℝ F]` | typing | Real normed space structure on `F`. |
| `{L : E × F → ℝ}` | ruled (plan.md section 7) | Product objective function in `uniform_convex_snd_of_strongMonotone`. |
| `{D : E × F → StrongDual ℝ (E × F)}` | ruled (plan.md section 7) | Fréchet derivative field of `L`. |
| `{c : ℝ}` | ruled (plan.md section 7) | Second-coordinate strong monotonicity constant. |
| `(hD : ∀ z, HasFDerivAt L (D z) z)` | ruled (plan.md section 7) | Global Fréchet differentiability of `L`. |
| `(hmono : ∀ z₁ z₂ : E × F, c * \lVert z₁.2 - z₂.2 \rVert ^ 2 ≤ (D z₁ - D z₂) (z₁ - z₂))` | ruled (plan.md section 7) | Second-coordinate strong monotonicity of `D`. |
| `{a b : ℝ}` | ruled (plan.md section 7) | Convex combination weights in `uniform_convex_snd_of_strongMonotone`. |
| `(ha : 0 ≤ a)` | ruled (plan.md section 7) | Nonnegativity of first weight in product theorem. |
| `(hb : 0 ≤ b)` | ruled (plan.md section 7) | Nonnegativity of second weight in product theorem. |
| `(hab : a + b = 1)` | ruled (plan.md section 7) | Weight normalization in product theorem. |
| `(z₁ z₂ : E × F)` | ruled (plan.md section 7) | Segment endpoints in `E × F`. |
