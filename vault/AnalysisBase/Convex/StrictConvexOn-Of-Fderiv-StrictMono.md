---
type: "theorem"
title: "Strict convexity from strict monotonicity of the Fréchet derivative"
summary: "A function on a convex subset of a real normed space whose Fréchet derivative is strictly monotone is strictly convex."
tags: ["analysis", "convexity", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.strictConvexOn_of_fderiv_strictMono"]
challenge: "Challenges.AnalysisBase.Convex.StrictMonotoneGradient"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed vector space, let $s \subseteq E$ be convex, let $f : E \to \mathbb{R}$, and let $df : E \to E^*$ be such that $f$ has Fréchet derivative $df(x)$ at every $x \in s$. If
$$
\bigl(df(x) - df(y)\bigr)(x - y) > 0
$$
for all $x, y \in s$ with $x \neq y$, then $f$ is strictly convex on $s$.

## Why it matters

Provides a first-order criterion for strict convexity of differentiable functionals on Banach spaces, complementing the converse direction `fderiv_strictMono_of_strictConvexOn`.

## Proof idea

For distinct $x, y \in s$, restrict $f$ to $\gamma(t) = y + t(x - y)$ on $[0, 1]$. Strict monotonicity of $df$ implies that $g'(t) = df(\gamma(t))(x - y)$ is strictly increasing on $(0, 1)$, so `StrictMonoOn.strictConvexOn_of_deriv` yields strict convexity of $g$ on $[0, 1]$, and hence the strict convexity inequality for $f$ at $x$ and $y$.

## Fidelity

No source prints this statement; it is a project lemma, the converse of [[Fderiv-StrictMono-Of-StrictConvexOn]]. Ekeland and Témam (1999), Chapter I, §5.2, print two neighbouring results for a Gâteaux-differentiable function $F$ on a convex subset $\mathcal{A}$ of a real locally convex space $V$ (Definition I.5.2, printed p. 23): Proposition I.5.4 (printed pp. 24–25), whose strict part says that $F$ is strictly convex over $\mathcal{A}$ exactly when $F(v) > F(u) + \langle F'(u), v - u \rangle$ for all $u \neq v$ in $\mathcal{A}$ ((5.14) $\Leftrightarrow$ (5.15)), and Proposition I.5.5 (printed pp. 25–26), which says that $F$ is convex exactly when $F'$ is monotone (5.20). Neither says that strict monotonicity of the derivative gives strict convexity. The statement follows by the argument printed for the converse half of Proposition I.5.5, with strict inequalities: along a segment, $\phi(\lambda) = F(u + \lambda(v - u))$ has the strictly increasing derivative $\phi'(\lambda) = \langle F'(u + \lambda(v - u)), v - u \rangle$, so $\phi$ is strictly convex on $[0, 1]$.

The source assumes only a Gâteaux differential. This note assumes more: a Fréchet derivative at every point of $s$, on a real normed space. A Fréchet derivative is a Gâteaux derivative, so the hypothesis is stronger than the source's setting, and the note makes no claim for a function that is only Gâteaux differentiable. The Lean statement takes explicit `HasFDerivAt` witnesses `df x` at every $x \in s$, not the totalized `fderiv`.

Vacuity check: `HasFDerivAt f (df x) x` for all $x \in s$ rules out totalized `fderiv` defaults; any strictly convex $C^1$ function on a convex set satisfies all hypotheses.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.StrictMonotoneGradient`

**Lean:** `AnalysisBase.Convex.strictConvexOn_of_fderiv_strictMono`, in `AnalysisBase.Convex.StrictMonotoneGradient`

```lean
AnalysisBase.Convex.strictConvexOn_of_fderiv_strictMono.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {df : E → E →L[ℝ] ℝ}
  (hf : ∀ x ∈ s, HasFDerivAt f (df x) x)
  (hmono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < (df x - df y) (x - y)) : StrictConvexOn ℝ s f
```

**Proof record:** [[StrictConvexOn-Of-Fderiv-StrictMono.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
