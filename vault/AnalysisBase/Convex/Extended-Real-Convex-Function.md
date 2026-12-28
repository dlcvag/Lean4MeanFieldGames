---
type: "definition"
title: "Convexity of an extended-real function"
summary: "A function with values in the extended reals is convex if the convexity inequality holds whenever its right-hand side is defined."
tags: ["analysis", "convexity"]
aliases: []
lean: ["AnalysisBase.Convex.ERealConvex"]
sources: ["Ekeland"]
authored_by: ["claude"]
---
## Statement

Let $E$ be a real vector space and $F : E \to [-\infty, +\infty]$. Then $F$ is **convex** if for all $u, v \in E$ and $t \in [0, 1]$ such that $F(u)$ and $F(v)$ are not the two opposite infinities,
$$
F(tu + (1 - t)v) \le t\,F(u) + (1 - t)\,F(v).
$$
The function need not be proper: it may take the value $-\infty$.

## Why it matters

It is the notion of convexity for functions that may take both infinite values, which the characterization of the Legendre transform needs, since its class [[Legendre-Characterization-Class]] contains the constant $-\infty$ and functions equal to $+\infty$ off a point.

## Behaviour

When $F(u)$ and $F(v)$ are opposite infinities the inequality isn't asked, because its right-hand side is undefined. Otherwise the products are those of extended reals, with $0 \cdot (\pm\infty) = 0$, so at $t = 0$ and $t = 1$ the inequality is an identity. A convex function with values in $\mathbb{R}$ is convex in this sense, and so are the constants $+\infty$ and $-\infty$ and the indicator of a convex set. A function taking $-\infty$ at one point and $+\infty$ at a second point is not excluded, since the inequality at those two points isn't asked.

## Fidelity

Ekeland and Témam, *Convex Analysis and Variational Problems*, Chapter I, Section 2.1, Definition 2.1, equation (2.1). The definition was moved unchanged from `AnalysisBase.Convex.ExtendedRealConvexity` to `AnalysisBase.Spec.Convex.Basic` on 11 December 2026 (`docs/SPEC_CHANGES.md`), so that the class of Appendix C of Tran (2021) can be specification.

Differences: Ekeland and Témam state the inequality for $t \in (0, 1)$; the Lean also allows $t = 0$ and $t = 1$, where it holds trivially (multiplication on `EReal` sends $0 \cdot (\pm\infty)$ to $0$). The products $t\,F(u)$ are in `EReal`, with $t$ cast from $\mathbb{R}$.

Vacuity check: satisfiable (every constant) and not always true ($F(x) = -x^2$ on $\mathbb{R}$ fails at $u = -1$, $v = 1$, $t = 1/2$). No derivative, integral or division appears; the only junk would be the undefined sum $(+\infty) + (-\infty)$, which the two hypotheses exclude.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.ERealConvex`, in `AnalysisBase.Spec.Convex.Basic`

```lean
AnalysisBase.Convex.ERealConvex.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (F : E → EReal) :
  Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
