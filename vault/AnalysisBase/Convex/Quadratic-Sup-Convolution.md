---
type: "definition"
title: "Quadratic sup-convolution and inf-convolution"
summary: "For a bounded u on R^n and eps > 0, the sup-convolution u^eps(x) = sup_y (u(y) - |y - x|^2/(2 eps)) and the inf-convolution u_eps(x) = inf_y (u(y) + |y - x|^2/(2 eps))."
tags: ["analysis", "convexity", "sup-convolution"]
aliases: []
lean: ["AnalysisBase.Convex.quadraticSupConvolution", "AnalysisBase.Convex.quadraticInfConvolution"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $u : \mathbb{R}^n \to \mathbb{R}$ and $\varepsilon \in \mathbb{R}$. For $x \in \mathbb{R}^n$ put
$$
S_x = \Bigl\{\, u(y) - \frac{|y - x|^2}{2\varepsilon} : y \in \mathbb{R}^n \Bigr\}, \qquad I_x = \Bigl\{\, u(y) + \frac{|y - x|^2}{2\varepsilon} : y \in \mathbb{R}^n \Bigr\},
$$
where $|y - x|^2/(2\varepsilon)$ is read as $0$ when $\varepsilon = 0$. The **sup-convolution** $u^\varepsilon(x)$ is the real number $\sup S_x$ when $S_x$ is bounded above, and $0$ when it is not; the **inf-convolution** $u_\varepsilon(x)$ is $\inf I_x$ when $I_x$ is bounded below, and $0$ when it is not.

When $u$ is bounded and $\varepsilon > 0$, $S_x$ is bounded above by $\sup u$ and $I_x$ is bounded below by $\inf u$, so
$$
u^\varepsilon(x) = \sup_{y \in \mathbb{R}^n} \Bigl( u(y) - \frac{|y - x|^2}{2\varepsilon} \Bigr), \qquad u_\varepsilon(x) = \inf_{y \in \mathbb{R}^n} \Bigl( u(y) + \frac{|y - x|^2}{2\varepsilon} \Bigr),
$$
the sup- and inf-convolutions of the book. Outside that case the two operations are the totalized ones just described, and are not convolutions in the book's sense.

## Why it matters

They are the standard regularizations of semicontinuous viscosity sub- and supersolutions, due to Jensen: $u^\varepsilon$ is semiconvex and Lipschitz, and stays a subsolution of a nearby equation ([[Quadratic-Sup-Convolution-Properties]], [[Sup-Convolution-Of-Viscosity-Subsolution]]).

## Behaviour

For bounded $u$ and $\varepsilon > 0$ the definitions are the book's, with $u_\varepsilon = -(-u)^\varepsilon$; $S_x$ is bounded above but not, in general, below (for $u = 0$ and $n \ge 1$ it is unbounded below), and $I_x$ is bounded below. Outside that range the fallback $0$ occurs exactly when the penalized set is unbounded in the relevant direction, not whenever $u$ is: for $n = 1$, $\varepsilon = 1$, $x = 0$, the unbounded $u(y) = y$ gives $u^1(0) = \sup_y (y - y^2/2) = 1/2$, a genuine supremum, while $u(y) = y^4$ makes $S_0$ unbounded above and $u^1(0) = 0$. For bounded $u$, $n \ge 1$ and $\varepsilon < 0$ the penalty has the wrong sign, $S_x$ is unbounded above and $u^\varepsilon = 0$. In dimension $n = 0$ the space has one point, the penalty vanishes, and both operations equal $u(0)$ for every $\varepsilon$. At $\varepsilon = 0$ the penalty is dropped, so $u^0(x) = \sup u$ when $u$ is bounded above. Every theorem about these operations assumes $\varepsilon > 0$ and $|u| \le M$, except the identity $u_\varepsilon = -(-u)^\varepsilon$ of [[Quadratic-Sup-Convolution-Properties]], which holds for the totalized operations with no hypothesis.

## Fidelity

Tran (2021), Definition F.1, `appendix-sup-convolution.tex`, lines 22–35. The definitions were moved unchanged from `AnalysisBase.Convex.QuadraticSupConvolution` to `AnalysisBase.Spec.Convex.QuadraticSupConvolution` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Differences: the book takes $u$ bounded and $\varepsilon > 0$ in the definition; the Lean definitions are total, and those conditions are hypotheses of the theorems. For bounded $u$ and $\varepsilon > 0$, the inf-convolution agrees with the extended-real [[Infimal-Convolution]] of $u$ with $|z|^2/(2\varepsilon)$ (`coe_quadraticInfConvolution_eq_infConvolution`).

Vacuity check: the fallback values are those described in Behaviour, where the penalized set is unbounded in the relevant direction or $\varepsilon = 0$; only the identity $u_\varepsilon = -(-u)^\varepsilon$ is stated where they can occur, and its note says so. No derivative or integral appears.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.quadraticSupConvolution`, in `AnalysisBase.Spec.Convex.QuadraticSupConvolution`

```lean
AnalysisBase.Convex.quadraticSupConvolution {n : ℕ} (ε : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
  (x : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
