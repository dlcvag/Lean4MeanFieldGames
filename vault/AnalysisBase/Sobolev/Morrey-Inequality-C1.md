---
type: "theorem"
title: "Morrey's inequality for $C^1$ functions"
summary: "For finite p greater than the dimension, the derivative controls Hölder oscillation and the function and derivative control the uniform bound."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.morrey_inequality_c1"]
challenge: "Challenges.AnalysisBase.Sobolev.MorreyC1"
sources: ["evansPartialDifferentialEquations2010", "evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n\ge 0$ be an integer, let $p$ be a real number with $n < p < \infty$, and put
$\gamma=1-n/p$. There is a constant $C=C(n,p)>0$ such that every function
$u:\mathbb R^n\to\mathbb R$ of class $C^1$ satisfies both
$$
\lvert u(x)-u(y)\rvert\le C\|x-y\|^\gamma\|Du\|_{L^p(\mathbb R^n)}
\qquad (x,y\in\mathbb R^n)
$$
and
$$
\sup_{x\in\mathbb R^n}|u(x)|
\le C\bigl(\|u\|_{L^p(\mathbb R^n)}+\|Du\|_{L^p(\mathbb R^n)}\bigr).
$$
The space carries its Euclidean norm and Lebesgue measure. The norm $\|Du(x)\|$
is the operator norm of the Fréchet derivative, equivalently the Euclidean norm of
the gradient, and
$$
\|f\|_{L^p(\mathbb R^n)}
=\left(\int_{\mathbb R^n}\|f(z)\|^p\,dz\right)^{1/p}\in[0,\infty].
$$
Both inequalities and the supremum are interpreted in $[0,\infty]$, with
$0\cdot\infty=0$; no finiteness of either $L^p$ quantity is assumed. Dimension zero
is included, in which case $p>0$ and $\gamma=1$.

## Why it matters

When the derivative has finite $L^p$ norm, this controls the Hölder oscillation of
$u$. If $u$ also has finite $L^p$ norm, it gives a global uniform bound. These are the
classical smooth estimates behind the supercritical Sobolev embedding.

## Proof idea

Apply [[Ball-Average-Potential-Estimate-C1]] and Hölder's inequality. The condition
$p>n$ gives the required conjugate integrability of the radial kernel and the
factor $r^{1-n/p}$. For two distinct points, compare their oscillations through a
ball around their midpoint contained in both radius-$\|x-y\|$ balls. For the uniform
bound, compare a value to the average on its unit ball and bound the average by the
global $L^p$ norm. Choose one constant for both bounds. The proof handles the
singleton space in dimension zero separately.

## Fidelity

Evans, *Partial Differential Equations*, second edition, §5.6.2, Theorem 4, printed
p. 280, states the combined Hölder-norm estimate for $C^1(\mathbb R^n)$ functions
and $n<p\le\infty$. Its proof gives the uniform estimate (23) on printed p. 282
and the homogeneous oscillation estimate on printed p. 283. Lean separates those
two estimates, uses the same positive constant for both, and restricts to finite
$p$. It expresses the right side of the uniform estimate as the sum of the
function and derivative $L^p$ quantities rather than using a Sobolev-space norm.

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
§4.5.3, Theorem 4.10, printed p. 167, gives a related local oscillation estimate
for Sobolev functions and the existence of a Hölder-continuous representative.
It does not state the global uniform bound above. The formal statement here
concerns globally $C^1$ real-valued functions and holds at every point, rather
than almost everywhere or after choosing a representative of a Sobolev class.

Lean uses `p : ℝ≥0∞` with `n < p` and `p ≠ ⊤`, and sets the real exponent to
`1 - (n : ℝ) / p.toReal`. Its `eLpNorm` quantities may be infinite, and its
pointwise supremum is an extended supremum, not an essential supremum. No
`MemLp` hypothesis is imposed, so the finite Hölder and uniform bounds require
the corresponding finite norms. The derivative is `fderiv ℝ u`, with the
Euclidean operator norm; `ContDiff ℝ 1 u` rules out an undefined derivative.
Dimension zero is also covered: it is a singleton, and the allowed exponents
include $0<p<1$, where the displayed $L^p$ expression is only a quasi-norm.
No project-specific definition occurs in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.MorreyC1`

**Lean:** `AnalysisBase.Sobolev.morrey_inequality_c1`, in `AnalysisBase.Sobolev.MorreyC1`

```lean
AnalysisBase.Sobolev.morrey_inequality_c1 {n : ℕ} {p : ENNReal} (hp : ↑n < p) (hp_top : p ≠ ⊤) :
  have γ := 1 - ↑n / p.toReal;
  ∃ C,
    0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContDiff ℝ 1 u →
          (∀ (x y : EuclideanSpace ℝ (Fin n)),
              ‖u x - u y‖ₑ ≤
                ENNReal.ofReal C * ‖x - y‖ₑ ^ γ *
                  MeasureTheory.eLpNorm (fderiv ℝ u) p MeasureTheory.volume) ∧
            ⨆ x, ‖u x‖ₑ ≤
              ENNReal.ofReal C *
                (MeasureTheory.eLpNorm u p MeasureTheory.volume +
                  MeasureTheory.eLpNorm (fderiv ℝ u) p MeasureTheory.volume)
```

**Proof record:** [[Morrey-Inequality-C1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
