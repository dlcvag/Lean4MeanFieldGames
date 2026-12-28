---
type: "theorem"
title: "Strict convexity or concavity of a quadratic function by the sign of its leading coefficient"
summary: "y ↦ ½p|y|² + b·y + g is strictly convex when p > 0 and strictly concave when p < 0."
tags: ["mfg", "linear-quadratic", "convexity", "project-lemma"]
aliases: []
lean: ["MFG.LinearQuadratic.quadratic_strict_convexity"]
challenge: "Challenges.MFG.LinearQuadratic.QuadraticHJBAnsatz"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $p,g\in\mathbb R$ and $b\in\mathbb R^d$ (Euclidean space), and $f(y)=\tfrac12p\|y\|^2+\langle b,y\rangle+g$. If $p>0$ then $f$ is strictly convex on $\mathbb R^d$; if $p<0$ then $f$ is strictly concave on $\mathbb R^d$.

## Why it matters

Applied to $V(t,\cdot)$ of [[Quadratic-HJB-Ansatz-Coefficient-ODEs]], it says the value function is strictly convex where $P(t)>0$ (for instance $\theta>0$ in [[Scalar-Riccati-Exists-Unique]]) and strictly concave where $P(t)<0$.

## Proof idea

For $s+r=1$, $s,r>0$, one has $f(sx+ry)=sf(x)+rf(y)-\tfrac12p\,sr\,\|x-y\|^2$, which is strictly below (resp. above) $sf(x)+rf(y)$ when $x\ne y$ and $p>0$ (resp. $p<0$).

## Fidelity

No printed source states it: it is a project lemma. No hypothesis on the dimension is needed; for $d=0$ the space has one point and strict convexity is vacuous. For $p=0$ the function is affine and neither conclusion is claimed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.LinearQuadratic.QuadraticHJBAnsatz`

**Lean:** `MFG.LinearQuadratic.quadratic_strict_convexity`, in `MFG.LinearQuadratic.QuadraticHJBAnsatz`

```lean
MFG.LinearQuadratic.quadratic_strict_convexity {d : ℕ} (p g : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
  (0 < p → StrictConvexOn ℝ Set.univ fun y => 1 / 2 * p * ‖y‖ ^ 2 + inner ℝ b y + g) ∧
    (p < 0 → StrictConcaveOn ℝ Set.univ fun y => 1 / 2 * p * ‖y‖ ^ 2 + inner ℝ b y + g)
```

**Proof record:** [[Quadratic-Strict-Convexity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
