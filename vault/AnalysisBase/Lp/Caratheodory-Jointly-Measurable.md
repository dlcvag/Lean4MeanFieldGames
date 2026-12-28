---
type: "theorem"
title: "Joint measurability of Carathéodory functions"
summary: "Measurability in the base variable and continuity in the Euclidean variable imply joint measurability."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.caratheodory_jointly_measurable"]
challenge: "Challenges.AnalysisBase.Lp.CaratheodoryFunctions"
sources: ["Ekeland"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(X,\mathcal M)$ be a measurable space, let $m\in\mathbb N$, and let
$f:X\times\mathbb R^m\to\mathbb R$. Equip the Euclidean spaces with their usual
topologies and Borel $\sigma$-algebras. Suppose that $x\mapsto f(x,y)$ is measurable
for every $y\in\mathbb R^m$ and that $y\mapsto f(x,y)$ is continuous for every
$x\in X$. Then $f$ is measurable from
$(X\times\mathbb R^m,\mathcal M\otimes\mathcal B(\mathbb R^m))$ to
$(\mathbb R,\mathcal B(\mathbb R))$, where $\mathcal B$ denotes the Borel
$\sigma$-algebra.

## Why it matters

Joint measurability permits integration of nonlinear integrands in both variables.
For a measurable $u:X\to\mathbb R^m$, it also gives measurability of
$x\mapsto f(x,u(x))$ by composition with $x\mapsto(x,u(x))$.

## Proof idea

Apply Mathlib's theorem for a function continuous in its first variable and
measurable in its second variable, with the variables reversed. Compose with the
measurable coordinate swap to recover the original order.

## Fidelity

Related source: Ekeland–Temam, *Convex Analysis and Variational Problems*,
Chapter VIII, §1.3, Definition 1.2 and Proposition 1.1, printed p. 234
(PDF p. 249). Proposition 1.1 states that a Carathéodory function is a normal
integrand; it is not stated as the joint-measurability theorem above. The meaning
of normal integrand is given in Definition 1.1, printed p. 232: lower
semicontinuity in the second variable and agreement with a jointly Borel
measurable representative, both outside a null set of base points.

The source's standing setting is an open set $\Omega\subseteq\mathbb R^n$ with
Lebesgue measure (printed p. 231), a Borel parameter set $B\subseteq\mathbb R^p$,
and extended-real-valued functions. Its Carathéodory definition requires
continuity in the second variable only for almost every base point and
Lebesgue-measurability of every first-variable section. Here the base is any
measurable space, the parameter set is the whole finite-dimensional Euclidean
space, the values are real, and continuity holds at every base point. The
conclusion is measurability of the original function for the product
$\sigma$-algebra, with no change of representative. No measure or topology on
$X$ is assumed. The proof directly restates Mathlib's
`measurable_uncurry_of_continuous_of_measurable`, after swapping coordinates.
The signature uses no project-defined constants.

## References

- [@Ekeland, Definition 1.2 and Proposition 1.1, p. 234] variant: the book proves that a Carathéodory function on Omega x B is a normal integrand, where Omega is open in R^n with Lebesgue measure, B is Borel in R^p, values are extended real, sections are Lebesgue measurable, and parameter sections are continuous a.e. Ours uses any measurable base, the whole parameter space R^m, real values, and measurable/continuous sections at every point; it concludes joint measurability of f itself for the product sigma-algebra rather than agreement a.e. with a jointly Borel representative. Anchor: "is a normal integrand".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.CaratheodoryFunctions`

**Lean:** `AnalysisBase.Lp.caratheodory_jointly_measurable`, in `AnalysisBase.Lp.CaratheodoryFunctions`

```lean
AnalysisBase.Lp.caratheodory_jointly_measurable.{u_1} {X : Type u_1} [MeasurableSpace X] {m : ℕ}
  {f : X × EuclideanSpace ℝ (Fin m) → ℝ}
  (hmeas : ∀ (y : EuclideanSpace ℝ (Fin m)), Measurable fun x => f (x, y))
  (hcont : ∀ (x : X), Continuous fun y => f (x, y)) : Measurable f
```

**Proof record:** [[Caratheodory-Jointly-Measurable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
