---
type: "theorem"
title: "Measurable infima and minimizing selections for Carathéodory functions"
summary: "Minimizing a Carathéodory function over a fixed nonempty compact Euclidean set gives a measurable value function and a measurable minimizer."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.caratheodory_infimum_measurable"]
challenge: "Challenges.AnalysisBase.Lp.CaratheodoryFunctions"
sources: ["Ekeland"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(X,\mathcal M)$ be a measurable space, let $m\in\mathbb N$, and let
$f:X\times\mathbb R^m\to\mathbb R$. Equip the Euclidean spaces with their usual
topologies and Borel $\sigma$-algebras. Suppose that $x\mapsto f(x,y)$ is
measurable for every $y\in\mathbb R^m$ and that $y\mapsto f(x,y)$ is continuous
for every $x\in X$. Let $C\subseteq\mathbb R^m$ be nonempty and compact.
Then the real-valued function
$$
v(x)=\inf_{y\in C} f(x,y)
$$
is measurable, and there exists a measurable function $u:X\to\mathbb R^m$
such that, for every $x\in X$,
$$
u(x)\in C,\qquad f(x,u(x))=v(x),\qquad
f(x,u(x))\le f(x,y)\quad\hbox{for every }y\in C.
$$

## Why it matters

Optimization of a nonlinear integrand must preserve measurability of both its
value and a chosen optimizer. This result supplies both for a fixed compact
control set, so a pointwise minimization can be used inside integral and
variational arguments.

## Proof idea

Continuity reduces each compact-set infimum to an infimum over a countable dense
subset, which is measurable. For the selection, cover $C$ by closed balls with
centers in a fixed dense sequence and radii tending geometrically to zero.
Measurably choose the first ball whose intersection with $C$ still attains the
global minimum, keeping successive centers geometrically close. The centers
form a measurable Cauchy sequence. Its limit lies in $C$, is measurable, and
attains the minimum by continuity.

## Fidelity

Source: Ekeland–Temam, *Convex Analysis and Variational Problems*, Chapter VIII,
§1.4, Theorem 1.2 and its following consequence, printed pp. 236–237
(PDF pp. 251–252). The source assumes a normal
integrand on $\Omega\times B$ and a fixed compact set $B\subseteq\mathbb R^p$;
it does not state a theorem for a varying feasible multifunction. The theorem
gives a measurable minimizing function; immediately after its proof, on
printed p. 237, the source explicitly deduces measurability of the minimum.
Its standing domain $\Omega$ is open in $\mathbb R^n$ with Lebesgue measure
(printed p. 231), and its values may be extended real.

Here the base is an arbitrary measurable space, the values are real, and $C$ is
explicitly nonempty. The function is defined on all of $X\times\mathbb R^m$,
and every second-variable section is continuous on all of $\mathbb R^m$, not
merely lower semicontinuous on the compact feasible set. Definition 1.1 of a
normal integrand (printed p. 232) uses lower semicontinuity and agreement with a
Borel representative only almost everywhere in the base variable. Lean uses
the original function and pointwise hypotheses and conclusions at every
$x\in X$, without a measure, an exceptional set, or a representative change.
The source also prints the minimizing equality for all $x\in\Omega$, although
its normal-integrand definition allows exceptional base points and earlier
normal-integrand arguments change representatives; that representative issue
is absent from the formal statement.

Lean's real infimum is indexed by the subtype of points in $C$. Nonemptiness,
compactness, and continuity make it a finite attained minimum, so no default
value for an empty or unbounded-below real infimum enters this result. The final
inequality in the Lean conclusion states the minimizing property explicitly.
The signature uses no project-defined constants.

## References

- [@Ekeland, Theorem 1.2 and the unnumbered consequence following its proof, pp. 236-237] variant: the book gives a measurable minimizer for a normal integrand on an open set Omega in R^n with Lebesgue measure and a compact parameter set B in R^p, and then deduces measurability of the minimum value. Its values are extended real and its normality hypotheses hold only a.e. in the base. Ours uses an arbitrary measurable base, a real-valued function on X x R^m with measurable sections and continuous parameter sections at every point, and a nonempty compact C; measurability and minimization concern the original function at every base point. Anchor: "Let B be a compact subset".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.CaratheodoryFunctions`

**Lean:** `AnalysisBase.Lp.caratheodory_infimum_measurable`, in `AnalysisBase.Lp.CaratheodoryFunctions`

```lean
AnalysisBase.Lp.caratheodory_infimum_measurable.{u_1} {X : Type u_1} [MeasurableSpace X] {m : ℕ}
  {f : X × EuclideanSpace ℝ (Fin m) → ℝ}
  (hmeas : ∀ (y : EuclideanSpace ℝ (Fin m)), Measurable fun x => f (x, y))
  (hcont : ∀ (x : X), Continuous fun y => f (x, y)) {C : Set (EuclideanSpace ℝ (Fin m))}
  (hC : IsCompact C) (hCne : C.Nonempty) :
  (Measurable fun x => ⨅ y, f (x, ↑y)) ∧
    ∃ u,
      Measurable u ∧
        (∀ (x : X), u x ∈ C) ∧
          (∀ (x : X), f (x, u x) = ⨅ y, f (x, ↑y)) ∧ ∀ (x : X), ∀ y ∈ C, f (x, u x) ≤ f (x, y)
```

**Proof record:** [[Caratheodory-Infimum-Measurable.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
