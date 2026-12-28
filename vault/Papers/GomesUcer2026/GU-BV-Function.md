---
type: "definition"
title: "Bounded variation on the cylinder, with traces"
summary: "A function in L^1 with an L^1 spatial gradient, a finite time-derivative measure, and interior traces, tied together by Green's identity."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Cylinder.IsBVCylinder", "TimeDependentMFGChallenge.Cylinder.IsBVCylinder.mk", "TimeDependentMFGChallenge.Cylinder.IsInitialTrace"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

Let $T \in \mathbb{R}$, let $u$ be a [[GU-Cylinder|space-time field]], $Du$ a space-time gradient field, $\nu$ a finite signed measure on $\mathbb{R}\times\mathbb{R}^d$, and $u_0, u_T^{\rm tr} : \mathbb{R}^d \to \mathbb{R}$ fields. Write $Q$ for the [[GU-Cylinder|cylinder]], and $\int f\,d\nu$ for the [[GU-Signed-Integral|signed integral]]. The tuple $(u, Du, \nu, u_0, u_T^{\rm tr})$ is a **bounded-variation datum on $Q$** if:
- $u \in L^1(Q)$, and each component $Du_i \in L^1(Q)$;
- (weak gradient) for every [[GU-Test-Function|test function]] $\varphi$ and every $i$,
$$\int_Q Du_i\,\varphi\,dz = -\int_Q u\,\partial_{x_i}\varphi\,dz;$$
- ($\nu$ lives on the open cylinder) $\nu(A) = 0$ for every measurable $A$ disjoint from $Q$;
- $u_0$ and $u_T^{\rm tr}$ are integrable on the [[GU-Unit-Cube|unit cube]];
- (Green's identity) for every test function $\varphi$,
$$
\int_Q u\,\varphi_t\,dz = -\int \varphi\,d\nu + \int_{[0,1)^d} u_T^{\rm tr}(x)\,\varphi(T,x)\,dx - \int_{[0,1)^d} u_0(x)\,\varphi(0,x)\,dx .
$$

When $T>0$, as in [[GU-Problem-Setting]], $Du$ is then the weak spatial gradient of $u$, $\nu$ is its time derivative $u_t$, and $u_0$, $u_T^{\rm tr}$ are its interior traces $u(0,\cdot)$, $u(T,\cdot)$. The definition itself does not ask $T>0$: when $T=0$ the cylinder is empty, and every constant $u_0=u_T^{\rm tr}=c$ satisfies the conditions with $u=0$, so these are then not traces in any sense. Say that $u_0$ is an **initial trace** of $u$ if there exist $Du$, $\nu$ and $u_T^{\rm tr}$ such that $(u,Du,\nu,u_0,u_T^{\rm tr})$ is a bounded-variation datum.

## Why it matters

It is the meaning of "$u \in BV(Q)$ with $Du \in L^1$" in the solution concepts [[GU-MFG-Solution]] and [[GU-VI-Solution]], and of the traces $u(0,\cdot)$ and $u(T,\cdot)$ that appear in their conditions.

## Fidelity

The paper (`main.tex`, l. 509–525) says $u \in BV(Q)$, that the spatial derivative is an $L^1$ density $Du$, that $du_t$ is a measure, and that the values at $t=0$ and $t=T$ are interior traces. It gives no integration-by-parts characterization. The Lean statement is a choice of formalization, recorded in `docs/drafts/GomesUcer2026/DESIGN.md` (choices 3 and 4):

- **Witnesses.** $Du$, $\nu$, $u_0$, $u_T^{\rm tr}$ are arguments, not existentials. Given $u$ and $T>0$, they are unique up to null sets, because Green's identity is tested against functions that do not vanish at $t=0$ and $t=T$. For $u \in BV(Q)$ the interior traces are exactly the $L^1$ functions making the identity hold.
- **Traces without a trace operator.** The traces are defined by Green's identity, not as limits.
- **Positive horizon.** The paper fixes $T>0$ (Problem 1, l. 200–217). The definition takes any real $T$, and the trace interpretation and uniqueness above hold only for $T>0$; at $T=0$ the conditions hold for $u=Du=0$, $\nu=0$ and any constant $u_0=u_T^{\rm tr}$. Every use is under [[GU-Problem-Setting]], which assumes $T>0$.
- **Finite measure.** A Mathlib `SignedMeasure` is finite, so $u_t$ is a finite measure, as for $u \in BV$. It is required to vanish on sets disjoint from $Q$, hence it is carried by the open cylinder, and its Jordan parts are too.
- **$u$ and $Du$ are functions, not classes.** Only their values on $Q$ matter.
- **Periodic tests on a non-periodic $u$.** The function $u$ is not assumed periodic, but all tests are, so the weak-gradient identity also forces matching values across the faces of the cube, as in the torus.
- **Integrals.** All integrals are of integrable functions: $u$, $Du_i$ are in $L^1(Q)$ and test functions and their derivatives are bounded on the closed cylinder, and the traces are in $L^1$ of the cube.

**Point for the author.** The Lean takes the definition of $BV(Q)$ with $Du\in L^1$ to be: $u\in L^1$, an $L^1$ weak spatial gradient, a finite time-derivative measure, and traces through Green's identity. Is this the intended meaning of "$u\in BV(Q)$" and of "interior trace" at l. 509–525?

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Cylinder.IsBVCylinder`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Cylinder.IsBVCylinder {d : ℕ} (T : ℝ)
  (u : TimeDependentMFGChallenge.STField d) (Du : TimeDependentMFGChallenge.STGradient d)
  (ν : MeasureTheory.SignedMeasure (TimeDependentMFGChallenge.SpaceTime d))
  (u0 uEnd : TimeDependentMFGChallenge.Field d) : Prop
```

## Lean dependencies

- [[GU-Cylinder]]
- [[GU-Signed-Integral]]
- [[GU-Test-Function]]
- [[GU-Unit-Cube]]
<!-- generated:end -->
