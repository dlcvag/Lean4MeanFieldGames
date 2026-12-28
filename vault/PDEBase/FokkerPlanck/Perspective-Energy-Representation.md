---
type: "theorem"
title: "Density energies in mass coordinates"
summary: "For a smooth lift with m(X) X' = 1, the energy of a periodic density equals the integral of the volume perspective of X'."
tags: ["pde", "fokker-planck", "mass-coordinates", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.integral_comp_density_eq_integral_volumePerspective"]
challenge: "Challenges.PDEBase.FokkerPlanck.QuantileGeodesicConvexity"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $U,m,X:\mathbb R\to\mathbb R$ with $U$ continuous on $(0,\infty)$, $m$ continuous, $1$-periodic and positive, $X$ of class $C^1$ with $X(a+1)=X(a)+1$ for all $a$, and
$$m(X(a))\,X'(a)=1\quad\text{for all }a\in\mathbb R .$$
With the volume perspective $V_0(s)=s\,U(1/s)$,
$$\int_0^1U\bigl(m(x)\bigr)\,dx=\int_0^1V_0\bigl(X'(a)\bigr)\,da .$$

## Why it matters

It turns the Eulerian energy $\int U(m)$ into an energy of the specific volume $X'$ in mass coordinates, as produced by [[Periodic-Mass-Coordinates-Existence]], where convexity along linear interpolation of lifts can be studied ([[Volume-Perspective-Geodesic-Convexity]]).

## Proof idea

The change of variables $x=X(a)$ over one period gives $\int_0^1\phi(X(a))X'(a)\,da=\int_0^1\phi(x)\,dx$ for $1$-periodic continuous $\phi=U\circ m$. Since $m(X)=1/X'$, the integrand $U(m(X))X'$ equals $X'\,U(1/X')=V_0(X')$.

## Fidelity

No printed source states it: this is a project lemma. All hypotheses are printed above. $U\circ m$ is continuous because $m>0$ and $U$ is continuous on $(0,\infty)$, so both integrals are genuine Bochner integrals of continuous functions.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

**Lean:** `PDEBase.FokkerPlanck.integral_comp_density_eq_integral_volumePerspective`, in `PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

```lean
PDEBase.FokkerPlanck.integral_comp_density_eq_integral_volumePerspective {U m X : ℝ → ℝ}
  (hX : ContDiff ℝ 1 X) (hX_lift : ∀ (a : ℝ), X (a + 1) = X a + 1) (hm_cont : Continuous m)
  (hm_per : Function.Periodic m 1) (hm_pos : ∀ (x : ℝ), 0 < m x)
  (hjac : ∀ (a : ℝ), m (X a) * deriv X a = 1) (hU_cont : ContinuousOn U (Set.Ioi 0)) :
  ∫ (x : ℝ) in 0..1, U (m x) = ∫ (a : ℝ) in 0..1, (fun s => s * U (1 / s)) (deriv X a)
```

**Proof record:** [[Perspective-Energy-Representation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
