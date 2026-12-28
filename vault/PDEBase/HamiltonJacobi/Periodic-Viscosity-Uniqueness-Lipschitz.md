---
type: "theorem"
title: "Uniqueness of periodic viscosity solutions when one is Lipschitz"
summary: "Two continuous periodic viscosity solutions with the same initial datum coincide if one of them is spatially Lipschitz."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.periodic_viscosity_unique_of_lip_left"]
challenge: "Challenges.PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $d\in\mathbb N$, $T>0$ and let $H:\mathbb R^d\times\mathbb R^d\to\mathbb R$, $(x,p)\mapsto H(x,p)$, be $C^2$ with $H(x+k,p)=H(x,p)$ for all $k\in\mathbb Z^d$, $x,p\in\mathbb R^d$. (periodic in $x$ in the sense of [[Smooth-Periodic-Function]]). The gradient of a test function, a linear functional, is turned into a vector by the Riesz isomorphism, so that the equation is $\partial_t w+H(x,D_xw)=0$. Let $u,v:\mathbb R\times\mathbb R^d\to\mathbb R$ be continuous on $[0,T]\times\mathbb R^d$ and $\mathbb Z^d$-periodic in space, $u(t,x+k)=u(t,x)$ and $v(t,x+k)=v(t,x)$ for $t\in[0,T]$, $k\in\mathbb Z^d$.
Suppose $u$ and $v$ are [[Viscosity-Solution]]s of $\partial_tw+H(x,D_xw)=0$ on $(0,T)\times\mathbb R^d$ with $u(0,x)=v(0,x)$ for every $x$, and $C_L\ge0$ with $|u(t,x)-u(t,y)|\le C_L\|x-y\|$ for all $t\in[0,T]$ and $x,y$. Then $v(t,x)=u(t,x)$ for all $t\in[0,T]$ and $x\in\mathbb R^d$.

## Why it matters

It identifies the continuous periodic viscosity solution of the Cauchy problem whenever a spatially Lipschitz one is known, for instance one obtained by a method that preserves a Lipschitz bound, without any growth assumption on $H$.

## Proof idea

Compare $u$ as a subsolution with $v$ as a supersolution by [[Periodic-Viscosity-Comparison-Lipschitz-Subsolution]], and $v$ as a subsolution with the Lipschitz function $u$ as a supersolution by [[Periodic-Viscosity-Comparison-Lipschitz-Supersolution]].

## Fidelity

A project lemma; no printed source states it separately from the comparison, see arXiv:2612.09142. The Lean hypotheses are those above, with solutions meaning sub- and supersolution on $(0,T)\times\mathbb R^d$ for the library definition.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz`

**Lean:** `PDEBase.HamiltonJacobi.periodic_viscosity_unique_of_lip_left`, in `PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz`

```lean
PDEBase.HamiltonJacobi.periodic_viscosity_unique_of_lip_left {d : ℕ} {T : ℝ} (hT : 0 < T)
  {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
  (hH_per : ∀ (p : EuclideanSpace ℝ (Fin d)), AnalysisBase.Domains.IsPeriodic fun x => H x p)
  {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
  (hv_cont : ContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => u (t, x))
  (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => v (t, x))
  (hu_sol :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T)
      (fun x x_1 p => H x_1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) u)
  (hv_sol :
    PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioo 0 T)
      (fun x x_1 p => H x_1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) v)
  (hinit : ∀ (x : EuclideanSpace ℝ (Fin d)), u (0, x) = v (0, x)) {C_L : ℝ} (hCL : 0 ≤ C_L)
  (hu_lip :
    ∀ t ∈ Set.Icc 0 T, ∀ (x y : EuclideanSpace ℝ (Fin d)), |u (t, x) - u (t, y)| ≤ C_L * ‖x - y‖)
  (t : ℝ) : t ∈ Set.Icc 0 T → ∀ (x : EuclideanSpace ℝ (Fin d)), v (t, x) = u (t, x)
```

**Proof record:** [[Periodic-Viscosity-Uniqueness-Lipschitz.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Viscosity-Solution]]
<!-- generated:end -->
