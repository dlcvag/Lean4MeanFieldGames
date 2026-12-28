---
type: "theorem"
title: "Comparison for periodic viscosity solutions with a Lipschitz supersolution"
summary: "The comparison of periodic viscosity solutions also holds when the supersolution, rather than the subsolution, is spatially Lipschitz."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_right"]
challenge: "Challenges.PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $d\in\mathbb N$, $T>0$ and let $H:\mathbb R^d\times\mathbb R^d\to\mathbb R$, $(x,p)\mapsto H(x,p)$, be $C^2$ with $H(x+k,p)=H(x,p)$ for all $k\in\mathbb Z^d$, $x,p\in\mathbb R^d$. (periodic in $x$ in the sense of [[Smooth-Periodic-Function]]). The gradient of a test function, a linear functional, is turned into a vector by the Riesz isomorphism, so that the equation is $\partial_t w+H(x,D_xw)=0$. Let $u,v:\mathbb R\times\mathbb R^d\to\mathbb R$ be continuous on $[0,T]\times\mathbb R^d$ and $\mathbb Z^d$-periodic in space, $u(t,x+k)=u(t,x)$ and $v(t,x+k)=v(t,x)$ for $t\in[0,T]$, $k\in\mathbb Z^d$.
Suppose $u$ is a [[Viscosity-Subsolution]] and $v$ a [[Viscosity-Supersolution]] of $\partial_tw+H(x,D_xw)=0$ on $(0,T)\times\mathbb R^d$, with $u(0,x)\le v(0,x)$ for every $x$. Suppose also that $C_L\ge0$ and $|v(t,x)-v(t,y)|\le C_L\|x-y\|$ for all $t\in[0,T]$ and $x,y$. Then $u(t,x)\le v(t,x)$ for all $t\in[0,T]$ and $x\in\mathbb R^d$.

## Why it matters

It is the mirror of [[Periodic-Viscosity-Comparison-Lipschitz-Subsolution]], needed for uniqueness when only one of two solutions is known to be Lipschitz, see [[Periodic-Viscosity-Uniqueness-Lipschitz]].

## Proof idea

Negation: $-v$ is a viscosity subsolution and $-u$ a viscosity supersolution of $\partial_tw+H'(x,D_xw)=0$ with $H'(x,p)=-H(x,-p)$, which is again $C^2$ and periodic, and $-v$ is spatially $C_L$-Lipschitz. Apply [[Periodic-Viscosity-Comparison-Lipschitz-Subsolution]] to $(-v,-u)$.

## Fidelity

A project lemma; no printed source states this form separately, it is the negation corollary in the same section of arXiv:2612.09142. The Lean statement has the hypotheses printed above.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz`

**Lean:** `PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_right`, in `PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz`

```lean
PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_right {d : ℕ} {T : ℝ} (hT : 0 < T)
  {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
  (hH_per : ∀ (p : EuclideanSpace ℝ (Fin d)), AnalysisBase.Domains.IsPeriodic fun x => H x p)
  {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
  (hv_cont : ContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
  (hu_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => u (t, x))
  (hv_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic fun x => v (t, x))
  (hu_sub :
    PDEBase.HamiltonJacobi.IsViscositySubsolution (Set.Ioo 0 T)
      (fun x x_1 p => H x_1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) u)
  (hv_sup :
    PDEBase.HamiltonJacobi.IsViscositySupersolution (Set.Ioo 0 T)
      (fun x x_1 p => H x_1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm p)) v)
  (hinit : ∀ (x : EuclideanSpace ℝ (Fin d)), u (0, x) ≤ v (0, x)) {C_L : ℝ} (hCL : 0 ≤ C_L)
  (hv_lip :
    ∀ t ∈ Set.Icc 0 T, ∀ (x y : EuclideanSpace ℝ (Fin d)), |v (t, x) - v (t, y)| ≤ C_L * ‖x - y‖)
  (t : ℝ) : t ∈ Set.Icc 0 T → ∀ (x : EuclideanSpace ℝ (Fin d)), u (t, x) ≤ v (t, x)
```

**Proof record:** [[Periodic-Viscosity-Comparison-Lipschitz-Supersolution.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
