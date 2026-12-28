---
type: "theorem"
title: "Comparison for periodic viscosity solutions with a Lipschitz subsolution"
summary: "For a C2 periodic Hamiltonian with no growth condition, a spatially Lipschitz periodic viscosity subsolution lies below a periodic supersolution that dominates it at time zero."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_left"]
challenge: "Challenges.PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz"
task: "PERIODIC-HJ-VISCOSITY-COMPARISON-LIPSCHITZ"
sources: []
authored_by: ["claude"]
---

## Statement

Let $d\in\mathbb N$, $T>0$ and let $H:\mathbb R^d\times\mathbb R^d\to\mathbb R$, $(x,p)\mapsto H(x,p)$, be $C^2$ with $H(x+k,p)=H(x,p)$ for all $k\in\mathbb Z^d$, $x,p\in\mathbb R^d$. (periodic in $x$ in the sense of [[Smooth-Periodic-Function]]). The gradient of a test function, a linear functional, is turned into a vector by the Riesz isomorphism, so that the equation is $\partial_t w+H(x,D_xw)=0$. Let $u,v:\mathbb R\times\mathbb R^d\to\mathbb R$ be continuous on $[0,T]\times\mathbb R^d$ and $\mathbb Z^d$-periodic in space, $u(t,x+k)=u(t,x)$ and $v(t,x+k)=v(t,x)$ for $t\in[0,T]$, $k\in\mathbb Z^d$.
Suppose $u$ is a [[Viscosity-Subsolution]] and $v$ a [[Viscosity-Supersolution]] of $\partial_tw+H(x,D_xw)=0$ on $(0,T)\times\mathbb R^d$, with $u(0,x)\le v(0,x)$ for every $x$. Suppose also that $C_L\ge0$ and $|u(t,x)-u(t,y)|\le C_L\|x-y\|$ for all $t\in[0,T]$ and $x,y$. Then $u(t,x)\le v(t,x)$ for all $t\in[0,T]$ and $x\in\mathbb R^d$.

## Why it matters

No growth condition and no global Lipschitz bound on $H$ is assumed, unlike [[Viscosity-Comparison-Cauchy]]: the Lipschitz bound on $u$ confines the momenta of the doubling of variables to a ball, and a $C^2$ periodic Hamiltonian is Lipschitz in $x$ on every such ball. It gives uniqueness of continuous periodic viscosity solutions when one is spatially Lipschitz, see [[Periodic-Viscosity-Uniqueness-Lipschitz]], and the mirror statement [[Periodic-Viscosity-Comparison-Lipschitz-Supersolution]].

## Proof idea

Suppose $u>v$ somewhere. A point of $(0,T)\times\mathbb R^d$ with $u-v=\delta_0>0$ exists since $u\le v$ at time $0$. Maximize over $[0,T_1]^2\times(\mathbb R^d)^2$, with $T_1<T$ close to $T$, the function $u(t,x)-v(s,y)-\frac{|x-y|^2+(t-s)^2}{2\alpha}-\gamma t-\frac{\mu}{T-t}-\frac{\mu}{T-s}$. Periodicity reduces the maximum to a compact set, $\mu$ and $T_1$ keep the maximum off $t=T_1$, uniform continuity and $u\le v$ at time $0$ keep it off $t=0$ and $s=0$, and the Lipschitz bound on $u$ gives $|x-y|/\alpha\le 2C_L$ at the maximum. The two viscosity inequalities, tested with smooth functions on $(0,T)\times\mathbb R^d$, give $\gamma+\mu/(T-t)^2+\mu/(T-s)^2\le H(y,p)-H(x,p)$ with $|p|\le 2C_L$, and $H$ is Lipschitz in $x$ on that ball with constant $L_H$, so the right side is at most $L_H|x-y|\le 2L_HC_L\alpha<\gamma$ for small $\alpha$, a contradiction.

## Fidelity

No printed source states it in this generality; it is Step 5 of the periodic comparison argument of Filho, Pimentel and Sousa (arXiv:2612.09142, no bibliography key yet), proved by the doubling of variables of Crandall and Lions. All hypotheses printed above are those of the Lean statement. The Lean viscosity definitions are the library's, for the time set $(0,T)$ with the Hamiltonian $(t,x,p)\mapsto H(x,p^\sharp)$, where $p^\sharp$ is the Riesz vector of the functional $p$; Lean takes a $C^2$ function on $\mathbb R^d\times\mathbb R^d$ for the Hamiltonian, and periodicity as $H(x+k,p)=H(x,p)$ for all integer vectors $k$. The Lipschitz hypothesis is needed for every time in $[0,T]$ and bounds only the spatial difference quotient. The case $C_L=0$ is allowed.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz`

**Lean:** `PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_left`, in `PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz`

```lean
PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_left {d : ℕ} {T : ℝ} (hT : 0 < T)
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
  (hu_lip :
    ∀ t ∈ Set.Icc 0 T, ∀ (x y : EuclideanSpace ℝ (Fin d)), |u (t, x) - u (t, y)| ≤ C_L * ‖x - y‖)
  (t : ℝ) : t ∈ Set.Icc 0 T → ∀ (x : EuclideanSpace ℝ (Fin d)), u (t, x) ≤ v (t, x)
```

**Proof record:** [[Periodic-Viscosity-Comparison-Lipschitz-Subsolution.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
