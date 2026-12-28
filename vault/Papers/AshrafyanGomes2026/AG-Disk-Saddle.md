---
type: "theorem"
title: "The saddle flow on a disk (Section 6.4)"
summary: "On the disk the perturbations $\\psi_t$ of the saddle $\\kappa xy$ keep the trace and are orthogonal to $q_0$; at $t_c=3\\kappa/(4R^2)$ the energy drops to $\\frac{53}{36}\\kappa R^2=\\frac{53}{72}J[\\psi_0]$ while the peak intensity rises to $\\frac{7\\kappa}{2\\pi}$; every $\\psi_t$ is admissible for the lifting $\\kappa xy$, so the saddle flow minimizes neither $J$ on $\\mathcal A$ nor $\\mathcal J$ on $\\mathcal B$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.hasDerivAt_saddle_trace", "CrowdCollision.TD2_diskFamily", "CrowdCollision.denseEnergy_diskFamily", "CrowdCollision.denseEnergy_diskFamily_zero", "CrowdCollision.denseEnergy_diskFamily_tc", "CrowdCollision.intensity_diskFamily_tc", "CrowdCollision.integral_diskFamily_mul_diskKernel", "CrowdCollision.diskFamily_mem_classA", "CrowdCollision.diskSaddle_not_minimizer"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

On the [[AG-Saddle-Disk|disk of radius $R$ about $0$]], with $\psi_t=\kappa xy+t\,xy(R^2-x^2-y^2)$ and $q_0$ the [[AG-Saddle-Disk|generator]]:
- **Flux.** The derivative in $\theta$ of the trace $\kappa(R\cos\theta)(R\sin\theta)$ is $R\cdot\kappa R\cos2\theta$, i.e. the tangential derivative per unit arclength is $j=\kappa R\cos2\theta$.
- **$TD^2$** ([[AG-TD2-Pointwise]]). $TD^2\psi_t=(2\kappa+2t(R^2-3x^2-3y^2),\ 0)$.
- **Energy.** For $R>0$, $J[\psi_t]=4\int_0^R|\kappa+tR^2-3tr^2|\,r\,dr$ ([[AG-Collision-Intensity]]).
- **$t=0$.** For $\kappa,R>0$, $J[\psi_0]=2\kappa R^2$.
- **$t=t_c:=3\kappa/(4R^2)$.** For $\kappa,R>0$, $J[\psi_{t_c}]=\frac{53}{36}\kappa R^2=\frac{53}{72}J[\psi_0]$.
- **Intensity.** For $t=t_c$, $\mathcal C_{t_c}=\frac{\kappa}{2\pi}\bigl|7-9|p|^2/R^2\bigr|$ on the disk with supremum $\frac{7\kappa}{2\pi}$, while $\mathcal C_0\equiv\frac{2\kappa}\pi$.
- **Orthogonality.** For all $\kappa,R,t$, $\int_{\{|p|< R\}}\psi_t\,q_0=0$, hence $P_0\psi_t=0$ ([[AG-Disk-Projection]]).
- **Admissibility.** For all $\kappa,t$ and $R>0$, $\psi_t$ lies in [[AG-Class-A|$\mathcal A$]] for the lifting $\kappa xy$ (so it has the trace of $\kappa xy$), and its energy $J[\psi_t]$ of [[AG-Class-A]] is the pointwise energy above.
- **Not a minimizer.** For $\kappa,R>0$, $J[\psi_{t_c}]< J[\psi_0]$; so $\psi_0$ does not minimize $J$ on $\mathcal A$, nor $\mathcal J$ on [[AG-Class-B|$\mathcal B$]], and $\min_{\mathcal B}\mathcal J\le\frac{53}{36}\kappa R^2$.

## Why it matters

It shows that the saddle flow, which minimizes on the square ([[AG-Square-Nonuniqueness]]), is not a minimizer on the disk: a perturbation with the same trace and the same normalization lowers the energy by the factor $53/72$, although it raises the peak intensity. It is explained by the natural boundary condition.

## Proof idea

Polar integration: $TD^2\psi_t$ is radial in $r^2$, $J[\psi_t]=\frac1\pi\int_0^{2\pi}\int_0^R2|\kappa+t(R^2-3r^2)|\,r\,dr\,d\theta=4\int_0^R|\cdot|r\,dr$. At $t_c$ the integrand is $\frac\kappa4\,|7-9r^2/R^2|\,r$, which changes sign once, at $r^2=7R^2/9$; splitting the integral there gives $\frac{53}{36}\kappa R^2$ (the Lean evaluates $\int_0^R|7-9r^2/R^2|\,r\,dr$ and multiplies by $\kappa/4$). Admissibility: $\psi_t-\kappa xy=-2t\,xy\,q_0$, and a smooth multiple of $q_0$ is in $W^{1,1}_0$ of the disk, by the cutoffs $\chi((n+1)q_0)$, as the paper says that $\psi_t$ "is smooth and has trace $\bar\jmath$". Since $\mathcal J=J$ on $\mathcal A\subseteq\mathcal B$, $\psi_{t_c}$ also beats $\psi_0$ in $\mathcal B$. The orthogonality is by oddness: $\psi_t\,q_0$ is odd under the reflection $(x,y)\mapsto(-x,y)$, which preserves the disk and Lebesgue measure.

## Fidelity

Section 6.4, `sec:disk_saddle` (l. 2507–2647).

- **Comparison.** As in the paper: every $\psi_t$ is in $\mathcal A$ for the lifting $\kappa xy$ (`diskFamily_mem_classA`), the paper's "same trace", and $\psi_0$ minimizes neither $J$ on $\mathcal A$ nor $\mathcal J$ on $\mathcal B$ (`diskSaddle_not_minimizer`). The trace is the class's: $\psi_t-\kappa xy\in W^{1,1}_0$.
- **Energy.** `denseEnergy` is the pointwise energy, equal to $J$ of [[AG-Class-A]] as $\psi_t$ is a polynomial (`diskFamily_mem_classA`).
- **Disk at the origin.** The disk is about the origin ([[AG-Saddle-Disk]]), with $q_0$ the generator of that disk; the paper's $\kappa xy$ trace needs the centre at $0$.
- **Peak.** The paper's peak $7\kappa/(2\pi)$ is stated as `IsLUB` of the intensities over the open disk (attained at the centre).
- **Polar integration.** The paper integrates in polar coordinates; the Lean's route is through `denseEnergy_diskFamily`, the radial form $4\int_0^R|\cdot|r\,dr$, which is the paper's displayed formula.
- No difference in the values.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.hasDerivAt_saddle_trace`, in `Papers.AshrafyanGomes2026.Disk`

```lean
CrowdCollision.hasDerivAt_saddle_trace (κ R θ : ℝ) :
  HasDerivAt (fun θ => κ * (R * Real.cos θ) * (R * Real.sin θ)) (R * (κ * R * Real.cos (2 * θ))) θ
```

**Proof record:** [[AG-Disk-Saddle.proof]]

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Class-B]]
- [[AG-Collision-Intensity]]
- [[AG-Saddle-Disk]]
- [[AG-TD2-Pointwise]]
<!-- generated:end -->
