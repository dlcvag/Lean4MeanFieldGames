---
type: "theorem"
title: "The total collision functional of a dense flow is J (Section 4.2)"
summary: "For $v=D^\\perp\\psi$, the symmetric part of $Dv$ is $A[\\psi]$ and the angular integral of $(e^\\top Dv\\,e)^-$ is $|TD^2\\psi|$; on a bounded $\\Omega$ with $\\psi\\in C^2(\\overline\\Omega)$, $\\mathcal C_\\Omega=J[\\psi]$ when $m\\equiv1$, and $J[\\psi]=\\frac{\\sqrt2}{\\pi}\\int_\\Omega|E(D^\\perp\\psi)|$, all finite."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.tendsto_influx_div_perpGrad", "CrowdCollision.influxDensity_perpGrad", "CrowdCollision.totalCollision_perpGrad", "CrowdCollision.denseEnergy_eq_symGrad"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ be open, with the [[AG-Partial-Derivatives|partial derivatives]] $\psi_x,\psi_y,\dots$, let $v=D^\perp\psi=(\psi_y,-\psi_x)$ be the dense velocity, and $TD^2\psi$ the [[AG-TD2-Pointwise|pointwise operator]] $(2\psi_{xy},\psi_{xx}-\psi_{yy})$. Items 0, 1 and 2 assume $\psi\in C^2(\Omega)$; items 3 and 4 assume that $\Omega$ is bounded and $\psi\in C^2(\overline\Omega)$, read as $C^2$ on an open set containing $\overline\Omega$. Then:

0. **The limit of the influx.** If $m=1$ on $\Omega$, then at every $x\in\Omega$, $F_r(x)/(\pi r^2)\to\frac{m(x)}\pi\int_0^{2\pi}\bigl(e(\theta)^\top Dv(x)e(\theta)\bigr)^-d\theta$ as $r\downarrow0$, for the [[AG-Influx|influx]] $F_r$; that is, the limit of [[AG-Influx-Asymptotics]] holds for $v=D^\perp\psi$ without Assumption A1.
1. **The symmetric velocity gradient.** At every $x\in\Omega$, with $Dv(x)$ the matrix of the partial derivatives of the components of $v$, $\tfrac12\bigl(Dv(x)+Dv(x)^\top\bigr)$ is the [[AG-Symmetric-Velocity-Gradient|symmetric velocity gradient]] $A[\psi](x)$ built from $\psi_{xx},\psi_{xy},\psi_{yy}$ at $x$.
2. **The angular integral.** At every $x\in\Omega$, the [[AG-Influx-Density|influx density]] $\int_0^{2\pi}\bigl(e(\theta)^\top Dv(x)e(\theta)\bigr)^-d\theta$ is $|TD^2\psi(x)|$.
3. **The total collision functional.** If $m=1$ on $\Omega$, the integrand below is integrable on $\Omega$ and
$$\mathcal C_\Omega=\int_\Omega m(x)\,\frac{m(x)}{\pi}\int_0^{2\pi}\bigl(e(\theta)^\top Dv(x)e(\theta)\bigr)^-d\theta\,dx=J[\psi],$$
the [[AG-Collision-Intensity|dense energy]] $\pi^{-1}\int_\Omega|TD^2\psi|$.
4. **The symmetric-gradient form.** The intensity $\pi^{-1}|TD^2\psi|$ is integrable on $\Omega$, and $J[\psi]=\frac{\sqrt2}{\pi}\int_\Omega|E(D^\perp\psi)|$, where $E(D^\perp\psi)=\tfrac12(Dv+Dv^\top)$ and $|\cdot|$ is the Frobenius norm.

## Why it matters

It is the reduction of the general collision model of Section 3 to the dense energy $J$ that the rest of the paper minimizes: the paper's sentence "the total collision functional (3.x) reduces to" equation `eq:dense_energy_original`. [[AG-Dense-Energy-Density]] has the same identities for numbers, at one point; this note states them for a stream function and integrates them.

## Proof idea

Item 0, as the revision says: $v$ is differentiable at $x$, so $v(x+re)-v(x)-Dv(x)re=o(r)$ uniformly in the unit direction $e$; since $|a^+-b^+|\le|a-b|$ and $ds=r\,d\theta$, $F_r(x)=r^2\int_0^{2\pi}(e^\top Dv(x)e)^-d\theta+o(r^2)$. At $x\in\Omega$, $\psi$ is $C^2$ near $x$, so $\psi_x$ and $\psi_y$ are differentiable at $x$ and $\psi_{yx}=\psi_{xy}$ (symmetry of the second derivative). Then $Dv(x)=\begin{pmatrix}\psi_{xy}&\psi_{yy}\\-\psi_{xx}&-\psi_{xy}\end{pmatrix}$, whose symmetric part is $A[\psi]$, and $e^\top Dv\,e=e^\top A[\psi]e$, so the angular integral is the [[AG-Collision-Integral|collision integral]] of $A[\psi]$, which is $|TD^2\psi|$ by [[AG-Dense-Energy-Density]]. Items 3 and 4 integrate these pointwise identities over $\Omega$, item 4 with $|A[\psi]|_F=|TD^2\psi|/\sqrt2$. The second derivatives of $\psi$ are continuous on a neighbourhood of the compact set $\overline\Omega$, so $|TD^2\psi|$ is bounded there and the integrals are finite.

## Fidelity

Item 0 is the sentence added in the revision of 21 December 2026, lines 645–648: "for $m\equiv1$ and $v=D^\perp\psi$, the limit in Lemma 3.1 still holds". It needs only $\psi\in C^2$ near $x$ and $m=1$ on $\Omega$; the circle lies in $\Omega$ for small $r$. The rest of this section is about items 1–4.

Lines 486–503 (the local collision intensity $\mathcal C(x)$ and `eq:total_collision`) and 641–716 (the computation for $v=D^\perp\psi$, `eq:dense_energy_original`, `eq:dense_energy_TD2`, and line 713).

- **Local intensity.** The paper defines $\mathcal C(x)=m(x)\lim_{r\to0}F_r(x)/(\pi r^2)$, which by [[AG-Influx-Asymptotics]] is $\frac{m(x)^2}{\pi}\int_0^{2\pi}(e^\top Dv\,e)^-d\theta$; item 3 writes this integrand directly, through the influx density, as the paper's second expression does. The paper's second expression uses $A$ and the first $Dv$; item 1 and the equality $e^\top Dv\,e=e^\top Ae$ (line 491) connect them.
- **Dense regime.** "$m\equiv1$" is read as $m=1$ on $\Omega$, which is all the integral sees.
- **Regularity.** Section 4.2 starts from $\psi\in C^2(\overline\Omega)$ on a bounded domain (line 641). Items 3 and 4 take exactly that, with $C^2(\overline\Omega)$ read as $C^2$ on an open neighbourhood of $\overline\Omega$, as for $Z$ in [[AG-Smooth-Optimality]], and they state that the integrands are integrable, so the equalities are between finite numbers and not the value $0$ that Lean gives a non-integrable function. Items 1 and 2 are pointwise and need $\psi$ to be $C^2$ only near the point. The statements were changed to this form on 21 December 2026, on the owner's decision, after a Codex audit found that the earlier form, with $\psi\in C^2(\Omega)$ on any open $\Omega$, gave the value $0$ to both sides for $\psi=1/x$ on $(0,1)^2$, whose collision energy is infinite.
- **$E(D^\perp\psi)$** is the classical symmetric gradient of the $C^1$ field $D^\perp\psi$, written with the partial derivatives of its components.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.tendsto_influx_div_perpGrad`, in `Papers.AshrafyanGomes2026.InfluxPerpGrad`

```lean
CrowdCollision.tendsto_influx_div_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ}
  (hψ : ContDiffOn ℝ 2 ψ Ω) {m : ℝ × ℝ → ℝ} (hm : ∀ x ∈ Ω, m x = 1) {x : ℝ × ℝ} (hx : x ∈ Ω) :
  Filter.Tendsto
    (fun r =>
      CrowdCollision.influx m (fun p => (CrowdCollision.dy ψ p, -CrowdCollision.dx ψ p)) x r /
        (Real.pi * r ^ 2))
    (nhdsWithin 0 (Set.Ioi 0))
    (nhds
      (m x / Real.pi *
        CrowdCollision.influxDensity (fun p => (CrowdCollision.dy ψ p, -CrowdCollision.dx ψ p)) x))
```

**Proof record:** [[AG-Dense-Energy-Reduction.proof]]

## Lean dependencies

- [[AG-Collision-Intensity]]
- [[AG-Influx]]
- [[AG-Influx-Density]]
- [[AG-Partial-Derivatives]]
- [[AG-Symmetric-Velocity-Gradient]]
- [[AG-TD2-Pointwise]]
<!-- generated:end -->
