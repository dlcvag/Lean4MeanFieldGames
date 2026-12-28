---
type: "definition"
title: "Bounded variation on the rectangle, with traces"
summary: "An integrable function with two finite derivative measures carried by the open rectangle and four side traces, tied together by the Gauss–Green formula."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.IsBVRect", "RankingMFPChallenge.IsBVRect.mk"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T\in\mathbb{R}$, let $\varphi$ be a function on [[ABGU-Rectangle|space-time]], $\mu_t,\mu_x$ finite signed measures on $\mathbb{R}\times\mathbb{R}$, and $\varphi_0,\varphi_T,\varphi_L,\varphi_R:\mathbb{R}\to\mathbb{R}$. Write $\Omega$ for the open rectangle and $\int f\,d\nu$ for the [[ABGU-Signed-Integral|signed integral]]. The tuple $(\varphi,\mu_t,\mu_x,\varphi_0,\varphi_T,\varphi_L,\varphi_R)$ is a **bounded-variation datum on $\Omega$** if:
- $\varphi$ is integrable on $\Omega$;
- $\mu_t(A)=0$ and $\mu_x(A)=0$ for every measurable $A$ disjoint from $\Omega$;
- $\varphi_0$ and $\varphi_T$ are integrable on $(0,1)$, and $\varphi_L$ and $\varphi_R$ are integrable on $(0,T)$;
- (Gauss–Green in time) for every continuously differentiable $\zeta:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$,
$$\int_\Omega \varphi\,\zeta_t\,dz = -\int \zeta\,d\mu_t + \int_0^1 \varphi_T(x)\,\zeta(T,x)\,dx - \int_0^1 \varphi_0(x)\,\zeta(0,x)\,dx;$$
- (Gauss–Green in space) for every continuously differentiable $\zeta:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$,
$$\int_\Omega \varphi\,\zeta_x\,dz = -\int \zeta\,d\mu_x + \int_0^T \varphi_R(t)\,\zeta(t,1)\,dt - \int_0^T \varphi_L(t)\,\zeta(t,0)\,dt .$$

If $T>0$, then $\mu_t=D_t\varphi$ and $\mu_x=D_x\varphi$ are the derivative measures of $\varphi$, and $\varphi_0,\varphi_T,\varphi_L,\varphi_R$ are its traces on the sides $t=0$, $t=T$, $x=0$, $x=1$. For $T\le 0$ the conditions are defined, and nothing is claimed about them: for $T=0$ they hold for $\varphi=0$, $\mu_t=\mu_x=0$, $\varphi_L=\varphi_R=0$ and $\varphi_0=\varphi_T=c$, for every constant $c$.

## Why it matters

It is the meaning of $\varphi\in BV(\Omega)$, of the measures $D_t\varphi$, $D_x\varphi$ and of the traces in the weak formulation [[ABGU-Weak-Solution]].

## Fidelity

The paper defines $BV(\Omega)$ by finite total variation (`BV_functions`, `main.tex`, l. 901–909) and recalls the Gauss–Green formula with traces as Theorem 3.5 (`thm:Gauss--Green-bv`, l. 910–919). The Lean takes the Gauss–Green formula as the definition (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 7, accepted on 19 November 2026).

- **Witnesses.** The measures and the four traces are arguments, not existentials. For $T>0$ and given $\varphi$, the identities determine the measures, and the traces up to null sets. For $T=0$ they do not determine $\varphi_0$ and $\varphi_T$, since the two sides coincide and their terms cancel.
- **$T$.** $T$ is any real number in the definition, and the paper has $T>0$. Every theorem assumes $T>0$.
- **Equivalence with the paper's definition** is not stated here. For $\varphi\in BV(\Omega)$ in the paper's sense, the derivative measures and the traces of Theorem 3.5 satisfy the two identities; the converse holds because the identities with $\zeta$ compactly supported in $\Omega$ say that the distributional derivatives are the finite measures $\mu_t,\mu_x$.
- **Finite measures.** A Mathlib `SignedMeasure` is finite, and it is required to vanish on sets disjoint from $\Omega$.
- **Test functions** are continuously differentiable on the whole plane, as in Theorem 3.5, and $\zeta_t$, $\zeta_x$ are their usual partial derivatives.
- **Integrals.** $\varphi$ is integrable on $\Omega$ and the traces on the sides, and $\zeta$, $\zeta_t$, $\zeta_x$ are bounded on the closed rectangle, so every integral is honest.
- **$\varphi$ is a function,** not a class; only its values on $\Omega$ matter, up to null sets.

**Point for the author.** The Lean takes '$\varphi\in BV(\Omega)$ with its traces' to mean: integrable, with finite derivative measures and four side traces satisfying the Gauss–Green formula of Theorem 3.5. Is this the intended meaning of the traces in Definition 1.4?

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.IsBVRect`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.IsBVRect (T : ℝ) (φ : RankingMFPChallenge.SpaceTime → ℝ)
  (μt μx : MeasureTheory.SignedMeasure RankingMFPChallenge.SpaceTime) (φ0 φT φL φR : ℝ → ℝ) : Prop
```

## Lean dependencies

- [[ABGU-Rectangle]]
- [[ABGU-Signed-Integral]]
<!-- generated:end -->
