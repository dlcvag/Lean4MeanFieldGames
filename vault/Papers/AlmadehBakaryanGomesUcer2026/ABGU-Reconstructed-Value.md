---
type: "definition"
title: "The value function reconstructed from a potential"
summary: "The value function given by the Linking Lemma's formula from the derivatives of the perspective function along a potential."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.reconstructU"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T\in\mathbb{R}$, $H:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$, and let $\varphi$ be a function on the [[ABGU-Rectangle|closed rectangle]]. With $F_j[\varphi]$ and $F_m[\varphi]$ the [[ABGU-Perspective-Function|derivatives of the perspective function along $\varphi$]], the **reconstructed value function** is
$$
u_\varphi(t,x) := -\int_0^x F_j[\varphi](t,y)\,dy - \int_0^t F_m[\varphi](s,0)\,ds ,
$$
where each integral is taken to be $0$ when its integrand is not integrable on the interval of integration. So $u_\varphi$ is the reconstruction of the paper only where both integrands are integrable and $F_j[\varphi]$, $F_m[\varphi]$ have the meaning of the paper. This is the case when $T>0$, $H$ satisfies the [[ABGU-Hamiltonian-Assumption|Hamiltonian assumption]], $\varphi$ is $C^2$ on the closed rectangle with $\varphi_x>0$ there, and $(t,x)$ is in the closed rectangle. It need not be the case otherwise: for $T=1$, $H(x,p)=p^2/2$ and $\varphi(t,x)=t+x^2$, one has $F_j[\varphi](t,y)=-1/(2y)$ for $0 < y \le 1$, which is not integrable on $(0,1)$, and $u_\varphi(1/2,1)=0$.

## Why it matters

It is the $u$ of the Linking Lemma: [[ABGU-Theorem-Linking-Potential-To-MFP]] says it solves the ranking problem together with $m=\varphi_x$, and [[ABGU-Theorem-Linking-MFP-To-Potential]] says every normalized solution has this form.

## Fidelity

This is the second line of `solutions`, `main.tex`, l. 498–503.

- **Integrals.** For $\varphi$ as in [[ABGU-Classical-Potential]] and under [[ABGU-Hamiltonian-Assumption|Assumption 1]], both integrands are continuous, so the integrals are honest. The definition itself asks for nothing, and for other $\varphi$ an integral may be $0$ by default.
- **Normalization.** $u_\varphi(0,0)=0$.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.reconstructU`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.reconstructU (T : ℝ) (H : ℝ → ℝ → ℝ) (φ : RankingMFPChallenge.SpaceTime → ℝ)
  (z : RankingMFPChallenge.SpaceTime) : ℝ
```

## Lean dependencies

- [[ABGU-Rectangle]]
<!-- generated:end -->
