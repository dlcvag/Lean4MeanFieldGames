---
type: "definition"
title: "Weak solution of the associated problem"
summary: "A function of bounded variation with nonnegative space derivative, the reference traces in time, one-sided lateral traces, and Minty's variational inequality."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.IsWeakSolution"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $T\in\mathbb{R}$, $H:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$ with [[ABGU-Lagrangian|Lagrangian]] $L$, $m_0,m_T:\mathbb{R}\to\mathbb{R}$ with [[ABGU-Reference-Potential|reference potential]] $\varphi^0$, and let $\varphi$ be a function on [[ABGU-Rectangle|space-time]]. Then $\varphi$ is a **weak solution of Problem 2** if there are finite signed measures $\mu_t,\mu_x$ on $\mathbb{R}\times\mathbb{R}$ and functions $\varphi_L,\varphi_R:\mathbb{R}\to\mathbb{R}$ such that:
- $(\varphi,\mu_t,\mu_x,\varphi^0(0,\cdot),\varphi^0(T,\cdot),\varphi_L,\varphi_R)$ is a [[ABGU-BV-Rectangle|bounded-variation datum]] on the open rectangle $\Omega$;
- $\mu_x(A)\ge0$ for every measurable set $A$;
- $\varphi_L(t)\ge0$ and $\varphi_R(t)\le1$ for almost every $t\in(0,T)$;
- for every [[ABGU-Test-Potential|admissible test potential]] $\eta$, with [[ABGU-Partial-Derivatives|partial derivatives]] $\eta_t,\eta_x$ and with $F_j[\eta]$, $F_m[\eta]$ the [[ABGU-Perspective-Function|derivatives of the perspective function along $\eta$]],
$$
\int_\Omega \bigl(-F_j[\eta]\,\eta_t + F_m[\eta]\,\eta_x + \eta\,\eta_x\bigr)\,dz
- \Bigl[\int \bigl(-F_j[\eta]\bigr)\,d\mu_t + \int F_m[\eta]\,d\mu_x + \int \eta\,d\mu_x
+ L(0,0)\int_0^T \varphi_L(t)\,dt + \bigl(L(1,0)+1\bigr)\int_0^T \bigl(1-\varphi_R(t)\bigr)\,dt\Bigr] \ge 0 ,
$$
where the integrals against $\mu_t$ and $\mu_x$ are [[ABGU-Signed-Integral|signed integrals]], and the integral over $\Omega$ is taken to be $0$ when its integrand is not integrable on $\Omega$.

So the inequality has the meaning of the paper only where that integrand is integrable and $F_j[\eta]$, $F_m[\eta]$ have the meaning of the paper. This is the case when $T>0$ and $H$ satisfies the [[ABGU-Hamiltonian-Assumption|Hamiltonian assumption]], since then $F_j[\eta]$ and $F_m[\eta]$ are bounded and continuous on the closed rectangle. It need not be the case otherwise: for $T=1$, $\eta(t,x)=x$ and $H(x,p)=p^2/2+W(x)$ with $W(x)=1/x$ for $x>0$ and $W(0)=0$, the integrand is $x-1/x$ on $\Omega$, which is not integrable, and the integral over $\Omega$ is $0$.

## Why it matters

It is the solution concept of the existence theorem, [[ABGU-Theorem-Existence-Weak]].

## Fidelity

This is Definition 1.4 (`def:weak_solution`), `main.tex`, l. 370–382.

- **Traces in time.** The paper's $\varphi(0,\cdot)=\varphi^0(0,\cdot)$ and $\varphi(T,\cdot)=\varphi^0(T,\cdot)$ in the sense of traces are imposed by passing $\varphi^0(0,\cdot)$ and $\varphi^0(T,\cdot)$ as the trace witnesses of [[ABGU-BV-Rectangle]].
- **Lateral traces.** The paper's $\varphi(\cdot,0)\ge\varphi^0(\cdot,0)=0$ and $\varphi(\cdot,1)\le\varphi^0(\cdot,1)=1$ are stated as $\varphi_L\ge0$ and $\varphi_R\le1$ almost everywhere on $(0,T)$. The equalities $\varphi^0(\cdot,0)=0$, $\varphi^0(\cdot,1)=1$ hold under [[ABGU-Boundary-Data|Assumption 2]].
- **$D_x\varphi\ge0$** is $\mu_x(A)\ge0$ for every measurable $A$.
- **Existentials.** The measures and the lateral traces are existentially quantified; they are determined by $\varphi$, the traces up to null sets.
- **Integrals.** Under [[ABGU-Hamiltonian-Assumption|Assumption 1]] and for an admissible $\eta$, each integrand is continuous on the closed rectangle, so no integral is $0$ by default; the traces are integrable by [[ABGU-BV-Rectangle]].
- **What it does not say.** It does not say that a classical solution is a weak one. The paper does not state this, and it is not a target (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 9).

**Point for the author.** The reading of the trace conditions through the Gauss–Green formula (see [[ABGU-BV-Rectangle]]).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.IsWeakSolution`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.IsWeakSolution (T : ℝ) (H : ℝ → ℝ → ℝ) (m₀ mT : ℝ → ℝ)
  (φ : RankingMFPChallenge.SpaceTime → ℝ) : Prop
```

## Lean dependencies

- [[ABGU-Rectangle]]
<!-- generated:end -->
