---
type: "definition"
title: "The perspective function and its derivatives"
summary: "The perspective function of the Lagrangian, and its two partial derivatives given by formulas and evaluated along a function on the rectangle."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.perspective", "RankingMFPChallenge.Fj", "RankingMFPChallenge.Fm", "RankingMFPChallenge.FjAlong", "RankingMFPChallenge.FmAlong"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $H:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$, with [[ABGU-Lagrangian|Lagrangian]] $L$ and velocity derivative $D_vL$, and let $x,j,m\in\mathbb{R}$. The **perspective function** is
$$
F(x,j,m) := \sup_{p\in\mathbb{R}}\bigl(-j\,p - m\,H(x,p)\bigr),
$$
where, as for $L$, the supremum is taken to be $0$ when the set is not bounded above. So $F(x,j,m)$ is the supremum in the usual sense only where that supremum is finite. This is the case for $m>0$ when $H(x,\cdot)$ is continuous and superlinear, and then $F(x,j,m)=m\,L(x,j/m)$. Superlinearity alone isn't enough: for $H(x,0)=0$ and $H(x,p)=p^2-1/p^2$ for $p\ne0$, with $j=0$ and $m=1$, the supremum is $+\infty$ and $F(x,0,1)=0$. It also need not be the case for $m\le 0$: for $H(x,p)=p^2/2$, $j=1$ and $m=0$ the supremum is $+\infty$ and $F(x,1,0)=0$.

Define, with the convention $j/0=0$,
$$
F_j(x,j,m) := D_vL\Bigl(x,\frac{j}{m}\Bigr), \qquad
F_m(x,j,m) := -D_vL\Bigl(x,\frac{j}{m}\Bigr)\frac{j}{m} + L\Bigl(x,\frac{j}{m}\Bigr).
$$
For $T\in\mathbb{R}$, a function $f$ on the [[ABGU-Rectangle|closed rectangle]] with [[ABGU-Partial-Derivatives|partial derivatives]] $f_t,f_x$, and $z=(t,x)$, write
$$
F_j[f](z) := F_j\bigl(x,-f_t(z),f_x(z)\bigr), \qquad F_m[f](z) := F_m\bigl(x,-f_t(z),f_x(z)\bigr).
$$
The formulas for $F_j$ and $F_m$ have the meaning of the paper only for $m>0$, and those along $f$ only where $f_x(z)>0$.

## Why it matters

The associated problem [[ABGU-Classical-Potential]], the reconstruction [[ABGU-Reconstructed-Value]] and the weak formulation [[ABGU-Weak-Solution]] are written with $F_j$ and $F_m$ along a potential.

## Fidelity

The paper defines $F$ by `gen_pers_func` (`main.tex`, l. 323), notes $F(x,j,m)=m\,L(x,j/m)$ for $m>0$ (l. 327), and gives $F_j$, $F_m$ by `eq:pers-derivatives` (l. 439).

- **$F_j$, $F_m$ by formula.** The Lean defines them by the formulas of `eq:pers-derivatives`, not as derivatives of $F$. For $m>0$ and under [[ABGU-Hamiltonian-Assumption|Assumption 1]] they are the partial derivatives of $F$; this is part of Remark 2.1, to be proved.
- **$m\le 0$.** Lean's $j/0$ is $0$, so the formulas have a value at $m=0$ that means nothing. They are used only where the density argument is positive: [[ABGU-Classical-Potential]] and [[ABGU-Test-Potential]] require $f_x>0$ on the closed rectangle.
- **$F$ itself** enters no target statement. It is defined to identify $F_j$ and $F_m$. The paper's $F$ is a supremum that can be $+\infty$ at $m=0$; the Lean's is real-valued and is $0$ there, so the two agree only where the supremum is finite.
- **Along $f$.** The $x$ in $F_j[f](z)$ is the space coordinate of $z$.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.perspective`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.perspective (H : ℝ → ℝ → ℝ) (x j m : ℝ) : ℝ
```

## Lean dependencies

- [[ABGU-Rectangle]]
<!-- generated:end -->
