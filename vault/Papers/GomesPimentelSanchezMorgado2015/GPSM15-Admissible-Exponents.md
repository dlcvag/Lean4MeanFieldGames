---
type: "definition"
title: "Admissible coupling exponent"
summary: "A coupling exponent for which the exponents of Section 10 of the paper can be chosen so that its conditions (35)-(43), (45)-(46) and (49)-(50) hold together."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["SubquadraticMFGParameters.Admissible"]
task: ""
sources: ["gomesTimeDependentMeanFieldGames2015"]
authored_by: ["claude"]
---

## Statement

Let $d,\gamma,\alpha$ be real numbers. The exponent $\alpha$ is **admissible** for $(d,\gamma)$ if there are real numbers $\beta_0,\lambda,\zeta,\upsilon,\theta,a,b,r,\tilde r,p,\tilde p,F,G$ such that
- $1\le\beta_0<\dfrac{d}{d-2}$;
- (35) $0\le\upsilon<1<\theta$;
- (36) $b=\dfrac{d(\alpha+1)\beta_0\theta}{(\alpha+1)d\upsilon+\theta\beta_0(d-2)(1-\upsilon)}$ and $a=\dfrac{\alpha+1}{1-\upsilon}$;
- (37) $p>\dfrac d2$ and $r=\dfrac{p\,(d(\theta-1)+2)}{2p-d}$;
- (38) $\dfrac ba\cdot\dfrac{a-\alpha}{\alpha}>\dfrac d2$;
- (39) $0\le\zeta\le1$ and $\tilde p\,\dfrac{\tilde r-1}{\tilde r}>\dfrac d2$;
- (40) $\dfrac1{\tilde p}=\dfrac{1-\zeta}{\left(1+\frac1\alpha\right)\frac{d}{d-2}}+\dfrac{\zeta}{b/\alpha}$;
- (41) $\dfrac1{\tilde r}=\dfrac{1-\zeta}{1+\frac1\alpha}+\dfrac{\zeta}{a/\alpha}$;
- (42) $0\le\lambda\le1$ and $\dfrac{1}{2(\gamma-1)r}=\dfrac\lambda\gamma+\dfrac{1-\lambda}{F}$;
- (43) $\dfrac{1}{2(\gamma-1)p}=\dfrac\lambda\gamma+\dfrac{1-\lambda}{G}$;
- (45) $\dfrac F\gamma=\dfrac a\alpha$, and (46) $\dfrac G\gamma=\dfrac b\alpha$;
- (49) $\dfrac{(1-\lambda)(\gamma-1)(4\zeta-\gamma\zeta)}{2-\gamma}\cdot\dfrac{r\upsilon\alpha\left(1-\frac1\theta\right)}{\beta_0(\theta-1)}<1$;
- (50) $\dfrac{(1-\lambda)(\gamma-1)(2+\gamma\zeta)}{\gamma}\cdot\dfrac{r\upsilon\alpha\left(1-\frac1\theta\right)}{\beta_0(\theta-1)}<1$.

## Why it matters

These are the conditions under which the estimates of Section 10 of the paper close: the bound for $Du$ in $L^F(0,T;L^G)$ of its Lemma 10.5 needs all of them at once. [[GPSM15-Lemma-Parameters]] says that every $\alpha$ below the [[GPSM15-Threshold|threshold]] is admissible.

## Behaviour

For $d>2$, $1<\gamma<2$ and $0<\alpha<\frac{2}{d-2}$ the choice $\lambda=\zeta=\upsilon=0$, $\beta_0=1$, $\theta=\frac{\gamma(\alpha+1)}{(\gamma-1)\alpha d}$ is a witness, with (49) and (50) reading $0<1$. So the definition is not vacuous. The solution module gives witnesses for every $0<\alpha<T(\gamma,d)$, and in each of them all of $a,b,p,r,\tilde p,\tilde r,F,G$ are at least $1$, as exponents of Lebesgue spaces should be; this was checked in exact arithmetic on a grid, not proved in Lean.

Equations with a reciprocal on the left, such as (40), are satisfied in Lean by $\tilde p=0$ when the right side is $0$, because $1/0=0$ there. The strict inequalities (37) and (39) rule this out.

## Fidelity

The conditions are those of the paper with the same numbers (`cpde_final.tex`, labels `eq:1sec10` to `eq:eqG`, `eq:5sec10`, `eq:6sec10`, `eq:7sec10`, `eq:8sec10`), written as printed. There are four differences.

- **$\beta_0$ is chosen with the other parameters.** The paper fixes "$1\le\beta_0<\frac{2^*}{2}$" at the start of Section 10 and does not list $\beta_0$ in Lemma 2.1. It must be free: the paper has $m\in L^\infty(0,T;L^r)$ for every $r<\frac{2^*}2$ (l. 1062), and with $\beta_0=1$ a numerical search finds no solution up to the printed bound in some cases.
- **$\upsilon<1$ replaces $\upsilon\le1$ in (35).** At $\upsilon=1$ the paper's $a_\upsilon$ is undefined. In Lean it would be $0$, and (38) would then fail, so nothing is lost.
- **The dimension is a real number.**
- **No condition asks the exponents to be at least 1,** as in the paper.

The names: $a,b$ are the paper's $a_\upsilon,b_\upsilon$, and $\tilde r,\tilde p$ are `r'`, `p'` in Lean. The derivation of the conditions is in `docs/drafts/2026-11-18-gpsm-lemma-2-1.md`, Section 1.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** pending.

**Lean:** `SubquadraticMFGParameters.Admissible`, in `Papers.GomesPimentelSanchezMorgado2015.Spec.Definitions`

```lean
SubquadraticMFGParameters.Admissible (d γ α : ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
