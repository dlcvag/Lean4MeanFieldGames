---
type: "theorem"
title: "Stability of laws of square-integrable random variables in the Wasserstein space"
summary: "W2(L(X), L(Y))^2 is at most E|X-Y|^2, for variables and for pairs, and the law depends only on the a.e. class."
tags: ["analysis", "optimal-transport", "probability", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Transport.lawOfFun_congr_ae", "AnalysisBase.Transport.dist_lawOfFun_sq_le", "AnalysisBase.Transport.dist_lawOfLp_le", "AnalysisBase.Transport.dist_pairLaw_sq_le", "AnalysisBase.Transport.dist_safeLaw_sq_le", "AnalysisBase.Transport.dist_safePairLaw_sq_le"]
challenge: "Challenges.AnalysisBase.Transport.LawOfL2"
task: "TRANSPORT-L2-LAW-WASSERSTEIN"
sources: []
authored_by: ["claude"]
---

## Statement

Let $(\Omega,P)$ be a probability space and $E$, $F$ complete separable normed spaces with their Borel $\sigma$-algebras, with the laws of [[Law-Of-L2-Random-Variable]] and $\mathcal P_2$ with its Wasserstein distance $W_2$. For $X,Y\in L^2(P;E)$:

* if $X=Y$ a.e. then $\mathcal L(X)=\mathcal L(Y)$;
* $W_2(\mathcal L(X),\mathcal L(Y))^2\le\int\|X-Y\|^2\,dP$, and the same for the total laws;
* for $\theta_1,\theta_2\in L^2(P;E)$, $W_2(\mathcal L(\theta_1),\mathcal L(\theta_2))\le\|\theta_1-\theta_2\|_{L^2}$;
* for $X_1,X_2\in L^2(P;E)$ and $Y_1,Y_2\in L^2(P;F)$, with $E\times F$ carrying the Euclidean norm, $W_2(\mathcal L(X_1,Y_1),\mathcal L(X_2,Y_2))^2\le\int\|X_1-X_2\|^2\,dP+\int\|Y_1-Y_2\|^2\,dP$, and the same for the total joint laws.

## Why it matters

This is the estimate that makes the law map $L^2\to\mathcal P_2$ a contraction, hence every coefficient that is Lipschitz in the law is Lipschitz in the random variable, as in the fixed point and extragradient arguments for mean field games of controls. The marginals are $1$-Lipschitz by [[Wasserstein-Marginals-Lipschitz]].

## Proof idea

The diagonal coupling of $P$ with itself couples $P\circ X^{-1}$ and $P\circ Y^{-1}$, and its transport cost is $\|X-Y\|_{L^2}$ (TauCeti's pushforward estimate for the laws of two maps). For pairs, $\|(a,b)\|^2=\|a\|^2+\|b\|^2$.

## Fidelity

No printed source states it in this form; it is the standard coupling argument (Carmona and Delarue use it in the same way), so a project lemma. $E$ is only a complete separable normed space, so $\mathcal P_2(E)$ is a metric space; the integral $\int\|X-Y\|^2dP$ is finite because $X,Y\in L^2$, so the right-hand sides are not the default $0$ of a non-integrable integral. The statements are not vacuous: $E=\mathbb R^d$ and $P$ any probability measure satisfy all hypotheses, and the bound is attained when $X$ and $Y$ differ by a constant vector.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Transport.LawOfL2`

**Lean:** `AnalysisBase.Transport.lawOfFun_congr_ae`, in `AnalysisBase.Transport.LawOfL2`

```lean
AnalysisBase.Transport.lawOfFun_congr_ae.{u_1, u_2} {Ω : Type u_1} {E : Type u_2}
  [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] {X Y : Ω → E}
  (hX : MeasureTheory.MemLp X 2 P) (hY : MeasureTheory.MemLp Y 2 P) (h : X =ᵐ[P] Y) :
  AnalysisBase.Transport.lawOfFun P X hX = AnalysisBase.Transport.lawOfFun P Y hY
```

**Proof record:** [[L2-Law-Wasserstein-Stability.proof]]

## Lean dependencies

- [[Law-Of-L2-Random-Variable]]
<!-- generated:end -->
