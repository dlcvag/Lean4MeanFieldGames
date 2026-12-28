---
type: "theorem"
title: "Optimal couplings are realized by random variables on a rich probability space"
summary: "On a rich probability space, any two laws of the Wasserstein space are the laws of random variables whose mean square distance is the squared Wasserstein distance."
tags: ["analysis", "probability", "optimal-transport", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Transport.exists_memLp_lawOfFun_eq_dist"]
challenge: "Challenges.AnalysisBase.Transport.RichSpace"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $(\Omega,P)$ be a rich probability space ([[Rich-Probability-Space]]), $E$ a complete separable normed space and $\mu,\nu\in\mathcal P_2(E)$. Then there are $X,Y\in L^2(P;E)$ with $\mathcal L(X)=\mu$, $\mathcal L(Y)=\nu$ ([[Law-Of-L2-Random-Variable]]) and
$$W_2(\mu,\nu)^2=\int_\Omega\|X-Y\|^2\,dP.$$

## Why it matters

It shows that the bound $W_2(\mathcal L(X),\mathcal L(Y))^2\le E\|X-Y\|^2$ of [[L2-Law-Wasserstein-Stability]] is attained, so $W_2$ is exactly the infimum of the $L^2$ distance of realizations; this is what turns monotonicity or Lipschitz conditions on $L^2$ into conditions on $\mathcal P_2$.

## Proof idea

An optimal coupling $\pi$ of $\mu$ and $\nu$ exists on a Polish space (TauCeti). Realize $\pi$ on $E\times E$ by [[Law-Realization-On-Rich-Space]] as $Z=(X,Y)$; then the laws of $X$ and $Y$ are the marginals $\mu,\nu$ and $E\|X-Y\|^2=\int\|x-y\|^2d\pi=W_2^2$.

## Fidelity

No printed source states it as such; it is the standard realization of an optimal plan by random variables, so a project lemma. The right side is a genuine integral because $X-Y\in L^2$, and equals the squared optimal cost, so it is not the default $0$ of a non-integrable function.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Transport.RichSpace`

**Lean:** `AnalysisBase.Transport.exists_memLp_lawOfFun_eq_dist`, in `AnalysisBase.Transport.RichSpace`

```lean
AnalysisBase.Transport.exists_memLp_lawOfFun_eq_dist.{u_1, u_2} {Ω : Type u_1} {E : Type u_2}
  [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] (hP : AnalysisBase.Transport.IsRichSpace P)
  (μ ν : TauCeti.WassersteinSpace 2 E) :
  ∃ X Y,
    ∃ (hX : MeasureTheory.MemLp X 2 P) (hY : MeasureTheory.MemLp Y 2 P),
      AnalysisBase.Transport.lawOfFun P X hX = μ ∧
        AnalysisBase.Transport.lawOfFun P Y hY = ν ∧ dist μ ν ^ 2 = ∫ (ω : Ω), ‖X ω - Y ω‖ ^ 2 ∂P
```

**Proof record:** [[Optimal-Coupling-Realization-On-Rich-Space.proof]]

## Lean dependencies

- [[Law-Of-L2-Random-Variable]]
- [[Rich-Probability-Space]]
<!-- generated:end -->
