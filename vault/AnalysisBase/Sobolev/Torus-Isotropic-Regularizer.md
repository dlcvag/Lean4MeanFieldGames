---
type: "definition"
title: "Isotropic p-regularizer on the torus Sobolev space"
summary: "For p > 1, the functional v to the integral of |u|^{p-2} u v plus the integral of |Du|^{p-2} Du . Dv on W^{1,p} of the torus, with |Du| the Euclidean length of the gradient."
tags: ["analysis", "sobolev-spaces", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Sobolev.Torus.regularizerIso", "AnalysisBase.Sobolev.Torus.isoPairing", "AnalysisBase.Sobolev.Torus.isoFluxCoord", "AnalysisBase.Sobolev.Torus.isoFlux", "AnalysisBase.Sobolev.Torus.memLp_isoFluxCoord", "AnalysisBase.Sobolev.Torus.continuous_isoFluxCoord", "AnalysisBase.Sobolev.Torus.abs_isoFluxCoord_le", "AnalysisBase.Sobolev.Torus.isoFluxCoord_growth"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $d$ be a natural number and $p > 1$ real, with conjugate exponent $q = p/(p-1)$. For $u \in W^{1,p}(\mathbb{T}^d)$, the [[Torus-Sobolev-Space]] with normalized Haar measure ([[Torus-Measure]]), the isotropic regularizer $R(u)$ is the continuous linear functional on $W^{1,p}(\mathbb{T}^d)$
$$
\langle R(u), v \rangle = \int_{\mathbb{T}^d} |u|^{p-2}\,u\,v\,dx + \int_{\mathbb{T}^d} |Du|^{p-2}\,Du \cdot Dv\,dx,
$$
where $Du$ is the [[Torus-Gradient-Field]] and $|Du|$ its Euclidean length. It is formed as the [[Lp-Duality-Map]] of the value of $u$, applied to the value of $v$, plus, for each coordinate $i$, the Hölder pairing of the $i$th flux $|Du|^{p-2}\,\partial_i u$, a class in $L^q(\mathbb{T}^d)$, with $\partial_i v$. The $i$th flux is the $i$th coordinate of the [[Power-Map]] of $Du(x)$.

## Why it matters

It is the $p$-Laplacian regularization $|u|^{p-2}u - \operatorname{div}(|Du|^{p-2}Du)$ in weak form: a monotone, hemicontinuous operator with $\langle R(u), u \rangle = \|u\|_{L^p}^p + \||Du|\|_{L^p}^p$, which makes the regularized mean-field game operator coercive ([[Power-Growth-Value-Regularizer]]).

## Behaviour

`AnalysisBase.Sobolev.Torus.regularizerIso_apply` is the integral formula above, `regularizerIso_self` the energy identity, and `isMonotoneOperator_regularizerIso` and `isHemicontinuousOperator_regularizerIso` give monotonicity and hemicontinuity. `norm_rpow_le_regularizerIso_self` bounds $\|u\|_{W^{1,p}}^p$ by $\langle R(u), u \rangle$. All are in `AnalysisBase.Sobolev.TorusRegularizerIsotropic`. It differs from the coordinatewise regularizer, which uses $\sum_i |\partial_i u|^{p-2}\partial_i u\,\partial_i v$, unless $d = 1$ or $p = 2$.

The other declarations of this note are the pieces of the construction: `isoPairing` is the Hölder pairing of an $L^q$ class with $L^p$, `isoFluxCoord` the $i$th coordinate of $w \mapsto |w|^{p-2}w$ on $\mathbb{R}^d$, and `isoFlux` the $L^q$ class of the $i$th flux, which needs the lemmas `memLp_isoFluxCoord`, `continuous_isoFluxCoord`, `abs_isoFluxCoord_le` and `isoFluxCoord_growth` to be formed.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), the last term of equation `defAepsi` (lines 924–930 of the revised source), with $p = \bar\gamma$: $\int (|Du|^{\bar\gamma-2} Du \cdot D\nu + |u|^{\bar\gamma-2} u\,\nu)\,dx$.
- It matches the source's formula for general $p > 1$; the paper's $|Du|$ is Euclidean, as here. The definitions are in `AnalysisBase.Spec.Sobolev.TorusRegularizerIso`; the helpers were private in `AnalysisBase.Sobolev.TorusRegularizerIsotropic` before they moved there.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Sobolev.Torus.regularizerIso`, in `AnalysisBase.Spec.Sobolev.TorusRegularizerIso`

```lean
AnalysisBase.Sobolev.Torus.regularizerIso {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
  (u : ↥(AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal p))) :
  StrongDual ℝ ↥(AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal p))
```

## Lean dependencies

- [[Torus-Gradient-Field]]
- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
