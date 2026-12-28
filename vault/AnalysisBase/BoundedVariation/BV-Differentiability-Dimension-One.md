---
type: "theorem"
title: "Differentiability of functions of locally bounded variation on the line in the essential supremum sense"
summary: "For f of locally bounded variation on the line, at almost every point the essential supremum of |f(y) - f(x) - Df(x)(y - x)| over B(x,r) is o(r), where Df is the density of the absolutely continuous part of the derivative measure. This is the endpoint n = 1, 1* = infinity of the L^{1*} differentiability theorem."
tags: ["analysis", "bounded-variation", "differentiability", "fine-properties", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_ae_linfty_differentiable_dim_one"]
challenge: "Challenges.AnalysisBase.BoundedVariation.BVDifferentiabilityLine"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $E = \mathbb{R}^1$ carry its Euclidean norm and Lebesgue measure $\mathcal{L}^1$, and let $f : E \to \mathbb{R}$ be of locally bounded variation: for every open $V \subseteq E$ with compact closure, $f$ is integrable on $V$ and has finite variation $V_V(f) < \infty$ in the sense of [[Bounded-Variation]].

The derivative $[Df]$ of $f$ enters through data that satisfy the conclusions of [[BV-Loc-Structure-Theorem]] and [[BV-Loc-Lebesgue-Decomposition]] with $U = E$. Such data exist for every $f \in BV_{\mathrm{loc}}(E)$. They are:

* a Borel measure $\mu$ on $E$ with $\mu(K) < \infty$ for every compact $K$, and a map $\sigma : E \to E$ that is $\mu$-almost everywhere equal to a strongly measurable map, with $|\sigma| = 1$ $\mu$-almost everywhere, such that
$$\int_E f \,\varphi' \,dx = -\int_E \varphi \, \sigma \,d\mu \qquad \text{for every } \varphi \in C^1_c(E; E),$$
so that the derivative measure is $[Df] = \sigma\mu$;
* a Borel set $N \subseteq E$ with $\mathcal{L}^1(N) = 0$ such that the restriction of $\mu$ to $E \setminus N$ is absolutely continuous with respect to $\mathcal{L}^1$ (the singular part of $[Df]$ is carried by $N$);
* a locally integrable map $g : E \to E$ such that for every compact $K$ and every Borel set $A \subseteq K$,
$$\int_{A \setminus N} \sigma \,d\mu = \int_A g \,dx .$$

So $g$ is the density $Df$ of the absolutely continuous part of $[Df]$, up to a null set. Here $E$ is identified with $\mathbb{R}$ in the products $\varphi\,\sigma$ and $g(x)(y-x)$, which are inner products in $E$, and in $\varphi'$, which is the divergence.

Write $B(x,r)$ for the open ball, the interval $(x - r, x + r)$. Then for $\mathcal{L}^1$-almost every $x \in E$,
$$\frac{1}{r}\;\operatorname*{ess\,sup}_{y \in B(x,r)} \bigl|f(y) - f(x) - g(x)(y - x)\bigr| \longrightarrow 0 \qquad (r \to 0^+).$$
The essential supremum is taken in $[0,\infty]$, so its finiteness for small $r$ is part of the claim.

## Why it matters

It completes [[BV-Differentiability-Lpstar]] at the endpoint: the critical exponent $1^* = n/(n-1)$ is $\infty$ for $n = 1$. Near almost every point, a function of locally bounded variation on the line is approximated by its tangent line uniformly, up to a null set, and not only in an average.

## Proof idea

**The oscillation is bounded by the variation.** Let $B = B(x,r)$, and let $\eta, \chi$ be continuous probability densities supported in a closed ball inside $B$. The difference $\Phi$ of their distribution functions is $C^1$, has compact support in $B$, satisfies $|\Phi| \le 1$ because both distribution functions take values in $[0,1]$, and $\Phi' = \eta - \chi$. It is therefore an admissible test field, and for every locally integrable $u$
$$\left|\int u\,\eta\,dy - \int u\,\chi\,dy\right| \le V_B(u).$$
Take for $\chi$ the standard mollifier of radius $r/2$ centred at $x$, which is at most $4/\mathcal{L}^1(B)$, and for $\eta$ the mollifier of radius $1/(k+1)$ centred at $y \in B$. As $k \to \infty$ the first integral tends to $u(y)$ for almost every $y$. Hence, for almost every $y \in B$,
$$|u(y)| \le V_B(u) + \frac{4}{\mathcal{L}^1(B)}\int_B |u|\,dz .$$

**Conclusion.** Apply this to $u(y) = f(y) - f(x) - g(x)(y-x)$ at a good point $x$ of Step 1 of the proof of [[BV-Differentiability-Lpstar]]. The variation of $u$ in $B$ is at most $\int_B |g - g(x)|\,dy + \mu(B \cap N)$, which is $o(r)$ since $\mathcal{L}^1(B) = 2r$, and the average of $|u|$ over $B$ is $o(r)$ by the $L^1$ form of the theorem, which holds in every dimension.

## Fidelity

The source is Evans and Gariepy (2015), Section 6.1.1, Theorem 6.1, printed p. 258. The book states the theorem for $\mathbb{R}^n$ with $1^* = n/(n-1)$, and doesn't say what it means for $n = 1$. This note proves the endpoint reading $1^* = \infty$, which the book does not print:

- **Exponent.** The $L^{1^*}$ average over $B(x,r)$ is replaced by the essential supremum over $B(x,r)$, the limit of the $L^p$ averages as $p \to \infty$. In Lean it is `eLpNorm` with exponent $\infty$ for Lebesgue measure restricted to the ball. No normalization by $\mathcal{L}^1(B(x,r))$ is needed at this exponent.
- **Essential supremum, not supremum.** For the given representative $f$ the supremum can fail to be $o(r)$: changing $f$ on a countable dense set can spoil it at almost every point and changes neither the hypotheses nor the data.
- **Proof.** The last step of the printed proof uses the Poincaré inequality of Theorem 5.10(ii), which needs $n \ge 2$. Here it is replaced by the bound of the oscillation by the variation. The good points, the variation of the remainder and the $L^1$ form are those of the printed proof.
- **$Df$ and $[Df]_s$ are given as data,** and the balls are open, as in [[BV-Differentiability-Lpstar]], whose Fidelity section gives the reasons. The open and closed balls differ by a null set, so the essential supremum is the same.

Vacuity check: the hypotheses are met by $f = 0$, $\mu = 0$, $N = \emptyset$, $g = 0$, by $f(t) = |t|$ with $\mu = \mathcal{L}^1$, $\sigma = g = \operatorname{sign}$ and $N = \emptyset$, and by the data of every $f \in BV_{\mathrm{loc}}(\mathbb{R})$. The remainder is almost everywhere strongly measurable, so the essential supremum is not a junk value.

## References

- [@evansgariepy2015, Theorem 6.1, p. 258] variant: the endpoint $n = 1$, $1^* = \infty$, with the average read as an essential supremum, which the book does not discuss. Anchor: "Differentiability for BV functions".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.BVDifferentiabilityLine`

**Lean:** `AnalysisBase.BoundedVariation.bv_ae_linfty_differentiable_dim_one`, in `AnalysisBase.BoundedVariation.BVDifferentiabilityLine`

```lean
AnalysisBase.BoundedVariation.bv_ae_linfty_differentiable_dim_one
  {f : AnalysisBase.BoundedVariation.E 1 → ℝ}
  (hf :
    ∀ (V : Set (AnalysisBase.BoundedVariation.E 1)),
      IsOpen V → IsCompact (closure V) → AnalysisBase.BoundedVariation.MemBV V f)
  {μ : MeasureTheory.Measure (AnalysisBase.BoundedVariation.E 1)}
  {σ g : AnalysisBase.BoundedVariation.E 1 → AnalysisBase.BoundedVariation.E 1}
  {N : Set (AnalysisBase.BoundedVariation.E 1)}
  (hμK : ∀ (K : Set (AnalysisBase.BoundedVariation.E 1)), IsCompact K → μ K < ⊤)
  (hσm : MeasureTheory.AEStronglyMeasurable σ μ)
  (hσ : ∀ᵐ (x : AnalysisBase.BoundedVariation.E 1) ∂μ, ‖σ x‖ = 1)
  (hrep :
    ∀ (φ : AnalysisBase.BoundedVariation.E 1 → AnalysisBase.BoundedVariation.E 1),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          ∫ (x : AnalysisBase.BoundedVariation.E 1), f x * AnalysisBase.BoundedVariation.div φ x =
            -∫ (x : AnalysisBase.BoundedVariation.E 1), inner ℝ (φ x) (σ x) ∂μ)
  (hN : MeasurableSet N) (hN0 : MeasureTheory.volume N = 0)
  (hac : (μ.restrict Nᶜ).AbsolutelyContinuous MeasureTheory.volume)
  (hg : MeasureTheory.LocallyIntegrable g MeasureTheory.volume)
  (hdec :
    ∀ (K : Set (AnalysisBase.BoundedVariation.E 1)),
      IsCompact K →
        ∀ (A : Set (AnalysisBase.BoundedVariation.E 1)),
          MeasurableSet A →
            A ⊆ K →
              ∫ (x : AnalysisBase.BoundedVariation.E 1) in A ∩ Nᶜ, σ x ∂μ =
                ∫ (x : AnalysisBase.BoundedVariation.E 1) in A, g x) :
  ∀ᵐ (x : AnalysisBase.BoundedVariation.E 1),
    Filter.Tendsto
      (fun r =>
        ENNReal.ofReal r⁻¹ *
          MeasureTheory.eLpNorm (fun y => f y - f x - inner ℝ (g x) (y - x)) ⊤
            (MeasureTheory.volume.restrict (Metric.ball x r)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

**Proof record:** [[BV-Differentiability-Dimension-One.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
