---
type: "theorem"
title: "Young's convolution inequality"
summary: "On an abelian group with an invariant measure, the convolution of an Lp function and an Lq function lies in Lr, with norm at most the product of the norms, when 1 + 1/r = 1/p + 1/q."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.young_convolution"]
challenge: "Challenges.AnalysisBase.Lp.Young"
task: "LP-YOUNG"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $G$ be an abelian group with measurable addition and negation, and let $\mu$ be a $\sigma$-finite measure on $G$ that is invariant under translation and under $x \mapsto -x$. Let $1 \le p, q, r \le \infty$ with $1 + \frac1r = \frac1p + \frac1q$, where $\frac1\infty = 0$. Let $f \in L^p(\mu)$ be real-valued, and let $g \in L^q(\mu; F)$, where $F$ is a real Banach space. Then for almost every $x$, the function $y \mapsto f(y) \, g(x - y)$ is integrable. The convolution $f * g$, given by $(f * g)(x) = \int_G f(y) \, g(x - y) \, d\mu(y)$, lies in $L^r(\mu; F)$, and
$$
\| f * g \|_{L^r} \le \| f \|_{L^p} \, \| g \|_{L^q}.
$$

## Why it matters

It's the basic $L^p$ bound for mollification and for convolution with kernels, such as the heat kernel. One proof serves $\mathbb{R}^d$ and the torus group, since it uses only the invariance of the measure.

## Proof idea

If $p = 1$ or $q = 1$, apply Minkowski's integral inequality and translation invariance. Otherwise, split $|f(y)| \, |g(x - y)|$ into three factors, apply Hölder's inequality twice and then Tonelli. If $r = \infty$, the exponents $p$ and $q$ are conjugate, and Hölder's inequality gives a bound at every point.

## Fidelity

It's stated on a group because the proof uses only translation and reflection invariance, and both $\mathbb{R}^d$ and the torus group are instances. Reflection invariance is automatic for Haar measure on a locally compact abelian group, but not for an invariant measure on a general measurable group, so it's assumed. Brezis (2011), Theorem 4.15 is the case $p = 1$ on $\mathbb{R}^N$, and Theorem 4.33 is the general real-valued case there.

The constant is $1$, as stated, and isn't the sharp Beckner–Brascamp–Lieb constant. The hypothesis $r \ge 1$ isn't assumed, because the exponent relation with $p, q \ge 1$ implies it. In Lean, a Bochner integral is $0$ when its integrand isn't integrable, so the statement separately asserts almost-everywhere integrability, and without it the bound alone wouldn't say that the convolution is the integral. The $L^r$ membership includes measurability. The scalar factor is real-valued because that is what mollifiers and kernels need.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.33, p. 117] generalized: Brezis states $\Vert f \star g\Vert_r \le \Vert f\Vert_p \Vert g\Vert_q$ on $\mathbb{R}^N$ with Lebesgue measure for real functions and $1/r = 1/p + 1/q - 1 \ge 0$ (same exponent relation); here the setting is an abelian group with a $\sigma$-finite measure invariant under translation and reflection, $g$ takes values in a real Banach space, and almost-everywhere integrability is asserted. Anchor: "Young's inequality".
- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.15, p. 104] generalized: this is the specialization of ours to p=1, q=r, real-valued g and Euclidean space with Lebesgue measure. Brezis already states a.e. integrability of the convolution integrand, L^q membership and the norm bound with constant 1. His formula $\int f(x-y)g(y)\,dy$ equals ours $\int f(y)g(x-y)\,dy$ by the substitution y -> x-y. Ours permits all Young exponent triples and real Banach-valued g on a sigma-finite abelian measurable group with translation- and reflection-invariant measure. Anchor: "Theorem 4.15 (Young)".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Young`

**Lean:** `AnalysisBase.Lp.young_convolution`, in `AnalysisBase.Lp.Young`

```lean
AnalysisBase.Lp.young_convolution.{u_1, u_2} {G : Type u_1} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G] {μ : MeasureTheory.Measure G} [MeasureTheory.SigmaFinite μ]
  [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {F : Type u_2} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {p q r : ENNReal} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)
  {f : G → ℝ} {g : G → F} (hf : MeasureTheory.MemLp f p μ) (hg : MeasureTheory.MemLp g q μ) :
  (∀ᵐ (x : G) ∂μ, MeasureTheory.ConvolutionExistsAt f g x (ContinuousLinearMap.lsmul ℝ ℝ) μ) ∧
    MeasureTheory.MemLp (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) μ) r μ ∧
      MeasureTheory.eLpNorm (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) μ) r μ ≤
        MeasureTheory.eLpNorm f p μ * MeasureTheory.eLpNorm g q μ
```

**Proof record:** [[Young-Convolution-Inequality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
