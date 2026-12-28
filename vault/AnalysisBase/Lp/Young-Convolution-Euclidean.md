---
type: "theorem"
title: "Young's convolution inequality on Euclidean space"
summary: "On Euclidean space, the convolution of an Lp function and an Lq function lies in Lr, with norm at most the product of the norms, when 1 + 1/r = 1/p + 1/q."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.young_convolution_euclidean"]
challenge: "Challenges.AnalysisBase.Lp.Young"
task: "LP-YOUNG-EUCLIDEAN"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $1 \le p, q, r \le \infty$ with $1 + \frac1r = \frac1p + \frac1q$, where $\frac1\infty = 0$. Let $f \in L^p(\mathbb{R}^d)$ be real-valued, and let $g \in L^q(\mathbb{R}^d; F)$, where $F$ is a real Banach space. Then for almost every $x$, the function $y \mapsto f(y) \, g(x - y)$ is integrable. The convolution $f * g$, given by $(f * g)(x) = \int_{\mathbb{R}^d} f(y) \, g(x - y) \, dy$, lies in $L^r(\mathbb{R}^d; F)$, and
$$
\| f * g \|_{L^r} \le \| f \|_{L^p} \, \| g \|_{L^q}.
$$

## Why it matters

It's the basic $L^p$ bound for mollification and for convolution with kernels, such as the heat kernel, on $\mathbb{R}^d$.

## Proof idea

Apply [[Young-Convolution-Inequality]] with Lebesgue measure, which is invariant under translation and reflection.

## Fidelity

This is the form used for PDE on $\mathbb{R}^d$. Brezis (2011), Theorem 4.15 is the case $p = 1$, and Theorem 4.33 is the general real-valued case. The constant is $1$, as stated. It isn't the sharp Beckner–Brascamp–Lieb constant. Lebesgue measure on $\mathbb{R}^d$ is used. The hypothesis $r \ge 1$ isn't assumed, because the exponent relation with $p, q \ge 1$ implies it. In Lean, a Bochner integral is $0$ when its integrand isn't integrable, so the statement separately asserts almost-everywhere integrability, and without it the bound alone wouldn't say that the convolution is the integral. The $L^r$ membership includes measurability. The scalar factor is real-valued because that is what mollifiers and kernels need. The case $d = 0$ is allowed, and it's harmless.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.33, p. 117] generalized: Brezis states $\Vert f \star g\Vert_r \le \Vert f\Vert_p \Vert g\Vert_q$ on $\mathbb{R}^N$ for real functions with $1/r = 1/p + 1/q - 1 \ge 0$ (same exponent relation), leaving the proof to Exercise 4.30; here $g$ takes values in a real Banach space, and the statement adds almost-everywhere integrability of $y \mapsto f(y) g(x-y)$. Anchor: "Young's inequality".
- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.15, p. 104] generalized: this is the specialization of ours to p=1, q=r, real-valued g. Brezis already states a.e. integrability of the convolution integrand, L^q membership and the norm bound with constant 1. His formula $\int f(x-y)g(y)\,dy$ equals ours $\int f(y)g(x-y)\,dy$ by the substitution y -> x-y. Ours permits all Young exponent triples and real Banach-valued g. Anchor: "Theorem 4.15 (Young)".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Young`

**Lean:** `AnalysisBase.Lp.young_convolution_euclidean`, in `AnalysisBase.Lp.Young`

```lean
AnalysisBase.Lp.young_convolution_euclidean.{u_1} {d : ℕ} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {p q r : ENNReal} (hp : 1 ≤ p) (hq : 1 ≤ q)
  (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹) {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → F}
  (hf : MeasureTheory.MemLp f p MeasureTheory.volume)
  (hg : MeasureTheory.MemLp g q MeasureTheory.volume) :
  (∀ᵐ (x : EuclideanSpace ℝ (Fin d)),
      MeasureTheory.ConvolutionExistsAt f g x (ContinuousLinearMap.lsmul ℝ ℝ)
        MeasureTheory.volume) ∧
    MeasureTheory.MemLp
        (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) r
        MeasureTheory.volume ∧
      MeasureTheory.eLpNorm
          (MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) r
          MeasureTheory.volume ≤
        MeasureTheory.eLpNorm f p MeasureTheory.volume *
          MeasureTheory.eLpNorm g q MeasureTheory.volume
```

**Proof record:** [[Young-Convolution-Euclidean.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
