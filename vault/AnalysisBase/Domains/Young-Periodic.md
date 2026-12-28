---
type: "theorem"
title: "Youngs inequality for a kernel and a periodic function"
summary: "The convolution of a kernel on Euclidean space with a periodic function is periodic and bounded on the unit cell, using the sum of the kernel norms over integer translates of the cell."
tags: ["analysis", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.young_periodic"]
challenge: "Challenges.AnalysisBase.Domains.PeriodicConvolution"
task: "PERIODIC-YOUNG"
sources: []
authored_by: ["claude"]
---

## Statement

Let $Q = (0, 1]^d$. Let $1 \le p, q, r \le \infty$ with $1 + \frac1r = \frac1p + \frac1q$, where $\frac1\infty = 0$. Let $k : \mathbb{R}^d \to \mathbb{R}$ be measurable with $\sum_{n \in \mathbb{Z}^d} \Vert k \Vert_{L^q(Q + n)} < \infty$, and let $f : \mathbb{R}^d \to F$ be $\mathbb{Z}^d$-periodic with $f \in L^p(Q; F)$, where $F$ is a real Banach space. Then for almost every $x$, the function $y \mapsto k(y) f(x - y)$ is integrable on $\mathbb{R}^d$. The convolution $k * f$ is periodic, lies in $L^r(Q; F)$, and
$$
\Vert k * f \Vert_{L^r(Q)} \le \Bigl( \sum_{n \in \mathbb{Z}^d} \Vert k \Vert_{L^q(Q + n)} \Bigr) \Vert f \Vert_{L^p(Q)}.
$$

## Why it matters

It's the $L^p$--$L^r$ bound for kernels on $\mathbb{R}^d$ acting on the torus, such as the heat kernel, whose norm in this form is finite.

## Proof idea

Periodize: $k * f = (Pk) *_{\mathbb{T}^d} f$ with $Pk = \sum_n k(\cdot + n)$. Minkowski gives $\Vert Pk \Vert_{L^q(\mathbb{T}^d)} \le \sum_n \Vert k \Vert_{L^q(Q + n)}$, and then [[Young-Convolution-Inequality]] applies on the torus.

## Fidelity

The sum of norms is needed: the plain $L^q(\mathbb{R}^d)$ norm isn't enough for $q > 1$, because for $f = 1$ and a nonnegative $k$ in $L^q$ but not $L^1$, the integral diverges. The statement uses the periodic model on the cell, per the provisional torus model in section 14 of plan.md, and doesn't use `UnitAddTorus`, so it stays valid if that part of the model changes. The bound was derived by hand before being stated, and isn't from a cited source. Periodicity holds at every point, because the integrands agree exactly. The case $d = 0$ is allowed.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.PeriodicConvolution`

**Lean:** `AnalysisBase.Domains.young_periodic`, in `AnalysisBase.Domains.PeriodicConvolution`

```lean
AnalysisBase.Domains.young_periodic.{u_1} {d : ℕ} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {p q r : ENNReal} (hp : 1 ≤ p) (hq : 1 ≤ q)
  (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹) {k : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
  (hk : MeasureTheory.AEStronglyMeasurable k MeasureTheory.volume)
  (hkq :
    ∑' (n : Fin d → ℤ),
        MeasureTheory.eLpNorm k q
          (MeasureTheory.volume.restrict
            ((fun x => x + WithLp.toLp 2 fun i => ↑(n i)) ''
              {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioc 0 1})) ≠
      ⊤)
  (hper :
    ∀ (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)), f (x + WithLp.toLp 2 fun i => ↑(n i)) = f x)
  (hf :
    MeasureTheory.MemLp f p
      (MeasureTheory.volume.restrict {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioc 0 1})) :
  (∀ᵐ (x : EuclideanSpace ℝ (Fin d)),
      MeasureTheory.ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ)
        MeasureTheory.volume) ∧
    (∀ (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
        MeasureTheory.convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume
            (x + WithLp.toLp 2 fun i => ↑(n i)) =
          MeasureTheory.convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume x) ∧
      MeasureTheory.MemLp
          (MeasureTheory.convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) r
          (MeasureTheory.volume.restrict {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioc 0 1}) ∧
        MeasureTheory.eLpNorm
            (MeasureTheory.convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) r
            (MeasureTheory.volume.restrict {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioc 0 1}) ≤
          (∑' (n : Fin d → ℤ),
              MeasureTheory.eLpNorm k q
                (MeasureTheory.volume.restrict
                  ((fun x => x + WithLp.toLp 2 fun i => ↑(n i)) ''
                    {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioc 0 1}))) *
            MeasureTheory.eLpNorm f p
              (MeasureTheory.volume.restrict {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioc 0 1})
```

**Proof record:** [[Young-Periodic.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
