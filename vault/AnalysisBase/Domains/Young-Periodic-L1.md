---
type: "theorem"
title: "Youngs inequality for an integrable kernel and a periodic function"
summary: "For an integrable kernel on Euclidean space and a periodic function, the convolution is bounded on the unit cell by the product of the norms."
tags: ["analysis", "torus", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Domains.young_periodic_L1"]
challenge: "Challenges.AnalysisBase.Domains.PeriodicConvolution"
task: "PERIODIC-YOUNG-L1"
sources: []
authored_by: ["claude"]
---

## Statement

Let $Q = (0, 1]^d$. Let $1 \le p \le \infty$, let $k \in L^1(\mathbb{R}^d)$ be real-valued, and let $f : \mathbb{R}^d \to F$ be $\mathbb{Z}^d$-periodic with $f \in L^p(Q; F)$, where $F$ is a real Banach space. Then the integral defining $k * f$ converges for almost every $x$, and $k * f \in L^p(Q; F)$ with $\Vert k * f \Vert_{L^p(Q)} \le \Vert k \Vert_{L^1(\mathbb{R}^d)} \Vert f \Vert_{L^p(Q)}$.

## Why it matters

It's the bound for mollifiers on the torus, in the form most used.

## Proof idea

The case $q = 1$ of [[Young-Periodic]], since the sum of $L^1(Q + n)$ norms is $\Vert k \Vert_{L^1(\mathbb{R}^d)}$.

## Fidelity

The sibling has this only for its bump kernel. The statement uses the periodic model on the cell. The case $d = 0$ is allowed.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.PeriodicConvolution`

**Lean:** `AnalysisBase.Domains.young_periodic_L1`, in `AnalysisBase.Domains.PeriodicConvolution`

```lean
AnalysisBase.Domains.young_periodic_L1.{u_1} {d : ℕ} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {p : ENNReal} (hp : 1 ≤ p) {k : EuclideanSpace ℝ (Fin d) → ℝ}
  {f : EuclideanSpace ℝ (Fin d) → F} (hk : MeasureTheory.MemLp k 1 MeasureTheory.volume)
  (hper :
    ∀ (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)), f (x + WithLp.toLp 2 fun i => ↑(n i)) = f x)
  (hf :
    MeasureTheory.MemLp f p
      (MeasureTheory.volume.restrict {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioc 0 1})) :
  (∀ᵐ (x : EuclideanSpace ℝ (Fin d)),
      MeasureTheory.ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ)
        MeasureTheory.volume) ∧
    MeasureTheory.MemLp
        (MeasureTheory.convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) p
        (MeasureTheory.volume.restrict {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioc 0 1}) ∧
      MeasureTheory.eLpNorm
          (MeasureTheory.convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) p
          (MeasureTheory.volume.restrict {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioc 0 1}) ≤
        MeasureTheory.eLpNorm k 1 MeasureTheory.volume *
          MeasureTheory.eLpNorm f p
            (MeasureTheory.volume.restrict {x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioc 0 1})
```

**Proof record:** [[Young-Periodic-L1.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
