---
type: "theorem"
title: "Normalized representatives of BV functions on an interval"
summary: "On (0,T), a finite signed distributional derivative is exactly the Stieltjes measure of a normalized BV representative of minimal pointwise variation."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.interval_derivative_iff_normalized"]
challenge: "Challenges.AnalysisBase.BoundedVariation.SectionalBridge"
task: "INTERVAL-DISTRIBUTIONAL-BV-AND-NORMALIZED-REPRESENTATIVE"
sources: ["evansgariepy"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $T>0$, let $f:\mathbb R\to\mathbb R$, and let $\nu$ be a finite signed measure on $\mathbb R$. The following are equivalent.
- $f$ is integrable on $(0,T)$, $|\nu|(\mathbb R\setminus(0,T))=0$, and for every $C^1$ function $\psi$ with compact support contained in $(0,T)$, $\psi$ is $\nu$-integrable, $f\psi'$ is integrable on $(0,T)$, and $\int\psi\,d\nu=-\int_0^Tf\,\psi'\,dt$.
- There is $v:\mathbb R\to\mathbb R$, equal to $f$ almost everywhere on $(0,T)$ and of bounded pointwise variation on $\mathbb R$, which is right-continuous everywhere, continuous at $T$, constant on $(-\infty,0]$ and on $[T,\infty)$, whose Stieltjes measure is $\nu$, and such that $|\nu|(\mathbb R)=\operatorname{Var}(v;(0,T))=\inf\{\operatorname{Var}(w;(0,T)):w=f\text{ a.e. on }(0,T)\}$.

Here $\operatorname{Var}(w;(0,T))\in[0,\infty]$ is the pointwise variation of $w$ on the open interval.

## Why it matters

It is the one-dimensional bridge between distributional and pointwise BV, which the time slicing on the cylinder applies section by section; see [[Temporal-Sectional-Derivative-Reconstruction]].

## Proof idea

Given the distributional derivative, $f$ agrees a.e. with a constant plus the distribution function of $\nu$; this function is normalized and its Stieltjes measure is $\nu$. The variation of the normalized representative equals $|\nu|$ on $(0,T)$ and no representative has smaller pointwise variation. [[BV-Right-Continuous-Representative]], [[BV-Right-Limit-Stieltjes-Measure]] and [[BV-AE-Stieltjes-Measure-Invariance]] supply the normalization.

## Fidelity

Evans–Gariepy (1992), §5.10.1, Theorem 1, p. 217, proof pp. 217–219, and §5.1, Theorem 1, p. 167, for the measure interpretation. The normalization, the constant extension, the Stieltjes identity and the infimum over representatives are adapted conclusions; the book's essential variation by partitions through approximate-continuity points is not encoded, and no equivalence with it is claimed. Continuity at $T$ excludes an atom at $T$, which a jump exactly at $T$ would otherwise create. The derivative is a supplied measure on $\mathbb R$; transport to [[Bounded-Variation]] on $\mathbb R^1$ is not part of this statement. Not proved by BV-B2; open.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.SectionalBridge`

**Lean:** `AnalysisBase.BoundedVariation.interval_derivative_iff_normalized`, in `AnalysisBase.BoundedVariation.IntervalRepresentative`

```lean
AnalysisBase.BoundedVariation.interval_derivative_iff_normalized {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ)
  (ν : MeasureTheory.SignedMeasure ℝ) :
  (MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Ioo 0 T)) ∧
      (MeasureTheory.VectorMeasure.variation ν) (Set.Ioo 0 T)ᶜ = 0 ∧
        ∀ (ψ : ℝ → ℝ),
          ContDiff ℝ 1 ψ →
            HasCompactSupport ψ →
              tsupport ψ ⊆ Set.Ioo 0 T →
                MeasureTheory.VectorMeasure.Integrable ν ψ ∧
                  MeasureTheory.Integrable (fun t => f t * deriv ψ t)
                      (MeasureTheory.volume.restrict (Set.Ioo 0 T)) ∧
                    ∫ᵛ (t : ℝ), ψ t ∂•ν = -∫ (t : ℝ) in Set.Ioo 0 T, f t * deriv ψ t) ↔
    ∃ v,
      v =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 T)] f ∧
        ∃ (hv : BoundedVariationOn v Set.univ),
          (∀ (t : ℝ), ContinuousWithinAt v (Set.Ici t) t) ∧
            ContinuousAt v T ∧
              (∀ t ≤ 0, v t = v 0) ∧
                (∀ (t : ℝ), T ≤ t → v t = v T) ∧
                  ν = hv.vectorMeasure ∧
                    (MeasureTheory.VectorMeasure.variation ν) Set.univ =
                        eVariationOn v (Set.Ioo 0 T) ∧
                      (MeasureTheory.VectorMeasure.variation ν) Set.univ =
                        ⨅ w,
                          ⨅ (_ : w =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 T)] f),
                            eVariationOn w (Set.Ioo 0 T)
```

**Proof record:** [[Interval-Distributional-BV-And-Normalized-Representative.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
