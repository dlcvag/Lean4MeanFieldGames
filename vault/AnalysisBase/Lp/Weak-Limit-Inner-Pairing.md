---
type: "theorem"
title: "Inner-product pairing of a weakly convergent sequence in Lp"
summary: "The vector-valued form of the weak-limit pairing, with the Euclidean inner product."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_inner_pairing_of_weak"]
challenge: "Challenges.AnalysisBase.Lp.WeakLimitPairings"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $p,q$ be conjugate exponents and $g_n,v\in L^p(\mu;\mathbb R^d)$ with $\ell(g_n)\to\ell(v)$ for every continuous linear functional $\ell$. Then $\int\langle g_n,f\rangle\,d\mu\to\int\langle v,f\rangle\,d\mu$ for every $f\in L^q(\mu;\mathbb R^d)$.

## Why it matters

Vector fields (momenta, fluxes, gradients) are paired with test fields in the same way as scalars in [[Weak-Limit-Pairing]].

## Proof idea

The map $h\mapsto\int\langle h,f\rangle$ is `lpPairing` for `innerSL`, a continuous linear functional on $L^p$.

## Fidelity

The space is `EuclideanSpace ℝ (Fin d)` with its inner product, as in the source. A project lemma; the Lean proof is from the GomesUcer2026 formalization.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.WeakLimitPairings`

**Lean:** `AnalysisBase.Lp.tendsto_inner_pairing_of_weak`, in `AnalysisBase.Lp.WeakLimitPairings`

```lean
AnalysisBase.Lp.tendsto_inner_pairing_of_weak.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  {d : ℕ} {g : ℕ → ↥(MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) p μ)}
  {v : ↥(MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) p μ)}
  (hweak :
    ∀ (ℓ : StrongDual ℝ ↥(MeasureTheory.Lp (EuclideanSpace ℝ (Fin d)) p μ)),
      Filter.Tendsto (fun n => ℓ (g n)) Filter.atTop (nhds (ℓ v)))
  {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : MeasureTheory.MemLp f q μ) :
  Filter.Tendsto (fun n => ∫ (z : Ω), inner ℝ (↑↑(g n) z) (f z) ∂μ) Filter.atTop
    (nhds (∫ (z : Ω), inner ℝ (↑↑v z) (f z) ∂μ))
```

**Proof record:** [[Weak-Limit-Inner-Pairing.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
