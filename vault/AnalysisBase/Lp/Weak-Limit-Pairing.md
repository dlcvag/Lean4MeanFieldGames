---
type: "theorem"
title: "Pairing of a weakly convergent sequence in Lp"
summary: "If g_n converges weakly to v in L^p and f is in the conjugate space L^q, the integrals of g_n f converge to the integral of v f."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_pairing_of_weak"]
challenge: "Challenges.AnalysisBase.Lp.WeakLimitPairings"
task: "LP-WEAK-LIMIT-PAIRINGS"
sources: []
authored_by: ["claude"]
---

## Statement

Let $1\le p,q\le\infty$ be conjugate exponents and $g_n, v\in L^p(\mu;\mathbb R)$ with $\ell(g_n)\to\ell(v)$ for every continuous linear functional $\ell$ on $L^p$. Then $\int g_n f\,d\mu\to\int v f\,d\mu$ for every $f\in L^q(\mu)$.

## Why it matters

Passing to the limit in a term of the form $\int g_nf$ with a fixed test function is the basic step in every compactness argument, such as the limit passage for regularized solutions of a PDE system. The nonnegativity of weak limits is [[Ae-Nonneg-Of-Weakly-Tendsto]].

## Proof idea

The map $h\mapsto\int hf$ is a continuous linear functional on $L^p$ (Mathlib's `lpPairing`), so the hypothesis applies to it.

## Fidelity

Weak convergence is written out as convergence under every functional, with no reflexivity assumption, and $p$, $q$ are conjugate in the Mathlib sense, so $p=1$ and $p=\infty$ are allowed. A project lemma; its Lean proof is from the formalization of GomesUcer2026, moved into the library.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.WeakLimitPairings`

**Lean:** `AnalysisBase.Lp.tendsto_pairing_of_weak`, in `AnalysisBase.Lp.WeakLimitPairings`

```lean
AnalysisBase.Lp.tendsto_pairing_of_weak.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {μ : MeasureTheory.Measure Ω} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  {g : ℕ → ↥(MeasureTheory.Lp ℝ p μ)} {v : ↥(MeasureTheory.Lp ℝ p μ)}
  (hweak :
    ∀ (ℓ : StrongDual ℝ ↥(MeasureTheory.Lp ℝ p μ)),
      Filter.Tendsto (fun n => ℓ (g n)) Filter.atTop (nhds (ℓ v)))
  {f : Ω → ℝ} (hf : MeasureTheory.MemLp f q μ) :
  Filter.Tendsto (fun n => ∫ (z : Ω), ↑↑(g n) z * f z ∂μ) Filter.atTop
    (nhds (∫ (z : Ω), ↑↑v z * f z ∂μ))
```

**Proof record:** [[Weak-Limit-Pairing.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
