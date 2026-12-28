---
type: "theorem"
title: "Bounded L1-convergent sequences converge weakly in Lp"
summary: "A sequence bounded in Lp, 1 < p ≤ infinity, converging in L1 converges weakly in Lp to the same limit."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.memLp_and_weakly_tendsto_of_tendsto_L1"]
challenge: "Challenges.AnalysisBase.Lp.AeLimits"
task: "WEAK-LIMIT-OF-L1-LIMIT"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(f_n)$ be bounded in $L^p(\mu)$, and let $f$ be measurable with $\Vert f_n - f\Vert_1 \to 0$. Then $f \in L^p(\mu)$ and $f_n \rightharpoonup f$ weakly in $L^p$.

Here $1 < p \le \infty$, $q$ is the conjugate exponent ($q = p/(p-1)$, and $q = 1$ when $p = \infty$), and $f_n \rightharpoonup f$ weakly in $L^p$ means $\int f_n g \to \int f g$ for every $g \in L^q$. At $p = \infty$ this is weak-* convergence in $\sigma(L^\infty, L^1)$.

## Why it matters

Strong convergence of densities and gradients is what lets the existence proofs pass to the limit in nonlinear terms. These results upgrade the weak or pointwise convergence that compactness gives to strong convergence, or identify the weak limit with the pointwise one.

## Fidelity

Brezis (2011), Exercise 4.16, question 2, printed p. 123, for $1 < p < \infty$. The case $p = \infty$, with $q = 1$ and weak-* convergence, is added here, as section 14 of `plan.md` asks: for $g \in L^1$, split $g$ into a bounded part, against which $L^1$ convergence suffices, and a part small in $L^1$, against which the $L^\infty$ bound suffices. The endpoint $p = 1$ is left out, as in Brezis, because there the statement isn't this theorem but Hölder's inequality: for $g \in L^\infty$, $\lvert \int (f_n - f) g \rvert \le \Vert f_n - f \Vert_1 \Vert g \Vert_\infty \to 0$, and $f \in L^1$ since $f_n \in L^1$ and $\Vert f_n - f \Vert_1$ is eventually finite, so the boundedness hypothesis, which is the content of the result for $p > 1$, plays no part. Brezis's Chapter 4 works on a $\sigma$-finite measure space, but the proof doesn't use $\sigma$-finiteness, and section 14 of `plan.md` allows any measure for $L^p$ estimates; an auditor should check this. The $L^1$ distance is Lean's `eLpNorm` with exponent $1$, valued in $[0, \infty]$, so the hypothesis isn't vacuous when $f_n - f$ isn't integrable. Measurability of $f$ is stated, as Brezis's norm $\Vert f_n - f\Vert_1$ presupposes it. Weak convergence is tested against $g \in L^q$, as in [[Weak-Limit-Of-AE-Limit]].

## References

- [@brezisFunctionalAnalysisSobolev2010, Exercise 4.16, question 2, p. 123] generalized: Brezis takes $1 < p < \infty$ on a $\sigma$-finite measure space (p. 118), with the a.e. convergence of question 1 replaced by $\Vert f_n - f\Vert_1 \to 0$; this note also treats $p = \infty$ (weak-* convergence against $L^1$), allows any measure, and states that $f$ is measurable. Anchor: "Same conclusion if assumption".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.AeLimits`

**Lean:** `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_tendsto_L1`, in `AnalysisBase.Lp.AeLimits`

```lean
AnalysisBase.Lp.memLp_and_weakly_tendsto_of_tendsto_L1.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {p q : ENNReal} [p.HolderConjugate q] (hp : 1 < p) {f : ℕ → α → ℝ}
  {f₀ : α → ℝ} (hf : ∀ (n : ℕ), MeasureTheory.MemLp (f n) p μ)
  (hbdd : ∃ C, ∀ (n : ℕ), MeasureTheory.eLpNorm (f n) p μ ≤ ENNReal.ofReal C)
  (hf₀ : MeasureTheory.AEStronglyMeasurable f₀ μ)
  (hL1 : Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n - f₀) 1 μ) Filter.atTop (nhds 0)) :
  MeasureTheory.MemLp f₀ p μ ∧
    ∀ (g : α → ℝ),
      MeasureTheory.MemLp g q μ →
        Filter.Tendsto (fun n => ∫ (x : α), f n x * g x ∂μ) Filter.atTop
          (nhds (∫ (x : α), f₀ x * g x ∂μ))
```

**Proof record:** [[Weak-Limit-Of-L1-Limit.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
