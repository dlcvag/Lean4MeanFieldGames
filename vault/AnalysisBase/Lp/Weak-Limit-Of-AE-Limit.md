---
type: "theorem"
title: "Bounded almost-everywhere convergent sequences converge weakly"
summary: "A sequence bounded in Lp, 1 < p ≤ infinity, converging almost everywhere converges weakly to the same limit."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.memLp_and_weakly_tendsto_of_ae_tendsto"]
challenge: "Challenges.AnalysisBase.Lp.AeLimits"
task: "WEAK-LIMIT-OF-AE-LIMIT"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(f_n)$ be bounded in $L^p(\mu)$ with $f_n \to f$ almost everywhere. Then $f \in L^p(\mu)$ and $f_n \rightharpoonup f$ weakly in $L^p$.

Here $1 < p \le \infty$, $q$ is the conjugate exponent ($q = p/(p-1)$, and $q = 1$ when $p = \infty$), and $f_n \rightharpoonup f$ weakly in $L^p$ means $\int f_n g \to \int f g$ for every $g \in L^q$. At $p = \infty$ this is weak-* convergence in $\sigma(L^\infty, L^1)$.

## Why it matters

Strong convergence of densities and gradients is what lets the existence proofs pass to the limit in nonlinear terms. These results upgrade the weak or pointwise convergence that compactness gives to strong convergence, or identify the weak limit with the pointwise one.

## Fidelity

Brezis (2011), Exercise 4.16, question 1, printed p. 123, for $1 < p < \infty$. The case $p = \infty$, with $q = 1$ and weak-* convergence, is added here, as section 14 of `plan.md` asks: it follows by dominated convergence, since $|f_n g| \le C|g|$ with $g \in L^1$. Brezis's Chapter 4 works on a $\sigma$-finite measure space, but the proof doesn't use $\sigma$-finiteness, and section 14 of `plan.md` allows any measure for $L^p$ estimates; an auditor should check this. Weak convergence is tested against $g \in L^q$, which is the topology $\sigma(L^p, L^q)$ by the Riesz representation theorem, Brezis, Theorem 4.11, valid for any measure when $1 < p < \infty$. The bound is on Lean's `eLpNorm`, valued in $[0, \infty]$, so it can't hold vacuously, and the limit's membership in $L^p$, which Brezis leaves implicit in $f_n \rightharpoonup f$, is part of the conclusion. All integrals are of integrable functions, by Hölder.

## References

- [@brezisFunctionalAnalysisSobolev2010, Exercise 4.16, question 1, p. 123] generalized: Brezis takes $1 < p < \infty$ on a $\sigma$-finite measure space (p. 118) and asks for weak $\sigma(L^p, L^{p'})$ convergence; this note also treats $p = \infty$ (weak-* convergence against $L^1$), allows any measure, and concludes that the limit lies in $L^p$. Anchor: "be a sequence in".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.AeLimits`

**Lean:** `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_ae_tendsto`, in `AnalysisBase.Lp.AeLimits`

```lean
AnalysisBase.Lp.memLp_and_weakly_tendsto_of_ae_tendsto.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {p q : ENNReal} [p.HolderConjugate q] (hp : 1 < p) {f : ℕ → α → ℝ}
  {f₀ : α → ℝ} (hf : ∀ (n : ℕ), MeasureTheory.MemLp (f n) p μ)
  (hbdd : ∃ C, ∀ (n : ℕ), MeasureTheory.eLpNorm (f n) p μ ≤ ENNReal.ofReal C)
  (hae : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (f₀ x))) :
  MeasureTheory.MemLp f₀ p μ ∧
    ∀ (g : α → ℝ),
      MeasureTheory.MemLp g q μ →
        Filter.Tendsto (fun n => ∫ (x : α), f n x * g x ∂μ) Filter.atTop
          (nhds (∫ (x : α), f₀ x * g x ∂μ))
```

**Proof record:** [[Weak-Limit-Of-AE-Limit.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
