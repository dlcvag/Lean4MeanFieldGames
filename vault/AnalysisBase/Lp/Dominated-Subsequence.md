---
type: "theorem"
title: "Dominated subsequences of convergent sequences in Lp"
summary: "A sequence converging in Lp has an almost everywhere convergent subsequence dominated by one Lp function."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.exists_subseq_ae_tendsto_dominated"]
challenge: "Challenges.AnalysisBase.Lp.DominatedSubsequence"
task: "DOMINATED-SUBSEQUENCE"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $1 \le p \le \infty$ and $f_n \to f$ in $L^p(\mu)$. Then there are a subsequence $(f_{n_k})$ and $h \in L^p(\mu)$ with $f_{n_k} \to f$ almost everywhere and $|f_{n_k}| \le h$ almost everywhere for every $k$.

## Why it matters

Passing to the limit in a nonlinear term usually needs pointwise convergence and a dominating function, and convergence in $L^p$ gives both only along a subsequence. The existence proofs in the stationary and time-dependent papers use this when they pass to the limit in the Hamiltonian and the coupling.

## Fidelity

Brezis (2011), Theorem 4.9, printed p. 94, for real functions on a measure space, as here. Brezis's Chapter 4 works on a $\sigma$-finite measure space, but this proof doesn't use $\sigma$-finiteness, and section 14 of `plan.md` allows any measure for $L^p$ estimates. Convergence is stated as $\Vert f_n - f\Vert_p \to 0$ for representatives in $L^p$, and the bound holds almost everywhere for each $k$, which is equivalent to Brezis's form because there are countably many $k$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.9, p. 94] generalized: the book works on a sigma-finite measure space and ours is any measure; real-valued functions, $1 \le p \le \infty$, and the conclusion (a), (b) as printed. Anchor: "there exist a subsequence".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.DominatedSubsequence`

**Lean:** `AnalysisBase.Lp.exists_subseq_ae_tendsto_dominated`, in `AnalysisBase.Lp.DominatedSubsequence`

```lean
AnalysisBase.Lp.exists_subseq_ae_tendsto_dominated.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {p : ENNReal} (hp : 1 ≤ p) {f : ℕ → α → ℝ} {f₀ : α → ℝ}
  (hf : ∀ (n : ℕ), MeasureTheory.MemLp (f n) p μ) (hf₀ : MeasureTheory.MemLp f₀ p μ)
  (hlim : Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n - f₀) p μ) Filter.atTop (nhds 0)) :
  ∃ φ h,
    StrictMono φ ∧
      MeasureTheory.MemLp h p μ ∧
        (∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun k => f (φ k) x) Filter.atTop (nhds (f₀ x))) ∧
          ∀ (k : ℕ), ∀ᵐ (x : α) ∂μ, |f (φ k) x| ≤ h x
```

**Proof record:** [[Dominated-Subsequence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
