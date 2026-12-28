---
type: "theorem"
title: "Dual extrapolation inequality in an inner product space"
summary: "A telescoping inequality for dual extrapolation sequences with positive nonincreasing steps."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.Extragradient.dual_extrapolation"]
challenge: "Challenges.AnalysisBase.Monotone.Extragradient"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $K$ be a real inner product space, let $X,\bar X,Y,V,\bar V:\mathbb N\to K$ and let $\gamma:\mathbb N\to\mathbb R$ with $\gamma_i\gt 0$ and $\gamma_{i+1}\le\gamma_i$ for all $i$. Suppose $Y_0=\gamma_0^{-1}X_0$, $\bar X_i=X_i-\gamma_iV_i$, $Y_{i+1}=Y_i-\bar V_i$ and $X_{i+1}=\gamma_{i+1}Y_{i+1}$ for all $i$. Then for every $x\in K$ and $n\in\mathbb N$,
$$2\sum_{i\lt n}\langle\bar V_i,\bar X_i-x\rangle\le\frac{\|x-X_0\|^2}{\gamma_0}+\Bigl(\frac1{\gamma_n}-\frac1{\gamma_0}\Bigr)\|x\|^2+\sum_{i\lt n}\Bigl(\gamma_i\|\bar V_i-V_i\|^2-\frac1{\gamma_i}\|\bar X_i-X_i\|^2\Bigr).$$

## Why it matters

This is the engine of every extragradient estimate below. With a constant step the middle term vanishes and the last sum is nonpositive when the operator is Lipschitz and the step is at most the inverse constant, which gives the regret bound [[Extragradient-Regret-Bound]].

## Proof idea

One step of the recursion gives $2\langle\bar V_i,\bar X_i-x\rangle\le(\|x-X_i\|^2/\gamma_i-\|x-X_{i+1}\|^2/\gamma_{i+1})+(\gamma_{i+1}^{-1}-\gamma_i^{-1})\|x\|^2+(\gamma_i\|\bar V_i-V_i\|^2-\gamma_i^{-1}\|\bar X_i-X_i\|^2)$, by expanding the squares, using $X_i=\gamma_iY_i$ and $\gamma_{i+1}\le\gamma_i$. Summing telescopes the first two terms, and the nonpositive term $-\|x-X_n\|^2/\gamma_n$ is dropped.

## Fidelity

No book prints the statement in this form: the dual extrapolation inequality of Antonakopoulos, Belmega and Mertikopoulos is stated there for a Hilbert-type setting, and the version here, in an arbitrary real inner product space with the index starting at $0$, comes from Meynard's formalized generalization (arXiv:2602.14621, Lemma 1.2; no bibliography key yet). Every hypothesis of the Lean statement is printed above; the step sizes are only assumed positive and nonincreasing, and nothing is assumed about $V,\bar V$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.Extragradient`

**Lean:** `AnalysisBase.Monotone.Extragradient.dual_extrapolation`, in `AnalysisBase.Monotone.Extragradient`

```lean
AnalysisBase.Monotone.Extragradient.dual_extrapolation.{u_1} {K : Type u_1} [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] (X Xmid Y V Vmid : ℕ → K) (γ : ℕ → ℝ) (hγ_pos : ∀ (i : ℕ), 0 < γ i)
  (hγ_antitone : ∀ (i : ℕ), γ (i + 1) ≤ γ i) (hY₀ : Y 0 = (γ 0)⁻¹ • X 0)
  (hXmid : ∀ (i : ℕ), Xmid i = X i - γ i • V i) (hY_succ : ∀ (i : ℕ), Y (i + 1) = Y i - Vmid i)
  (hX_succ : ∀ (i : ℕ), X (i + 1) = γ (i + 1) • Y (i + 1)) (x : K) (n : ℕ) :
  2 * ∑ i ∈ Finset.range n, inner ℝ (Vmid i) (Xmid i - x) ≤
    ‖x - X 0‖ ^ 2 / γ 0 + ((γ n)⁻¹ - (γ 0)⁻¹) * ‖x‖ ^ 2 +
      ∑ i ∈ Finset.range n, (γ i * ‖Vmid i - V i‖ ^ 2 - (γ i)⁻¹ * ‖Xmid i - X i‖ ^ 2)
```

**Proof record:** [[Extragradient-Dual-Extrapolation.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
