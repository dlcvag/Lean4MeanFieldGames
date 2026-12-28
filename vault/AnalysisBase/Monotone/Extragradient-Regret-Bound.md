---
type: "theorem"
title: "Regret bound for the extragradient method"
summary: "For a Lipschitz operator and step at most the inverse Lipschitz constant, the extragradient midpoints have regret at most the squared distance over twice the step."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.Extragradient.ergodic_sum_le"]
challenge: "Challenges.AnalysisBase.Monotone.Extragradient"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $K$ be a real inner product space, let $v:K\to K$ satisfy $\|v(x)-v(y)\|\le L\|x-y\|$ for all $x,y$, and let $\gamma\gt 0$ with $\gamma L\le1$. Let $\alpha:\mathbb N\to K$ satisfy
$$\alpha_{i+1}=\alpha_i-\gamma\,v\bigl(\alpha_i-\gamma\,v(\alpha_i)\bigr),\qquad \alpha_{i+1/2}:=\alpha_i-\gamma\,v(\alpha_i),$$
for all $i$. Then for every $x\in K$ and $n\in\mathbb N$,
$$\sum_{i\lt n}\langle v(\alpha_{i+1/2}),\alpha_{i+1/2}-x\rangle\le\frac{\|x-\alpha_0\|^2}{2\gamma}.$$

## Why it matters

For a monotone operator the left side is bounded below at a solution, so the regret bound gives the ergodic rate [[Extragradient-Ergodic-Rate]] and summability of the residuals. It is the constant-step instance of [[Extragradient-Dual-Extrapolation]].

## Proof idea

Apply [[Extragradient-Dual-Extrapolation]] with $X_i=\alpha_i$, $V_i=v(\alpha_i)$, $\bar V_i=v(\alpha_{i+1/2})$ and $\gamma_i=\gamma$. The Lipschitz bound gives $\gamma\|\bar V_i-V_i\|^2\le\gamma L^2\|\bar X_i-X_i\|^2\le\gamma^{-1}\|\bar X_i-X_i\|^2$ since $\gamma L\le1$, so the last sum is nonpositive.

## Fidelity

No printed source states it in this exact form; it is the constant-step case of Meynard's formalized estimate (arXiv:2602.14621, proof of Theorem 2.5). The Lean statement has the Lipschitz hypothesis as $\|v(x)-v(y)\|\le L\|x-y\|$ for every $L$ with $\gamma L\le1$ and $\gamma\gt 0$, so $L\ge0$ is forced when $K$ is nontrivial, and the case $L\lt 0$ with $K$ trivial is harmless since both sides are then determined. The sequence $\alpha$ is arbitrary subject to the recursion, so $\alpha_0$ is free.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.Extragradient`

**Lean:** `AnalysisBase.Monotone.Extragradient.ergodic_sum_le`, in `AnalysisBase.Monotone.Extragradient`

```lean
AnalysisBase.Monotone.Extragradient.ergodic_sum_le.{u_1} {K : Type u_1} [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] {v : K → K} {L γ : ℝ} (hγ : 0 < γ)
  (hv_lip : ∀ (x y : K), ‖v x - v y‖ ≤ L * ‖x - y‖) (hstep : γ * L ≤ 1) {α : ℕ → K}
  (hα : ∀ (i : ℕ), α (i + 1) = α i - γ • v (α i - γ • v (α i))) (x : K) (n : ℕ) :
  ∑ i ∈ Finset.range n, inner ℝ (v (α i - γ • v (α i))) (α i - γ • v (α i) - x) ≤
    ‖x - α 0‖ ^ 2 / (2 * γ)
```

**Proof record:** [[Extragradient-Regret-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
