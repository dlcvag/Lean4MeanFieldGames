---
type: "theorem"
title: "Ergodic rate of the extragradient method"
summary: "Averages of a map Phi at the extragradient midpoints converge to Phi at a solution at rate 1/n, and the residual energy is summable."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.Extragradient.ergodic_rate"]
challenge: "Challenges.AnalysisBase.Monotone.Extragradient"
task: "EXTRAGRADIENT-HILBERT-RATES"
sources: []
authored_by: ["claude"]
---

## Statement

Let $K,E$ be real inner product spaces, $v:K\to K$ with $\|v(x)-v(y)\|\le L\|x-y\|$, $\Phi:K\to E$, $c\gt 0$ and $\gamma\gt 0$ with $\gamma L\le1$. Assume $c\|\Phi x-\Phi y\|^2\le\langle v(x)-v(y),x-y\rangle$ for all $x,y\in K$, and let $\alpha^*\in K$ solve the variational inequality $0\le\langle v(\alpha^*),x-\alpha^*\rangle$ for all $x\in K$. Let $\alpha:\mathbb N\to K$ satisfy
$$\alpha_{i+1}=\alpha_i-\gamma\,v\bigl(\alpha_i-\gamma\,v(\alpha_i)\bigr),\qquad \alpha_{i+1/2}:=\alpha_i-\gamma\,v(\alpha_i),$$
for all $i$. Then for every $n\gt 0$,
$$\Bigl\|\frac1n\sum_{i\lt n}\Phi(\alpha_{i+1/2})-\Phi(\alpha^*)\Bigr\|^2\le\frac{\|\alpha^*-\alpha_0\|^2}{2\gamma c\,n},$$
and $\sum_i\|\Phi(\alpha_{i+1/2})-\Phi(\alpha^*)\|^2\lt \infty$ (the series is summable).

## Why it matters

With $\Phi=\mathrm{id}$ this is the $O(1/n)$ ergodic rate for a strongly monotone operator. Other choices of $\Phi$ give the same rate for partial observables, for instance the part of the state that a monotone structure controls, which is where the weaker hypothesis on $\Phi$ rather than on $v$ is used.

## Proof idea

By [[Extragradient-Regret-Bound]] with $x=\alpha^*$ and the variational inequality, $c\sum_{i\lt n}\|\Phi(\alpha_{i+1/2})-\Phi\alpha^*\|^2\le\|\alpha^*-\alpha_0\|^2/(2\gamma)$. Summability follows, and the ergodic bound follows from the Cauchy–Schwarz inequality $\|\sum a_i\|^2\le n\sum\|a_i\|^2$.

## Fidelity

No printed source states it with a general $\Phi$; Meynard's formalized engine (arXiv:2602.14621, Theorems 2.5 and 2.11 and Corollary 3.2) is the source. All hypotheses printed above are those of the Lean statement. The map $\Phi$ is arbitrary, so the monotonicity hypothesis is a constraint on $v$ along $\Phi$ only; for $\Phi=\mathrm{id}$ it is strong monotonicity.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.Extragradient`

**Lean:** `AnalysisBase.Monotone.Extragradient.ergodic_rate`, in `AnalysisBase.Monotone.Extragradient`

```lean
AnalysisBase.Monotone.Extragradient.ergodic_rate.{u_1, u_2} {K : Type u_1} [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] {E : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : K → K}
  {Φ : K → E} {L c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
  (hv_lip : ∀ (x y : K), ‖v x - v y‖ ≤ L * ‖x - y‖) (hstep : γ * L ≤ 1)
  (hmono : ∀ (x y : K), c * ‖Φ x - Φ y‖ ^ 2 ≤ inner ℝ (v x - v y) (x - y)) {α : ℕ → K}
  (hα : ∀ (i : ℕ), α (i + 1) = α i - γ • v (α i - γ • v (α i))) {αStar : K}
  (hvi : ∀ (x : K), 0 ≤ inner ℝ (v αStar) (x - αStar)) :
  (∀ (n : ℕ),
      0 < n →
        ‖(↑n)⁻¹ • ∑ i ∈ Finset.range n, Φ (α i - γ • v (α i)) - Φ αStar‖ ^ 2 ≤
          ‖αStar - α 0‖ ^ 2 / (2 * γ * c * ↑n)) ∧
    Summable fun i => ‖Φ (α i - γ • v (α i)) - Φ αStar‖ ^ 2
```

**Proof record:** [[Extragradient-Ergodic-Rate.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
