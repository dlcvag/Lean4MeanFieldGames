---
type: "theorem"
title: "Linear convergence of the extragradient method"
summary: "For a strongly monotone Lipschitz operator and step below the inverse Lipschitz constant, the extragradient iterates converge linearly and the midpoints decay like o(1/n)."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.Extragradient.linear_convergence"]
challenge: "Challenges.AnalysisBase.Monotone.Extragradient"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $K$ be a real inner product space, $v:K\to K$ with $\|v(x)-v(y)\|\le L\|x-y\|$ and $L\ge0$, $c\gt 0$ with $c\|x-y\|^2\le\langle v(x)-v(y),x-y\rangle$ for all $x,y$, and $\alpha^*\in K$ with $v(\alpha^*)=0$. Let $\gamma\gt 0$ with $\gamma L\lt 1$. Then the rate $r=\sqrt{1-\min\bigl(\gamma c,\,(1-\gamma^2L^2)/2\bigr)}$, which depends only on $\gamma$, $L$ and $c$, lies in $(0,1)$, and every sequence $\alpha:\mathbb N\to K$ with
$$\alpha_{i+1}=\alpha_i-\gamma\,v\bigl(\alpha_i-\gamma\,v(\alpha_i)\bigr),\qquad \alpha_{i+1/2}:=\alpha_i-\gamma\,v(\alpha_i),$$
for all $i$ satisfies $\|\alpha_n-\alpha^*\|\le r^n\|\alpha_0-\alpha^*\|$ for all $n$, and for every $C\gt 0$ there is $n_0$ with $\|\alpha_{n+1/2}-\alpha^*\|^2\le C/n$ for all $n\ge n_0$.

## Why it matters

The step range $0\lt \gamma\lt 1/L$ is sharp, by [[Extragradient-Boundary-Step-Counterexample]], and the constant $r$ does not depend on the starting point. The geometric bound is stronger than the summability in [[Extragradient-Ergodic-Rate]]: it gives both the summability of the squared midpoint errors and their $o(1/n)$ decay. Neither of these two properties implies the other ($1/(n\log n)$ is $o(1/n)$ and not summable, and a sequence that is $1/k^2$ at $n=2^k$ and $0$ elsewhere is summable and not $o(1/n)$).

## Proof idea

With $\kappa=\min(\gamma c,(1-\gamma^2L^2)/2)$ one shows $\|\alpha_{n+1}-\alpha^*\|^2\le(1-\kappa)\|\alpha_n-\alpha^*\|^2$ from the identity for $\|\alpha_{n+1}-\alpha^*\|^2-\|\alpha_n-\alpha^*\|^2$ in terms of the midpoint, strong monotonicity at the midpoint and the Lipschitz bound. Take $r=\sqrt{1-\kappa}$, the explicit rate of the statement. The midpoints satisfy $\|\alpha_{n+1/2}-\alpha^*\|\le(1+\gamma L)\|\alpha_n-\alpha^*\|$, and $n\,r^{2n}\to0$.

## Fidelity

No printed source states the full range $0\lt \gamma\lt 1/L$ (Meynard's printed theorem, arXiv:2602.14621v3, Theorem 2.11, with Remark 2.10 on the midpoints, assumes the smaller range $\gamma\lt\min(1/(2L),c/L^2)$; this project lemma extends it, with the proof sketched above). The Lean statement has $L\ge0$ explicit and $\gamma L\lt 1$; when $L=0$ the hypotheses force $K$ to be trivial. The rate $r$ is written out in the statement as $\sqrt{1-\min(\gamma c,(1-\gamma^2L^2)/2)}$, so it depends on $\gamma,L,c$ only, and not on the operator, its zero or the starting point.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.Extragradient`

**Lean:** `AnalysisBase.Monotone.Extragradient.linear_convergence`, in `AnalysisBase.Monotone.Extragradient`

```lean
AnalysisBase.Monotone.Extragradient.linear_convergence.{u_1} {K : Type u_1} [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] {v : K → K} {L c γ : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hγ : 0 < γ)
  (hγL : γ * L < 1) (hv_lip : ∀ (x y : K), ‖v x - v y‖ ≤ L * ‖x - y‖)
  (hmono : ∀ (x y : K), c * ‖x - y‖ ^ 2 ≤ inner ℝ (v x - v y) (x - y)) {αStar : K}
  (hzero : v αStar = 0) :
  √(1 - min (γ * c) ((1 - γ ^ 2 * L ^ 2) / 2)) ∈ Set.Ioo 0 1 ∧
    ∀ (α : ℕ → K),
      (∀ (i : ℕ), α (i + 1) = α i - γ • v (α i - γ • v (α i))) →
        (∀ (n : ℕ),
            ‖α n - αStar‖ ≤ √(1 - min (γ * c) ((1 - γ ^ 2 * L ^ 2) / 2)) ^ n * ‖α 0 - αStar‖) ∧
          ∀ (C : ℝ), 0 < C → ∃ n₀, ∀ n ≥ n₀, ‖α n - γ • v (α n) - αStar‖ ^ 2 ≤ C / ↑n
```

**Proof record:** [[Extragradient-Linear-Convergence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
