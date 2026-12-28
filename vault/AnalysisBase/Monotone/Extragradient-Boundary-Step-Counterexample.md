---
type: "theorem"
title: "Last iterate fails at the boundary step"
summary: "For the identity operator on the line and step equal to the inverse Lipschitz constant, the extragradient iterates stay at their starting point while every midpoint is the zero."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.Extragradient.boundary_step_no_last_iterate"]
challenge: "Challenges.AnalysisBase.Monotone.Extragradient"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $v=\mathrm{id}:\mathbb R\to\mathbb R$. Then $v$ is $1$-Lipschitz, $1$-strongly monotone, and $v(0)=0$. If $\alpha:\mathbb N\to\mathbb R$ has $\alpha_0=1$ and $\alpha_{i+1}=\alpha_i-v(\alpha_i-v(\alpha_i))$ for all $i$ (the extragradient iteration with $\gamma=1=1/L$), then $\alpha_n=1$ and $\alpha_n-v(\alpha_n)=0$ for every $n$.

## Why it matters

It shows that the strict inequality $\gamma L\lt 1$ in [[Extragradient-Linear-Convergence]] cannot be relaxed to $\gamma L\le1$ for convergence of the last iterate, although the ergodic bound [[Extragradient-Ergodic-Rate]] still holds at $\gamma L=1$.

## Proof idea

For $v=\mathrm{id}$ and $\gamma=1$ the midpoint $\alpha_i-\alpha_i=0$ and the next iterate is $\alpha_i-v(0)=\alpha_i$, so the sequence is constant.

## Fidelity

A project lemma; no printed source states this example, and the formalization it comes from keeps it as a sharpness remark. The statement is the three facts about $v$ together with the behaviour of every sequence that satisfies the recursion from $1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.Extragradient`

**Lean:** `AnalysisBase.Monotone.Extragradient.boundary_step_no_last_iterate`, in `AnalysisBase.Monotone.Extragradient`

```lean
AnalysisBase.Monotone.Extragradient.boundary_step_no_last_iterate :
  (∀ (x y : ℝ), ‖id x - id y‖ ≤ 1 * ‖x - y‖) ∧
    (∀ (x y : ℝ), 1 * ‖x - y‖ ^ 2 ≤ inner ℝ (id x - id y) (x - y)) ∧
      id 0 = 0 ∧
        ∀ (α : ℕ → ℝ),
          α 0 = 1 →
            (∀ (i : ℕ), α (i + 1) = α i - 1 • id (α i - 1 • id (α i))) →
              ∀ (n : ℕ), α n = 1 ∧ α n - 1 • id (α n) = 0
```

**Proof record:** [[Extragradient-Boundary-Step-Counterexample.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
