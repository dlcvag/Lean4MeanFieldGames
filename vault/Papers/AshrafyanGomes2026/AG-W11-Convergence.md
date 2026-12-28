---
type: "definition"
title: "Convergence in $W^{1,1}(\\Omega)$"
summary: "A sequence in $W^{1,1}$ converges to $\\psi$ when the $L^1$ distance of the functions plus that of the weak gradients tends to $0$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.TendstoW11"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\psi_n,\psi:\mathbb{R}^2\to\mathbb{R}$ and $\Omega\subseteq\mathbb{R}^2$. Then $\psi_n\to\psi$ **in $W^{1,1}(\Omega)$** if $\psi$ and every $\psi_n$ belong to [[AG-W11|$W^{1,1}(\Omega)$]], with [[AG-Weak-Gradient|weak gradients]] $(h_1,h_2)$ and $(g_{1,n},g_{2,n})$ integrable on $\Omega$, and
$$\int_\Omega\bigl(|\psi_n-\psi|+|g_{1,n}-h_1|+|g_{2,n}-h_2|\bigr)\to0.$$
On an open $\Omega$, weak gradients are unique up to a null set, so the condition does not depend on the choice. On a set with empty interior every function has every integrable pair as a weak gradient, since the only test function is $0$; there the predicate, which asks for some choice, can hold while another choice of gradients gives a positive integral. The definition is meant for open $\Omega$, as in the paper. The integrand is integrable under the stated membership, so the integral is the ordinary one.

The definition is a predicate for every sequence and every set, but it is the paper's convergence only on open sets. If some $\psi_n$ or $\psi$ is not in $W^{1,1}(\Omega)$ it is false, since membership is part of it.

## Why it matters

It is the strong convergence of [[AG-Relaxed-Closedness]], [[AG-Relaxed-Compactness]], [[AG-Relaxed-Sublevels]], [[AG-Strict-Recovery]], and the topology of the relaxation in [[AG-Relaxation-Energy]].

## Fidelity

The paper's norm is $\|u\|_{W^{1,1}}=\int|u|+\int|Du|$ with the Euclidean norm of $Du$ (CONVENTIONS, "Section 5"). The Lean sums the absolute values of the two components of $D(\psi_n-\psi)$ instead of its Euclidean norm. The two differ by at most a factor $\sqrt2$ pointwise, so convergence is the same; the statement of [[AG-Coercivity]], where a constant matters, uses the Euclidean norm.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.TendstoW11`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.TendstoW11 (Ω : Set (ℝ × ℝ)) (ψs : ℕ → ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
