---
type: "definition"
title: "Weak-* convergence of TD$^2$$\\psi_n$"
summary: "The measures representing $TD^2\\psi_n$ have uniformly bounded total variations and converge to the measure representing $TD^2\\psi$ against continuous fields with compact support in $\\Omega$: the paper's weak-* convergence in $\\mathcal M(\\Omega;\\mathbb{R}^2)=C_0(\\Omega;\\mathbb{R}^2)^*$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.TD2WeakStar"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\psi_n,\psi:\mathbb{R}^2\to\mathbb{R}$. Then $TD^2\psi_n\stackrel{*}{\rightharpoonup}TD^2\psi$ **in $\mathcal M(\Omega;\mathbb{R}^2)$** if there are vector measures $\mu_n$ and $\mu$ such that $\mu_n$ [[AG-TD2-Measure|represents]] $TD^2\psi_n$, $\mu$ represents $TD^2\psi$, the total variations are uniformly bounded,
$$\sup_n|\mu_n|(\mathbb{R}^2)<\infty,$$
and for every pair of continuous functions $\Phi_1,\Phi_2$ with compact support contained in $\Omega$
$$\int\Phi\cdot d\mu_n\to\int\Phi\cdot d\mu.$$
Representing measures are unique ([[AG-Energy-Reading]]) and carry no mass outside $\Omega$, so the choice of $\mu_n,\mu$ is immaterial and $|\mu_n|(\mathbb{R}^2)=|TD^2\psi_n|(\Omega)$. The test fields are continuous, not smooth.

This is the paper's weak-* convergence in $\mathcal M(\Omega;\mathbb{R}^2)=C_0(\Omega;\mathbb{R}^2)^*$. With the uniform bound, convergence against $C_c(\Omega;\mathbb{R}^2)$ gives convergence against every $\Phi\in C_0(\Omega;\mathbb{R}^2)$: take $\Phi^j\in C_c$ with $\|\Phi-\Phi^j\|_\infty\to0$, and the pairings differ by at most $(\sup_n|\mu_n|(\Omega)+|\mu|(\Omega))\|\Phi-\Phi^j\|_\infty$. Conversely, weak-* convergence implies the bound by the uniform boundedness principle on the Banach space $C_0(\Omega;\mathbb{R}^2)$. Without the bound, testing against $C_c$ alone would be vague convergence, which is strictly weaker: on $\Omega=(0,1)^2$ the functions $\psi_n=(n+2)^2\max(x-1+\frac1{n+2},0)$ converge vaguely to $0$, while their pairings with $(0,x(1-x)y(1-y))\in C_0$ tend to $+\infty$.

It is a predicate for every sequence and function. It is false unless each $\psi_n$ and $\psi$ have a finite representing measure; for non-integrable functions "represents" can hold for the trivial reason of [[AG-TD2-Measure]], so the definition is meant for $\psi_n,\psi\in W^{1,1}(\Omega)$.

## Why it matters

It is the weak-* convergence of [[AG-Relaxed-Closedness]], [[AG-Relaxed-Compactness]] and [[AG-Strict-Recovery]]. In each of them the bound on the variations also follows from the other hypotheses or conclusions: [[AG-Relaxed-Closedness]] assumes $\sup_n\mathcal J[\psi_n]<\infty$, [[AG-Relaxed-Compactness]] assumes $\sup_n|TD^2\psi_n|(\Omega)<\infty$, and [[AG-Strict-Recovery]] concludes $|TD^2\psi_k|(\Omega)\to|TD^2\psi|(\Omega)<\infty$.

## Fidelity

The paper defines weak-* convergence in $\mathcal M(\Omega;\mathbb{R}^2)$ in duality with $C_0(\Omega;\mathbb{R}^2)$, the closure of $C_c(\Omega;\mathbb{R}^2)$ in the supremum norm (Section 2, lines 400–401), and writes $TD^2\psi_n\stackrel{*}{\rightharpoonup}TD^2\psi$ in Section 5. The Lean states the equivalent form above: a uniform bound on the total variations together with convergence against continuous compactly supported fields in $\Omega$ (CONVENTIONS, "Section 5"). An earlier version omitted the bound and so defined vague convergence; a Codex audit of 11 December 2026 gave the counterexample above, and the bound was added on 12 December 2026 (`docs/SPEC_CHANGES.md`).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.TD2WeakStar`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.TD2WeakStar (Ω : Set (ℝ × ℝ)) (ψs : ℕ → ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
