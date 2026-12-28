---
type: "definition"
title: "Standard mollifier"
summary: "ρ is smooth, nonnegative, with support in the open unit ball, and of integral 1."
tags: ["analysis", "pde", "mollification"]
aliases: ["standard mollifier of Tran"]
lean: ["PDEBase.HamiltonJacobi.IsStandardMollifier"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer. A function $\rho : \mathbb{R}^n \to \mathbb{R}$ is a **standard mollifier** if $\rho$ is $C^\infty$, $\rho(x) \ge 0$ for every $x$, its support, the closure of the set where $\rho \neq 0$, lies in the open unit ball $B(0, 1) = \{x : \lvert x\rvert < 1\}$, and $\int_{\mathbb{R}^n} \rho(x)\,dx = 1$.

## Why it matters

It is the kernel of the [[Mollifier-Regularization]] $\rho^\delta \star u$ that the book uses to give the regularized Cauchy problem `eq:C1` a smooth initial datum.

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, line 1176: "Let $\rho \in C_c^\infty(\mathbb{R}^n, [0, \infty))$ be a standard mollifier". The book defines the term in its appendix of notation, `appendix-HJ-notions.tex`, lines 146–149: $\eta \in C_c^\infty(\mathbb{R}^n, [0, \infty))$, $\operatorname{supp}(\eta) \subset B(0, 1)$, $\int \eta = 1$, with $B(0, 1)$ the open ball (line 60).
2. Differences from the book: none. The book's $\operatorname{supp}$ is read as the topological support, the closure of the set where the function is not $0$, which is Mathlib's `tsupport`. The support condition implies compact support, so $\rho \in C_c^\infty$. (An earlier version of this definition asked only for support in the closed ball, which admits the full-radius bump below; the Codex audit of 13 December 2026 pointed out the appendix's definition.)
3. Integrals: $\rho$ is continuous with compact support, so the integral is a true integral.
4. Satisfiable: the normalized bump $x \mapsto C \exp(-1/(1 - 4\lvert x\rvert^2))$ for $\lvert x\rvert < 1/2$, $0$ otherwise, is one; its support is the closed ball of radius $1/2$. The full-radius bump $C \exp(-1/(1 - \lvert x\rvert^2))$ is not, since its support is the closed unit ball. For $n = 0$ the function $1$ is one.
5. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsStandardMollifier`, in `PDEBase.Spec.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.IsStandardMollifier {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
