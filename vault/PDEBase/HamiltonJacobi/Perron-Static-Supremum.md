---
type: "definition"
title: "Perron supremum for the static equation"
summary: "The pointwise supremum over the Perron family of the static equation, evaluated at a point."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.perronStaticSupremum"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$, $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $C_0 \in \mathbb{R}$, $C_1 \ge 0$, and let $\mathcal{S}(H, C_0, C_1)$ be the family of functions $v : \mathbb{R}^n \to \mathbb{R}$ that are $C_1$-Lipschitz, take values in $[-C_0, C_0]$ and are subsolutions of $v + H(x, Dv) = 0$ on $\mathbb{R}^n$ (the set defined in the Perron family for the static equation). The **Perron supremum** is the function
$$
u(x) = \sup\{\, v(x) : v \in \mathcal{S}(H, C_0, C_1) \,\}, \qquad x \in \mathbb{R}^n,
$$
where the supremum is the real supremum of the set of values (equal to $0$ if that set is empty or unbounded above).

## Why it matters

This is the candidate solution in Perron's method for the static equation: under coercivity of $H$ it is a Lipschitz viscosity solution (the Perron theorem for the static equation). The definition alone makes no claim.

## Behaviour

Condition 1 of the family bounds every value by $C_0$, so when the family is nonempty the supremum at each point is a genuine supremum in $[-C_0, C_0]$. When the family is empty (for example $C_0 < 0$) the formal supremum takes the junk value $0$, which is outside $[-C_0, C_0]$. Example: for $H(x, p) = \|p\|^2$, $C_0 = 0$ and any $C_1 \ge 0$ the family is $\{0\}$, so $u \equiv 0$.

## Fidelity

1. Tran (2021), Theorem 1.30, `chapter1-HJ.tex`, lines 1522–1525 (formula for $u$).
2. Differences from the book:
   - The book writes the supremum without comment; the Lean uses the real-valued supremum, which has the junk value $0$ on an empty or unbounded set. Under the hypotheses of the theorem about it the family is nonempty (it contains $-C_0$) and bounded above by $C_0$, so the junk value is never used there.
   - The constants are parameters, as for the Perron family for the static equation.
3. Vacuity check: for the parameters of the Perron theorem for the static equation the family contains the constant $-C_0$ and the values are bounded by $C_0$, so the supremum is a true supremum. For other parameters the definition silently returns $0$ when the family is empty (for example $C_0 < 0$), which is why no statement about it is made outside that theorem's hypotheses.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 1.30.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.perronStaticSupremum`, in `PDEBase.Spec.HamiltonJacobi.PerronStatic`

```lean
PDEBase.HamiltonJacobi.perronStaticSupremum {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (C₀ : ℝ) (C₁ : NNReal)
  (x : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
