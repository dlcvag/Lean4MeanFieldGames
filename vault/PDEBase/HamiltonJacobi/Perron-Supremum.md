---
type: "definition"
title: "Perron supremum for the Cauchy problem"
summary: "The pointwise supremum, over the Perron family of subsolutions between u0(x) - C0 t and u0(x) + C0 t, of the values at a given space-time point."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.perronSupremum"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$, $H : \mathbb{R}^d \times (\mathbb{R}^d)^* \to \mathbb{R}$, $u_0 : \mathbb{R}^d \to \mathbb{R}$ and $C_0 \in \mathbb{R}$, and let $\mathcal{S}(H, u_0, C_0)$ be the family of [[Perron-Subsolutions]]. The **Perron supremum** is the function $\bar u : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ defined at a point $z = (t, x)$ by
$$
\bar u(z) = \sup\{\, v(z) : v \in \mathcal{S}(H, u_0, C_0) \,\}.
$$
It is the supremum in the real numbers of the set of values at $z$, with the convention that the supremum of an empty or unbounded-above set of reals is $0$.

## Why it matters

Perron's method for the Cauchy problem consists in showing that this function, when continuous, is a viscosity solution of $\partial_t u + H(x, D_x u) = 0$ in $(0, \infty) \times \mathbb{R}^d$ between the two barriers ([[Perron-Cauchy-Viscosity-Solution]]).

## Behaviour

At a point with $t > 0$ every member $v$ of the family satisfies $v(z) \le u_0(x) + C_0 t$, so the set of values at $z$ is bounded above; it is nonempty as soon as the family is nonempty. For $C_0 \ge 0$, $u_0 \in C^1$, $H$ continuous and $|H(x, Du_0(x))| \le C_0$ the family contains $u_0 - C_0 t$ and the supremum is a genuine real number with $u_0(x) - C_0 t \le \bar u(t, x) \le u_0(x) + C_0 t$. If the family is empty (for instance $C_0 < 0$) the set of values is empty and the Lean value is $0$, which carries no information. At points with $t \le 0$ the members of the family are unconstrained (they may take arbitrarily large values), so the set of values is typically unbounded above and the Lean value is again $0$; this is a junk value and no statement about the Perron supremum is made at such points. Example: $H = 0$, $u_0 = 0$, $C_0 = 0$: the family consists of functions equal to $0$ at every point with $t > 0$, so $\bar u(t, x) = 0$ for $t > 0$.

## Fidelity

1. Tran (2021), Theorem 1.34, label `Perron method for Cauchy problem`, `chapter1-HJ.tex`, lines 1701–1714, where the supremum defining $u$ is displayed.
2. Differences from the book:
   - The book defines $u(x, t)$ for $t \in [0, \infty)$ as the supremum over the family; its family consists of functions on $t > 0$ only, so at $t = 0$ the book's displayed definition does not literally apply. The Lean defines $\bar u$ on all of $\mathbb{R} \times \mathbb{R}^d$ but its value is meaningful only for $t > 0$, which is all the theorem claims.
   - The book writes the supremum of real numbers without comment on finiteness; the Lean uses the real supremum with the junk-value convention above. Finiteness for $t > 0$ comes from the upper barrier (and nonemptiness from the lower barrier), as described in Behaviour.
   - The variable order is $(t, x)$ in the Lean and $(x, t)$ in the book.
3. Vacuity check: for $t > 0$ and data satisfying the hypotheses of [[Perron-Cauchy-Viscosity-Solution]], the supremum is over a nonempty set (the lower barrier is a member) that is bounded above (by the upper barrier), so the Lean `sSup` is the true supremum and not the junk value. For other data, or for $t \le 0$, the value can be the junk value $0$, which is why the theorem that uses this definition carries the data hypotheses and speaks only about $t > 0$. No derivative, integral or division occurs.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement of Theorem 1.34 (row 26 concerns the proof of Theorem 1.36, which prints the upper barrier with the wrong sign).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.perronSupremum`, in `PDEBase.Spec.HamiltonJacobi.Perron`

```lean
PDEBase.HamiltonJacobi.perronSupremum {d : ℕ}
  (H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
  (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (C₀ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->
