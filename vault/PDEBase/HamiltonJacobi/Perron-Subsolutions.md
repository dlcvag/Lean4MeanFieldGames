---
type: "definition"
title: "Perron family of subsolutions between two barriers"
summary: "The set of functions continuous on the open half-space t > 0 that are viscosity subsolutions of the autonomous equation there and lie between u0(x) - C0 t and u0(x) + C0 t."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.perronSubsolutions"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $H : \mathbb{R}^d \times (\mathbb{R}^d)^* \to \mathbb{R}$, $(x, p) \mapsto H(x, p)$, let $u_0 : \mathbb{R}^d \to \mathbb{R}$ and let $C_0 \in \mathbb{R}$. The **Perron family** $\mathcal{S}(H, u_0, C_0)$ is the set of functions $v : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ such that

1. $v$ is continuous on $(0, \infty) \times \mathbb{R}^d$;
2. $u_0(x) - C_0 t \le v(t, x) \le u_0(x) + C_0 t$ for all $t > 0$ and $x \in \mathbb{R}^d$;
3. $v$ is a [[Viscosity-Subsolution]] of $\partial_t v + H(x, D_x v) = 0$ on $(0, \infty) \times \mathbb{R}^d$, the Hamiltonian being the time-independent one $(t, x, p) \mapsto H(x, p)$.

## Why it matters

Perron's method builds a solution of the Cauchy problem as the pointwise supremum of this family ([[Perron-Supremum]]). The barriers $u_0 \mp C_0 t$ are the classical sub- and supersolution that confine the family and fix the initial datum, and by [[Viscosity-Subsolution-Supremum]] the supremum stays a subsolution ([[Perron-Cauchy-Viscosity-Solution]]).

## Behaviour

Only the values at $t > 0$ matter: the function $v$ is arbitrary at $t \le 0$, and nothing constrains $v$ at $t = 0$, since the book's test functions are continuous on $\mathbb{R}^d \times (0, \infty)$. The family may be empty for a bad choice of data; it contains the lower barrier $(t, x) \mapsto u_0(x) - C_0 t$ exactly when that function is continuous on $(0, \infty) \times \mathbb{R}^d$, is a viscosity subsolution there, and $C_0 \ge 0$ (the lower barrier satisfies the lower inequality of (2) trivially, and the upper inequality $-C_0 t \le C_0 t$ holds for all $t > 0$ exactly when $C_0 \ge 0$). Being a viscosity subsolution is not enough by itself, because continuity is a separate condition of the family: for $d = 1$, $H = 0$, $C_0 = 0$ and $u_0 = 1_{(0, \infty)}$ the lower barrier $u_0$ is a viscosity subsolution of $\partial_t v = 0$ (it is constant in $t$) but is not continuous, and since both barriers coincide the family is empty. All three conditions hold when $u_0$ is $C^1$, $H$ is continuous, $C_0 \ge 0$ and $|H(x, Du_0(x))| \le C_0$ everywhere (shown in the proof of [[Perron-Cauchy-Viscosity-Solution]]). If $C_0 < 0$ then $u_0(x) - C_0 t > u_0(x) + C_0 t$ for every $t > 0$, so condition (2) cannot hold and the family is empty; the definition is intended for $C_0 \ge 0$. Examples: for $H = 0$, $u_0 = 0$, $C_0 = 0$ condition (2) forces $v = 0$ on $t > 0$, and the family consists of the functions that vanish on $t > 0$. For $H = 0$, $u_0 = 0$, $C_0 = 1$ the family contains $v = 0$ and $v(t, x) = -t$, which are classical subsolutions with $|v| \le t$ (a classical subsolution of $\partial_t v = 0$ needs $\partial_t v \le 0$), so the family is nonempty and not a singleton.

## Fidelity

1. Tran (2021), Theorem 1.34 (Perron's method for the Cauchy problem), label `Perron method for Cauchy problem`, `chapter1-HJ.tex`, lines 1701–1714, where the set is written inside the definition of $u$.
2. Differences from the book:
   - The book takes $\varphi \in C(\mathbb{R}^n \times (0, \infty))$ with $\varphi_1 \le \varphi \le \varphi_2$, where $\varphi_{1,2}(x, t) = u_0(x) \mp C_0 t$, that are subsolutions of the Cauchy problem. The Lean takes functions on all of $\mathbb{R} \times \mathbb{R}^d$ continuous on $t > 0$ with the barrier inequality required for $t > 0$ only. The values at $t \le 0$ are unconstrained and do not affect the Perron supremum at $t > 0$.
   - The book's order of variables is $(x, t)$; the Lean's is $(t, x)$, and the gradient is a continuous linear functional.
   - The book's constant $C_0$ is a positive constant defined from $H$ and $u_0$; the Lean takes $C_0$ as a parameter, and the family is empty for $C_0 < 0$.
   - The book's Cauchy problem uses the notion of subsolution for the open set $\mathbb{R}^n \times (0, \infty)$ with test functions $C^1$ there; the Lean's notion tests with globally $C^1$ functions at points with $t > 0$, equivalent for continuous $v$ by [[Viscosity-Smooth-Test-Equivalence]].
3. Vacuity check: the set is nonempty in the cases that matter: when $u_0 \in C^1$, $H$ is continuous and $|H(x, Du_0(x))| \le C_0$, the lower barrier belongs to it. In general it can be empty (for $C_0 < 0$, or if the lower barrier is not continuous or not a subsolution and no other function is in the family). The definition contains no derivative with a junk value beyond the test-function derivatives (genuine since test functions are $C^1$), no integral, no division. It contains no infimum or supremum itself; its supremum is the next definition.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement of Theorem 1.34.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.perronSubsolutions`, in `PDEBase.Spec.HamiltonJacobi.Perron`

```lean
PDEBase.HamiltonJacobi.perronSubsolutions {d : ℕ}
  (H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ)
  (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (C₀ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
