---
type: "definition"
title: "Perron family for the static equation"
summary: "The set of C₁-Lipschitz viscosity subsolutions of u + H(x, Du) = 0 on the whole space with values in [-C₀, C₀]."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.perronStaticSubsolutions"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $(x, p) \mapsto H(x, p)$, and let $C_0 \in \mathbb{R}$ and $C_1 \ge 0$. The **Perron family** $\mathcal{S}(H, C_0, C_1)$ is the set of functions $v : \mathbb{R}^n \to \mathbb{R}$ such that

1. $-C_0 \le v(x) \le C_0$ for every $x \in \mathbb{R}^n$;
2. $v$ is globally $C_1$-Lipschitz: $\lvert v(x) - v(y) \rvert \le C_1 \|x - y\|$ for all $x, y$;
3. $v$ is a [[Static-Viscosity-Subsolution]] of $v + H(x, Dv) = 0$ on all of $\mathbb{R}^n$, that is, $v(x) + H(x, p) \le 0$ for every $x$ and every $p$ in the [[Frechet-Superdifferential]] of $v$ at $x$.

## Why it matters

Perron's method for the static equation builds a solution as the pointwise supremum of this family. The two-sided bound and the Lipschitz constant keep the family bounded and equicontinuous, so that the supremum is finite and Lipschitz.

## Behaviour

Continuity of $v$ is not stated separately but follows from condition 2. The family is empty if $C_0 < 0$ (condition 1 fails for every $v$). It always contains the constant $v \equiv -C_0$ when $\lvert H(x, 0) \rvert \le C_0$ for all $x$: its superdifferential at each point is $\{0\}$ and $-C_0 + H(x, 0) \le 0$. Example: for $H(x, p) = \|p\|^2$ and $C_0 = 0$ condition 1 forces $v \equiv 0$, and $0$ is a subsolution (its superdifferential is $\{0\}$ and $0 + 0 \le 0$), so the family is the single function $0$ for every $C_1 \ge 0$. For $C_0 = 1$ it contains every constant in $[-1, 0]$, so it is not a singleton.

## Fidelity

1. Tran (2021), Theorem 1.30 (Perron's method for the static equation), `chapter1-HJ.tex`, lines 1519–1527, where the set is written inside the formula defining $u$.
2. Differences from the book:
   - The book requires $\|Dv\|_{L^\infty(\mathbb{R}^n)} \le C_1$; the Lean requires the equivalent $C_1$-Lipschitz bound. The two agree for a bounded Lipschitz function (almost-everywhere gradient bound versus global Lipschitz constant on $\mathbb{R}^n$).
   - The book's viscosity subsolutions are continuous by definition; here continuity comes from the Lipschitz condition.
   - The constants $C_0, C_1$ are parameters of the definition. In the book they are determined by $H$ ($C_0 = \sup_x \lvert H(x, 0) \rvert$ and $C_1$ from coercivity); the theorem the Perron theorem for the static equation takes them as hypotheses. The definition itself puts no condition on them.
3. Vacuity check: the family is nonempty under the natural hypothesis $\lvert H(x, 0) \rvert \le C_0$ (the constant $-C_0$ belongs to it), and it is not always the whole set of functions (a function with a supergradient where $v + H > 0$ is excluded). The only derivative-like object is the Fréchet superdifferential, a set defined by an inequality that is empty where there is none, so no junk value arises. No integral, infimum, supremum or division occurs in the definition.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 1.30.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.perronStaticSubsolutions`, in `PDEBase.Spec.HamiltonJacobi.PerronStatic`

```lean
PDEBase.HamiltonJacobi.perronStaticSubsolutions {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (C₀ : ℝ) (C₁ : NNReal) :
  Set (EuclideanSpace ℝ (Fin n) → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->
