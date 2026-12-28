---
type: "definition"
title: "Strong and weak solutions, in the exact form"
summary: "The paper’s two solution concepts, with their function spaces and integrability included."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGExact.IsStrongSolution", "StationaryMFGExact.IsStrongSolution.mk", "StationaryMFGExact.IsWeakSolution", "StationaryMFGExact.IsWeakSolution.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $Q$ be the [[FGU-Exact-Torus|unit cube]], let $V,m,u$ be fields with $V$ measurable, let $Du$ be a gradient field, and let $H$ and $D_pH$ satisfy [[FGU-Exact-Monotone-Hamiltonian|(H1)]], with [[FGU-Exact-Zero-Density|extended Hamiltonian]] $\bar H$ and [[FGU-Exact-Zero-Density|flux]] $J$. Strong solutions are defined for $H$ and $D_pH$ that also satisfy (H2), that is, the limit defining $\bar H$ exists for almost every $x$ and every $p$, and [[FGU-Exact-Zero-Density|(H3)]]. Weak solutions are defined for $H$ and $D_pH$ that are also [[FGU-Exact-Monotone-Hamiltonian|monotone]].

Both notions ask that $m \in L^1(Q)$, that $m \ge 0$ almost everywhere, and that $Du$ is a [[FGU-Exact-Sobolev-Gradient|Sobolev gradient]] of $u$ with exponent $1$.

The triple $(m,u,Du)$ is a **strong solution** if, in addition:
- $J(x,Du,m)$ is integrable on $Q$;
- $u + \bar H(x,Du,m) \le V$ almost everywhere on $Q$, with equality almost everywhere on $\{m>0\}$;
- for every [[FGU-Exact-Sobolev-Gradient|test function]] $\varphi$,
$$
\int_Q (m-1)\varphi + J(x,Du,m)\cdot D\varphi \, dx = 0 .
$$

It is a **weak solution** if, in addition, for every $\mu \in L^\infty(Q)$ with positive essential infimum, and every $\upsilon$ with Sobolev gradient $D\upsilon$ of exponent $\infty$, the function
$$
F = \bigl(-\upsilon - H(x,D\upsilon,\mu) + V\bigr)(\mu-m) + \mu\,D_pH(x,D\upsilon,\mu)\cdot(D\upsilon-Du) + (\mu-1)(\upsilon-u)
$$
is integrable on $Q$ and $\int_Q F\,dx \ge 0$.

## Why it matters

They are the conclusions of the paper's main theorems.

## Fidelity

These are `def:strong` and `def:weak`.

- **The data.** The paper's definitions suppose that $V$ is measurable, and (H1) to (H3) for strong solutions or `onH.monotone` for weak ones. Those are conditions on the data, stated above, and not fields of the Lean predicates, which can be written for any functions. Outside those conditions the predicates have no meaning in the paper. In [[FGU-Exact-Theorem-Simple-Power-Growth]], [[FGU-Exact-Theorem-Congestion-Growth]] and [[FGU-Exact-Theorem-Weak-Growth]] they all hold: (H1) and monotonicity are assumed, (H2) is [[FGU-Exact-Extended-Hamiltonian-Limit]], (H3) is part of congestion growth and follows from the bound on $D_pH$ under simple power growth, and $V$ is in an $L^p$ space.
- **The spaces are part of the definition,** as in the paper: $(m,u) \in L^1 \times W^{1,1}$. In [[FGU-Strong-Solution]] and [[FGU-Weak-Solution]] they are stated separately.
- **The Hamilton–Jacobi inequality** is between elements of $\mathbb{R}\cup\{\infty\}$, written as $\bar H \le V - u$. It implies that $\bar H$ is finite almost everywhere.
- **Integrals.** Every integrand in the transport identity is integrable, since $m$ and $J$ are and the test functions are bounded. For the weak inequality, integrability of $F$ is required explicitly, so it can't hold because Lean gives a non-integrable function the integral $0$.
- **Test densities** are bounded below by a positive constant almost everywhere. [[FGU-Weak-Test-Pair]] asks for it at every point.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGExact.IsStrongSolution`, in `Papers.FerreiraGomesUcer2025.Spec.Exact`

```lean
StationaryMFGExact.IsStrongSolution {d : ℕ} (V : StationaryMFGExact.Field d)
  (H : StationaryMFGExact.Point d → StationaryMFGExact.Point d → ℝ → ℝ)
  (DpH : StationaryMFGExact.Point d → StationaryMFGExact.Point d → ℝ → StationaryMFGExact.Point d)
  (m u : StationaryMFGExact.Field d) (Du : StationaryMFGExact.Gradient d) : Prop
```

## Lean dependencies

- [[FGU-Exact-Sobolev-Gradient]]
- [[FGU-Exact-Torus]]
- [[FGU-Exact-Zero-Density]]
<!-- generated:end -->
