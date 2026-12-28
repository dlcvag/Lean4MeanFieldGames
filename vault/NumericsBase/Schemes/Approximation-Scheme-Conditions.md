---
type: "definition"
title: "Locality, monotonicity and consistency of an approximation scheme"
summary: "For grids X_k in R^n and operators M_k acting on functions on X_k, the conditions of Barles and Souganidis as stated by Tran: X_k locally finite; M_k u(x) depends only on u near x; M_k is monotone when u touches v from above; and M_k(phi + s_k)(x_k) tends to F(x, phi(x), D phi(x))."
tags: ["numerics", "finite-differences", "viscosity-solutions"]
aliases: []
lean: ["NumericsBase.Schemes.IsLocallyFiniteSet", "NumericsBase.Schemes.IsLocalScheme", "NumericsBase.Schemes.IsMonotoneScheme", "NumericsBase.Schemes.IsConsistentScheme"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $U \subseteq \mathbb{R}^n$, let $X_k \subseteq \mathbb{R}^n$ for $k \in \mathbb{N}$, and let $M_k$ map each function $u : \mathbb{R}^n \to \mathbb{R}$ to a function $M_k u : \mathbb{R}^n \to \mathbb{R}$. Only the values of $u$ on $X_k$, and of $M_k u$ on $X_k \cap U$, enter the conditions below.

- A set $X \subseteq \mathbb{R}^n$ is **locally finite** if $X \cap K$ is finite for every compact $K \subseteq \mathbb{R}^n$.
- The scheme is **local** on $U$ if there are $\varepsilon_k > 0$ with $\varepsilon_k \to 0$ such that, for every $k$, all $u, v$ and every $x \in X_k \cap U$: if $u = v$ on $X_k \cap B(x, \varepsilon_k)$ (the open ball), then $M_k u(x) = M_k v(x)$.
- The scheme is **monotone** on $U$ if, for every $k$, all $u, v$ and every $x \in X_k \cap U$: if $u(x) = v(x)$ and $v \le u$ on $X_k$ ($u$ touches $v$ from above at $x$), then $M_k u(x) \le M_k v(x)$.
- For $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$, the scheme is **consistent** with $F(x, u, Du) = 0$ on $U$ if $U$ is open and, for every real sequence $s_k \to 0$, every $\varphi$ that is $C^1$ on $U$, every $x \in U$ and every sequence $x_k \in X_k$ with $x_k \to x$,
$$
M_k(\varphi + s_k)(x_k) \longrightarrow F\bigl(x, \varphi(x), \nabla \varphi(x)\bigr) \qquad (k \to \infty).
$$
No scheme is consistent on a set $U$ that is not open.

## Why it matters

A locally finite, local, monotone and consistent scheme whose solutions converge (in the sense of [[Monotone-Scheme-Convergence]]) converges to a viscosity solution of $F(x, u, Du) = 0$. The finite-difference schemes of [[Upwind-Scheme]], [[Lax-Friedrichs-Scheme-1D]] and [[Lax-Friedrichs-Scheme-2D]] are monotone under a CFL condition.

## Behaviour

The grids $X_k = h_k \mathbb{Z}^n$ with $h_k > 0$ are locally finite. For $n = 1$, $U = \mathbb{R}$ and $F(x, r, p) = r$, the operators $M_k u(x) = u(x)$ form a local, monotone and consistent scheme. The operators $M_k u(x) = -u(x)$ are local and monotone (monotonicity compares $M_k u$ and $M_k v$ only at a point where $u = v$) but not consistent with this $F$. With $h_k \to 0$ and $\varepsilon_k = 2 h_k$, the one-sided difference $M_k u(x) = u(x) - u(x - h_k)$ is local and monotone: if $v \le u$ on $X_k$ with equality at $x$, then $u(x) - u(x - h_k) \le v(x) - v(x - h_k)$. The forward difference $M_k u(x) = u(x + h_k) - u(x)$ is not monotone.

## Fidelity

1. Tran (2021), Section 3.4, `chapter3-HJ.tex`: the schemes at lines 818–821, the locality condition (3.28) at lines 829–835, monotonicity (3.29) at lines 837–843, consistency (3.30) at lines 845–851.
2. Differences from the book:
   - The book's $M_k$ maps $\mathbb{R}^{X_k}$, the real functions on $X_k$, to functions on $X_k$ (it writes $\mathbb{R}$, misprint row 27 of `paper_registry/misprints/Tran2021.md`). Here $M_k$ acts on functions on $\mathbb{R}^n$ and its value is used only at points of $X_k \cap U$. Locality makes $M_k u(x)$ depend only on the values of $u$ on $X_k \cap B(x, \varepsilon_k)$, so for a local scheme, the setting of every theorem, $M_k u(x)$ depends only on the restriction of $u$ to $X_k$, as in the book.
   - **Monotonicity.** The book says "if $u$ touches $v$ from above at $x$" without defining touching. Here it means $u(x) = v(x)$ and $v \le u$ on all of $X_k$. For a local scheme this is equivalent to touching on $X_k \cap B(x, \varepsilon_k)$, since $v$ can be changed off that set to lie below $u$ without changing $M_k v(x)$; the book's proof of Theorem 3.16 uses touching on a ball in just this way (lines 879–882).
   - The book's locality uses the ball $B(x, \varepsilon_k)$, and its sequence $\varepsilon_k \to 0$; here also $\varepsilon_k > 0$, which the book takes for granted.
   - **Consistency.** The book takes $\varphi \in C^1(U)$; here $\varphi$ is a function on $\mathbb{R}^n$ that is $C^1$ on $U$ (`ContDiffOn`), and $D\varphi(x)$ is written as the gradient vector. Openness of $U$, which the book assumes at line 814, is part of the condition: on an open $U$ the gradient of $\varphi$ at $x \in U$ is determined by $\varphi$ on $U$, so the condition depends only on $\varphi$ restricted to $U$, as $\varphi \in C^1(U)$ in the book. On a set that is not open it would not be: for $U = \{0\}$ the functions $0$ and $t$ agree on $U$ and have different gradients there. The sequences $x_k$ lie in $X_k$, as in the book, not necessarily in $U$.
   - The density condition (3.27) and its projection form (3.31) are not among these definitions: the convergence theorem states the projection form directly as a hypothesis ([[Monotone-Scheme-Convergence]]).
3. Vacuity check: satisfiable, by the example under Behaviour. No integral or division appears; the gradient is a genuine one at points of $U$, since consistency requires $U$ to be open.
4. The definitions were moved unchanged from `NumericsBase.Schemes.MonotoneSchemes` to `NumericsBase.Spec.Schemes.MonotoneSchemes` on 10 December 2026, and on 11 December 2026 the consistency condition gained the conjunct `IsOpen U`, after Codex's audit (`docs/SPEC_CHANGES.md`).
5. Misprints: row 27 of `paper_registry/misprints/Tran2021.md`, as above.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `NumericsBase.Schemes.IsLocallyFiniteSet`, in `NumericsBase.Spec.Schemes.MonotoneSchemes`

```lean
NumericsBase.Schemes.IsLocallyFiniteSet {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->
