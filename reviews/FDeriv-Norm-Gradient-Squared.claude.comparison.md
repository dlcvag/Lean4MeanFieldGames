# Fidelity comparison: FDeriv-Norm-Gradient-Squared

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean states that $v = \lVert\nabla u\rVert^2$ has Fréchet derivative $\xi \mapsto 2\,D^2u(x)(\nabla u(x),\xi)$ at a point where $u$ is $C^2$. This is GPV's "$v = |Du|^2$ implies $Dv = 2D^2u\,Du$" (proof of Lemma 3.10), stated pointwise on $\mathbb{R}^d$ under a weaker local hypothesis. The conclusion is a `HasFDerivAt`, so differentiability is proved, not assumed, and no junk value can make it trivial. No `excess` hypothesis.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, §3.3, proof of Lemma 3.10, printed p. 26 (the lemma itself is on p. 25).

- Lemma 3.10: $u : \mathbb{T}^d \to \mathbb{R}$ is $C^3$, $v = |Du|^2$, and $V$ is $C^1$.
- In the proof of the second estimate: "because $v = |Du|^2$ implies $Dv = 2D^2u\,Du$". This is a pointwise identity, used at every point of $\mathbb{T}^d$, in vector-matrix notation: $v_{x_k} = 2\sum_i u_{x_i}u_{x_ix_k}$.
- Standing: $d \ge 1$ is the torus dimension; functions are classical.

## Note against source

The note states the identity as the Fréchet derivative $\xi \mapsto 2D^2u(x)(\nabla u(x),\xi)$, which is $2D^2u\,Du$ paired with $\xi$ by symmetry of $D^2u(x)$. It moves from $\mathbb{T}^d$ to $\mathbb{R}^d$ and from global $C^3$ to $C^2$ at $x$, both disclosed. Nothing is restricted. The citation (Lemma 3.10 proof, pp. 25–26) is right.

## Lean against note

The Lean equals the challenge `Challenges.PDEBase.HamiltonJacobi.BochnerIdentity` (`hasFDerivAt_norm_gradient_sq`; I compared the normalized texts). Everything in the signature is Mathlib's: `gradient`, `fderiv`, `HasFDerivAt`, `ContDiffAt`.

`fderiv ℝ (fderiv ℝ u) x (gradient u x)` is the functional $\xi \mapsto D^2u(x)(\nabla u(x), \xi)$, in Mathlib's argument order (the first argument is the direction of the outer differentiation). By symmetry the order does not matter here.

**My verification.** $C^2$ at $x$ gives $C^2$ on a neighbourhood, so $y \mapsto \nabla u(y)$ is $C^1$ near $x$. Then $Dv(x)\xi = 2\langle\nabla u(x), D(\nabla u)(x)\xi\rangle = 2\sum_j \partial_ju(x)\,D^2u(x)(\xi, e_j) = 2D^2u(x)(\xi,\nabla u(x))$, and $D^2u(x)$ is symmetric (Schwarz, from $C^2$ at $x$), so this is $2D^2u(x)(\nabla u(x),\xi)$. True. Case $d = 0$: both sides are 0.

**Junk values.** `gradient u x` and `fderiv ℝ (fderiv ℝ u) x` are genuine under `ContDiffAt ℝ 2 u x`. None of the junk cases arises, and the conclusion carries the differentiability itself.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | plan.md section 14 (Euclidean setting for calculus); $\mathbb{T}^d \to \mathbb{R}^d$ and $d = 0$ allowed; my sketch above covers every $d$ |
| `u : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | plan.md section 14; the local identity on $\mathbb{R}^d$ applies to periodic lifts; sketch above |
| `x` | source | the identity holds at every point |
| `hu : ContDiffAt ℝ 2 u x` | ruled | plan.md section 14, weakening of the source's $C^3$ on $\mathbb{T}^d$; sketch above shows $C^2$ at $x$ suffices |

## Constants and witnesses

None. The derivative is an explicit expression in $D^2u(x)$ and $\nabla u(x)$, as in the source.

## Readability

Readable: "if $u$ is $C^2$ at $x$, then $|\nabla u|^2$ is differentiable at $x$ with derivative $2D^2u(x)(\nabla u(x),\cdot)$".
