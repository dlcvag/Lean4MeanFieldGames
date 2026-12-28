# Fidelity comparison: Bernstein-Identity-Stationary-HJ

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is GPV (3.19), rearranged: $-\Delta v + 2|D^2u|^2 + Du\cdot Dv + 2Du\cdot DV = 0$ for $v = |Du|^2$ and $u$ solving $-\Delta u + \tfrac12|Du|^2 + V = \overline H$. Signs, the factor $\tfrac12$ and the factor 2 on the potential term all match the source. The equation is assumed only on a neighbourhood of $x$, which is enough, and every derivative is genuine. No `excess` hypothesis.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, §3.3, (3.16), Theorem 3.11 and its proof, (3.18)–(3.19), printed pp. 25–26.

- (3.16): $-\Delta u + \tfrac12|Du|^2 + V(x) = \overline H$ on $\mathbb{T}^d$, with $\overline H$ a constant.
- Theorem 3.11: $u$ is a $C^3$ solution of (3.16), and $V$ is $C^1$.
- (3.18): differentiating the equation, $\Delta u_{x_i} = \tfrac12v_{x_i} + V_{x_i}$.
- (3.19): $-\Delta v = -2\sum_{i,j}u_{x_ix_j}^2 - 2\sum_iu_{x_i}(\tfrac12v_{x_i} + V_{x_i})$, pointwise.
- Standing: torus, classical functions.

## Note against source

(3.19) rearranges to $-\Delta v + 2\sum_{i,j}u_{x_ix_j}^2 + \sum_iu_{x_i}v_{x_i} + 2\sum_iu_{x_i}V_{x_i} = 0$, which is the note's identity with $dV = \nabla V(x)$. The setting change ($\mathbb{R}^d$, the equation on a neighbourhood of $x$, $V$ differentiable at $x$) is disclosed. Citation correct.

## Lean against note

The Lean equals the challenge (`bernstein_identity_stationary_hj`; normalized texts identical). `hhj` is `-Δ u y + ‖gradient u y‖ ^ 2 / 2 + V y = Hbar` eventually near $x$, which is (3.16) with the source's sign convention.

**My verification.** Near $x$, $\Delta u = \tfrac12v + V - \overline H$. The right side is differentiable at $x$: $v$ is (by $C^2$ at $x$), and $V$ is by `hV`. So $\nabla(\Delta u)(x) = \tfrac12\nabla v(x) + dV$, since functions equal near $x$ have the same derivative at $x$. Bochner at $x$ ($C^3$) gives $\Delta v(x) = 2|D^2u(x)|^2 + 2\langle\nabla u,\tfrac12\nabla v + dV\rangle$, which rearranges to the conclusion.

Note that `hV` adds almost nothing: near $x$, $V = \overline H + \Delta u - \tfrac12v$ is already $C^1$ by `hu`. `hV` only names $dV = \nabla V(x)$. It is weaker than the source's $V \in C^1$.

**Junk values.** $\Delta v(x)$, $\nabla v(x)$, $\nabla u(x)$ and $D^2u(x)$ are genuine under `hu`; $dV$ is the genuine gradient by `hV`. In `hhj`, $\Delta u(y)$ and $\nabla u(y)$ are genuine for $y$ near $x$. Satisfiable: given any smooth $u$, define $V$ by the equation.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | plan.md section 14 (Euclidean setting for calculus); sketch above holds for every $d$ |
| `u`, `V : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | plan.md section 14; $\mathbb{T}^d$ replaced by $\mathbb{R}^d$, local identity; sketch above |
| `x` | source | (3.19) holds at every point |
| `dV` | source | $DV(x)$, named |
| `Hbar` | source | the constant $\overline H$ of (3.16) |
| `hu : ContDiffAt ℝ 3 u x` | source | $u \in C^3$ (Theorem 3.11), localized |
| `hV : HasGradientAt V dV x` | source | $V \in C^1$, weakened to differentiability at $x$; covered by the sketch |
| `hhj` (equation near $x$) | source | (3.16), required only near $x$; covered by the sketch |

## Constants and witnesses

None; an identity. Matches.

## Readability

Readable: Bernstein's identity at a point near which $u$ solves the stationary quadratic HJ equation.
