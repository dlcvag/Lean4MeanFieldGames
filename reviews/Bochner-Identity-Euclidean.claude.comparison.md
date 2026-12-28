# Fidelity comparison: Bochner-Identity-Euclidean

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean states $\Delta(|\nabla u|^2)(x) = 2\sum_{i,j}(D^2u(x)(e_i,e_j))^2 + 2\langle\nabla u(x),\nabla(\Delta u)(x)\rangle$ when $u$ is $C^3$ at $x$. This is the identity behind GPV's (3.19), first equality, written pointwise on $\mathbb{R}^d$. Every derivative in it is genuine under the hypothesis. No `excess` hypothesis.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, §3.3, Lemma 3.10 (printed p. 25) and the proof of Theorem 3.11, (3.19) (printed p. 26).

- Theorem 3.11: $u$ is a $C^3$ solution of (3.16) on $\mathbb{T}^d$; $V$ is $C^1$; $v = |Du|^2$.
- (3.19), first equality: $-\Delta v = -2\sum_{i,j}u_{x_ix_j}^2 - 2\sum_i u_{x_i}\Delta u_{x_i}$. This is Bochner's identity $\Delta|Du|^2 = 2|D^2u|^2 + 2Du\cdot D\Delta u$, valid at each point for $C^3$ functions (it uses $\Delta u_{x_i} = (\Delta u)_{x_i}$).
- Standing: torus $\mathbb{T}^d$, classical functions.

## Note against source

The note states the Euclidean pointwise identity with $|D^2u|^2$ written as the double sum of squared entries in the standard basis, which is the source's $\sum_{i,j}u_{x_ix_j}^2$. It uses $\langle\nabla u,\nabla(\Delta u)\rangle$, the source's $\sum_iu_{x_i}\Delta u_{x_i}$ after commuting derivatives. The move from $\mathbb{T}^d$ to $\mathbb{R}^d$ and to a pointwise $C^3$ hypothesis is disclosed. Citation correct.

## Lean against note

The Lean equals the challenge (`laplacian_norm_gradient_sq` in `Challenges.PDEBase.HamiltonJacobi.BochnerIdentity`; normalized texts identical). `Δ` is Mathlib's `Laplacian.laplacian`, the trace of the second derivative over an orthonormal basis.

**My verification.** $C^3$ at $x$ gives $C^3$ on a neighbourhood $N$. With $g_j = \partial_ju$ ($C^2$ on $N$), $|\nabla u|^2 = \sum_jg_j^2$ and $\Delta(g_j^2) = 2\sum_i(\partial_ig_j)^2 + 2g_j\Delta g_j$. Schwarz for the $C^3$ function $u$ gives $\Delta g_j = \partial_j\Delta u$ at $x$. Summing over $j$ gives the identity. Case $d = 0$: both sides are 0.

**Junk values.** $|\nabla u|^2$ is $C^2$ near $x$, so its Laplacian at $x$ is genuine. $\Delta u$ is $C^1$ near $x$, so `gradient (Δ u) x` is genuine. `fderiv ℝ (fderiv ℝ u) x` is genuine. No division, integral or choice.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | plan.md section 14 (Euclidean setting for calculus); sketch above covers every $d$ including 0 |
| `u : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | plan.md section 14; $\mathbb{T}^d$ replaced by $\mathbb{R}^d$, pointwise identity; sketch above |
| `x` | source | identity at every point |
| `hu : ContDiffAt ℝ 3 u x` | source | the source's $u \in C^3$, localized to $x$ (a weakening, covered by the sketch) |

## Constants and witnesses

None; it is an identity. Matches the source.

## Readability

Readable: Bochner's formula at a point where $u$ is $C^3$.
