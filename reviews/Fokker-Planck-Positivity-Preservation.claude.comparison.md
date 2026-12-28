# Fidelity comparison: Fokker-Planck-Positivity-Preservation

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is GPV Proposition 4.3 for the Fokker–Planck equation (4.2): if $m_0 \ge 0$ and $m$ solves (4.2), then $m \ge 0$ on $\mathbb{T}^d \times [0,T]$. The Lean does not assume $m > 0$. The chapter's convention that solutions are positive would make the claim trivial, and leaving it out keeps the statement meaningful. The regularity is weakened to $C^{2,1}$ in $m$ and $C^1$ in $b$, and I verify the generalization below. No `excess` hypothesis.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4 opening and §4.1, Proposition 4.3, printed p. 36.

- (4.2) is $m_t + \operatorname{div}(bm) = \Delta m$ on $\mathbb{T}^d \times [0,T]$, with $b$ smooth.
- (4.3) is $m(\cdot,0) = m_0$, with $m_0 \ge 0$, $\int m_0 = 1$ and $m_0$ smooth.
- The conclusion is: if $m_0 \ge 0$ and $m$ solves (4.2), then $m(x,t) \ge 0$ for all $(x,t) \in \mathbb{T}^d \times [0,T]$.
- The source's proof is a duality argument with the adjoint equation (4.4).
- Quantifiers: for all $b$, $m_0$ and $m$, and for all $(x,t)$. No constants are involved.

## Note against source

The note keeps the source's conclusion, $m \ge 0$ everywhere on $\mathbb{R}^d \times [0,T]$, which by periodicity is the torus statement. It drops $\int m_0 = 1$ and does not assume $m > 0$, and it documents both.

## Lean against note

The Lean is identical to the challenge `Challenges.PDEBase.FokkerPlanck.ClassicalBasics`, which I checked by diff. The definitions are the `Spec` ones in `lean/AnalysisBase/Spec/Domains/Torus.lean`, as in the mass-conservation note.

**Truth of the generalized statement (my sketch).**

1. Write (4.2) as $m_t = \Delta m - b\cdot\nabla m - c\,m$, where $c = \operatorname{div} b$. This product-rule expansion is valid because the slices of $b$ are $C^1$ and those of $m$ are $C^2$.
2. $c$ is continuous on $\mathbb{R}^d \times [0,T]$ (since $b$ is $C^1$ within that set) and periodic, so $|c| \le M$ on the compact set $[0,1]^d \times [0,T]$.
3. Let $w = e^{-\lambda t} m$ with $\lambda > M$. $w$ is continuous and periodic in $x$, so it attains its minimum at some $(x_0,t_0)$ in the compact set.
4. Suppose $w(x_0,t_0) < 0$. Since $m_0 \ge 0$, we have $t_0 > 0$. At $x_0$, $\nabla m = 0$ and $\partial_{ii} m \ge 0$.
5. Because $t_0$ minimizes in time, the left difference quotient of $w$ is $\le 0$, so $\partial_t w(x_0,t_0) \le 0$. This holds whether $t_0 < T$ (where the derivative is 0) or $t_0 = T$ (a one-sided `derivWithin`).
6. Then $e^{\lambda t_0}\,\partial_t w = m_t - \lambda m = \Delta m - (c + \lambda) m \ge -(c+\lambda) m > 0$, which is a contradiction.

The argument does not use the periodicity of $b$, but that hypothesis is part of the source's torus setting.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | dimension of $\mathbb{T}^d$ |
| `T`, `hT : 0 < T` | standing | horizon $[0,T]$ |
| `m`, `b`, `m₀` | typing | carriers |
| `hm : ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T)` | standing | the solution is $C^\infty$ (weakened; sketch above) |
| `hmx` | standing | the solution is $C^\infty$ (weakened) |
| `hm_per` | standing | spatial domain $\mathbb{T}^d$ |
| `hb : ContDiffOn ℝ 1 b …` | standing | $b$ smooth (weakened) |
| `hb_per` | standing | $b$ defined on $\mathbb{T}^d$ |
| `hpde` | source | (4.2) |
| `hm₀` | source | (4.3) |
| `hm₀_nonneg : ∀ x, 0 ≤ m₀ x` | source | $m_0 \ge 0$ |

## Vacuity and junk values

- There are no integrals and no division.
- `derivWithin` is genuine because $T > 0$ and $m$ is $C^1$ within $[0,T]$.
- The `partialDeriv` terms are genuine because the slices are $C^1$ or $C^2$.
- The hypotheses are satisfiable, for example by $m \equiv c \ge 0$ with $b = 0$, or by $1 + e^{-4\pi^2 t}\cos(2\pi x_1)$.
- The conclusion is non-trivial because $m > 0$ is not assumed.

## Constants and witnesses

None, as in the source.
