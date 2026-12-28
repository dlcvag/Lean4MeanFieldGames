# Fidelity comparison: Fokker-Planck-Mass-Conservation

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is GPV Proposition 4.1 for the Fokker–Planck equation (4.2). For a spatially periodic classical solution, $\int_{\mathbb{T}^d} m(\cdot,t) = \int_{\mathbb{T}^d} m_0$ for every $t \in [0,T]$, with the torus modelled by $\mathbb{Z}^d$-periodic functions on $\mathbb{R}^d$ integrated over the unit cell. The source's $m_0 \ge 0$ and $\int m_0 = 1$ are dropped, and its conclusion "$= 1$" follows by specialization. The regularity is weakened from $C^\infty$ to $C^{2,1}$ in $m$ and $C^1$ in $b$, and I check below that the statement stays true. No `excess` hypothesis.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 4 opening and §4.1, Proposition 4.1, printed p. 35.

- (4.2) is $m_t + \operatorname{div}(bm) = \Delta m$ in $\mathbb{T}^d \times [0,T]$, with $b : \mathbb{T}^d \times [0,T] \to \mathbb{R}^d$ smooth.
- (4.3) is $m(x,0) = m_0(x)$.
- Standing assumptions: $m_0 \ge 0$, $\int m_0 = 1$, $m_0 \in C^\infty$, and a solution is a positive $C^\infty$ function.
- The conclusion is $\int_{\mathbb{T}^d} m(x,t)\,dx = 1$ for all $t$ (the source writes "$t \ge 0$" within the horizon $[0,T]$).
- The proof differentiates in $t$, integrates by parts, and uses $\int \Delta m = 0$.
- Quantifiers: for all $b$, $m_0$ and solutions $m$, and for all $t$. No constants are involved.

## Note against source

The note states conservation of $\int_{(0,1]^d} m(\cdot,t)$ for every $C^{2,1}$ periodic solution, with no sign or normalization on $m_0$. It also allows $d = 0$, and it documents each of these choices. The source's statement is the special case $\int m_0 = 1$, so nothing is lost.

## Lean against note

The Lean is identical to the challenge `Challenges.PDEBase.FokkerPlanck.ClassicalBasics`, which I checked by diff. `IsPeriodic`, `partialDeriv` and `euclideanCell` are the `Spec` definitions in `lean/AnalysisBase/Spec/Domains/Torus.lean`, which `TorusModel` imports:

- `IsPeriodic f` means $f(x + k) = f(x)$ for all $k \in \mathbb{Z}^d$;
- `partialDeriv i f x` is `fderiv ℝ f x (single i 1)`;
- `euclideanCell d` is $\{x \mid \forall i,\ x_i \in (0,1]\}$, which has Lebesgue measure 1.

Each definition means what its docstring says.

**Truth of the generalized statement (my sketch).**

- $m$ is $C^1$ on $\mathbb{R}^d \times [0,T]$, so $\partial_t m$, taken within $[0,T]$, is jointly continuous. By periodicity it is bounded on $\overline{\text{cell}} \times [0,T]$, so $t \mapsto \int_{\text{cell}} m(\cdot,t)$ is $C^1$ with derivative $\int \partial_t m$.
- Each $b_i(\cdot,t)\,m(\cdot,t)$ is $C^1$ and periodic, and each $\partial_i m(\cdot,t)$ is $C^1$ and periodic. So the integrals over the cell of $\partial_i(b_i m)$ and of $\partial_i \partial_i m$ vanish, by the one-dimensional fundamental theorem of calculus in $x_i$ and Fubini.
- Hence the derivative is 0 and the integral is constant on $[0,T]$.
- For $d = 0$ the cell is a point, both sums are empty, and $\partial_t m = 0$, so the conclusion holds.

**Derivatives.** `derivWithin … (Icc 0 T)` is genuine, since $T > 0$ gives unique differentiability and $m$ is $C^1$ within $[0,T]$. The spatial slices of $b$ and $m$ are $C^1$ and $C^2$ on $\mathbb{R}^d$, so every `partialDeriv` in `hpde` is a true derivative.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | dimension of $\mathbb{T}^d$ |
| `T`, `hT : 0 < T` | standing | horizon $[0,T]$ |
| `m`, `b`, `m₀` | typing | carriers; $\mathbb{T}^d$ modelled on $\mathbb{R}^d$ |
| `hm : ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T)` | standing | the solution is $C^\infty$ (weakened; sketch above) |
| `hmx : ∀ t, ContDiff ℝ 2 (m (·, t))` | standing | the solution is $C^\infty$ (weakened) |
| `hm_per` | standing | spatial domain $\mathbb{T}^d$ |
| `hb : ContDiffOn ℝ 1 b …` | standing | $b$ smooth (weakened) |
| `hb_per` | standing | $b$ defined on $\mathbb{T}^d$ |
| `hpde` | source | equation (4.2) |
| `hm₀ : ∀ x, m (x, 0) = m₀ x` | source | initial condition (4.3) |

## Vacuity and junk values

- The integrands $m(\cdot,t)$ and $m_0 = m(\cdot,0)$ are continuous and periodic, hence bounded on the bounded cell, so both Bochner integrals are genuine.
- There is no division.
- The hypotheses are satisfiable, for example by $m \equiv c$ with $b = 0$, or by $m = 1 + e^{-4\pi^2 t}\cos(2\pi x_1)$ with $b = 0$.
- The equality conclusion is not degenerate.

## Constants and witnesses

None. This is an identity, as in the source.
