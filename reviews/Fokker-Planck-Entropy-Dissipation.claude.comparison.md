# Fidelity comparison: Fokker-Planck-Entropy-Dissipation

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is GPV Proposition 4.4, identities (4.5) and (4.6), for a positive periodic classical solution of (4.2), together with $C^1$-in-time regularity of $t \mapsto \int \phi(m)$. The hypothesis on $\phi$ is weakened from $C^2(\mathbb{R})$ to $C^2$ on $(0,\infty)$. Since $m > 0$, only those values of $\phi$ enter, and I verify both identities in that generality below. All derivatives and integrals are genuine. No `excess` hypothesis.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, §4.2, Proposition 4.4, printed p. 36, with the Chapter 4 standing setup on p. 35.

- $m$ is a smooth solution of (4.2), $m_t + \operatorname{div}(bm) = \Delta m$ on $\mathbb{T}^d \times [0,T]$, with $b$ smooth and $m > 0$.
- $\phi \in C^2(\mathbb{R})$.
- (4.5) is $\frac{d}{dt}\int \phi(m) + \int \operatorname{div}(b)\,(m\phi'(m) - \phi(m)) = -\int \phi''(m)\,|Dm|^2$.
- (4.6) is $\frac{d}{dt}\int \phi(m) - \int m\,\phi''(m)\,Dm\cdot b = -\int \phi''(m)\,|Dm|^2$.
- Quantifiers: for all $\phi$, $b$ and $m$, and for all $t$. No constants are involved.

## Note against source

The note gives both identities at every $t \in [0,T]$, plus $C^1$ regularity of the functional, under $\phi \in C^2((0,\infty))$. The note documents the weakening. The source's case $\phi \in C^2(\mathbb{R})$ is included. I checked the source's signs independently, and they agree with the note.

## Lean against note

The Lean is identical to the challenge `Challenges.PDEBase.FokkerPlanck.EntropyDissipation`, which I checked by diff. The definitions are the `Spec` ones: `IsPeriodic`, `partialDeriv` and `euclideanCell` (measure 1). `gradient` is Mathlib's, so $\langle \nabla m, b\rangle = \sum_i \partial_i m\, b_i$ and $\|\nabla m\|^2 = |Dm|^2$.

**My verification.** $m$ is continuous, periodic and positive on $\mathbb{R}^d \times [0,T]$, so its values lie in a compact interval $[a, A] \subset (0,\infty)$.

- **Regularity in time.** $\phi'$ is continuous there, so $\partial_t \phi(m) = \phi'(m)\, m_t$ is jointly continuous and bounded. Hence $\int_{\text{cell}} \phi(m(\cdot,s))$ is $C^1$ on $[0,T]$, with derivative $\int \phi'(m)\, m_t$.
- **Substituting (4.2).** Integrate by parts in each $x_i$; boundary faces cancel by periodicity, and $\phi'(m(\cdot,t))$ is $C^1$ since $\phi \in C^2((0,\infty))$. This gives
  - $\int \phi'(m)\,\partial_{ii} m = -\int \phi''(m)\,(\partial_i m)^2$, and
  - $-\int \phi'(m)\,\partial_i(b_i m) = \int \phi''(m)\,\partial_i m\; b_i m$.
- **(4.6).** Combining the two gives (4.6).
- **(4.5).** Put $\psi(z) = z\phi'(z) - \phi(z)$, so $\psi'(z) = z\phi''(z)$. Then $\int m\,\phi''(m)\,\partial_i m\, b_i = \int b_i\, \partial_i \psi(m) = -\int \psi(m)\,\partial_i b_i$, again by periodicity. This turns (4.6) into (4.5).

**Junk values.**

- `deriv φ` and `deriv (deriv φ)` are evaluated at $m(x,t) > 0$, inside the open set $(0,\infty)$ where $\phi$ is $C^2$, so they are genuine.
- `derivWithin … (Icc 0 T)` is genuine because $T > 0$.
- The `partialDeriv` and `gradient` terms are genuine because the slices are $C^1$ or $C^2$.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | dimension of $\mathbb{T}^d$ |
| `T`, `hT : 0 < T` | standing | horizon $[0,T]$ |
| `m`, `b`, `φ` | typing | carriers |
| `hm : ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T)` | standing | smooth solution (weakened; verified above) |
| `hmx` | standing | smooth solution (weakened) |
| `hm_per` | standing | $\mathbb{T}^d$ |
| `hm_pos : 0 < m` | source | "with $m > 0$" |
| `hb : ContDiffOn ℝ 1 b …` | standing | $b$ smooth (weakened) |
| `hb_per` | standing | $b$ on $\mathbb{T}^d$ (used in the (4.5) integration by parts) |
| `hφ : ContDiffOn ℝ 2 φ (Ioi 0)` | source | $\phi \in C^2(\mathbb{R})$, weakened to the range of $m$; verified above |
| `hpde` | source | (4.2) |

## Vacuity and junk values

- All integrands are continuous and periodic, hence bounded on the bounded cell, so the Bochner integrals are genuine.
- There is no division.
- The hypotheses are satisfiable, for example by $m \equiv 1$ and $b = 0$ with any $\phi$.

## Constants and witnesses

None. These are identities, as in the source.
