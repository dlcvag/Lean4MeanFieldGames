# Fidelity comparison: Laplacian-Neg-Log

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean states that for $w > 0$ and $C^2$ at $x$, $u = -\ln w$ has gradient $-w(x)^{-1}\nabla w(x)$ at $x$ and $\Delta u(x) = -\Delta w(x)/w(x) + |\nabla u(x)|^2$. This is the chain-rule computation GPV use without writing it out in the proof of Theorem 5.14. Both conjuncts are true, and nothing in them is a junk value. No `excess` hypothesis.

One citation error, which does not change the statement and does not fail the audit: the note, the Lean module docstring and the challenge docstring all place Theorem 5.14 in "Section 5.5". In the book Theorem 5.14 is in **§5.7, "The Hopf-Cole transform"**, printed p. 58 (§5.5 is "Lipschitz regularity for the heat equation"). The page is right. This should be corrected.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, §5.7, Theorem 5.14 and its proof, printed p. 58.

- $m : \mathbb{T}^d \times [0,T] \to \mathbb{R}$, $m > 0$, solves $m_t + \operatorname{div}(bm) = \Delta m$ (classical, as everywhere in Chapter 5).
- Proof: "$w(x,t) = -\ln m(x,T-t)$. Then $w$ solves $-w_t + |Dw|^2 + b\cdot Dw - \operatorname{div}(b) = \Delta w$." The spatial computation used is $Dw = -Dm/m$ and $\Delta w = -\Delta m/m + |Dm|^2/m^2 = -\Delta m/m + |Dw|^2$, at each point, which needs $m > 0$ and $m$ twice differentiable in $x$.

## Note against source

The note isolates exactly the spatial computation, pointwise on $\mathbb{R}^d$, disclosed. Apart from the section number above, faithful.

## Lean against note

The Lean equals the challenge (`laplacian_neg_log` in `Challenges.PDEBase.HamiltonJacobi.HopfCole`; normalized texts identical).

**My verification.** $w$ is continuous at $x$ with $w(x) > 0$, so $w > 0$ on a neighbourhood, where $-\ln\circ w$ is $C^2$. Chain rule: $\nabla u = -w^{-1}\nabla w$ near $x$. Then $D^2u = -w^{-1}D^2w + w^{-2}\nabla w\otimes\nabla w$; the trace gives $-\Delta w/w + |\nabla w|^2/w^2 = -\Delta w/w + |\nabla u|^2$. True for every $d$, including 0.

**Junk values.** `Real.log` is the genuine logarithm near $x$ because $w > 0$ there. All gradients and Laplacians are of functions $C^2$ near $x$. The division is by $w(x) > 0$. The first conjunct is a `HasGradientAt`, so it proves differentiability.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | plan.md section 14 (Euclidean setting for calculus); sketch above covers every $d$ |
| `w : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | plan.md section 14; the spatial slice $m(\cdot,T-t)$ on $\mathbb{R}^d$ instead of $\mathbb{T}^d$; sketch above |
| `x` | source | the computation is pointwise |
| `hpos : 0 < w x` | source | $m > 0$ |
| `hw : ContDiffAt ℝ 2 w x` | standing | classical solutions in Chapter 5, localized to $x$ (a weakening, covered by the sketch) |

## Constants and witnesses

None; identities.

## Readability

Readable.
