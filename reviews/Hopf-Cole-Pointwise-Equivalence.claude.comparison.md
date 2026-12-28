# Fidelity comparison: Hopf-Cole-Pointwise-Equivalence

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean states that, for $w(x,t) > 0$ with $w(\cdot,t)$ $C^2$ at $x$ and $w(x,\cdot)$ differentiable at $t$, $u = -\ln w$ has $u_t = -w_t/w$ and
$u_t + |\nabla u|^2 + \langle b,\nabla u\rangle + c = \Delta u \iff w_t + \langle b,\nabla w\rangle - cw = \Delta w$ at $(x,t)$, for constants $b \in \mathbb{R}^d$, $c \in \mathbb{R}$. I checked the algebra, and it is true. It is a pointwise generalization of the computation in GPV's proof of Theorem 5.14 (constant parameters $b$, $c$ in place of $b(x,T-t)$ and $-\operatorname{div}b$), and the Fokker–Planck note uses it in that way. No `excess` hypothesis.

Citation error, not failing: the note and docstrings say "Section 5.5". Theorem 5.14 is in **§5.7** ("The Hopf-Cole transform"), printed p. 58. The page is right.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, §5.7, Theorem 5.14 and its proof, printed p. 58.

- $m > 0$ is a classical solution of $m_t + \operatorname{div}(bm) = \Delta m$ on $\mathbb{T}^d\times[0,T]$.
- Transform $w = -\ln m(x,T-t)$; claim: $w$ solves $-w_t + |Dw|^2 + b\cdot Dw - \operatorname{div}b = \Delta w$.
- The source states only this time-reversed, Fokker–Planck instance. The general equivalence with arbitrary drift and zeroth-order coefficient is not printed.

## Note against source

The note says it "isolates the general pointwise equivalence underlying Theorem 5.14", with $b$ and $c$ arbitrary and no time reversal. That is a correct description: it is a lemma for the source's computation, not a printed result. It discloses the separate spatial and temporal regularity hypotheses.

## Lean against note

The Lean equals the challenge (`hopf_cole_iff`; normalized texts identical). In the equation for $u$, the time derivative is written as the explicit value `-wt / w (x, t)`, and the first conjunct proves that this is the derivative of $s \mapsto -\ln w(x,s)$ at $t$, so the equation is not stated about a junk value.

**My verification.** Chain rule: $u_t = -w_t/w$. By [[Laplacian-Neg-Log]], $\nabla u = -\nabla w/w$ and $\Delta u = -\Delta w/w + |\nabla u|^2$. Substituting, the $|\nabla u|^2$ terms cancel, and the HJ equation becomes $-w_t/w - \langle b,\nabla w\rangle/w + c = -\Delta w/w$. Multiplying by $-w \neq 0$ gives $w_t + \langle b,\nabla w\rangle - cw = \Delta w$; the steps are reversible. With $b = b(x,T-t)$, $c = -\operatorname{div}b$ and time reversal, this is the source's computation.

**Junk values.** $w(x,\cdot)$ is continuous at $t$ (differentiable), and $w(\cdot,t)$ is continuous at $x$, so the logarithms are genuine near the point on each slice. Spatial derivatives are of $C^2$ functions; division is by $w(x,t) > 0$.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | plan.md section 14 (Euclidean setting for calculus); sketch above holds for every $d$ |
| `w : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | ruled | plan.md section 14; $\mathbb{R}^d\times\mathbb{R}$ in place of $\mathbb{T}^d\times[0,T]$, pointwise; sketch above |
| `x`, `t` | source | pointwise identity |
| `wt` | source | the time derivative of $w$ at $(x,t)$, named |
| `b : EuclideanSpace ℝ (Fin d)` | ruled | plan.md section 14: generalization of the source's $b(x,T-t)$ to an arbitrary vector, with identified use in `hopf_cole_fokker_planck_iff`; sketch above |
| `c : ℝ` | ruled | plan.md section 14: generalization of $-\operatorname{div}b(x,T-t)$ to an arbitrary scalar, same use; sketch above |
| `hpos : 0 < w (x, t)` | source | $m > 0$ |
| `hw_x : ContDiffAt ℝ 2 (fun y => w (y, t)) x` | standing | classical solutions (Chapter 5), localized; covered by the sketch |
| `hw_t : HasDerivAt (fun s => w (x, s)) wt t` | standing | classical solutions, localized; covered by the sketch |

## Constants and witnesses

None; a pointwise equivalence.

## Readability

Readable.
