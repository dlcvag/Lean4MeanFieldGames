# Fidelity comparison: Hopf-Cole-Fokker-Planck-Equivalence

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean states that, for $w(y,\tau) = -\ln m(y,T-\tau)$ with $m(x,T-t) > 0$, $\partial_\tau w(x,t) = m_s/m(x,T-t)$, and the backward HJ equation $-w_t + |\nabla w|^2 + \langle b,\nabla w\rangle - \operatorname{div}b = \Delta w$ at $(x,t)$ holds if and only if the Fokker–Planck equation $m_s + \operatorname{div}(mb) = \Delta m$ holds at $(x,T-t)$. Both equations are exactly those printed in GPV Theorem 5.14 and its proof, with the same signs, and the divergences are genuine traces of genuine derivatives. I checked the equivalence. No `excess` hypothesis.

Two citation errors, which do not change the statement and do not fail the audit, but should be corrected:

1. The note and the docstrings say "Section 5.5". Theorem 5.14 is in **§5.7** ("The Hopf-Cole transform"), printed p. 58.
2. The note's Fidelity section, the Lean module docstring and the challenge docstring call the Fokker–Planck equation "(5.23)". In the book the equation in Theorem 5.14 is unnumbered; (5.23) on p. 58 is a Hölder inequality $\|\rho\|_{L^{(2-\nu)r/(r-2)}} \le \dots$ in the proof of Theorem 5.12.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, §5.7, Theorem 5.14 and proof, printed p. 58.

- $m : \mathbb{T}^d\times[0,T] \to \mathbb{R}$, $m > 0$, solves $m_t + \operatorname{div}(bm) = \Delta m$, $m(x,0) = m_0(x)$; $\|b\|_{L^\infty} \le C$, $\|\operatorname{div}b\|_{L^r} \le C$. Solutions are classical in this chapter.
- Proof: $w(x,t) = -\ln m(x,T-t)$ solves $-w_t + |Dw|^2 + b\cdot Dw - \operatorname{div}(b) = \Delta w$, $w_T = \ln m_0$. The transform actually gives $w(x,T) = -\ln m_0(x)$, so the printed terminal datum has a sign misprint; the terminal datum is not part of this note, so it does not affect the statement, but it belongs in `paper_registry/misprints/` for GPV. The drift in the HJ equation is $b$ evaluated at time $T-t$.
- The theorem's conclusion (a lower bound on $m$) is not what this note formalizes; the note formalizes only the transformation step, and says so.

## Note against source

The note's two equations are the source's two equations, evaluated at the corresponding points. The note discloses that only the pointwise PDE equivalence is formalized, not the lower bound of Theorem 5.14. It is a lemma, not a weakened stand-in for the theorem: the title and summary describe it as the equivalence.

## Lean against note

The Lean equals the challenge (`hopf_cole_fokker_planck_iff`; normalized texts identical).

- $\operatorname{div}_xb(x,T-t)$ is `∑ i, ⟪db (e i), e i⟫` with `db` the derivative given by `hb_x`: the trace of the genuine Jacobian.
- $\operatorname{div}_x(mb)$ is `∑ i, ⟪fderiv ℝ (fun y => m (y, T - t) • b (y, T - t)) x (e i), e i⟫`. The product is differentiable at $x$ (both factors are), so this `fderiv` is genuine.
- $w_t$ appears as the explicit value `ms / m (x, T - t)`, and the first conjunct proves it is the derivative.

**My verification.** $\partial_\tau(-\ln m(x,T-\tau))|_{\tau=t} = -m_s\cdot(-1)/m = m_s/m$. With $\nabla w = -\nabla m/m$, $\Delta w = -\Delta m/m + |\nabla w|^2$ and $\operatorname{div}(mb) = m\operatorname{div}b + \langle b,\nabla m\rangle = m\operatorname{div}b - m\langle b,\nabla w\rangle$, the FP equation divided by $m > 0$ reads $w_t + \operatorname{div}b - \langle b,\nabla w\rangle = -\Delta w + |\nabla w|^2$, which is the HJ equation multiplied by $-1$. Reversible. True for every $d$.

**Junk values.** None arise: positivity near the point on each slice, $C^2$ in space, differentiable in time, $b$ differentiable in space. Satisfiable ($m \equiv 1$, $b \equiv 0$).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | plan.md section 14 (Euclidean setting for calculus); sketch above for every $d$ |
| `m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ` | ruled | plan.md section 14; $\mathbb{R}^d\times\mathbb{R}$ in place of $\mathbb{T}^d\times[0,T]$; pointwise sketch above |
| `b : … → EuclideanSpace ℝ (Fin d)` | source | the drift $b$ (same setting change as `m`) |
| `x`, `t` | source | pointwise |
| `T` | source | the horizon in $w(x,t) = -\ln m(x,T-t)$ |
| `ms` | source | $m_t(x,T-t)$, named |
| `db` | source | $D_xb(x,T-t)$, named so that $\operatorname{div}b$ is its trace |
| `hpos : 0 < m (x, T - t)` | source | $m > 0$ |
| `hm_x : ContDiffAt ℝ 2 (fun y => m (y, T - t)) x` | standing | classical solutions in Chapter 5, localized; covered by the sketch |
| `hm_t : HasDerivAt (fun s => m (x, s)) ms (T - t)` | standing | classical solutions, localized |
| `hb_x : HasFDerivAt (fun y => b (y, T - t)) db x` | standing | the pointwise equations use $\operatorname{div}b$ and $\operatorname{div}(bm)$, which for a classical solution requires $b$ differentiable in $x$; localized |

## Constants and witnesses

None; a pointwise equivalence.

## Readability

Readable, with divergences written as traces in the standard basis.
