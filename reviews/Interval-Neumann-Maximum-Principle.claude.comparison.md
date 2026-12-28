# Fidelity comparison: Interval-Neumann-Maximum-Principle

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean is Brezis Proposition 8.21, $\inf_I f \le u \le \sup_I f$ on $\bar I$ for the homogeneous Neumann problem. The solution is characterized by the weak identity (36) over $H^1(0,1)$, which by Proposition 8.17 is the same solution as Brezis's $H^2$ one. The extended-real essential bounds are replaced by an equivalent quantification over real a.e. bounds, which avoids the junk value of real `essSup`. No `excess` hypothesis.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.5, Proposition 8.21, printed p. 230, with the proof of Theorem 8.19 (p. 229) and footnote 16 on extended-real $\inf/\sup$.

- $I = (0,1)$ and $f \in L^2(I)$ is arbitrary.
- $u \in H^2(I)$ is the solution of $-u'' + u = f$ on $I$ with $u'(0) = u'(1) = 0$. By Proposition 8.17 it is the unique $u \in H^1$ satisfying (36), $\int u'v' + \int uv = \int fv$ for all $v \in H^1(I)$, and the proof uses only (36).
- The conclusion is that for every $x \in \bar I$, $\operatorname{ess\,inf}_I f \le u(x) \le \operatorname{ess\,sup}_I f$, with values in $[-\infty, +\infty]$.
- Convention: $u$ is its continuous representative on $\bar I$.

## Note against source

The note's hypotheses are: $u$ continuous on $[0,1]$, $u, u', f \in L^2$, $u'$ the weak derivative of $u$, and the weak Neumann identity for all continuous-representative $H^1$ test pairs. These say that $u \in H^1$ satisfies (36), so $u$ is exactly Brezis's solution. The conclusions are: every real a.e. upper bound $M$ of $f$ bounds $u$ on $[0,1]$, and likewise for lower bounds. If $\sup f = +\infty$ the source's upper bound is vacuous, and so is the Lean's, since no real $M$ qualifies. Otherwise taking $M = \operatorname{ess\,sup} f$ recovers it, and conversely any $M \ge \operatorname{ess\,sup} f$ follows. The two are equivalent and nothing is lost.

## Lean against note

The Lean declaration `PDEBase.Elliptic.interval_neumann_maximum_principle` in `lean/PDEBase/Elliptic/IntervalMaximumPrinciple.lean` is identical to the challenge `Challenges.PDEBase.Elliptic.IntervalMaximumPrinciple`, which I checked by diff.

- Test functions are $C^1$ with `HasCompactSupport` and `tsupport φ ⊆ Ioo 0 1`, which is exactly $C^1_c(0,1)$.
- The test class in `hu_sol` is all $v$ continuous on $[0,1]$ with $v, v' \in L^2$ and the weak identity, which is exactly $H^1(0,1)$.
- The bounds are `∀ᵐ x ∂ volume.restrict (Ioo 0 1), f x ≤ M` implies `∀ x ∈ Icc 0 1, u x ≤ M`, and the same for lower bounds.
- Pointwise values of $u$ on $[0,1]$ are those of the continuous representative, since `hu_cont` holds.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `u u' f : ℝ → ℝ` | typing | carriers |
| `hu_cont : ContinuousOn u (Icc 0 1)` | standing | Brezis identifies $u$ with its continuous representative (Theorem 8.2) |
| `hu : MemLp u 2 …` | source | $u \in H^1 \subset L^2$ |
| `hu' : MemLp u' 2 …` | source | $u' \in L^2$, part of $u \in H^1$ |
| `hf : MemLp f 2 …` | source | $f \in L^2(I)$ |
| `hu_weak` | source | $u'$ is the weak derivative of $u$ |
| `hu_sol` (with inner `v v'`, continuity, two `MemLp`, weak identity) | source | (36), $\int u'v' + \int uv = \int fv$ for all $v \in H^1$, which characterizes the source's $u$ (Proposition 8.17) |
| `M`, `∀ᵐ … f x ≤ M` | source | $\sup_I f$ through real a.e. upper bounds (footnote 16) |
| `m`, `∀ᵐ … m ≤ f x` | source | $\inf_I f$ through real a.e. lower bounds |

The statement uses no project definitions.

## Vacuity and junk values

- There is no `essSup` or `essInf`, so the junk value 0 is avoided.
- All integrals are of products of $L^2$ functions, or of $L^2$ functions and bounded continuous ones, so they are genuine.
- `deriv φ` is taken only for $C^1$ functions $\varphi$.
- The hypotheses are satisfiable, for example by $u \equiv c$, $u' = 0$, $f \equiv c$, or by $u = \cos \pi x$ with $f = (\pi^2+1)\cos \pi x$.
- Assuming only that $u$ is an $H^1$ weak solution is formally weaker than assuming $u \in H^2$, so the Lean is at least as strong as the source.

## Constants and witnesses

None. The bounds are exactly the given $M$ and $m$, as in the source.
