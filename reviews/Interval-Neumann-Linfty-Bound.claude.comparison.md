# Fidelity comparison: Interval-Neumann-Linfty-Bound

Auditor: claude (Anthropic family), 5 December 2026.

Verdict: PASS. A weak $H^1(0,1)$ Neumann solution of $-u''+u=f$ satisfies $|u|\le M$ on $[0,1]$ when $|f|\le M$ a.e., and under $f\in L^\infty$ it satisfies $\|u\|_\infty \le \|f\|_\infty$. It follows from Brezis Proposition 8.21 by taking $m=-M$, and the Lean copies the challenge.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.5, Proposition 8.21 (p. 230) and the Dirichlet Corollary 8.20(ii) (the $L^\infty$ bound). Setting: $I=(0,1)$, $f\in L^2(I)$, $u$ the (unique, by 8.17) $H^1$ solution of $\int u'v'+\int uv=\int fv$ for all $v\in H^1(I)$, with $u$ identified with its continuous representative. Conclusion of 8.21: $\operatorname{ess\,inf} f\le u\le \operatorname{ess\,sup} f$ on $\bar I$. Hence if $-M\le f\le M$ a.e. then $|u|\le M$, and if $f\in L^\infty$ then $|u|\le\|f\|_\infty$ everywhere on $\bar I$.

## Note against source

The note's hypotheses are those of the Neumann maximum principle. Part 1 is 8.21 with $-M\le f\le M$. Part 2 takes $M=\|f\|_{L^\infty(0,1)}$, which is finite, and then derives $u\in L^\infty(0,1)$ and $\|u\|_\infty \le \|f\|_\infty$, because $u$ is bounded by $M$ on $[0,1]$. The $L^\infty$ norm of $u$ is an a.e. quantity, bounded by the pointwise sup. All of these are true, and none uses an extra hypothesis.

## Lean against note

`interval_neumann_linfty_bound` has the same hypotheses `hu_cont`, `hu`, `hu'`, `hf`, `hu_weak`, `hu_sol` as `interval_neumann_sign`. The conclusion is a conjunction. (1): `∀ M, (∀ᵐ x, |f x| ≤ M) → ∀ x ∈ Icc 0 1, |u x| ≤ M`. (2): `MemLp f ⊤ … → MemLp u ⊤ … ∧ (∀ x ∈ Icc 0 1, |u x| ≤ (eLpNorm f ⊤ …).toReal) ∧ eLpNorm u ⊤ … ≤ eLpNorm f ⊤ …`. Identical to the challenge (text comparison).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `u u' f : ℝ → ℝ` | typing | carriers; only values on $[0,1]$ matter |
| `hu_cont : ContinuousOn u (Icc 0 1)` | standing | Brezis identifies $u \in H^1$ with its continuous representative |
| `hu : MemLp u 2 …` | source | $u \in H^1\subset L^2$ |
| `hu' : MemLp u' 2 …` | source | $u' \in L^2$ |
| `hf : MemLp f 2 …` | source | $f \in L^2(I)$ |
| `hu_weak` | source | $u'$ is the weak derivative of $u$ |
| `hu_sol` (inner `v v'`, continuity, two `MemLp`, weak identity, the weak equation) | source | identity (36), which characterizes Brezis's $u$ |
| `M : ℝ` with the a.e. bound on the absolute value of `f` | source | $\|f\|\le M$ a.e. (Cor. 8.20(ii) form) |
| `MemLp f ⊤ …` | source | $f\in L^\infty(0,1)$ |

The statement uses no project definitions.

## Vacuity and junk values

- `(eLpNorm f ⊤ …).toReal` is a genuine real: `MemLp f ⊤` gives `eLpNorm f ⊤ < ⊤`, so `toReal` does not hit the junk value 0.
- For $M<0$ the premise `|f| ≤ M` a.e. on a set of measure 1 is false, so the implication is vacuous, as expected, and cannot assert a false bound.
- The integrals are of $L^2$ products and are integrable. The test class is $H^1(0,1)$. Hypotheses are satisfiable ($u\equiv c$, $f\equiv c$, which is also in $L^\infty$).
- `MemLp u ⊤` follows from boundedness of $u$ on $[0,1]$ and a.e. strong measurability from `hu`. The bound `eLpNorm u ⊤ ≤ eLpNorm f ⊤` is the a.e. bound by the pointwise one, which is right.

## Constants and witnesses

The constant is exactly 1 ($|u|\le M$, $\|u\|_\infty\le\|f\|_\infty$), with no dependence on anything, which matches the source.
