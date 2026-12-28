# Fidelity comparison: Interval-Neumann-Sign

Auditor: claude (Anthropic family), 5 December 2026.

Verdict: PASS. A weak $H^1(0,1)$ solution of $-u''+u=f$ with homogeneous Neumann conditions has the a.e. sign of $f$ on all of $[0,1]$. This is the Neumann counterpart of Brezis Corollary 8.20(i), and it follows from Brezis Proposition 8.21. The Lean copies the challenge.

## Source premises (read before the Lean)

Brezis 2011, `literature/books/foundations/Brezis2011.pdf`, §8.5: Proposition 8.21 (p. 230, Neumann problem): $I=(0,1)$, $f \in L^2(I)$, $u \in H^2(I)$ the solution of $-u''+u=f$, $u'(0)=u'(1)=0$, which by Proposition 8.17 is the unique $u \in H^1$ with $\int u'v' + \int uv = \int fv$ for all $v \in H^1(I)$. Then $\operatorname{ess\,inf} f \le u \le \operatorname{ess\,sup} f$ on $\bar I$ ($u$ its continuous representative). Corollary 8.20(i) is the Dirichlet sign statement: $f\ge 0$ a.e. implies $u \ge 0$. The Neumann sign statement is the case $m=0$ (resp. $M=0$) of 8.21, as the note says.

## Note against source

The hypotheses say $u \in H^1$ (continuous on $[0,1]$, $u,u' \in L^2$, $u'$ the weak derivative) and the weak Neumann identity for every $H^1$ test pair. This is precisely Brezis's characterization (Prop. 8.17), so $u$ is Brezis's solution. The conclusions are the two sign implications. Taking $m = 0$ or $M=0$ in 8.21 gives them. The note records that no source prints this exact form.

## Lean against note

`interval_neumann_sign`: `u u' f : ℝ → ℝ`; `hu_cont : ContinuousOn u (Icc 0 1)`; `hu`, `hu'`, `hf : MemLp … 2 (volume.restrict (Ioo 0 1))`; `hu_weak` over $C^1$ compactly supported $\varphi$ with `tsupport φ ⊆ Ioo 0 1`; `hu_sol` over all $v,v'$ with `ContinuousOn v (Icc 0 1)`, $L^2$ on $(0,1)$, and weak derivative $v'$; the conclusion is the conjunction of the two implications. Identical to the challenge (text comparison).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `u u' f : ℝ → ℝ` | typing | carriers; only values on $[0,1]$ matter |
| `hu_cont : ContinuousOn u (Icc 0 1)` | standing | Brezis identifies $u \in H^1$ with its continuous representative |
| `hu : MemLp u 2 …` | source | $u \in H^1 \subset L^2$ |
| `hu' : MemLp u' 2 …` | source | $u' \in L^2$ |
| `hf : MemLp f 2 …` | source | $f \in L^2(I)$ |
| `hu_weak` | source | $u'$ is the weak derivative of $u$ |
| `hu_sol` (inner `v v'`, continuity, two `MemLp`, weak identity, the weak equation) | source | identity (36), $\int u'v'+\int uv=\int fv$ for all $v\in H^1$, which characterizes Brezis's $u$ |
| `∀ᵐ x, 0 ≤ f x` | source | $f \ge 0$ a.e. (Cor. 8.20(i), $m=0$ in 8.21) |
| `∀ᵐ x, f x ≤ 0` | source | $f \le 0$ a.e. ($M=0$ in 8.21) |

The statement uses no project definitions.

## Vacuity and junk values

- No `essSup` or `essInf`; the bounds are by a.e. inequalities, so no junk value arises.
- All integrals are of products of $L^2$ functions, or of $L^2$ and bounded continuous functions, so they are integrable and genuine. `deriv φ` is used only for $C^1$ functions.
- The test class equals $H^1(0,1)$, so it is neither too small (which would admit non-solutions) nor too large (which would be unsatisfiable). Hypotheses are satisfiable (for example $u \equiv c$, $u'=0$, $f \equiv c$).
- Only an $H^1$ weak solution is assumed, which is formally weaker than $H^2$, so the statement is at least as strong as the source's.

## Constants and witnesses

None.
