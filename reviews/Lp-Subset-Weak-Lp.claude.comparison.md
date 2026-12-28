# Fidelity comparison: Lp-Subset-Weak-Lp

Auditor: claude (Anthropic family), 5 December 2026.

Verdict: PASS. The Lean is Chebyshev's inequality in the form $t^p\mu\{t<\|f\|_e\} \le \|f\|_p^p$ for every $t \in [0,\infty]$, with the weak-$L^p$ quasi-norm bounded by $\|f\|_p<\infty$. It is true and matches the challenge. One citation defect in the note is recorded below (it does not change the statement).

## Source premises (read before the Lean)

Folland, *Real Analysis*, 2nd ed., §6.4 (`literature/books/foundations/Folland1999.txt`, near line 7605-7668): $\lambda_f(a) = \mu\{|f|>a\}$ and $[f]_p = \sup_{a>0} a\,\lambda_f(a)^{1/p}$ for $0<p<\infty$; weak $L^p$ is the set with $[f]_p<\infty$; "$L^p \subset$ weak $L^p$ and $[f]_p \le \|f\|_p$ (just a restatement of Chebyshev's inequality)", which is 6.17 for $a>0$: $\mu\{|f|>a\} \le (\|f\|_p/a)^p$. Premises: $0<p<\infty$ and $f \in L^p(\mu)$, for an arbitrary measure space.

## Note against source

The note's claims (1) and (2) are Chebyshev and the embedding. Defect in the citation, not in the statement: Folland's Proposition 6.24 is the layer-cake formula $\|f\|_p^p = p\int a^{p-1}\lambda_f(a)\,da$ (the challenge file itself cites 6.24(b) for that), whereas this result is Chebyshev (6.17) and the unnumbered embedding remark on p. 198. The note's alias "Folland Proposition 6.24" and its "Source" line should read 6.17 and the p. 198 remark. The statement remains the source's.

## Lean against note

`lp_subset_weak_lp`: `α` measurable, `μ`, `F` topological with `ContinuousENorm F`, `p : ℝ≥0∞` with `p ≠ 0`, `p ≠ ⊤`, `f : α → F`, `hf : MemLp f p μ`. The conclusion is a triple: (a) for all `t : ℝ≥0∞`, `t ^ p.toReal * μ {x | t < ‖f x‖ₑ} ≤ eLpNorm f p μ ^ p.toReal`; (b) `⨆ t, t * μ{…} ^ (1/p.toReal) ≤ eLpNorm f p μ`; (c) that supremum is `< ⊤`. Identical to the challenge (text comparison).

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `α`, `[MeasurableSpace α]`, `μ` | source | arbitrary measure space |
| `F`, `[TopologicalSpace F]`, `[ContinuousENorm F]` | typing | the codomain with an extended norm, which covers `ℝ`, `ℂ`, normed spaces (a generalization of Folland's scalars, and a true one, since only $\|f\|_e$ is used) |
| `p : ℝ≥0∞` | source | exponent |
| `hp₀ : p ≠ 0` | source | $p>0$ |
| `hp_top : p ≠ ⊤` | source | $p<\infty$ |
| `f : α → F` | source | the function |
| `hf : MemLp f p μ` | source | $f \in L^p(\mu)$ |

The statement uses no project definitions: the weak quasi-norm is written out as an iSup.

## Vacuity and junk values

- `p.toReal` is positive since `p ≠ 0, ⊤`, so no junk; for $p<1$ Mathlib's `eLpNorm` is still the right quasi-norm and Markov holds for any $p>0$ (my proof sketch: $t^p\mu\{t<\|f\|_e\} \le \int \|f\|_e^p$).
- At $t=\top$ the set $\{\top<\|f\|_e\}$ is empty, so $\top\cdot 0 = 0$ in `ℝ≥0∞` on both sides, which is the right value. At $t = 0$ the left side of (a) is $0\cdot\mu(\cdot)=0$ (with $0^{p}=0$ since $p>0$).
- The sup in (b) over $t \in [0,\infty]$ equals Folland's sup over $a>0$: $t=0$ and $t=\top$ contribute 0, since $0 \cdot \mu^{1/p} = 0$ and $\top \cdot 0 = 0$.
- `μ {…}` of a non-measurable set is the outer measure, which is the correct upper bound and does not weaken the statement. Hypotheses are satisfiable.

## Constants and witnesses

None; the constant is exactly 1, as in Folland ($[f]_p \le \|f\|_p$).
