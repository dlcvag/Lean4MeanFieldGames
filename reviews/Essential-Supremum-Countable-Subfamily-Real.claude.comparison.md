# Fidelity audit: Essential-Supremum-Countable-Subfamily-Real (claude)

Fingerprint: 96d81f06b7a7f3234ca9759c2bac1708a3de015c8fd73499b069de0a1d69a9f2

Verdict: PASS

## Premises from the sources (written before reading the note or the Lean)

Bogachev, *Measure Theory* Vol. I, Theorem 4.7.1, printed p. 277:

- $(X,\mathcal A,\mu)$ a measure space with $\mu$ σ-finite.
- $L^0(\mu)$: real μ-measurable functions, ordered by $f \le g$ μ-a.e.
- Claim 1: $L^0(\mu)$ is a complete lattice (every set with an upper bound has a supremum).
- Claim 2: if $\mathcal F \subset L^0(\mu)$ has an upper bound $h \in L^0(\mu)$, there is an at most countable $\{f_n\} \subset \mathcal F$ with $f \le \sup_n f_n \le h$ a.e. for all $f\in\mathcal F$. The proof builds $\sup_n f_n$ as the increasing limit of finite maxima.

Gomes–Üçer (2026), Lemma `lub-lemma` (main.tex, line 1339): $\mathcal F$ a non-empty family of Lebesgue measurable functions on a reference domain $U$; there are $f_1, f_2, \ldots \in \mathcal F$ and a measurable $f^*$ with $\max(f_1,\ldots,f_n) \to f^*$ a.e. and $f \le f^*$ a.e. for every $f\in\mathcal F$. Read with real values, it needs an upper bound (otherwise $f_n \equiv n$ breaks it), which is what Bogachev assumes.

Ruling R6 (`pending_decisions.md`, 2 December 2026): the real-valued version drops `Integrable B μ`; a finite a.e. upper bound $B$ suffices.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `α`, `[MeasurableSpace α]`, `μ` | source |
| `[SigmaFinite μ]` | source |
| `ι`, `[Nonempty ι]` (non-empty family, as Gomes–Üçer; also needed for `u : ℕ → ι`) | source |
| `f : ι → α → ℝ` | source |
| `hf : ∀ i, Measurable (f i)` | source |
| `B : α → ℝ`, any function, not required measurable; pending_decisions.md R6, sketch below | ruled |
| `hbdd : ∀ i, f i ≤ᵐ[μ] B` | source |
| conclusion witnesses `u : ℕ → ι`, `g : α → ℝ` | source |

## Source against note

- The note states Bogachev's claim 2 with the least-upper-bound property (claim 1 restricted to this family) and the realization by finite partial maxima of Gomes–Üçer. Nothing is lost: item 1 is $f \le g \le B$, item 2 is that $g$ is the supremum in the a.e. order (against all real $h$, even non-measurable ones, which is stronger), item 3 is Gomes–Üçer's convergence.
- `Measurable` rather than μ-measurable: equivalent here, since each μ-measurable $f_i$ agrees a.e. with a measurable version, and only countably many indices enter the partial maxima.
- The upper bound $B$ need not be measurable. Sketch that this is true: take the countable subfamily from the unbounded extended-valued version (Bogachev's proof, or truncation $\min(n,\cdot)$), $g_E = \sup_n f_{u(n)}$. Since each $f_{u(n)} \le B$ a.e. and there are countably many, $g_E \le B < \infty$ a.e.; and $g_E \ge f_{u(0)} > -\infty$. So $g = \mathrm{toReal}\circ g_E$ is measurable and equals $g_E$ a.e.; partial maxima increase to it a.e.; and any $h$ with $f_i \le h$ a.e. dominates the countable sup a.e. Hence the statement holds with any real $B$, as R6 allows.
- The Fidelity section discloses R6, the non-measurable $B$, and the need for an upper bound in Gomes–Üçer's real reading.

## Note against Lean

The Lean and the challenge match the Statement binder by binder: `Finset.range (n + 1)).sup'` is $\max_{0\le k\le n} f_{u(k)}(x)$, convergence is `Tendsto … atTop (𝓝 (g x))` in ℝ for a.e. $x$, and items 1–2 are `≤ᵐ[μ]` statements.

## Constants and witnesses

No constants. The witnesses $u$ and $g$ depend on the family and μ only (B enters only through the a.e. bound), as in the sources.

## Vacuity and junk values

Satisfiable: $f_i \equiv 0$, $B \equiv 0$ with any σ-finite μ. No division, integral or derivative; `sup'` carries its nonemptiness proof, so no `⊥` junk value. The conclusion is not trivial: $g$ must be measurable and real-valued.

## Mechanical warnings

`mfg.py coherence` printed no warning for this statement.

## Conclusion

PASS. A faithful real-valued form of Bogachev's Theorem 4.7.1 with Gomes–Üçer's partial-maxima realization, under the a.e. upper bound that R6 allows.
