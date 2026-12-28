# Fidelity comparison: Spectral-Mapping-Eigenvalues

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source: Brezis (2011), Proposition 11.32, equation (21), printed p. 367 (PDF p. 382). Setting: `E` a complex Banach space, `T ∈ L(E)`, `Q(t) = Σ a_k t^k` a complex polynomial (no degree restriction printed). `EV(T)` = the set of eigenvalues `{μ : ∃ x ≠ 0, Tx = μx}`. Printed claim (21): `Q(EV(T)) = EV(Q(T))` (and (22) for the spectrum, not part of this note). Proof: `⊂` as in Exercise 6.22 (induction); for `⊃`, if `μ ∈ EV(Q(T)) \ Q(EV(T))`, write `Q(t) - μ = α(t-t_1)...(t-t_p)` with `α ≠ 0` and every `t_i ∉ EV(T)`, then each `T - t_i I` is injective, so `Q(T)x = μx` forces `x = 0`.

The printed proof needs `α ≠ 0`, i.e. `Q - μ` nonconstant-or-nonzero. For a constant `Q = c`, `μ = c`, `Q - μ = 0`.

## Statement versus source

The Statement adds "degree of `Q` at least 1" and works for a complex normed space (not necessarily Banach). Checks:

1. Degree hypothesis. The printed (21) is false for a constant `Q = c` if `E ≠ {0}` and `T` has no eigenvalue: `EV(Q(T)) = EV(cI) = {c}` but `Q(EV(T)) = ∅`. Counterexample: the unilateral right shift on `ℓ²(ℕ; ℂ)` has no eigenvalue. The statement is true for `deg Q ≥ 1` (my proof sketch: `⊃` by induction `Q(T)x = Q(t)x`; `⊂`: with `P = Q - μ` of degree ≥ 1, `P = α∏(X - t_k)`, `α ≠ 0` over `ℂ`, and if no `t_k` is an eigenvalue then the factors `T - t_k` are injective so `P(T)` is injective, contradicting `P(T)x = 0, x ≠ 0`). So this hypothesis is a correction of the source: classified `standing` with counterexample; **possible source erratum** (Prop. 11.32 (21) is false for constant `Q` on a space where `T` has no eigenvalue).
2. Complete space dropped. The algebraic proof uses neither completeness nor continuity: allowed generalization, `ruled` (plan.md section 14), with the sketch above.

The Statement displays both sets explicitly, so it stands alone, and it is true as mathematics (including `E = {0}` where both sides are empty).

## Binder table (`eigenvalues_aeval_eq`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E] [NormedSpace ℂ E]` | ruled | plan.md section 14 (The setting): complex normed instead of complex Banach, an allowed generalization; the proof is purely algebraic (sketch above) |
| `T : E →L[ℂ] E` | source | `T ∈ L(E)` |
| `Q : Polynomial ℂ` | source | complex polynomial |
| `hQ : 0 < Q.natDegree` | standing | NOT printed; needed because the printed statement is false for constant `Q` (counterexample: right shift on `ℓ²`, `Q = 0` or `Q = c`). Possible source erratum; implicit in the book's proof (which divides by `α ≠ 0`) |

Conclusion: `{μ | ∃ x ≠ 0, aeval T Q x = μ • x} = (fun t => Q.eval t) '' {t | ∃ x ≠ 0, T x = t • x}`: this is `EV(Q(T)) = Q(EV(T))`, with `aeval T Q` = `Q(T)` (Mathlib polynomial evaluation in the algebra `E →L[ℂ] E`). Equality of sets, both inclusions. No witnesses.

## Traps

- Junk values: none (no `finrank`, `sSup`, integrals; eigenvalue sets are defined by explicit existence).
- Vacuity: hypotheses satisfiable; conclusion nontrivial when `T` has eigenvalues.
- Restriction: only the degree condition (standing, necessary) and generalization to normed spaces. Equation (22) is not claimed in this note (it is a different Lean theorem, `spectrum_aeval_eq`), consistent with the note's title and Statement.
- Definition: `EV(T)` is the point spectrum, spelled out explicitly in the Statement.
- Mathlib restatement: no Mathlib lemma gives set equality for infinite-dimensional spaces (Mathlib has only `Module.End.aeval_apply_of_hasEigenvector`-type inclusions); the project proof (about 45 lines using `IsAlgClosed.card_roots_eq_natDegree` and a product-of-injective argument) is original. No `restates_mathlib`.

Verdict: PASS

Reasons: all binders are source, ruled or the one standing hypothesis `0 < natDegree Q`, which is shown necessary by an explicit counterexample to the printed statement (right shift on `ℓ²`, constant `Q`). Report as a possible erratum in Brezis Prop. 11.32 (21).
