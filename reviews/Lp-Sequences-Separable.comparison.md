# Fidelity comparison: Lp-Sequences-Separable

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis (2011), Proposition 11.16, printed p. 358 (PDF p. 373), with the definitions of the sequence spaces on printed p. 357 (PDF p. 372). Real sequences x = (x_k); l^p for 1 <= p < infinity with the l^p norm; l^infty with the sup norm; c = {x : lim x_k exists} and c_0 = {x : lim x_k = 0}, both subspaces of l^infty carrying the l^infty norm. Statement: c, c_0 and l^p with 1 <= p < infinity are separable. (The proof uses finitely supported rational sequences D, dense in l^p and in c_0, and D + lambda(1,1,1,...) for rational lambda dense in c.) The book's Proposition 11.17 shows l^infty itself is not separable, so the exclusion of p = infinity is essential.

## Binder table (separableSpace_lp_and_c0_and_c)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| p : ENNReal | typing | Exponent, which must live in an extended nonnegative real type to include infinity in `lp`. |
| [Fact (1 <= p)] | source | 1 <= p; also a typing necessity for `lp` to be a normed group. |
| hp : p != top | source | p < infinity. |
| Conclusion 1: SeparableSpace (lp (fun _ : N => R) p) | source | l^p separable, 1 <= p < infinity. |
| Conclusion 2: SeparableSpace {x : lp (fun _ => R) top // Tendsto x atTop (nhds 0)} | source | c_0 as a subset of l^infty with the induced (sup-norm) topology. |
| Conclusion 3: SeparableSpace {x : lp (fun _ => R) top // exists l, Tendsto x atTop (nhds l)} | source | c with the induced topology. |

## Constants and witnesses

None. Matches the source.

## Traps

- Junk values: none. `lp` is the genuine Banach space of summable p-th powers or bounded sequences; there is no Lean-specific totalization.
- Topology: c and c_0 are subtypes of `lp _ top`, so they carry the subspace topology from the sup norm, as in the book. Separability of a subspace of a metric space is meaningful and standard.
- Vacuity: none; the spaces are nonempty and the statement is not trivial (p = infinity is excluded).
- Restriction of class: none; all three spaces of the book, for every 1 <= p < infinity, over R.
- Extra hypotheses: none.
- Statement stands alone: yes, all spaces are defined in the Statement. The phrase "$p \in [0,\infty]$ with $1 \le p$ and $p \ne \infty$" is a Lean-flavored way of writing $1 \le p < \infty$ and is harmless (a cosmetic finding: "[0, infinity]" is meaningless to a reader). Mathematics is in LaTeX. The Statement is true with no Lean convention.
- restates_mathlib: not checked in detail by me (I did not open the solution proof); the statement is the book's Proposition and not a single Mathlib lemma as far as I know. No claim.

Verdict: PASS

Reasons: Statement, Lean and Proposition 11.16 agree on all three spaces, the exponent range, and the topology.
