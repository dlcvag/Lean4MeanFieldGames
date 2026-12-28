# Fidelity comparison: Annihilator-Dimension-Codimension

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Statement or the Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Proposition 11.13, printed p. 355 (PDF p. 370; offset PDF = printed + 15, confirmed at printed 6/PDF 21, 46/PDF 61, 86/PDF 101; the proof is on p. 356, PDF 371, also read, along with Prop. 11.14). Text layer used. Real scalars by the Preface convention.

Hypotheses: E is a Banach space and M in E a closed subspace. Conclusions: (a) dim M < infinity if and only if codim M^perp < infinity, and then dim M = codim M^perp; (b) codim M < infinity if and only if dim M^perp < infinity, and then codim M = dim M^perp. Here M^perp = {f in E' : f vanishes on M}, codim N = dim of the algebraic quotient (so codim M^perp = dim(E'/M^perp), codim M = dim(E/M)). The proof uses Prop. 11.10 (E'/M^perp is isomorphic to M'), Prop. 11.9 (M^perp is isomorphic to (E/M)') and Prop. 11.3 (finite dimension of a normed space iff of its dual, with equal dimensions). Equalities are claimed only where the dimensions are finite.

## Statement of the note against the source

The note states the same four claims, with finrank in place of dim. The equality finrank(M) = finrank(E'/M^perp) is stated without the proviso "in that case". Because Module.finrank is 0 for an infinite-dimensional space, when M is infinite-dimensional both sides are 0 (E'/M^perp is isomorphic to M', which is infinite-dimensional when M is); the unconditional equality is true but carries no information beyond the iff. Likewise for (b). So the conjunction "iff and finrank equal" is exactly the book's content. The Statement is standalone; LaTeX only.

## Lean (`annihilator_finiteDimensional_and_finrank_eq`)

Hypotheses: M : Submodule ℝ E, closed; Mperp : Submodule ℝ (StrongDual ℝ E) with `hMperp : ∀ f, f ∈ Mperp ↔ ∀ x ∈ M, f x = 0`. This determines Mperp uniquely, as the annihilator; the hypothesis is satisfiable (take Mperp to be the annihilator), so it is a way of naming M^perp, not an extra assumption. Conclusion: `((FiniteDimensional ℝ M ↔ FiniteDimensional ℝ (E' ⧸ Mperp)) ∧ finrank M = finrank (E' ⧸ Mperp)) ∧ ((FiniteDimensional ℝ (E ⧸ M) ↔ FiniteDimensional ℝ Mperp) ∧ finrank (E ⧸ M) = finrank Mperp)`. `E ⧸ M` and `E' ⧸ Mperp` are the algebraic quotients (Submodule.Quotient), matching the source's codim as dim of the quotient vector space. FiniteDimensional ℝ is about the real vector-space structure, with no topology. Both parts (a) and (b) are present with both the iff and the equality.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, [NormedAddCommGroup E] | typing | Banach space E |
| [NormedSpace ℝ E] | standing | real scalars |
| [CompleteSpace E] | source | E Banach |
| M : Submodule ℝ E | source | subspace M |
| hM : IsClosed M | source | M is closed |
| Mperp : Submodule ℝ (StrongDual ℝ E) | typing | a name for M^perp in E' |
| hMperp (characterisation of Mperp) | standing | the source's definition of M^perp, notation |
| (a) iff and finrank equality | source | Prop. 11.13 (a) |
| (b) iff and finrank equality | source | Prop. 11.13 (b) |

## Constants and witnesses

None.

## Traps

- Junk values: Module.finrank is 0 for infinite-dimensional spaces. Present, but harmless: both sides are simultaneously infinite-dimensional exactly when the iff's say so, so equality 0 = 0 is consistent with the true theorem; the finite case carries the content. Checked that the junk equality cannot be false: if M is infinite-dimensional, M' and hence E'/M^perp are, so both finrank are 0; for (b), E/M infinite-dimensional iff (E/M)' = M^perp infinite-dimensional.
- Wrong quotient: the algebraic quotient is the right one (the source's codim is the dimension of the quotient vector space).
- Vacuity: hypotheses satisfiable (M = E, Mperp = 0; or M = 0, Mperp = E'). Closedness of M is genuinely needed in the source for the identification with duals and is kept.
- Not a Mathlib restatement: the proof builds two linear equivalences and uses a project lemma `finiteDimensional_and_finrank_eq_strongDual`.
- Standalone: the Statement defines M^perp but says nothing about the helper Mperp; fine.

Verdict: PASS. Hypotheses (Banach, closed subspace) and both iff-and-equality statements match Prop. 11.13; the unconditional finrank equalities are true and only add junk-consistent content.
