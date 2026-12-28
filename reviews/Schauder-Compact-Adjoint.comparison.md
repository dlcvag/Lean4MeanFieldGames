# Fidelity comparison: Schauder-Compact-Adjoint

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source: Brezis (2011), Theorem 6.4 (Schauder), printed p. 159 (PDF p. 174). Setting: `E, F` Banach spaces; `K(E,F)` is the set of bounded operators `T` for which `T(B_E)` has compact closure in `F` (compact operators, defined on the preceding pages). Theorem: if `T ∈ K(E,F)` then `T* ∈ K(F',E')`, and conversely. The proof: Ascoli-Arzela on `K = closure T(B_E)` for the forward direction; for the converse, apply the forward direction to `T*`, giving `T**` compact on `E''`, and `T(B_E) = T**(B_E)` inside the closed subspace `F ⊂ F''`.

## Statement versus source

The Statement is the full iff for real Banach spaces, `T* v = v ∘ T`, with "compact operator" left to the standard definition (image of the unit ball relatively compact); I note that this term is not defined in the Statement text, a minor stand-alone finding. Mathlib's `IsCompactOperator` (exists compact `K` with `T⁻¹'K` a neighbourhood of 0) is equivalent for continuous linear maps between normed spaces to relative compactness of `T(B)`; the project even uses `isCompactOperator_iff_isCompact_closure_image_closedBall` in the proof. True as mathematics.

## Binder table (`schauder_compact_adjoint`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]` | source | real Banach space `E` |
| `F`, `[NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]` | source | real Banach space `F` |
| `T : E →L[ℝ] F` | source | `T ∈ L(E,F)` (bounded) |

Conclusion: `IsCompactOperator T ↔ IsCompactOperator (precomp ℝ T)`, where `precomp ℝ T : StrongDual ℝ F →L StrongDual ℝ E` is `v ↦ v.comp T` (checked in Mathlib: `ContinuousLinearMap.precomp`, `toFun f := f.comp L`), i.e. the Banach adjoint, with the operator-norm topologies. Both directions present. No witnesses.

## Traps

- Junk values, vacuity: none.
- Topologies: compactness of `T*` is in the norm topology of `E'`, as in the book (not weak-star).
- Restriction of class: none, Banach spaces as printed, both directions as printed ("and conversely").
- Mathlib restatement: no Mathlib lemma gives this; the project proof is about 100 lines (total boundedness / Arzela-Ascoli style for one direction, bidual argument for the converse). No `restates_mathlib`.

Verdict: PASS

Reasons: hypotheses and both directions match Theorem 6.4; the compact-operator notion is equivalent to the book's. Minor: "compact operator" not defined in the Statement.
