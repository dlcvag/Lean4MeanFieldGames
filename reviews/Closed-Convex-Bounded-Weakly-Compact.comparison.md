# Fidelity comparison: Closed-Convex-Bounded-Weakly-Compact

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Statement or the Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Corollary 3.22, printed p. 71 (PDF p. 86; offset PDF = printed + 15, confirmed at printed 6/PDF 21, 46/PDF 61, 86/PDF 101). Text layer used; I also read the proof, which cites Theorem 3.7 (convex strongly closed implies weakly closed) and Theorem 3.17 (Kakutani: closed unit ball weakly compact iff reflexive). Real scalars (Preface).

Hypotheses: E is a reflexive Banach space (J : E -> E'' surjective); K in E is bounded, closed (norm topology) and convex. Conclusion: K is compact in sigma(E, E'). Nothing is said about nonemptiness; the empty set is trivially fine.

## Statement of the note against the source

The note says "reflexive real normed space (meaning the canonical embedding E -> E'' is surjective)" and K bounded, closed, convex; conclusion: weakly compact. The only difference from the source is "normed" for "Banach". This is a harmless generalisation: if J : E -> E'' is surjective then, since J is an isometry (Brezis p. 9, read) onto the complete space E'', E is isometric to a complete space, hence complete. So reflexive normed spaces are exactly the reflexive Banach spaces and nothing is generalised. Standalone: yes, with reflexive defined. LaTeX only.

## Lean (`closed_convex_bounded_weakly_compact`)

`hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)`. I opened the definition (Mathlib/Analysis/Normed/Module/DoubleDual.lean): it is `E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` with `x ↦ (f ↦ f x)`, the canonical J. `hK_closed : IsClosed K` (norm topology of E), `Convex ℝ K`, `Bornology.IsBounded K` (equivalent to K contained in some ball). Conclusion `IsCompact (toWeakSpace ℝ E '' K)`: compactness in `WeakSpace ℝ E`, which carries sigma(E, E'). No CompleteSpace instance, which, as shown above, is implied by hE.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, [NormedAddCommGroup E] | typing | the space E |
| [NormedSpace ℝ E] | standing | real scalars |
| hE : J surjective | source | E reflexive |
| (missing) CompleteSpace E | standing | the source's Banach assumption, implied by hE (sketch above), so omitted without loss |
| K : Set E | typing | the subset |
| hK_closed : IsClosed K | source | K closed |
| hK_conv : Convex ℝ K | source | K convex |
| hK_bdd : IsBounded K | source | K bounded |

## Constants and witnesses

None (the source's constant m with K in mB_E is hidden inside IsBounded).

## Traps

- Topology: closedness is in the norm topology (as in the source, which then derives weak closedness from Theorem 3.7), compactness is in the weak topology via `toWeakSpace`, i.e. the image set in `WeakSpace ℝ E`. Correct on both counts.
- Hypothesis dropped (CompleteSpace): not excess, since it is redundant for reflexive E; documented in the note's Fidelity section.
- Junk values: none. Vacuity: satisfiable (any bounded closed convex set in a Hilbert space; K = empty is allowed and trivially compact).
- Mathlib restatement: yes. The proof is two Mathlib lemmas: `NormedSpace.isCompact_closure_of_isBounded` (Banach-Alaoglu transported through the double dual) and `Convex.toWeakSpace_closure` (Mazur: closed convex sets are weakly closed), plus the bookkeeping that the closure lies in the range of J. The note should carry `restates_mathlib`, naming `NormedSpace.isCompact_closure_of_isBounded` and `Convex.toWeakSpace_closure`. A finding to report, not a failure.
- Standalone: yes.

Verdict: PASS. Hypotheses and conclusion match Corollary 3.22; the only difference (normed instead of Banach) is vacuous because reflexivity forces completeness; the statement is a thin restatement of Mathlib.
