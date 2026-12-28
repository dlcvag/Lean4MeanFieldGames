# Fidelity comparison: Reflexive-Separable-Iff-Dual-Separable

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source: Brezis (2011), Corollary 3.27, printed p. 73 (PDF p. 88). Setting: `E` a Banach space (Theorem 3.26 and the corollary are stated for Banach spaces). Corollary 3.27: `E` is reflexive and separable if and only if `E'` is reflexive and separable. Proof route: Cor. 3.21 (reflexive iff dual reflexive) and Theorem 3.26 (dual separable implies `E` separable); for the forward direction `E'' ≅ E` is separable so `E'` is separable by 3.26 applied to `E'`.

## Statement versus source

The Statement is the printed biconditional for a real Banach space. "Reflexive" and "separable" are not defined inside the Statement (the Cor. 3.21 and Theorem 3.26 notes define or use them); both are standard terms, I count this as a minor finding, not a FAIL: the note's Fidelity section and the neighbouring notes define them, but the Statement alone relies on the reader's knowledge. True as mathematics.

## Binder table (`reflexive_and_separableSpace_iff_strongDual`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E] [NormedSpace ℝ E]` | source | real normed space |
| `[CompleteSpace E]` | source | Banach, as printed |

Conclusion: `(Surjective J_E ∧ SeparableSpace E) ↔ (Surjective J_{E'} ∧ SeparableSpace (StrongDual ℝ E))`. Exactly the printed iff, both directions, both conjuncts on each side. `SeparableSpace` is the norm-topology separability (dense countable set), the book's meaning for `E` and for `E'` with the dual norm.

## Traps

- Junk values and vacuity: none.
- Restriction: none. Closure/topology: separability of `StrongDual ℝ E` is for the norm topology, as in the book (not weak-star).
- Mathlib restatement: the proof is short (about 12 lines) but composes two project lemmas (`reflexive_iff_strongDual_reflexive`, `separableSpace_of_separableSpace_strongDual`, plus `separableSpace_iff_separableSpace_strongDual_of_reflexive`), none of which is a Mathlib theorem (grep of Mathlib shows no such lemma). No `restates_mathlib`.

Verdict: PASS

Reasons: statement, hypotheses and both directions match Corollary 3.27. Minor: "reflexive" and "separable" undefined in the Statement text.
