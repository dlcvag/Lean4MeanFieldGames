# Fidelity comparison: Reflexive-Iff-Dual-Reflexive

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source: Brezis (2011), Corollary 3.21, printed pp. 70-71 (PDF pp. 85-86). Setting: `E` a real Banach space (Chapter 3 standing assumption), `J : E → E''` the canonical injection, `E` reflexive means `J` surjective. Corollary 3.21: `E` is reflexive if and only if `E'` is reflexive. Proof: forward direction by pulling `φ ∈ E'''` back along `J`; converse via `E''` reflexive, `J(E)` closed in `E''`, closed subspaces of reflexive spaces are reflexive (Prop. 3.20), and `E ≅ J(E)`.

## Statement versus source

The Statement is the full iff for a real Banach space, with reflexivity defined in the Statement as surjectivity of the canonical embedding. Matches the source. True as mathematics, no conventions hidden.

## Binder table (`reflexive_iff_dual_reflexive`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E] [NormedSpace ℝ E]` | source | real normed space |
| `[CompleteSpace E]` | source | Banach, as printed |

Conclusion: `Surjective (inclusionInDoubleDual ℝ E) ↔ Surjective (inclusionInDoubleDual ℝ (StrongDual ℝ E))`. Both directions of the source iff; `StrongDual` is `E'` with the operator norm, `inclusionInDoubleDual` is `J`. No constants or witnesses.

## Traps

- Junk values and vacuity: none.
- Restriction of class: none; both directions present, Banach as in the source.
- Definitions: reflexivity as surjectivity of the canonical map, which is Brezis's definition.
- Mathlib restatement: I did not find the statement in Mathlib (grep of Mathlib and TauCeti); the project proves it by hand (about 50 lines; forward direction a pullback, converse uses closed range of an isometry). No `restates_mathlib`.

Verdict: PASS

Reasons: exact match with Corollary 3.21 (hypotheses and both directions); Statement stands alone and is true.
