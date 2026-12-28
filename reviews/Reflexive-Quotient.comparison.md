# Fidelity comparison: Reflexive-Quotient

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source: Brezis (2011), Proposition 11.11, printed p. 355 (PDF p. 370). Setting of Section 11.2: `E` Banach, `M` closed subspace, `E/M` with the quotient norm (Banach by Prop. 11.8). Proposition 11.11: if `E` is a reflexive Banach space and `M` a closed subspace, then `E/M` is reflexive. Proof in the book: `E'` reflexive (Cor. 3.21), `M^⊥` closed in `E'` hence reflexive (Prop. 3.20), `(E/M)'` isometric to `M^⊥` (Prop. 11.9), so `(E/M)'` reflexive, so `E/M` reflexive (Cor. 3.21).

## Statement versus source

The Statement says "reflexive real normed space" instead of "reflexive Banach space". These classes coincide: if the canonical isometry `J : E → E''` is surjective, `E` is isometric to the Banach space `E''`, hence complete. So the Statement is equivalent to the source (proof sketch of the generalization: reflexive normed implies complete; apply the source). The Statement defines reflexivity, is true as mathematics, and stands alone. Quotient is with the quotient norm (implicit, standard).

## Binder table (`reflexive_quotient`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E] [NormedSpace ℝ E]` | ruled | normed instead of Banach, allowed (plan.md section 14); no content is gained because reflexive implies complete, as shown above |
| `hE : Surjective (inclusionInDoubleDual ℝ E)` | source | `E` reflexive |
| `M : Submodule ℝ E` | source | the subspace |
| `hM : IsClosed ↑M` | source | printed "closed subspace" |

Conclusion: `Surjective (inclusionInDoubleDual ℝ (E ⧸ M))`: reflexivity of `E/M` for Mathlib's quotient norm. Matches. No constants or witnesses.

## Traps

- Junk values, vacuity: none. `hM` is unused in the Lean proof but printed in the source, so `source`.
- Restriction of class: none; Lean is equivalent or more general.
- Definitions: `E ⧸ M` is Mathlib's quotient normed space (infimum norm), the same as the book's.
- Mathlib restatement: the proof (about 25 lines) rebuilds the argument via the isometry `(E/M)' ≃ M^⊥` and Hahn-Banach extension (`exists_extension_norm_eq`); different from the book's route but valid. No Mathlib lemma restates it.

Verdict: PASS

Reasons: same hypotheses and conclusion as Proposition 11.11; the omitted completeness is automatic from reflexivity, as I showed.
