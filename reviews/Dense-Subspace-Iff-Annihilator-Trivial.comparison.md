# Fidelity comparison: Dense-Subspace-Iff-Annihilator-Trivial

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Corollary 1.8 and Remark 5, printed p. 8 (PDF p. 23; printed 8 visible on the page, so printed = PDF − 15; I read the page image because the text layer drops the closure bar). Setting: Section 1.2, E is a real normed vector space with dual E⋆. Corollary 1.8 as printed: if F ⊂ E is a linear subspace whose closure F̄ is not E, then there is a nonzero f in E⋆ with ⟨f, x⟩ = 0 for all x in F. Remark 5: this is used to prove that F is dense: it suffices to show that every continuous linear functional on E vanishing on F vanishes everywhere. So the source states one direction: (annihilator of F is {0}) ⇒ (F dense), as the contrapositive of the corollary. The other direction (F dense ⇒ annihilator trivial) is not printed in the corollary; it is immediate from continuity: if F is dense and f vanishes on F, then f vanishes on the closure of F, which is E.

## Binder and hypothesis table

Declaration: `AnalysisBase.FunctionalAnalysis.dense_subspace_iff_annihilator_eq_bot` (challenge `Challenges.AnalysisBase.FunctionalAnalysis.Annihilators`; compared with the note's signature: identical). Annihilator meaning: `F.orthogonalBilin (topDualPairing ℝ E).flip = {f : StrongDual ℝ E | ∀ x ∈ F, f x = 0}` (Mathlib's `orthogonalBilin B S = {y | ∀ n ∈ S, B n y = 0}`, `topDualPairing f x = f x`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | typing | Carrier. |
| `[NormedAddCommGroup E]` | standing | Normed space. |
| `[NormedSpace ℝ E]` | standing | Real scalars; no completeness is assumed, matching the source (Corollary 1.8 is for a normed space, not necessarily Banach). |
| `F : Submodule ℝ E` | typing | "F ⊂ E a linear subspace"; no closedness assumed, as in the source. |
| conclusion: `Dense (F : Set E) ↔ annihilator = ⊥` | source | Contains the book's direction (⇐: trivial annihilator implies dense, i.e. Cor 1.8 contrapositive / Remark 5) and the converse (⇒), which is the continuity remark above. |

## Constants and witnesses

None: there are no constants or witnesses in the conclusion.

## Traps

- Direction: the source states only one implication; the Lean states an iff. The extra direction is strictly weaker mathematics than the one in the source (it needs no Hahn–Banach), is true, and is the common reading of Remark 5. This is a strengthening of the conclusion, not an extra hypothesis and not a restriction of the class. Proof of the converse: let F be dense, f a continuous functional vanishing on F; for x ∈ E pick F ∋ x_n → x; f(x) = lim f(x_n) = 0. So f = 0.
- Wrong topology: density and closure are in the norm topology of E, as in the source, and annihilator functionals are the norm-continuous ones (`StrongDual`), as in the source; no weak or weak-star topology arises.
- Junk values: none (no division, integral, finrank, supremum). The annihilator is defined by ∀ x ∈ F; for F = ⊥ it is the whole dual, for F dense it is ⊥. In the trivial space E = {0}, F = E is dense and the dual is {0}, so both sides hold: no degenerate counterexample.
- Vacuity: the statement has no hypotheses beyond the typing of E and F; it is true for every pair and nontrivial (both sides can be true or false).
- Restriction of the source's class: none; arbitrary real normed space, arbitrary subspace.
- Standalone Statement: it defines the annihilator F^⊥ explicitly; no undefined symbol.
- `restates_mathlib`: no. I grepped Mathlib for a density-via-annihilator theorem and found none. The proof is about 20 lines: it reduces to the project's biorthogonal identity (F^⊥)^⊥ = closure F, itself proved via Mathlib's `geometric_hahn_banach_closed_point`. That is more than one or two Mathlib lemmas.

Verdict: PASS

The Lean iff contains Brezis Corollary 1.8 (in its contrapositive form of Remark 5) together with its trivial converse, with exactly the source's setting (real normed space, arbitrary subspace); every row is classified source, standing, typing or ruled.
