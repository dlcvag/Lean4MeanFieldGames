# Fidelity comparison: Subspace-Dual-Quotient-Isometry

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 11.2, Proposition 11.10 and the discussion just before it, printed pp. 354-355 (PDF pp. 369-370). Setting: E a Banach space, M a closed subspace, E' and M' the duals, M-perp the annihilator of M in E'. The restriction map T : E' -> M', T f = f restricted to M, has kernel M-perp and (by Hahn-Banach) range all of M'. It factors through the quotient E'/M-perp as a bijective operator T~. Proposition 11.10: T~ is an isometry onto M' for the quotient norm. The proof extends f|_M to some f~ in E' of the same norm (so f - f~ is in M-perp and dist(f, M-perp) <= ||f|_M||), and the reverse inequality is immediate. Completeness of E is used nowhere in the argument.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` `[NormedAddCommGroup E]` | ruled | Book has a Banach space; normed space is more general. plan.md section 14 (Functional analysis row: "Normed, Banach or Hilbert spaces, as the argument requires"). Sketch below. |
| `[NormedSpace ℝ E]` | source | Real scalars, as in the book. |
| `M : Submodule ℝ E` | source | The subspace M. |
| `hM : IsClosed (M : Set E)` | source | The book takes M closed. (The Lean proof does not use it, so the statement is stronger than printed; this is harmless.) |
| conclusion 1 `ker (precomp M.subtypeL) = orthogonalBilin ...` | source | N(T) = M-perp. Checked in Mathlib: `orthogonalBilin S B = {y | ∀ x ∈ S, B x y = 0}`, and with B = `(topDualPairing ℝ E).flip`, `B x g = g x`. So it is exactly {g \| g x = 0 for all x in M}. |
| conclusion 2 `‖mk f‖ = ‖f ∘ subtypeL‖` | source | The isometry property of T~ on classes. |
| conclusion 3 `∃ e : (E' ⧸ M-perp) ≃ₗᵢ[ℝ] M', e (mk f) = f ∘ subtypeL` | source | Existence of the surjective linear isometry T~ with T~(pi f) = f|_M. |

Constants and witnesses: e exists and is determined by the formula e [f] = f|_M, so it is unique. No constants. This agrees with the book, where T~ is the explicit map.

## Why the generalization to a normed space is true (own sketch)

Let E be a normed space and M a subspace. (1) The kernel of the restriction map is M-perp by definition. (2) For f in E', Hahn-Banach (valid on any normed space) gives g in E' with g|_M = f|_M and ||g|| = ||f|_M||. Then f - g is in M-perp, so dist(f, M-perp) <= ||g|| = ||f|_M||. Conversely, for any h in M-perp, ||f - h|| >= ||(f-h)|_M|| = ||f|_M||, so dist(f, M-perp) >= ||f|_M||. Equality follows. (3) The restriction map is surjective onto M' by Hahn-Banach, so it descends to a bijective linear isometry from the quotient. M' is a Banach space and M-perp is weak-star closed, hence norm-closed, in any case. Nothing in the argument uses completeness of E.

## Traps

- Junk values: none. No division, no integral and no `sSup` in the statement. The quotient norm is the infimum over the coset, which is a genuine norm because M-perp is closed. (In Lean, the instance resolved on the quotient is the seminormed one, which is the same function.)
- Vacuity: E = R, M = {0} gives M' = 0 and M-perp = E'. M = E gives M-perp = 0. Both are valid instances.
- Restriction of class: none. The Lean is for all normed spaces, all closed subspaces.
- Statement stands alone: E', M', M-perp, quotient norm and "linear isometry" are all defined or standard. "e : (E'/M-perp) ≃_li M'" is explained as a surjective linear isometry.
- Mathlib restatement: the proof is about sixty lines, using `exists_extension_norm_eq` (Hahn-Banach) and quotient-norm lemmas; it is not one or two Mathlib lemmas.

Verdict: PASS

Reasons: all three conclusions of Brezis Prop. 11.10 and the preceding paragraph are present, no hypothesis is added, and the only change is the strengthening from Banach to normed, which I have proved above.
