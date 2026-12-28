# Fidelity comparison: Quotient-Dual-Annihilator-Isometry

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source: Brezis (2011), Proposition 11.9, printed pp. 353-354 (PDF pp. 368-369). Standing setting of Section 11.2: `E` is a Banach space, `M ⊂ E` a closed subspace, `E/M` carries the quotient norm `inf_{m∈M}|x-m|` (a Banach space by Prop. 11.8), `π : E → E/M` the canonical map, `|π| <= 1`. `M^⊥ = {f ∈ E' : <f,x> = 0 for all x ∈ M}`. Proposition 11.9: `R(π*) = M^⊥`; more precisely `π*` is bijective from `(E/M)'` onto `M^⊥` and `|π*(ξ)|_{E'} = |ξ|_{(E/M)'}` for all `ξ`; in particular `(E/M)'` is isomorphic and isometric to `M^⊥`. The proof uses only the infimum definition of the quotient norm and the factorization of `f ∈ M^⊥` through `π`; completeness of `E` is not used.

## Statement versus source

The Statement has three conclusions: `R(π*) = M^⊥`; norm equality; existence of a surjective linear isometry `e : (E/M)' ≃ M^⊥` with `e f = f ∘ π`. These cover the source (bijectivity follows from isometry plus range equality, and the existence of `e` is the "isomorphic and isometric" claim). The Statement works for a real normed `E` instead of a Banach `E`. I verified this generalization myself: the book's proof never uses completeness (only `|ξ(y)| <= |f| |x-m|` for all `m ∈ M`, then the infimum; and `|π| <= 1`), and the quotient seminorm of a closed subspace of a normed space is a norm. So the general statement is true. The Statement is true as mathematics and stands alone ("quotient" implicitly with the quotient norm and `M^⊥` with the norm of `E'`, both standard).

## Binder table (`quotient_dual_annihilator_isometry`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `E`, `[NormedAddCommGroup E] [NormedSpace ℝ E]` | ruled | normed instead of Banach: allowed generalization, plan.md section 14; proof sketch above shows completeness unused |
| `M : Submodule ℝ E` | source | the subspace |
| `hM : IsClosed ↑M` | source | printed "closed subspace" (not used by the Lean proof, since Mathlib's quotient is then a seminorm, but printed in the source) |

Conclusion rows:

| Conclusion component | Classification | Reason |
|---|---|---|
| `(precomp ℝ M.mkQL).range = orthogonalBilin (topDualPairing ℝ E).flip M` | source | `R(π*) = M^⊥`; I opened Mathlib's `orthogonalBilin` (carrier `{y | ∀ x ∈ S, B x y = 0}`) and `(topDualPairing ℝ E).flip x g = g x`, so this is `{g ∈ E' | ∀ x ∈ M, g x = 0}` |
| `∀ f, ‖precomp ℝ M.mkQL f‖ = ‖f‖` | source | printed norm equality; `precomp` is `f ↦ f.comp L` (Mathlib `ContinuousLinearMap.precomp`) = the adjoint |
| `∃ e : StrongDual ℝ (E ⧸ M) ≃ₗᵢ[ℝ] M^⊥, ∀ f, ↑(e f) = f ∘SL M.mkQL` | source | "isomorphic and isometric", with `e` the adjoint |

## Traps

- Junk values: none (no `sSup`, integral or `finrank`).
- Vacuity: none; holds for all closed `M`.
- Restriction of class: none, the Lean is more general (normed vs Banach), and the three conclusions include everything the source states.
- Definitions: `M^⊥` is the annihilator in `E'` (not the Hilbert orthogonal), via `orthogonalBilin` as checked; `E ⧸ M` carries Mathlib's quotient norm (`inf`).
- Mathlib restatement: proof is a from-scratch construction (about 55 lines: `liftQL`, norm lemma `norm_precomp_mkQL`, building `e`). Not a one- or two-lemma restatement.

Verdict: PASS

Reasons: all three conclusions of the source are present with the same objects; the only deviation is the allowed generalization from Banach to normed `E`, which I checked is true.
