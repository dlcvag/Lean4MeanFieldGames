# Fidelity comparison: Projection-Onto-Convex-Set-Complex

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source: Brezis (2011), Proposition 11.26, printed pp. 364-365 (PDF pp. 379-380), in Section 11.4 (complex spaces). Standing setting: `H` is a Hilbert space over `C` with scalar product linear in the first variable and conjugate-linear in the second; `H_R` (same vectors, real scalar product `Re(u,v)`) is a real Hilbert space with the same norm, so Chapter 5 applies. Proposition 11.26: for `K ⊂ H` nonempty, closed, convex (convexity is the real notion, as `K` is regarded in `H_R`), and every `f ∈ H`: there is a unique `u ∈ K` with `|f-u| = min_{v∈K}|f-v| = dist(f,K)`; moreover `u` is characterized by `u ∈ K` and `Re(f-u, v-u) <= 0` for all `v ∈ K`.

## Statement versus source

The Statement has (1) existence and uniqueness of a minimizer, (2) the characterization as an iff for every `u ∈ H`. Both parts of the source are present. "Convex over R" is exactly the source's notion. The `Re` of the inner product is invariant under the convention (conjugate-linear in first vs second slot) because `Re<a,b> = Re<b,a>`, so the Statement is correct even though it does not fix the convention. True as mathematics (the infimum is attained, so no junk value).

## Binder table (`exists_unique_norm_sub_eq_iInf_complex`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `H`, `[NormedAddCommGroup H] [InnerProductSpace ℂ H]` | source | complex Hilbert space |
| `[CompleteSpace H]` | source | Hilbert = complete |
| `K : Set H` | source | the set |
| `hne : K.Nonempty` | source | printed "nonempty" |
| `hK : IsClosed K` | source | printed "closed" |
| `hconv : Convex ℝ K` | source | printed "convex", real convexity as in the book (via `H_R`) |
| `f : H` | source | "for every `f ∈ H`" |

Conclusion: `(∃! u, u ∈ K ∧ ‖f-u‖ = ⨅ v : K, ‖f-v‖) ∧ ∀ u, (u ∈ K ∧ ‖f-u‖ = ⨅ v:K, ‖f-v‖) ↔ (u ∈ K ∧ ∀ v ∈ K, (⟪f-u, v-u⟫_ℂ).re ≤ 0)`. This is the source's existence+uniqueness and the characterization. `min = dist(f,K)` is rendered by the infimum, attained; `dist(f,K)` is not separately stated in the Lean, but `‖f-u‖ = ⨅ v:K, ‖f-v‖` is precisely `= dist(f,K)` (the `⨅` is `infDist`); no content lost. No constants or witnesses other than `u`, unique.

## Traps

- Junk values: `⨅ v : K` is over a nonempty subtype bounded below by 0, so no `sInf` junk value.
- Vacuity: none; hypotheses satisfiable, conclusion non-trivial.
- Restriction/extra hypotheses: none. Convexity over `R` (not `C`) is the right and the source's notion (more general than complex convexity).
- Definition mismatch: Mathlib's inner product is conjugate-linear in the first slot; the statement only uses `Re`, which is convention-independent (the Lean docstring says so).
- Mathlib restatement: the proof applies Mathlib's `exists_norm_eq_iInf_of_complete_convex` and `norm_eq_iInf_iff_real_inner_le_zero` on the underlying real Hilbert space (`InnerProductSpace.rclikeToReal`) and then proves uniqueness by hand (about 15 lines). It is a thin transfer of the real result, not a one- or two-lemma restatement; I would not demand `restates_mathlib`, but the dependence on those two Mathlib names is worth recording.

Verdict: PASS

Reasons: all binders are printed in Proposition 11.26; both conclusions (existence/uniqueness and the real-part characterization) are present; no junk-value dependence.
