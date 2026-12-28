# Fidelity comparison: WeakStar-Ball-Metrizable-Iff-Separable

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 3.6, Theorem 3.28, printed pp. 74-75 (PDF pp. 89-90). Standing setting: E is a Banach space; B_E' is the closed unit ball of E' with the weak-star topology sigma(E', E). Theorem 3.28: if E is separable, then B_E' is metrizable for sigma(E', E). Conversely, if B_E' is metrizable for sigma(E', E), then E is separable. The proof of the first part uses a dense sequence (x_n) in B_E and the metric d(f, g) = sum 2^{-n} |<f - g, x_n>|. The converse takes a countable neighborhood base at 0, with finite sets Phi_n in E, lets D be their union, and shows that a functional vanishing on D lies in every neighborhood and is therefore 0, so the span of D is dense in E (Hahn-Banach). Neither direction uses completeness.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*} [NormedAddCommGroup E]` | ruled | Book: Banach. Normed is more general (plan.md section 14). Sketch below. |
| `[NormedSpace ℝ E]` | source | Real scalars. |
| LHS `MetrizableSpace ↑(WeakDual.toStrongDual ⁻¹' closedBall 0 1)` | source | B_E' with the subspace topology from `WeakDual ℝ E`, which is sigma(E', E). |
| RHS `SeparableSpace E` | source | E separable for its norm topology. |
| both directions of the `↔` | source | Theorem 3.28 states both. |

Constants and witnesses: none.

## Own proof sketch for the normed-space generalization

(E separable implies metrizable.) The normed space E is separable, so its unit ball B_E is separable (a subset of a separable metric space is separable, Brezis Prop. 3.25). Choose (x_n) dense in B_E and define the metric above. The book's argument (a) and (b) on p. 74-75 shows it induces sigma(E', E) on B_E'; completeness of E is not used. (Metrizable implies separable.) As above: D = union of the finite sets controlling a countable neighborhood base at 0. If the closed span of D were not E, Hahn-Banach on the normed space E gives a nonzero f in E' vanishing on D. After scaling, f/||f|| lies in B_E' and in every basic neighborhood, so it equals 0 in the Hausdorff space B_E', a contradiction. Hence span(D) is dense in E, and E is separable.

## Traps

- Junk values: none.
- Topology check: weak-star (`WeakDual ℝ E`), with the ball defined through `WeakDual.toStrongDual` and the norm of the strong dual; norm separability on the right. No mix-up of weak and weak-star.
- Vacuity: E = R: B_E' = [-1, 1], both sides true. E = l^1 would have a nonseparable dual but is itself separable, so the ball of l^infinity is weak-star metrizable; E = l^infinity is not separable, ball not metrizable, both sides false. Not vacuous.
- Restriction of class: none. Both directions formalized.
- Stand-alone Statement: B_E', sigma(E', E), "metrizable" and "separable" are standard.
- Mathlib restatement: partially. The direction "E separable implies metrizable" is `WeakDual.metrizable_of_isCompact` with `WeakDual.isCompact_closedBall` (Mathlib.Analysis.Normed.Module.WeakDual); the converse is a project proof of about 80 lines. The note does not need `restates_mathlib`, but its Fidelity section could cite these Mathlib lemmas for the first half.

Verdict: PASS

Reasons: the Lean states Brezis Theorem 3.28 with both implications, for real normed spaces, which is true by the sketch. No hypothesis added, nothing omitted.
