# Unbounded-Resolvent-Identity: Claude fidelity audit

Verdict: PASS

Audited on 7 December 2026, branch `spec/m1-m2-batches` (batch M2). Sources were read from the main checkout, `literature/books/foundations/Evans2010.pdf` (printed pp. 437-438 are PDF pages 451-452). The `mfg.py coherence` output will be attached by the recorder; I did not run it. Written from the current note, challenge and Lean, without reading any other system's comparison. Nothing was compiled and nothing audited was edited.

What changed: the statement did not change. `unboundedResolvent` moved unchanged into `lean/AnalysisBase/Spec/TimeSpaces/Semigroup.lean`; the production theorem `unboundedResolvent_sub_and_comm` is untouched; the new challenge `Challenges/AnalysisBase/TimeSpaces/SemigroupResolvent.lean` copies its signature exactly (checked binder by binder, against `lean/AnalysisBase/TimeSpaces/SemigroupGenerator.lean` lines 314-320). The note gained a `challenge:` field and a Fidelity sentence only.

## Premises from the source

Evans 2010, Section 7.4.1c, pp. 437-438.

- Standing: `X` a real Banach space (p. 434).
- p. 437: "Let `A` be a closed linear operator on `X`, with domain `D(A)`." `lambda in rho(A)` iff the real number `lambda` makes `lambda I - A : D(A) -> X` one-to-one and onto; `R_lambda u := (lambda I - A)^{-1} u`, bounded by the Closed Graph Theorem.
- Theorem 3(i), p. 438: if `lambda, mu in rho(A)` then (12) `R_lambda - R_mu = (mu - lambda) R_lambda R_mu` and (13) `R_lambda R_mu = R_mu R_lambda`. Universal over `lambda, mu in rho(A)`, no constants. Part (i) needs only the closed `A` of 7.4.1c, not the semigroup standing assumption; the proof is left to the reader (Problem 12).

## Source against note

Same setting and the same two identities, for all `lambda, mu in rho(A)`. The note's remark that it applies to every closed operator is the source's own setting. Nothing restricted, generalized or lost.

## Note against Lean

- `A : X →ₗ.[ℝ] X` is a linear operator on a submodule `D(A)`; `A.IsClosed` is closedness of its graph, which is Evans's closedness (Remark after Theorem 2, p. 436). No density is assumed, as in the source.
- `unboundedResolventSet A = {l | Bijective (l • ι - A)}` with `ι : D(A) -> X`: Evans's `rho(A)`.
- `unboundedResolvent A l` on the branch `A.IsClosed /\ l in rho(A)` is `ι ∘ (l • ι - A)^{-1}`, upgraded to `X →L[ℝ] X` by the closed graph theorem; otherwise `0`. Under `hA, hl, hm` both `unboundedResolvent A l` and `unboundedResolvent A m` take the good branch, so the junk value is not reached and the identity is not true by the junk convention (if both were `0`, the identity `0 - 0 = (m - l) • 0` would hold trivially; this does not happen under the hypotheses, and the hypotheses are exactly the source's).
- Conclusion: `R_l - R_m = (m - l) • R_l.comp R_m /\ R_l.comp R_m = R_m.comp R_l`. These are (12) and (13) with `lambda = l`, `mu = m`; the scalar `(m - l)` is `(mu - lambda)`. Quantifier order: `A, hA, l, m, hl, hm` before the conclusion, as in the source.
- Definitions with no arguments: none in the closure.
- Challenge: stand-alone, imports Mathlib and the `Spec/` module only; the same signature as the production theorem; the Spec definitions are identical to what the proof uses (same module, one definition).

## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| `X`, `[NormedAddCommGroup X]`, `[NormedSpace ℝ X]` | standing |
| `[CompleteSpace X]` | standing |
| `A : X →ₗ.[ℝ] X` | source |
| `hA : A.IsClosed` | source |
| `l m : ℝ` | source |
| `hl : l ∈ unboundedResolventSet A` | source |
| `hm : m ∈ unboundedResolventSet A` | source |

## Theorem constants and witnesses

None. The scalar `m - l` is Evans's `mu - lambda`.

## Vacuity

`A = 0` on `X = ℝ` (domain everything, closed), `l = 1`, `m = 2`: `rho(A)` contains both, `R_l = l⁻¹ id`, `R_m = m⁻¹ id`, and the identity reads `1 - 1/2 = (2 - 1)(1 · 1/2)`, which holds substantively.

## Readability

Standard.

## Mechanical warnings

Coherence output will be attached by the recorder. By inspection no `Prop`-valued definition without arguments occurs in the closure.

## Stale or wrong in the note

Nothing wrong. Its Proof idea uses the spec properties (inverse and commutation) from `unboundedResolvent_spec`, which is in the production module; this is consistent with the Lean.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit 99bf770e on 2026-12-07T10:37Z.

No warning or problem names this note.

Last line: coherence: 1069 notes, 0 problems
