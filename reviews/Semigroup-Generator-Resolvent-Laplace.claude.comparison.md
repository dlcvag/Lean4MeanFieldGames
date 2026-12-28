# Semigroup-Generator-Resolvent-Laplace: Claude fidelity audit

Verdict: PASS

Audited on 7 December 2026, branch `spec/m1-m2-batches` (batch M2). Sources were read from the main checkout, `literature/books/foundations/Evans2010.pdf` (printed pp. 434-438 are PDF pages 448-452). The `mfg.py coherence` output will be attached by the recorder; I did not run it. This audit was written from the current note, the new challenge and the Lean as they are now, without reading any other system's comparison. Nothing was compiled and nothing audited was edited.

What changed since the earlier Claude comparison: the statement did not change. `unboundedResolvent` moved, with identical body, docstring, namespace and signature, from `lean/AnalysisBase/TimeSpaces/SemigroupGenerator.lean` into `lean/AnalysisBase/Spec/TimeSpaces/Semigroup.lean` (`git diff main...HEAD` shows only that removal and addition for the Lean; I compared the two bodies line by line); the production theorem `semigroupGenerator_unboundedResolvent` is untouched; the new challenge `Challenges/AnalysisBase/TimeSpaces/SemigroupResolvent.lean` (with `.json`) states the same signature as the production theorem. The note gained only the `challenge:` field and one sentence in Fidelity.

## Premises from the source

Evans 2010, Section 7.4.1, pp. 434-438.

- Standing (p. 434): `X` is a real Banach space.
- Semigroup (pp. 434-435): bounded linear `S(t)`, `t >= 0`, with (4) `S(0) = I`, (5) `S(t+s) = S(t)S(s) = S(s)S(t)` for `t, s >= 0`, (6) `t -> S(t)u` continuous on `[0, infinity)` for each `u`. Contraction (7): `||S(t)|| <= 1`, `t >= 0`. Standing from p. 435: "Henceforth assume `{S(t)}` is a contraction semigroup on `X`".
- Generator (8)-(9), p. 435: `D(A) = {u : lim_{t->0+} (S(t)u - u)/t exists in X}`, `Au` that limit.
- Section 7.4.1c, p. 437: `A` a closed linear operator with domain `D(A)` (closedness of a generator is Theorem 2(ii), p. 436). `lambda` real belongs to `rho(A)` iff `lambda I - A : D(A) -> X` is one-to-one and onto. For `lambda in rho(A)`, `R_lambda u = (lambda I - A)^{-1} u`, bounded `X -> D(A)` by the Closed Graph Theorem.
- Theorem 3(ii), p. 438: if `lambda > 0` then `lambda in rho(A)`, `R_lambda u = int_0^infty e^{-lambda t} S(t) u dt` for all `u in X` (eq. (14)), "and so" `||R_lambda|| <= 1/lambda`. Quantifiers: for every `lambda > 0`, for every `u`. The step-2 proof text says the integral is defined because `lambda > 0` and `||S(t)|| <= 1`, i.e. integrability on `(0, infinity)` is part of what the source uses; no growth bound is needed beyond the contraction bound.

## Source against note

The note states the same four claims (membership in `rho(A)`, integrability, the Laplace formula, the bound `1/lambda`) for every `lambda > 0`. Integrability is added explicitly, which is stronger than the source's wording and removes the Bochner junk value. Nothing is restricted, generalized beyond the source's setting, or lost. The note's Statement is true as mathematics and does not rely on a Lean convention: the integral in item 3 comes with item 2.

## Note against Lean

- Production theorem `semigroupGenerator_unboundedResolvent` and the challenge target have the same binders `{X} [NormedAddCommGroup X] [NormedSpace R X] [CompleteSpace X] {S} (hS : IsContractionSemigroup S) {l} (hl : 0 < l)` and the same four-part conclusion `l in unboundedResolventSet (semigroupGenerator S) /\ (forall u, IntegrableOn (fun t => exp(-l t) • S t u) (Ioi 0)) /\ (forall u, unboundedResolvent (semigroupGenerator S) l u = int t in Ioi 0, exp(-l t) • S t u) /\ ||unboundedResolvent (semigroupGenerator S) l|| <= l⁻¹`. The challenge is stand-alone: it imports Mathlib and `AnalysisBase.Spec.TimeSpaces.Semigroup` only.
- `IsC0Semigroup`/`IsContractionSemigroup` in `Spec/` have the fields `map_zero`, `map_add` (for `0 <= t`, `0 <= s`), `strong_continuous` (`ContinuousOn` on `Ici 0`) and `norm_le_one` (`0 <= t`), which are (4)-(7). `S` is total on `R`; values at `t < 0` are unconstrained and never used (the integral is over `Ioi 0`, and the generator uses `nhdsWithin (>) 0`). Evans's second equality in (5) follows by commutativity of `+`.
- `semigroupGenerator S`: domain `{u | exists v, Tendsto (t⁻¹ • (S t u - u)) (nhdsWithin 0 (Ioi 0)) (nhds v)}`, value the limit chosen by `choose`; the limit is unique (Hausdorff target, non-trivial filter), so no arbitrary choice survives. Matches (8)-(9).
- `unboundedResolventSet A = {l | Bijective (l • A.domain.subtype - A.toFun)}`: Evans's `rho(A)`, Definition (i), with the map `lambda I - A : D(A) -> X` taken on the subtype of the domain. The carrier is `Set R` as in the source (real `lambda`).
- `unboundedResolvent A l`: if `A.IsClosed /\ l in rho(A)`, the inclusion of `D(A)` composed with the inverse of `l • ι - A`, packaged by `ContinuousLinearMap.ofIsClosedGraph` (graph closed as the preimage of the closed graph of `A` under a continuous map); otherwise `0`. On the good branch this is Evans's `(lambda I - A)^{-1}` as an operator `X -> X`.
- Closedness is not a hypothesis of the theorem. Junk analysis: if `A = semigroupGenerator S` were not closed or `l` were not in `rho(A)`, `unboundedResolvent` would be `0`, and conclusion 3 would read `0 = int e^{-lt} S(t)u dt` for all `u`. That is false for every `X != 0`: for `u != 0`, `l int_0^infty e^{-lt} S(t) u dt` is the Abel mean of `S(t)u`, whose limit as `l -> infinity` is `u` by strong continuity at 0 (and `||S|| <= 1`), so the integral cannot vanish identically in `u` for all `l`; more directly, Evans's step 2 shows `(lI - A) R~u = u` with `R~u` the integral, so `R~ != 0` when `X != 0`. And conclusion 1 together with Theorem 2(ii) (generators are closed) places the theorem on the good branch anyway. For `X = 0` everything is trivial. So the junk value does not weaken the statement, and conclusion 4 is the bound for the genuine resolvent.
- Bochner integral junk: conclusion 2 gives integrability, so conclusion 3's integral is the genuine one. The range `l > 0` is stated as in the source; no growth bound is needed because of the contraction bound, and the integrability claim is proved in Lean (the theorem is proved).
- Definitions with no arguments: none in the closure; every definition takes `S` or `A`.
- Quantifier order: `l` is fixed before `u`, and the same `R_l` is a bounded operator for all `u` (the conclusion `forall u` follows `l`), as in the source.

## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| `X`, `[NormedAddCommGroup X]`, `[NormedSpace ℝ X]` | standing |
| `[CompleteSpace X]` | standing |
| `S : ℝ → X →L[ℝ] X` (also defined for `t < 0`) | typing |
| `hS.map_zero : S 0 = id` | source |
| `hS.map_add : 0 ≤ t → 0 ≤ s → S (t + s) = S t ∘ S s` | source |
| `hS.strong_continuous : ContinuousOn (S · u) (Ici 0)` | source |
| `hS.norm_le_one : 0 ≤ t → ‖S t‖ ≤ 1` | source |
| `l : ℝ` | source |
| `hl : 0 < l` | source |

## Theorem constants and witnesses

The only constant is `l⁻¹`, Evans's `1/lambda`; it depends on `l` alone. No witnesses.

## Vacuity

`S t = id` on `X = ℝ` satisfies `hS`; then `A = 0`, `R_l = l⁻¹ id`, and the conclusion is substantive (`R_l u = int e^{-lt} u dt = u/l`).

## Readability

Standard: `exp(-l t) • S t u` reads as `e^{-lambda t} S(t) u`.

## Mechanical warnings

Coherence output will be attached by the recorder. By inspection, no `Prop`-valued definition without arguments occurs in the statement's closure.

## Stale or wrong in the note

Nothing wrong. The generated block's `Review: stale` is expected after the note's edit. The Proof idea paragraph does not mention closedness of `A` (the Lean obtains the good branch from the conclusion), which is harmless.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit aa6d5659 on 2026-12-07T10:36Z.

No warning or problem names this note.

Last line: coherence: 1069 notes, 0 problems
