# Fidelity comparison: Riemann-Interval-Iff-Bounded-And-Continuous-AE

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

The supplied metadata has no literature citation; reconstruct the standard Lebesgue criterion independently. For every real a<b and arbitrary real function f on [a,b], Riemann integrability is equivalent to boundedness on the entire closed interval and continuity relative to the interval at Lebesgue almost every point. No prior measurability is needed. The strict endpoint order excludes the degenerate interval, where integral conventions can conceal unboundedness; endpoint discontinuities do not affect the almost-everywhere condition. This is a project theorem, not an attributed source transcription.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| a : ℝ | source | Left endpoint of the reconstructed interval theorem. |
| b : ℝ | source | Right endpoint. |
| hab : a < b | standing | Nondegenerate interval, needed for the box carrier and standard criterion. |
| f : ℝ → ℝ | source | Arbitrary pointwise real function; no measurability assumed. |
| x : Fin 1 → ℝ in the integrand | typing | One-coordinate realization of the real interval. |
| index of the box endpoint/order functions | typing | Unique coordinate; its order proof is hab. |
| x : ℝ in the a.e. conclusion | source | Lebesgue-almost every point of [a,b]. |

## Comparison and checks

The metadata has no source because this is the unconditional companion to a bounded-function criterion. The note's background citation was checked visually after reading it: Friedman, local `Friedman1982.pdf`, PDF page 35 contains printed pp.62–63. Theorem 2.11.1 assumes a bounded function on [a,b] and equates Riemann integrability with continuity almost everywhere. The preceding definition uses all tags in closed partition intervals and a real limiting Riemann sum. The project adds boundedness to the right-hand side rather than presupposing it; it does not incorrectly attribute that unconditional statement verbatim to Friedman.

Note → Lean: `AnalysisBase/Lp/RiemannLebesgue.lean:578` and the challenge at line 73 have identical binders and equivalence. The box has endpoints a,b in Fin 1, its integration parameters are `Riemann` (not Henstock–Kurzweil), and its additive volume is standard box volume. The integrand x↦f(x 0) is the measure-preserving coordinate identification with ℝ. Boundedness is `Bornology.IsBounded (f '' Icc a b)`; continuity is `ContinuousWithinAt f (Icc a b)` under restricted volume. Thus behavior outside [a,b] has no effect.

Independent equivalence check: Riemann-integrability forces boundedness: choose a fixed sufficiently fine finite partition, hold all but one tag fixed, and use boundedness of the convergent sums for every choice of the remaining tag to bound f on that cell; finitely many cells cover [a,b]. Then apply the bounded-function Lebesgue criterion. Conversely boundedness plus a.e. continuity gives the source criterion, transported through the one-coordinate box. Endpoint-only changes are harmless since endpoints form a null set and contribute vanishingly to sufficiently fine sums. For interior points, within-interval continuity is ordinary continuity, so replacing the source's continuity by the displayed within condition has the same a.e. meaning.

Constants/witnesses: the Riemann integral and any boundedness bound can depend on f,a,b. No uniform bound is claimed. The exceptional null set of discontinuities also depends on f and the interval. All these witnesses lie in the conclusion/predicate, not among extra premises.

Vacuity/junk: f≡0 passes; f=1 on rational points and 0 otherwise is bounded but discontinuous everywhere and fails both sides. An unbounded f, such as f(x)=1/x for x≠0 and f(0)=0 on [0,1], fails. `BoxIntegral.Integrable` asserts existence of a genuine limiting integral; it is not an equality involving the fallback value of `BoxIntegral.integral`. The strict interval order excludes a zero-measure shortcut. No project structures, L∞ duality, weak compactness or compact-support convention are involved. This is the full unconditional criterion, not merely one implication.

Verdict: PASS

## Mechanical checks

`python3 tools/mfg.py coherence` printed no warning for this target, including no argument-free `Prop` warning. Its two errors are stale generated book editions; its task warnings are unrelated. No book, note, declaration or record was changed. This audit does not claim a fresh build or kernel replay.
