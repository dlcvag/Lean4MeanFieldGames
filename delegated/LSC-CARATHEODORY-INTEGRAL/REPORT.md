# LSC-CARATHEODORY-INTEGRAL: report

File: `lean/AnalysisBase/Convex/WeakLowerSemicontinuityCaratheodory.lean` (about 345 lines),
all three results proved, no `sorry`. The proof is the Mazur route of the existing
`lintegral_le_liminf_of_weakly_tendsto` (adapted from an existing one-dimensional proof for the
special case of part 3): sublevel sets are convex, norm-closed by Fatou along an a.e.-convergent
subsequence, hence weakly closed by Hahn-Banach.

## Statements and changes from TASK.md

1. `lintegral_le_liminf_of_weakly_tendsto_caratheodory`: as proposed, plus the instances
   `[MeasurableSpace E] [BorelSpace E]` (needed to talk about measurability of `x ↦ f x v`
   composed with a representative of `u x`; harmless for a finite-dimensional space). Joint
   measurability from `measurable_uncurry_of_continuous_of_measurable` (Mathlib).
2. `integral_le_liminf_of_weakly_tendsto_caratheodory`: Bochner form. Changes:
   * The lower bound is `∀ᵐ x, ∀ v, -a x ≤ f x v` with `a` integrable (not assumed measurable): a
     measurable representative and a measurable null set are chosen inside the proof.
   * An extra hypothesis `hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n => ∫ f (u n))`. Without it
     the statement is false: `liminf` of an unbounded-above real sequence is junk (`sSup` of an
     unbounded set is `0` in `ℝ`), and for `f = ‖v‖⁴` in `L²` the integrals of a weakly
     convergent sequence can tend to `+∞`. (Equivalent to the unconditional statement in `EReal`.)
   * Integrability of `f (u n)` and `f (u₀)` is assumed, as required.
3. `integral_le_liminf_of_weakly_tendsto_curve`: `L` jointly continuous (`Continuous (uncurry L)`),
   convex in the second variable, `-b ≤ L`, `y` continuous on `[t, T]` only. The measurability of
   `s ↦ L (y s) v` on all of `ℝ` fails for `y` merely continuous on `[t, T]`, so `y` is replaced
   by its continuous extension `IccExtend` inside the proof (it agrees with `y` on `Ioc t T`).
   Integrability hypotheses and `hbdd` as in part 2. For `T ≤ t` the interval is empty, trivial.

## Already available

Mathlib: `measurable_uncurry_of_continuous_of_measurable`, `geometric_hahn_banach_closed_point`,
`lintegral_liminf_le'`. Library: the structure of `WeakLowerSemicontinuity.lean`.

## New definitions

None.

## Doubts

None known. `p = ∞` is covered (weak topology against `(L^∞)*`).
