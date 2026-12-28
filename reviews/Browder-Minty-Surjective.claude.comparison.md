# Audit of Browder-Minty-Surjective (claude)

## Premises from the source (Brezis 2011, Problem 31, Part B, Q. 3, printed p. 484; setting p. 483)
E a reflexive Banach space, A : E -> E* monotone ((Au - Av, u - v) >= 0), continuous (hemicontinuity suffices in the classical Browder-Minty theorem) and coercive ((Av, v)/||v|| -> +inf as ||v|| -> inf). Then A is surjective.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| X real normed space, hX : inclusionInDoubleDual surjective | source | reflexivity; with the canonical embedding isometric into the (complete) bidual, a surjective embedding makes X complete, so this is exactly a reflexive Banach space (no separate completeness hypothesis is excess) |
| A : X -> StrongDual R X | source | no linearity |
| hmono : IsMonotoneOperator univ A | source | monotone on all of X (definition: 0 <= (A v1 - A v2)(v1 - v2)) |
| hhemi : IsHemicontinuousOperator univ A | ruled | plan.md sec. 14 generalization: Brezis assumes norm continuity; continuity of t -> <A((1-t)u+tv), w> is weaker (radial continuity), so the statement is stronger; it is the classical Browder-Minty hypothesis and the proof via Strong-VI-Reflexive does not use more (decided by the owner, plan.md section 7 / section 14) |
| hcoer : IsCoerciveOperator univ A (exists v0, <Av - Av0, v - v0>/norm(v) -> inf along cobounded) | ruled | plan.md sec. 14 generalization: shifted coercivity is implied by Brezis's. With v0 = 0: <Av - A0, v>/||v|| >= <Av,v>/||v|| - ||A0|| -> inf. So the hypothesis is weaker and the statement is stronger (decided by the owner, plan.md section 7 / section 14) |

## Note against source
Conclusion Function.Surjective A: same. Proof check: Strong-VI-Reflexive on B = A - f gives u with <Au - f, v - u> >= 0 for all v, and testing v = u ± w gives Au = f (the note's argument). The note explicitly says the two coercivity formulas are not identified; the direction of implication above shows the Lean hypothesis is weaker, so no restriction.

## Vacuity / junk values
Satisfiable (A = identification on a Hilbert space, e.g. X = R, A = id). Division by ||v||: the limit is along cobounded where ||v|| > 0, so v = 0 junk does not enter. On X = {0} the cobounded filter is trivial but A is surjective anyway (dual is {0}). No fderiv or integral.

## Mechanical warnings
None; the closure's definitions (monotone, hemicontinuous, coercive) all take arguments.

Verdict: PASS
