# Fidelity comparison: Convolution-Essential-Support-Subset

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Brezis (2011), Proposition 4.18, printed p. 106 (PDF p. 121, page image inspected), with the definition of the (essential) support in Proposition 4.17 and Remark 9, printed pp. 105-106 (PDF pp. 120-121), and Theorem 4.15 (Young), p. 104.

Brezis defines, for an arbitrary function f on R^N, supp f as the complement of omega, the union of all open sets on which f = 0 a.e. This is intrinsic: a.e.-equal functions have the same support (Remark 9a). Proposition 4.18: f in L^1(R^N), g in L^p(R^N), 1 <= p <= infinity. Then supp(f * g) is contained in the closure of supp f + supp g. The proof: for x outside supp f + supp g the integrand f(x-y) g(y) vanishes (a.e.) in y, so (f * g)(x) = 0 there; hence f * g = 0 a.e. on the interior of the complement of the sum, which gives the inclusion for the support.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : N | ruled | plan.md section 14 (explicit Euclidean setting); d = 0 is a point, where both sides are trivially compatible. N >= 1 in the book. |
| p : ENNReal, _hp : 1 <= p | source | 1 <= p <= infinity, endpoint infinity included. |
| f g : EuclideanSpace R (Fin d) -> R | typing | Representatives of classes. |
| _hf : Integrable f volume | source | f in L^1. |
| _hg : MemLp g p volume | source | g in L^p. |
| Conclusion: (volume.restrict (support (f * g))).support ⊆ closure ((volume.restrict (support f)).support + (volume.restrict (support g)).support) | source | The printed inclusion, with Brezis's supp expressed as Mathlib's `Measure.support` of the Lebesgue measure restricted to the set where the function is non-zero. The identification is Proposition 4.17 as formalized (see the note Essential-Support, whose statement I checked: complement of the union of open a.e.-null sets equals that measure support). `+` is pointwise addition of sets. |

## Constants and witnesses

None; the conclusion is a set inclusion with no constants.

## Traps

- Representatives: the Lean uses the pointwise function `f * g` (Mathlib's `convolution`, junk 0 where the integral does not converge, a null set by Young). Replacing a function by an a.e.-equal one changes `support h` only by a null set, so `volume.restrict (support h)` is unchanged and the essential support is representative-independent; the same holds for f and g (and a.e.-equal f, g give pointwise-equal convolutions). So the Lean quantity is the book's supp.
- Junk integral: the convolution is the junk 0 only on a null set, harmless for the essential support. Own proof that the statement is true: for x outside S_f + S_g (S_* the essential supports), for every y either y is outside S_f or x - y is outside S_g; f vanishes a.e. outside S_f and g(x - .) vanishes a.e. outside x - S_g, so f(y) g(x-y) = 0 for a.e. y and (f * g)(x) = 0. Hence support(f * g) is inside S_f + S_g, and the essential support of f * g is inside the closure of the support, so inside the closure of S_f + S_g.
- Vacuity: f = g = indicator of the closed unit ball, d = 1: the left side is the closed ball of radius 2, which is exactly the closure of the sum; non-trivial. The hypotheses are satisfiable.
- The three source hypotheses are unused in the proof (the inclusion holds without them, by the argument above) but they are the printed ones, so they are `source`, not excess.
- Restriction: none. Extra hypotheses: none. Not a Mathlib restatement (the essential-support notion is the project's).
- Standalone Statement: the Statement writes "(the measure support of Lebesgue measure restricted to {u != 0})" without defining "measure support" (points all of whose neighbourhoods have positive measure) and does not define the convolution f * g. Both are standard, and the parenthetical pins down the object, so I record this as a minor finding rather than a failure. Mathematics is in LaTeX.
- Fidelity section: accurate (Proposition 4.18, p. 106). Its claim that the hypotheses are kept "so that the convolution converges a.e." is fine.

Verdict: PASS

The Lean inclusion is Brezis's Proposition 4.18 with the intrinsic essential support, representative-independent, with all printed hypotheses.
