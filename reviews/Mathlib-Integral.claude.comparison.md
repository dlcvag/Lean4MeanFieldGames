# Audit of Mathlib-Integral (claude)

Fingerprint audited: `94fc8cbf42f9b8aa1f14b2b32cb60e109e06ac49bb070b34cd93b3e44bec50d2`

## Premises from the source
The source is Mathlib itself (`upstream: "Mathlib"`, no literature source). Reconstructed before reading the note's Statement: Mathlib.MeasureTheory.Integral.Bochner.Basic: `irreducible_def integral (μ) (f : α → G) : G := if _ : CompleteSpace G then (if hf : Integrable f μ then L1.integral (hf.toL1 f) else 0) else 0`, for `[NormedAddCommGroup G] [NormedSpace ℝ G]`. `L1.integral` is the continuous linear extension of the integral of integrable simple functions.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| α with MeasurableSpace | source | domain |
| G with NormedAddCommGroup, NormedSpace ℝ G | source | the note says normed real vector space |
| completeness of G (tested by `if CompleteSpace G`) | typing | the construction needs it; the note states the 0 junk value for incomplete G |
| μ : Measure α | source | measure |
| f : α → G | source | integrand |

No structure or bundle of the project is used; the definition is Mathlib's own.

## Definition verdicts
Body: matches, including both junk branches (not integrable gives 0, G incomplete gives 0), which the note states in Statement, Behaviour and Fidelity. Carrier/type: G-valued, as stated. Representatives: the value is invariant under a.e. changes of f (it factors through L^1 classes). Characterizes the source: yes for integrable f on a Banach space. Arbitrary choice/junk value: the 0 fallback is explicit, and the note states it. The Statement is not misleading: it says `otherwise 0`.

## Source against note
The subset integral as the integral for μ.restrict s is correct. Links exist.

## Note against Lean
The lean field names the Mathlib declaration and the generated block shows its signature, which agrees with the Statement.

## Vacuity and junk values
No hypotheses that could be unsatisfiable; every junk value of the definition is stated in the note (see above), so the Statement is not true only by an unstated Lean convention.

## Readability
Plain mathematics; the note's generality is Mathlib's own.

## Weak target
Not applicable: it restates a Mathlib definition.

## Mechanical warnings
No `Prop` with no arguments in the closure; nothing to address.

Verdict: PASS
