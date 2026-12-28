# Audit of Mathlib-Lintegral (claude)

Fingerprint audited: `c9c19fc069b7fec772d9d26a4a53a77267f940d30ddb1ea45c7400aece94712a`

## Premises from the source
The source is Mathlib itself (`upstream: "Mathlib"`, no literature source). Reconstructed before reading the note's Statement: Mathlib.MeasureTheory.Integral.Lebesgue.Basic: `lintegral μ f := ⨆ (g : α →ₛ ℝ≥0∞) (_ : ⇑g ≤ f), g.lintegral μ`; `SimpleFunc.lintegral g μ := ∑ x ∈ g.range, x * μ (g ⁻¹' {x})`.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| α with MeasurableSpace | source | domain |
| μ : Measure α | source | measure |
| f : α → ℝ≥0∞ | source | any function, measurability not required |

No structure or bundle of the project is used; the definition is Mathlib's own.

## Definition verdicts
Body: matches (supremum over measurable simple functions below f of the sum v·μ(g⁻¹{v})). Carrier/type: [0,∞]-valued, as stated. Representatives: invariant under a.e. equality of f. Characterizes the source: yes on measurable f; for non-measurable f the note correctly says it is the inner integral. Arbitrary choice/junk: none (supremum, no fallback).

## Source against note
The 0·∞ = 0 remark is consistent with `x * μ(...)` in ENNReal. Links (Mathlib-E-Lp-Norm, Mathlib-Integrable, Minkowski-Integral-Inequality and others) exist.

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
