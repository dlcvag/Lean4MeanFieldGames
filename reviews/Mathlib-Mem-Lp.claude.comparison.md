# Audit of Mathlib-Mem-Lp (claude)

Fingerprint audited: `68b0d5bd3072f75d3ee9d77474633fce217a7f7e21a5af83c49316cdac112e75`

## Premises from the source
The source is Mathlib itself (`upstream: "Mathlib"`, no literature source). Reconstructed before reading the note's Statement: Mathlib.MeasureTheory.Function.LpSeminorm.Defs: `def MemLp [TopologicalSpace ε] (f) (p : ℝ≥0∞) (μ) : Prop := eLpNorm f p μ < ∞`, with `eLpNorm f p μ := if AEStronglyMeasurable f μ then (if p = 0 then 0 else if p = ∞ then eLpNormEssSup f μ else eLpNorm' f p.toReal μ) else ∞`, `eLpNorm' f q μ = (∫⁻ ‖f a‖ₑ ^ q ∂μ) ^ (1/q)`, `eLpNormEssSup = essSup ‖f ·‖ₑ μ`. Setting `[ENorm ε] [TopologicalSpace ε]`. `memLp_one_iff_integrable` holds.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| α with MeasurableSpace | source | domain |
| ε with [ENorm ε] [TopologicalSpace ε] | source | extended norm target; the note says the same |
| f : α → ε | source | function |
| p : ℝ≥0∞ | source | exponent in [0,∞] |
| μ : Measure α | source | measure |

No structure or bundle of the project is used; the definition is Mathlib's own.

## Definition verdicts
Body: matches `eLpNorm f p μ < ∞`. Carrier: Prop. Representatives: invariant under a.e. changes of f. Characterizes the source: the note's unfolded equivalent (a.e. strongly measurable with finite ∫⁻‖f‖ₑ^p for 0 < p < ∞, finite essential supremum for p = ∞) is correct because eLpNorm is ∞ off a.e. strong measurability, and (∫⁻ …)^(1/p) < ∞ iff ∫⁻ … < ∞ for p.toReal > 0. The p = 0 bullet (equivalent to a.e. strong measurability) and the p = 1 bullet (equivalent to Integrable) are right. Choice/junk: none; the ∞ value of eLpNorm for non-measurable f is correctly handled.

## Source against note
Fidelity correctly separates this from the quotient space Lp. Links exist.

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
