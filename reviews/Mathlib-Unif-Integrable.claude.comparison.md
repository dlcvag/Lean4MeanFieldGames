# Mathlib-Unif-Integrable: Claude fidelity audit

Verdict: PASS. The note restates `MeasureTheory.UnifIntegrable` correctly, and its Behaviour claims are consistent with Mathlib's definition of `eLpNorm`.

## Premises from the source

The source is Mathlib, `Mathlib/MeasureTheory/Function/UniformIntegrable.lean:67`: `def UnifIntegrable {_ : MeasurableSpace α} (f : ι → α → β) (p : ℝ≥0∞) (μ : Measure α) : Prop := Tendsto (fun ε ↦ ⨆ (i : ι) (s : Set α) (_ : μ s ≤ ε), eLpNorm (f i) p (μ.restrict s)) (𝓝 0) (𝓝 0)`, with `β` a `NormedAddCommGroup`; the docstring says uniform absolute continuity of integrals. The theorem `unifIntegrable_iff` gives `∀ ε > 0, ∃ δ > 0, ∀ i s, μ s ≤ δ → eLpNorm (f i) p (μ.restrict s) ≤ ε`, with arbitrary (not necessarily measurable) sets s. Here ε in the Tendsto is an `ℝ≥0∞`.

## Source against note

- Carrier: a `Prop` about a family f : ι → α → β; matches.
- Body: the note's limit formula is the Lean one (the neighbourhood of 0 in ℝ≥0∞ is one-sided). The note's equivalent epsilon-delta form with sets s ⊆ α is exactly `unifIntegrable_iff`, with non-strict inequality. Matches.
- Junk values: `eLpNorm` is ∞ for non-a.e.-strongly-measurable functions at every p, including p = 0 (`eLpNorm` is defined by `if AEStronglyMeasurable f μ then … else ∞`), so the note's p = 0 remark ("holds trivially for a.e. strongly measurable families") is correct. The p = ∞ remark is loosely phrased but not false: the ess-sup over a small set s must be small for every small s.
- No `Classical.choose`; independent of representatives apart from a.e. changes (eLpNorm is a.e.-invariant).
- Fidelity: uniform absolute continuity of ∫_s ‖f_i‖^p for 0 < p < ∞, and the note rightly says the uniform L^p bound is absent. Links resolve.

## Note against Lean

| Binder or hypothesis | Classification |
|---|---|
| `α` with `MeasurableSpace`, measure `μ` | source |
| `β` with `NormedAddCommGroup β` | source |
| `ι` index type | source |
| `f : ι → α → β` | source |
| `p : ℝ≥0∞` | source |

## Vacuity, junk values, readability

An empty family satisfies it, as does a single integrable function; a family like f_n = n·1_[0,1/n] fails it, so the definition is neither trivial nor empty. No division or integral junk beyond `eLpNorm` conventions noted above.

## Constants and witnesses

δ depends on ε and the family, as in the definition.

## Mechanical warnings

No `Prop` with no arguments appears in the closure.
