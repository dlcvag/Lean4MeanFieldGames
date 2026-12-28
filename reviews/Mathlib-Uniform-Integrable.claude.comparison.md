# Mathlib-Uniform-Integrable: Claude fidelity audit

Verdict: PASS. The note restates `MeasureTheory.UniformIntegrable` correctly; its Behaviour and measurability remarks hold in current Mathlib.

## Premises from the source

The source is Mathlib, `Mathlib/MeasureTheory/Function/UniformIntegrable.lean:72`: `def UniformIntegrable (f : ι → α → β) (p : ℝ≥0∞) (μ : Measure α) : Prop := UnifIntegrable f p μ ∧ ∃ C : ℝ≥0, ∀ i, eLpNorm (f i) p μ ≤ C`, β a `NormedAddCommGroup`. Docstring: probability-theory uniform integrability is the measure-theory sense plus uniform boundedness. Related: `UniformIntegrable.memLp`, `.aestronglyMeasurable`, and `uniformIntegrable_iff` (finite measure, 1 ≤ p < ∞): AEStronglyMeasurable plus the tail condition ∀ ε>0 ∃ C, ∀ i, eLpNorm ({x | C ≤ ‖f i x‖₊}.indicator (f i)) p μ ≤ ε.

## Source against note

- Carrier: a `Prop` on a family; matches.
- Body: UnifIntegrable and a uniform bound C : ℝ≥0 on eLpNorm; the note's "finite C ∈ [0,∞)" is the ℝ≥0 witness. Matches.
- Measurability remark: in current Mathlib `eLpNorm f p μ = ∞` when f is not a.e. strongly measurable (any p), so a finite bound entails a.e. strong measurability and MemLp; this is `UniformIntegrable.memLp`/`aestronglyMeasurable`. Correct.
- Equivalence in Behaviour is `uniformIntegrable_iff`, with the same hypotheses (finite measure, 1 ≤ p < ∞) and the measurability clause the note adds. Correct.
- Empty ι: UnifIntegrable is vacuous (empty supremum is 0) and C = 0 works. Correct.
- No choice or junk issue in the definition itself (the existential C is a Prop-level witness). Links resolve.

## Note against Lean

| Binder or hypothesis | Classification |
|---|---|
| `α` with `MeasurableSpace`, measure `μ` | source |
| `β` with `NormedAddCommGroup β` | source |
| `ι`, `f : ι → α → β` | source |
| `p : ℝ≥0∞` | source |
| `UnifIntegrable f p μ` conjunct | source |
| `∃ C : ℝ≥0, ∀ i, eLpNorm (f i) p μ ≤ C` conjunct | source |

## Vacuity, junk values, readability

Not trivial: f_n = n·1_[0,1/n] on [0,1] is bounded in L^1 but not UnifIntegrable; unbounded constants fail the second conjunct on a finite space with p = 1. The note's Fidelity remark limits the standard-definition match to finite measure spaces, which is accurate.

## Constants and witnesses

C may depend on the family, p and μ, as in the definition.

## Mechanical warnings

No `Prop` with no arguments appears in the closure.
