# Audit of Mathlib-Lp (claude)

Fingerprint audited: `3e5c0ce2a0c7958bb76eb6a5bb4d89e596d415c03bf8b90e439a5b4199b4faed`

## Premises from the source
The source is Mathlib itself (`upstream: "Mathlib"`, no literature source). Reconstructed before reading the note's Statement: Mathlib.MeasureTheory.Function.LpSpace.Basic: `def Lp (E) (p : ℝ≥0∞) (μ) : AddSubgroup (α →ₘ[μ] E)` with carrier `{ f | eLpNorm f p μ < ∞ }`. The norm `‖f‖ = (eLpNorm f p μ).toReal` (`instNorm`) is available for all p, but `NormedAddCommGroup (Lp E p μ)` and `NormedSpace` need `[Fact (1 ≤ p)]` (`instNormedAddCommGroup`, line 402). I searched Mathlib for any topology or uniform structure on `α →ₘ[μ] E` or on `Lp E p μ` without `Fact (1 ≤ p)` and found none: `AEEqFun.lean` has no `TopologicalSpace`/`UniformSpace` instance, and no `IsTopologicalAddGroup (Lp ..)` instance exists.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| α with MeasurableSpace, μ : Measure α | source | domain and measure |
| E with NormedAddCommGroup | source | target |
| p : ℝ≥0∞ | source | exponent in [0,∞] |
| [Fact (1 ≤ p)] (for the norm instances only) | typing | needed for the norm and Banach structure, as the note says |

No structure or bundle of the project is used; the definition is Mathlib's own.

## Definition verdicts
Body (the Statement): matches, an additive subgroup of a.e. classes with finite eLpNorm, norm as stated for 1 ≤ p. Carrier: correct. Representatives: elements are a.e. classes, so independent of representatives. Characterizes the source: yes, it is the Bochner-Lebesgue space for 1 ≤ p ≤ ∞. Junk/choice: none. The p = 0 bullet is correct (eLpNorm f 0 = 0 for a.e. strongly measurable f, and every class is).

## Source against note
PROBLEM in the Behaviour section: the second bullet says that for 0 < p < 1 `Lp E p μ` is 'defined as an additive subgroup and topological group'. In this Mathlib `Lp E p μ` for p < 1 is an `AddSubgroup (α →ₘ[μ] E)` and carries only the `Norm`, `NNNorm`, `Dist` and `EDist` data (lines 221-229 of the file named above) with no topology, uniform structure or `IsTopologicalAddGroup` instance, since `α →ₘ[μ] E` has none and the normed-group instance requires `Fact (1 ≤ p)`. So the note states a structure Mathlib does not provide, which would mislead a reader into thinking `Lp` for p < 1 is a topological group in Mathlib. The correct sentence is that for 0 < p < 1 only the additive subgroup, norm-like functions and distance are defined, and the normed-group, normed-space and Banach structure need `Fact (1 ≤ p)`.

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

The fault is a false statement about Mathlib in the Behaviour section, not in the Statement or Fidelity; the fix is one sentence.

Verdict: FAIL
