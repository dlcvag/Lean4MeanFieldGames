# Audit of Mathlib-Has-Gradient-At (claude)

Fingerprint audited: `7b0a84518d954a6c8765c1776c9e65babf70f4776a9676a2172e614b4f2ca7e3`

## Premises from the source
The source is Mathlib itself (`upstream: "Mathlib"`, no literature source). Reconstructed before reading the note's Statement: Mathlib.Analysis.Calculus.Gradient.Basic: `HasGradientAt f f' x := HasGradientAtFilter f f' x (𝓝 x)`, i.e. `HasFDerivAtFilter f (toDual 𝕜 F f') (𝓝 x ×ˢ pure x)`; docstring `f x' = f x + ⟨f', x' - x⟩ + o(x' - x)`. Here `toDual 𝕜 F f'` is `v ↦ ⟪f', v⟫` (`toDual_apply_apply`). Setting: `[RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]`. It is a Prop, no junk value (the junk-valued `gradient` is a different declaration).

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| 𝕜 with [RCLike 𝕜] | source | K in {R, C} |
| F with NormedAddCommGroup, InnerProductSpace 𝕜 F | source | inner product space |
| [CompleteSpace F] | typing | needed for the Riesz map `toDual`; the note says so |
| f : F → 𝕜 | source | scalar function |
| f' : F | source | candidate gradient |
| x : F | source | base point |

No structure or bundle of the project is used; the definition is Mathlib's own.

## Definition verdicts
Body: matches (Frechet derivative equals the functional v ↦ ⟨f', v⟩; equivalent little-o expansion). Carrier/type: F → 𝕜, f' in F, as in the note. Representatives: no quotient involved. Characterizes the source's meaning: yes, it is the standard Riesz gradient; f' is unique when it exists. Arbitrary choice or junk value: none, it is a Prop.

## Source against note
The Statement, Behaviour and Fidelity say exactly this; the claim that CompleteSpace is needed for `InnerProductSpace.toDual` is right. Linked note AestronglyMeasurable-Gradient-Sections exists. Convention remark: Mathlib's inner product is conjugate-linear in the first slot, consistent with the note's ⟨f', v⟩.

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
