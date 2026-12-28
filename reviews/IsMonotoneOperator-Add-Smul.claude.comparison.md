# Claude audit of IsMonotoneOperator-Add-Smul

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`, and its Fidelity says so. Compared against standard mathematics: X a real normed space with dual X'; K ⊆ X any set; A, B : X → X' monotone on K; c ∈ ℝ with c ≥ 0. Conclusion: the pointwise operator v ↦ Av + c·Bv is monotone on K. Nonnegativity of c is needed (c < 0 fails with A = 0, B = identity-like on ℝ).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X, [NormedAddCommGroup X], [NormedSpace ℝ X] | standing | real normed space |
| K : Set X | source | arbitrary set |
| A B : X → StrongDual ℝ X | source | operators into the continuous dual |
| hA : IsMonotoneOperator K A | source | A monotone on K |
| hB : IsMonotoneOperator K B | source | B monotone on K |
| c : ℝ | source | scalar |
| hc : 0 ≤ c | source | nonnegative scalar |

## Definitions used
`IsMonotoneOperator` (lean/AnalysisBase/Spec/Monotone/Basic.lean:32) is the standard ⟨Av₁ − Av₂, v₁ − v₂⟩ ≥ 0 on D. `A + c • B` is the `Pi` sum and scalar multiple, so `(A + c • B) v = A v + c • B v` in `StrongDual ℝ X`, which is what the note says.

## Proof sketch
For v₁, v₂ ∈ K: ((A + cB)v₁ − (A + cB)v₂)(v₁ − v₂) = (Av₁ − Av₂)(v₁ − v₂) + c (Bv₁ − Bv₂)(v₁ − v₂) ≥ 0.

## Note against Lean (and challenge)
`IsMonotoneOperator.add_smul` in lean/AnalysisBase/Monotone/VanishingRegularization.lean:63 matches the note; the challenge states the same signature verbatim. c = 0 is allowed, as the note says.

## Constants and witnesses
None.

## Vacuity and junk values
Satisfiable: A = B = 0, c = 0, any K. No junk-valued operation appears.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement.

## Readability and weak targets
Standard and readable. The hypothesis hc is necessary: with X = ℝ, K = ℝ, A = 0, B v = (w ↦ v w), c = −1, the sum is antimonotone.

Verdict: PASS
