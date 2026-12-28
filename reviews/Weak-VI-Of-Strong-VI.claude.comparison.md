# Claude audit of Weak-VI-Of-Strong-VI

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`, and its Fidelity says so. Compared against standard mathematics (the easy half of Minty's lemma): X a real normed space with dual X'; K ⊆ X any set; A : X → X' monotone on K, that is ⟨Av₁ − Av₂, v₁ − v₂⟩ ≥ 0 for all v₁, v₂ ∈ K; u ∈ K with ⟨Au, v − u⟩ ≥ 0 for all v ∈ K. Conclusion: ⟨Av, v − u⟩ ≥ 0 for all v ∈ K. No convexity, closedness, completeness or continuity is needed.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X, [NormedAddCommGroup X], [NormedSpace ℝ X] | standing | real normed space |
| K : Set X | source | arbitrary set |
| A : X → StrongDual ℝ X | source | operator into the continuous dual |
| hA : IsMonotoneOperator K A | source | monotone on K |
| u : X | source | the candidate solution |
| hu : u ∈ K | source | u ∈ K |
| hstrong : ∀ v ∈ K, 0 ≤ A u (v - u) | source | strong VI |
| v : X, v ∈ K | source | the universally quantified test point of the conclusion |

## Definitions used
`IsMonotoneOperator D A := ∀ v₁ ∈ D, ∀ v₂ ∈ D, 0 ≤ (A v₁ - A v₂) (v₁ - v₂)` (lean/AnalysisBase/Spec/Monotone/Basic.lean:32). This is the standard definition of monotonicity on D, with the pairing as evaluation of a continuous linear functional; no junk value or choice.

## Proof sketch
For v ∈ K: (Av)(v − u) = (Av − Au)(v − u) + (Au)(v − u) ≥ 0 + 0.

## Note against Lean (and challenge)
`weak_vi_of_strong_vi` in lean/AnalysisBase/Monotone/VanishingRegularization.lean:52 matches the note exactly; the final `(v : X) : v ∈ K → …` in the exported signature is the curried form of `∀ v ∈ K`. The challenge `Challenges.AnalysisBase.Monotone.VanishingRegularization` states the same signature verbatim.

## Constants and witnesses
None: the conclusion is a pointwise inequality.

## Vacuity and junk values
Satisfiable: X = ℝ, K = {0}, A = 0, u = 0. No division, integral or derivative appears.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement (no zero-argument `Prop` in its closure; the only definition reached is `IsMonotoneOperator`, which takes arguments).

## Readability and weak targets
Every hypothesis is standard; a project lemma, not standing in for a source theorem.

Verdict: PASS
