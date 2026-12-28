# Claude audit of Norm-Continuity-Implies-Hemicontinuity

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`. Compared against standard mathematics. Setting: X a real normed space, X' its dual with the operator-norm topology, D ⊆ X, A : X → X'. Hemicontinuity on D (the approved [[Hemicontinuous-Operator]], part (c) of the definition in Ferreira, Gomes and Üçer 2025): for all u, v ∈ D and w ∈ X, t ↦ ⟨A((1−t)u + tv), w⟩ is continuous on [0, 1]. Standard fact: a norm-continuous operator is hemicontinuous. Since the segments between points of a nonconvex D leave D, the natural hypothesis is continuity on a set containing those segments, such as conv D. Quantifiers: for all X, D, A, continuity of A on conv D implies hemicontinuity on D.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X, [NormedAddCommGroup X], [NormedSpace ℝ X] | standing | real normed space |
| D : Set X | standing | the domain |
| A : X → StrongDual ℝ X | standing | the operator, X' with norm topology |
| hA : ContinuousOn A (convexHull ℝ D) | source | norm continuity on the convex hull of D |

## Definitions used
`IsHemicontinuousOperator D A := ∀ u ∈ D, ∀ v ∈ D, ∀ w, ContinuousOn (fun t => A ((1 - t) • u + t • v) w) (Icc 0 1)` (lean/AnalysisBase/Spec/Monotone/Basic.lean:45), approved as its own note. `StrongDual ℝ X` carries the operator-norm topology, as the note says.

## Proof sketch (project lemma)
For u, v ∈ D, the map γ(t) = (1−t)u + tv is continuous ℝ → X and sends [0, 1] into segment u v ⊆ convexHull D. Hence A ∘ γ is continuous on [0, 1] into X' (ContinuousOn.comp with MapsTo), and evaluation φ ↦ φ w is a continuous linear map X' → ℝ, so the composite is continuous on [0, 1]. True.

## Note against Lean (and challenge)
Lean (lean/AnalysisBase/Monotone/OperatorCalculus.lean, `isHemicontinuousOperator_of_continuousOn`) and the challenge (Challenges/AnalysisBase/Monotone/OperatorCalculus.lean:56) are the same statement as the note: hypothesis on `convexHull ℝ D` with the subspace topology, conclusion `IsHemicontinuousOperator D A`. Nothing restricted or generalized. The hypothesis is weaker than continuity on all of X and is the natural one, as the Fidelity explains; it is not an excess hypothesis but the lemma's premise.

## Constants and witnesses
None.

## Vacuity and junk values
Satisfiable: any constant A, or A = 0. No division, integral or derivative appears. If D is empty both sides are trivial, which is correct. Not a weak target.

## Coherence
`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
