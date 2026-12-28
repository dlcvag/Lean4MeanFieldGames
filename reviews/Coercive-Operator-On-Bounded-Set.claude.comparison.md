# Claude audit of Coercive-Operator-On-Bounded-Set

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`, and its Fidelity says so. Compared against standard mathematics (the Kinderlehrer–Stampacchia setting, as in the project's approved definition [[Coercive-Operator]], part (b) of the definition in Ferreira, Gomes and Üçer 2025). Setting: X a real normed space, X' its dual, D ⊆ X, A : X → X' arbitrary. A is coercive on D if there is a base point v̄ ∈ D with ⟨Av − Av̄, v − v̄⟩/‖v‖ → +∞ as ‖v‖ → ∞ with v ∈ D. The standard fact: when D is bounded the limit "as ‖v‖ → ∞ in D" is over no points at all, so the condition holds for any base point; the bounded case of the existence theory (Hartman–Stampacchia, Debrunner–Flor) needs no coercivity. Quantifiers: for every X, every bounded nonempty D and every A, A is coercive on D. Nonemptiness is needed for the base point.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X, [NormedAddCommGroup X], [NormedSpace ℝ X] | standing | real normed space |
| D : Set X | standing | the domain |
| A : X → StrongDual ℝ X | standing | arbitrary operator, no continuity or monotonicity |
| hD : Bornology.IsBounded D | source | D bounded (norm bornology) |
| hne : D.Nonempty | source | D nonempty, gives the base point |

## Definitions used
`IsCoerciveOperator D A := ∃ v₀ ∈ D, Tendsto (fun v => (A v - A v₀) (v - v₀) / ‖v‖) (cobounded X ⊓ 𝓟 D) atTop` (lean/AnalysisBase/Spec/Monotone/Basic.lean:39). Already approved as its own note; it normalizes by ‖v‖ rather than ‖v − v₀‖, which is equivalent at infinity. The definition's own docstring records the bounded case.

## Proof sketch (project lemma)
If D is bounded then Dᶜ ∈ cobounded X, so cobounded X ⊓ 𝓟 D contains Dᶜ ∩ D = ∅ and is ⊥; `Tendsto f ⊥ l` always holds. Take v₀ from hne. True.

## Note against Lean (and challenge)
Lean (lean/AnalysisBase/Monotone/OperatorCalculus.lean:104): `isCoerciveOperator_of_isBounded (hD : Bornology.IsBounded D) (hne : D.Nonempty) : IsCoerciveOperator D A`, identical to the challenge `Challenges.AnalysisBase.Monotone.OperatorCalculus` (line 77). Matches the note's Statement: same quantifiers, no hidden hypothesis.

## Constants and witnesses
The witness v₀ may be any point of D; the note and the source convention say the same.

## Vacuity and junk values
Hypotheses satisfiable (D = {0} in any X). The conclusion holds vacuously along ⊥, but that is precisely the mathematical content (coercivity is no condition on a bounded set) and is what the note states, so it is not a junk pass. Division by ‖v‖ = 0 at v = 0 is irrelevant along the cobounded filter. Not a weak target: the statement is the intended lemma.

## Coherence
`mfg.py coherence` prints no warning for this statement (it reported only out-of-date book editions).

Verdict: PASS
