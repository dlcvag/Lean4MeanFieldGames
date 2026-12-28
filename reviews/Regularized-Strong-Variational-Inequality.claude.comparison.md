# Claude audit of Regularized-Strong-Variational-Inequality

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`. Compared against standard mathematics: the Browder–Minty / Hartman–Stampacchia existence theorem (Kinderlehrer–Stampacchia, ch. III) applied to a regularized operator. Standard premises: X a reflexive real Banach space, K ⊆ X nonempty closed convex, A : X → X' monotone and hemicontinuous on K, B : X → X' monotone, hemicontinuous and coercive on K, ε > 0. Conclusion: there is u ∈ K with ⟨(A + εB)u, v − u⟩ ≥ 0 for every v ∈ K. Quantifiers: for every ε > 0 a solution u = u_ε exists; nothing uniform in ε is claimed. Nonemptiness of K is implied by coercivity (it carries a base point in K); completeness is implied by reflexivity.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X, [NormedAddCommGroup X], [NormedSpace ℝ X] | standing | real normed space |
| hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) | source | reflexivity |
| K : Set X | standing | the constraint set |
| hK : Convex ℝ K | source | K convex |
| hK_closed : IsClosed K | source | K closed |
| A B : X → StrongDual ℝ X | standing | the operators |
| ε : ℝ | standing | the regularization parameter |
| hε : 0 < ε | source | ε > 0 |
| hA_mono : IsMonotoneOperator K A | source | A monotone on K |
| hA_hemi : IsHemicontinuousOperator K A | source | A hemicontinuous on K |
| hB_mono : IsMonotoneOperator K B | source | B monotone on K (needed for A + εB monotone) |
| hB_coer : IsCoerciveOperator K B | source | B coercive on K |
| hB_hemi : IsHemicontinuousOperator K B | source | B hemicontinuous on K |

## Definitions used
`IsMonotoneOperator`, `IsCoerciveOperator`, `IsHemicontinuousOperator` (lean/AnalysisBase/Spec/Monotone/Basic.lean), all approved as their own notes. Reflexivity as surjectivity of the canonical map X → X'' is the standard definition; the map is an isometry (Hahn–Banach), so a surjective one makes X isometric to the complete X'', hence complete, which is why no `[CompleteSpace X]` binder is needed.

## Proof sketch (project lemma)
A + εB is monotone on K (sum of monotone, nonnegative multiple). It is coercive with B's base point v₀: ⟨(A+εB)v − (A+εB)v₀, v − v₀⟩/‖v‖ ≥ ε⟨Bv − Bv₀, v − v₀⟩/‖v‖ → +∞, using A's monotonicity. It is hemicontinuous (sum and scalar multiple). K is nonempty (contains v₀), closed, convex, X reflexive, so the strong VI theorem [[Strong-VI-Reflexive]] gives u. True.

## Note against Lean (and challenge)
Lean `exists_strong_vi_regularized` (lean/AnalysisBase/Monotone/OperatorCalculus.lean:124) and the challenge (Challenges/AnalysisBase/Monotone/OperatorCalculus.lean:94) are identical, and match the note's Statement hypothesis by hypothesis. The conclusion `∃ u ∈ K, ∀ v ∈ K, 0 ≤ (A + ε • B) u (v - u)` unfolds (pointwise Pi operations) to ⟨Au + εBu, v − u⟩ ≥ 0, the strong VI. No hypothesis is hidden or added; the omitted `K.Nonempty` and completeness are implied, as said.

## Constants and witnesses
The solution u depends on X, K, A, B and ε, as in the source; no uniform bound is claimed.

## Vacuity and junk values
Satisfiable: X = ℝ, K = ℝ, A = 0, B v = (w ↦ v w) (the duality map on ℝ), ε = 1: B is monotone, continuous, and coercive (⟨Bv − B0, v⟩/|v| = |v| → ∞). Coercivity cannot hold vacuously with an empty K (it requires v₀ ∈ K). No junk division, integral or derivative in the statement. Not a weak target: it is the full regularized existence statement.

## Coherence
`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
