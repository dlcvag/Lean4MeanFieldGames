# Claude audit of Exists-Strong-VI-Of-Regularized-Strong-VI

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`, and its Fidelity says so. Compared against the standard vanishing-regularization argument plus Minty's lemma: X a reflexive real normed space with dual X'; K ⊆ X convex and closed; A : X → X' monotone and hemicontinuous on K; B : X → X' monotone on K; ε_n > 0, ε_n → 0; u_n ∈ K solving ⟨(A + ε_n B)u_n, v − u_n⟩ ≥ 0 for all v ∈ K; ‖u_n‖ ≤ C. Conclusion: ∃ u₀ ∈ K and a subsequence u_{φ(n)} ⇀ u₀ with ⟨Au₀, v − u₀⟩ ≥ 0 for all v ∈ K. Hemicontinuity in the standard sense: t ↦ ⟨A(u + t(v − u)), w⟩ continuous on [0, 1] for u, v ∈ K.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X, [NormedAddCommGroup X], [NormedSpace ℝ X] | standing | real normed space |
| hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) | source | reflexivity |
| K : Set X | source | the constraint set |
| hK : Convex ℝ K | source | K convex |
| hK_closed : IsClosed K | source | K closed |
| A B : X → StrongDual ℝ X | source | operator and regularizer |
| hA : IsMonotoneOperator K A | source | A monotone on K |
| hB : IsMonotoneOperator K B | source | B monotone on K |
| hA_hemi : IsHemicontinuousOperator K A | source | A hemicontinuous on K (needed for Minty) |
| ε : ℕ → ℝ | source | regularization parameters |
| hε_pos : ∀ n, 0 < ε n | source | ε_n > 0 |
| hε : Tendsto ε atTop (𝓝 0) | source | ε_n → 0 |
| u : ℕ → X | source | regularized solutions |
| hu : ∀ n, u n ∈ K | source | u_n ∈ K |
| hvi : ∀ n, ∀ v ∈ K, 0 ≤ (A + ε n • B) (u n) (v - u n) | source | strong VI for A + ε_n B |
| C : ℝ | source | a priori bound |
| hbound : ∀ n, ‖u n‖ ≤ C | source | uniform norm bound |

## Definitions used
`IsMonotoneOperator` (lean/AnalysisBase/Spec/Monotone/Basic.lean:32): standard. `IsHemicontinuousOperator D A` (same file, line 45): for u, v ∈ D and w ∈ X, t ↦ A((1 − t)u + tv) w is continuous on [0, 1]. This is the standard hemicontinuity along segments of D, tested against every w; it neither characterizes a stronger nor a weaker property than the textbook one restricted to K. No junk value or choice.

## Proof sketch (project lemma, no printed source)
By the weak-VI existence result (audited separately as Exists-Weak-VI-Of-Regularized-Strong-VI) there are u₀ ∈ K and φ with u_{φ(n)} ⇀ u₀ and ⟨Av, v − u₀⟩ ≥ 0 for v ∈ K. Minty: for v ∈ K and t ∈ (0, 1], w_t = (1 − t)u₀ + tv ∈ K by convexity, so ⟨Aw_t, t(v − u₀)⟩ ≥ 0, hence ⟨Aw_t, v − u₀⟩ ≥ 0; letting t → 0⁺ with hemicontinuity (u = u₀, w = v − u₀) gives ⟨Au₀, v − u₀⟩ ≥ 0. The statement is true.

## Note against Lean (and challenge)
`exists_strong_vi_of_regularized_strong_vi` in lean/AnalysisBase/Monotone/VanishingRegularization.lean:205 matches the note hypothesis by hypothesis; the conclusion `0 ≤ A u₀ (v - u₀)` is the strong VI. The challenge states the same signature verbatim.

## Constants and witnesses
u₀ and φ are existential and may depend on all data, as in the standard result.

## Vacuity and junk values
Satisfiable: X = ℝ, K = {0}, A = B = 0 (monotone, hemicontinuous), ε n = 1/(n+1), u = 0, C = 0. No division, integral or derivative; total operators, no junk value.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement.

## Readability and weak targets
Standard and readable; the full existence statement of the scheme. B needs no hemicontinuity or coercivity here because the u_n and their bound are inputs, as the Fidelity says.

Verdict: PASS
