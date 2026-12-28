# Claude audit of Exists-Weak-VI-Of-Regularized-Strong-VI

## Premises (source first)
No printed source: the note is tagged `project-lemma`, has `sources: []`, and its Fidelity says so. Compared against the standard vanishing-regularization argument: X a reflexive real normed space (hence Banach) with dual X'; K ⊆ X nonempty, convex and closed; A, B : X → X' monotone on K; ε_n > 0 with ε_n → 0; u_n ∈ K solving the strong VI ⟨(A + ε_n B)u_n, v − u_n⟩ ≥ 0 for all v ∈ K; sup_n ‖u_n‖ ≤ C. Conclusion: some subsequence u_{φ(n)} converges weakly to some u₀ ∈ K, and u₀ solves Minty's weak VI ⟨Av, v − u₀⟩ ≥ 0 for all v ∈ K. Quantifiers: ∃ u₀, φ depending on all the data; no constant in the conclusion.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X, [NormedAddCommGroup X], [NormedSpace ℝ X] | standing | real normed space |
| hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) | source | reflexivity (implies completeness, as X is isometric to X'') |
| K : Set X | source | the constraint set |
| hK : Convex ℝ K | source | K convex |
| hK_closed : IsClosed K | source | K closed |
| A B : X → StrongDual ℝ X | source | operator and regularizer |
| hA : IsMonotoneOperator K A | source | A monotone on K |
| hB : IsMonotoneOperator K B | source | B monotone on K |
| ε : ℕ → ℝ | source | regularization parameters |
| hε_pos : ∀ n, 0 < ε n | source | ε_n > 0, the usual setting (0 ≤ ε_n would also do) |
| hε : Tendsto ε atTop (𝓝 0) | source | ε_n → 0 |
| u : ℕ → X | source | the regularized solutions |
| hu : ∀ n, u n ∈ K | source | u_n ∈ K |
| hvi : ∀ n, ∀ v ∈ K, 0 ≤ (A + ε n • B) (u n) (v - u n) | source | strong VI for A + ε_n B |
| C : ℝ | source | the a priori bound |
| hbound : ∀ n, ‖u n‖ ≤ C | source | uniform norm bound |

## Definitions used
`IsMonotoneOperator` (lean/AnalysisBase/Spec/Monotone/Basic.lean:32) is the standard definition. `(A + ε n • B) (u n)` is the `Pi` sum, equal to A u_n + ε_n B u_n. Weak convergence is written as convergence of f(u_{φ(n)}) for every f ∈ `StrongDual ℝ X`, the standard definition. Reflexivity as surjectivity of the canonical map into the double dual is the standard definition.

## Proof sketch (project lemma, no printed source)
A reflexive space is Banach, so the bounded sequence has a weakly convergent subsequence u_{φ(n)} ⇀ u₀ (Eberlein–Šmulian). K closed and convex is weakly closed (Mazur), so u₀ ∈ K. For v ∈ K, monotonicity of A + ε_n B on K (ε_n ≥ 0) and the strong VI give ⟨Av, v − u_n⟩ + ε_n⟨Bv, v − u_n⟩ ≥ ⟨(A + ε_n B)u_n, v − u_n⟩ ≥ 0. Along φ, ⟨Av, v − u_{φ(n)}⟩ → ⟨Av, v − u₀⟩ and ⟨Bv, v − u_{φ(n)}⟩ converges, hence is bounded, so ε_{φ(n)}⟨Bv, ·⟩ → 0. The limit gives ⟨Av, v − u₀⟩ ≥ 0. The statement is true.

## Note against Lean (and challenge)
`exists_weak_vi_of_regularized_strong_vi` in lean/AnalysisBase/Monotone/VanishingRegularization.lean:186 matches the note hypothesis by hypothesis, and the conclusion (u₀ ∈ K, StrictMono φ, weak convergence along φ, weak VI `0 ≤ A v (v - u₀)` for v ∈ K) is the note's. The challenge states the same signature verbatim.

## Constants and witnesses
u₀ and φ are existential and may depend on all data, as in the standard result. C is used only as a bound; no constant appears in the conclusion.

## Vacuity and junk values
Hypotheses are jointly satisfiable: X = ℝ (reflexive), K = {0}, A = B = 0, ε n = 1/(n+1), u = 0, C = 0. An empty K makes `hu` unsatisfiable, which is harmless (the standard result needs u_n ∈ K anyway). No division, integral or derivative appears; the operators are total maps, so no junk value enters.

## Mechanical warnings
`mfg.py coherence` printed no warning for this statement.

## Readability and weak targets
Every hypothesis is standard. The statement is the full compactness-plus-limit step of the scheme, not a weaker stand-in; the sharper `…_of_isBounded` variant with 0 ≤ ε_n also exists in the file.

Verdict: PASS
