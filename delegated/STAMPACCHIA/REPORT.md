# Report: STAMPACCHIA

## Summary of Proof

Implemented `lean/AnalysisBase/Monotone/Stampacchia.lean` proving `AnalysisBase.Monotone.existsUnique_stampacchia` following Brezis (Theorem 5.6):

- **Orthogonal projection onto `K` (`projK`):** Defined the metric projection onto a nonempty closed convex subset `K ⊆ H` using `exists_norm_eq_iInf_of_complete_convex` (`IsClosed.isComplete`), derived the variational inequality `⟪w - projK w, v - projK w⟫ ≤ 0` (`inner_projK_le_zero`) via `norm_eq_iInf_iff_real_inner_le_zero`, and proved non-expansiveness `‖projK w₁ - projK w₂‖ ≤ ‖w₁ - w₂‖` (`norm_projK_sub_le`).
- **Riesz representation and contraction:** Represented `a u` and `φ` in `H` via `InnerProductSpace.toDual ℝ H`. For `M = ‖a‖^2 + C^2 > 0` and step size `ρ = C / M > 0`, showed that `d ↦ d - ρ • A d` is a strict contraction with factor `k = √(‖a‖^2 / M) < 1`, hence `T(u) = projK(u - ρ • (A u - f))` satisfies `ContractingWith k T` on `K`.
- **Existence and uniqueness:** Applied Banach's fixed point theorem (`ContractingWith.fixedPoint`) on the complete metric space `K` (`IsClosed.completeSpace_coe`) and translated the fixed point equation into the variational inequality `φ (v - u₀) ≤ a u₀ (v - u₀)`. Proved uniqueness by adding the variational inequalities for two solutions and invoking coercivity `C * ‖u₁ - u₀‖ * ‖u₁ - u₀‖ ≤ a (u₁ - u₀) (u₁ - u₀) ≤ 0`.

## Mathlib Lemmas Used

- `exists_norm_eq_iInf_of_complete_convex`
- `norm_eq_iInf_iff_real_inner_le_zero`
- `InnerProductSpace.toDual` / `InnerProductSpace.toDual_symm_apply`
- `ContractingWith.fixedPoint` / `ContractingWith.fixedPoint_isFixedPt`
- `IsClosed.completeSpace_coe` / `IsClosed.isComplete`

## Verification

- `lake build AnalysisBase.Monotone.Stampacchia Challenges.AnalysisBase.Monotone.Stampacchia check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/Monotone/Stampacchia.json`
- `lake exe check_axioms AnalysisBase.Monotone.Stampacchia`
