# Report: ET-SQRT-ENERGY-DUAL

## Summary

Formalized all requested results from Chapter VII, Section 2 of I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999, pp. 195–196 and 201–202) in two modules:

### `lean/AnalysisBase/Convex/SqrtEnergyConjugate.lean`
- **`AnalysisBase.Convex.conjugate_neg_sqrt_one_sub_sq_pointwise`** (`(2.10)`–`(2.12)`, p. 196): for `0 < a` and `b` in a real inner product space `E`, proves `sup_{‖ξ‖ ≤ 1} [⟪b, ξ⟫ + a √(1 - ‖ξ‖²)] = √(‖b‖² + a²)` and shows the supremum is attained at `ξ = (√(‖b‖² + a²))⁻¹ • b` with `‖ξ‖ ≤ 1`.
- **`AnalysisBase.Convex.conjugate_linear_comp_eq`** (Lemma VII.2.1 `(2.8)`, abstract form, p. 195): for real normed spaces `V`, `Y`, `ℓ : StrongDual ℝ V`, `Λ : V →L[ℝ] Y`, and `pstar : StrongDual ℝ Y`, proves `conjugate (fun v => (ℓ v : EReal)) (pstar.comp Λ) = if pstar.comp Λ = ℓ then 0 else ⊤`.
- **`AnalysisBase.Convex.conjugate_sqrt_energy_L2`** (Lemma VII.2.1 `(2.9)`, pp. 195–196): on a finite measure space `(X, μ)` and a real inner product space `E`, for measurable `a` with `η ≤ a ≤ A` a.e. (`0 < η`), proves that the conjugate of `G(p) = -∫ a √(1 - ‖p‖²) dμ` (for `‖p‖ ≤ 1` a.e., `⊤` otherwise) on `Lp E 2 μ` at `innerSL ℝ pstar` equals `∫ √(‖pstar‖² + a²) dμ`, via the explicit measurable maximizer `p_bar(x) = (√(‖pstar x‖² + a x ^ 2))⁻¹ • pstar x`.

### `lean/AnalysisBase/Convex/SqrtEnergyDifferentiability.lean`
- **`AnalysisBase.Convex.sqrt_energy_twice_gateaux_diff`** (Lemma VII.2.2, pp. 201–202): proves that `J(p) = ∫ √(a x ^ 2 + ‖p x‖ ^ 2) dμ` on `Lp E 2 μ` is twice Gâteaux differentiable, with:
  - `(J' p) x = (√(a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • p x` a.e. `(2.40)` and `‖J' p x‖ ≤ 1` a.e. `(2.38)`, `(2.41)`;
  - `HasDerivAt (fun t : ℝ => J (p + t • q)) ⟪J' p, q⟫ 0`;
  - `(J'' p q) x = (√(a x ^ 2 + ‖p x‖ ^ 2))⁻¹ • q x - (((√(a x ^ 2 + ‖p x‖ ^ 2)) ^ 3)⁻¹ * ⟪p x, q x⟫) • p x` a.e. `(2.42)`;
  - `HasDerivAt (fun t : ℝ => J' (p + t • q)) (J'' p q) 0` in the `L²` norm;
  - uniform operator-norm bound `‖J'' p‖ ≤ η⁻¹` independent of `p` and `μ(X)` `(2.39)`.

## Book Findings & Notes

- **Sign of `div` in `(2.8)` (pp. 195–196):** the book's printed proof writes `⟨f - div p*, v⟩` where `⟨Λ* p*, v⟩ - F(v)` with `Λ = ∇` is `-⟨div p* + f, v⟩`. Our abstract statement `pstar.comp Λ = ℓ` is sign-free.
- **Spurious integral signs in `(2.42)` (p. 202):** the printed formula has `∫_Ω ... dx` around `J''(p) · q`, even though `J''(p) q ∈ L²(Ω)²`. We state the pointwise-a.e. formula.
- **False bound in printed `(2.44)` (p. 202):** the printed bound `‖J''(p)‖ ≤ (mes Ω) / η + c₀(η) mes Ω` fails for small `mes Ω` (e.g., `a ≡ 1`, `p = 0` gives `J''(0) = id` with `‖J''(0)‖ = 1`, whereas the printed RHS tends to `0` as `mes Ω → 0`). We prove the true sharp bound `‖J''(p)‖ ≤ η⁻¹` independently of `p` and `μ(X)`.
- **Role of `η ≤ a x`:** ensures `a x ^ 2 + ‖p x‖ ^ 2 ≥ η ^ 2 > 0` everywhere (so `Real.sqrt` is smooth) and yields both the uniform Hessian bound `η⁻¹` and the Lipschitz domination needed for dominated convergence in the second Gâteaux derivative.
- Statement proposals and design notes are recorded in `docs/proposals/ET-SQRT-ENERGY-DUAL.md`.
- **New definitions:** none.
- **Unfinished items:** none.

## Verification

- `lake build AnalysisBase.Convex.SqrtEnergyConjugate AnalysisBase.Convex.SqrtEnergyDifferentiability check_axioms`: succeeded (0 errors).
- `lake exe check_axioms AnalysisBase.Convex.SqrtEnergyConjugate AnalysisBase.Convex.SqrtEnergyDifferentiability`: `check_axioms: OK (52 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11390 declarations in 473 modules)`, `check_axioms: OK (10551 declarations)`, both book PDFs built, `coherence: 549 notes, 0 problems`).
