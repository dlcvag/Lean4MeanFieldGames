# Proposal: ABGU-UNIQUENESS-ASSOCIATED

All in `Papers/AlmadehBakaryanGomesUcer2026/UniquenessAssociated.lean`, namespace `RankingMFPChallenge`.

| Name | Statement | Signature |
|---|---|---|
| `uniqAssoc_contDiffOn_FjAlong` | `F_j(x,-φ_t,φ_x)` is `C¹` on `Ω̄` for `φ ∈ C²(Ω̄)`, `φ_x > 0` | `(hT : 0 < T) (hH : HypothesisH H DpH) (hφ : ContDiffOn ℝ 2 φ (closedRect T)) (hpos : ∀ z ∈ closedRect T, 0 < partialX T φ z) : ContDiffOn ℝ 1 (FjAlong T H φ) (closedRect T)` |
| `uniqAssoc_contDiffOn_FmAlong` | same for `F_m` | same, conclusion `ContDiffOn ℝ 1 (FmAlong T H φ) (closedRect T)` |
| `uniqAssoc_openRect_subset_closedRect` | `Ω ⊆ Ω̄` | `(T : ℝ) : openRect T ⊆ closedRect T` |
| `uniqAssoc_equation_partials` | the witnesses of the equation are the within-rectangle partials: `(F_j)_t - (F_m)_x - φ_x = 0` on `Ω` | `(hT) (hH) (h : IsClassicalPotential T H m₀ mT φ) (hz : z ∈ openRect T) : partialT T (FjAlong T H φ) z - partialX T (FmAlong T H φ) z - partialX T φ z = 0` |
| `uniqAssoc_dFj`, `uniqAssoc_dFm`, `uniqAssoc_dPhi` | `F_j² - F_j¹`, `F_m² - F_m¹`, `φ² - φ¹` | defs |
| `uniqAssoc_partialT_sub`, `uniqAssoc_partialX_sub` | `∂_t`, `∂_x` within `Ω̄` of a difference of `C¹` functions | `(hT) (hf hg : ContDiffOn ℝ 1 _ (closedRect T)) (hz : z ∈ closedRect T) : partialT T (fun y => f y - g y) z = partialT T f z - partialT T g z` |
| `uniqAssoc_difference_equation` | the difference of the two equations on `Ω` | `(hT) (hH) (h₁ h₂ : IsClassicalPotential ..) (hz : z ∈ openRect T) : ∂_t uniqAssoc_dFj - ∂_x uniqAssoc_dFm - ∂_x uniqAssoc_dPhi = 0` |
| `uniqAssoc_monoIntegrand`, `uniqAssoc_monoIntegrand_eq` | `-(ΔF_j) w_t + ΔF_m w_x` equals `ΔF_j Δj + ΔF_m Δm` on `Ω̄` | def; `(hT) (hp1 hp2 : ContDiffOn ℝ 1 φᵢ ..) (hz : z ∈ closedRect T)` |
| `uniqAssoc_integral_monoIntegrand_eq_zero` | step (2): integration by parts, `∫_Ω uniqAssoc_monoIntegrand = 0` | `(hT) (hH) (h₁ h₂) : ∫ z in openRect T, uniqAssoc_monoIntegrand T H φ₁ φ₂ z = 0` |
| `uniqAssoc_monoIntegrand_eq_zero` | steps (3)-(4): nonnegative, continuous, zero integral, so zero on `Ω̄` | `(hT) (hH) (h₁ h₂) : ∀ z ∈ closedRect T, uniqAssoc_monoIntegrand T H φ₁ φ₂ z = 0` |
| `Theorems.uniqueness_associated` | Theorem 1.2 | exactly the challenge's signature |
