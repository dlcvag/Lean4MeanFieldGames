# Proposal: ABGU-LINKING-FORWARD

All in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/LinkingForward.lean`, namespace `RankingMFPChallenge`. Hypotheses: `hT : 0 < T`, `hH : HypothesisH H DpH`, `hφ : IsClassicalPotential T H m₀ mT φ`.

| Name | Statement | Lean signature (hypotheses abbreviated as above) |
|---|---|---|
| `contDiffOn_partials_of_C2` | `φ ∈ C²(Ω̄)` gives `φ_t, φ_x ∈ C¹(Ω̄)` | `(hφ : ContDiffOn ℝ 2 φ (closedRect T)) : ContDiffOn ℝ 1 (partialT T φ) (closedRect T) ∧ ContDiffOn ℝ 1 (partialX T φ) (closedRect T)` |
| `contDiffOn_FjAlong`, `contDiffOn_FmAlong` | `F_j`, `F_m` along `φ` are `C¹` on `Ω̄` | `(hH) (hφ : ContDiffOn ℝ 2 φ _) (hpos : ∀ z ∈ closedRect T, 0 < partialX T φ z) : ContDiffOn ℝ 1 (FjAlong T H φ) (closedRect T)` (and `FmAlong`) |
| `mul_DpH_neg_Fj` | `m D_pH(x, -F_j(x,j,m)) = -j` | `(hH) (hx : x ∈ Icc 0 1) (j) (hm : m ≠ 0) : m * DpH x (-(Fj H x j m)) = -j` |
| `H_neg_Fj` | `H(x, -F_j) = -F_m` | `(hH) (hx) (j m) : H x (-(Fj H x j m)) = -(Fm H x j m)` |
| `partialX_congr_of_eq_time`, `partialT_congr_of_eq_space` | partials along a side depend only on the values on that side | for `φ ψ` `C¹` on `Ω̄` |
| `equation_on_closedRect` | `∂ₜF_j = ∂ₓF_m + φ_x` on all of `Ω̄` (equation extended by continuity) | `: ∀ z ∈ closedRect T, fderivWithin ℝ (FjAlong T H φ) (closedRect T) z (1,0) = fderivWithin ℝ (FmAlong T H φ) (closedRect T) z (0,1) + partialX T φ z` |
| `reconstructU_c1_partials` | `u` is `C¹`; `u_x = -F_j`; `u_t = -∫₀ˣ ∂ₜF_j - F_m(t,0)` | generic in `FjAlong`, `FmAlong` being `C¹` |
| `partialT_reconstructU` | `u_t = -F_m(t,x) - ∫₀ˣ φ_x(t,y)dy` on `Ω̄` | `(hz : z ∈ closedRect T) : partialT T (reconstructU T H φ) z = -(FmAlong T H φ z) - ∫ y in 0..z.2, partialX T φ (z.1, y)` |
| `partialX_reconstructU` | `u_x = -F_j` on `Ω̄` | `: partialX T (reconstructU T H φ) z = -(FjAlong T H φ z)` |
| `flux_reconstructU`, `H_reconstructU` | Legendre relations | `partialX T φ z * DpH z.2 (partialX T u z) = partialT T φ z`; `H z.2 (partialX T u z) = -(FmAlong T H φ z)` |
| `contDiffOn_reconstructU` | `u ∈ C²(Ω̄)` | `: ContDiffOn ℝ 2 (reconstructU T H φ) (closedRect T)` |
| `hamilton_jacobi_reconstructU` | HJ on `Ω̄` | `-(partialT T u z) + H z.2 (partialX T u z) = ∫ y in 0..z.2, partialX T φ (z.1, y)` |
| `transport_reconstructU` | transport equation on `Ω` | the `transport` field of `IsClassicalMFP` |
| `Theorems.linking_potential_to_mfp` | Lemma 2.4 (i) | exactly the challenge's signature |
