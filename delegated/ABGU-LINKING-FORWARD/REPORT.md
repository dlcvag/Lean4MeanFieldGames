# Report: ABGU-LINKING-FORWARD

## Proved
`RankingMFPChallenge.Theorems.linking_potential_to_mfp`, with exactly the challenge's signature, no `sorry`, in
`examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/LinkingForward.lean`.
Lemmas (one per paper step; see PROPOSAL.md): `contDiffOn_partials_of_C2`, `contDiffOn_FjAlong`, `contDiffOn_FmAlong`,
`mul_DpH_neg_Fj`, `H_neg_Fj`, `partialX_congr_of_eq_time`, `partialT_congr_of_eq_space`, `equation_on_closedRect`,
`reconstructU_c1_partials`, `partialT_reconstructU`, `partialX_reconstructU`, `flux_reconstructU`, `H_reconstructU`,
`contDiffOn_reconstructU`, `hamilton_jacobi_reconstructU`, `transport_reconstructU`.

## Findings on the paper's argument (no deviation from its steps)
- Step 5 (differentiation under the integral) needs no domination hypothesis: `F_j` is `C¹` on the closed rectangle
  (from `φ ∈ C²`, `φ_x > 0`, Assumption 1), so `∂ₜF_j` is continuous. The equation's witnesses `a`, `b` only identify
  `∂ₜF_j` and `∂ₓF_m` on the open rectangle; `equation_on_closedRect` extends `∂ₜF_j = ∂ₓF_m + φ_x` to the closed
  rectangle by continuity. The paper's identity is then used on `Ω̄` (so `u_t` formula holds on the boundary too).
- Step 6: `u ∈ C²(Ω̄)` does follow from `φ ∈ C²(Ω̄)` under Assumption 1 as stated, but only through the equation:
  `u_t = -F_m - ∫₀ˣ φ_x` is `C¹` although `u_t = -∫₀ˣ ∂ₜF_j - F_m(t,0)` alone is only continuous. Uses library
  `rect_contDiffOn_two_of_partials`.
- Boundary data: the paper's "φ_t = 0 on x = 0,1" is `partialT_congr_of_eq_space` plus `partialT_phi0_at_zero_x/one_x`.
- No Spec definition blocked the proof. Mixed-partials symmetry up to the boundary came from the library.

## Not proved / open
Nothing missing. `HypothesisData` is used only for the boundary conditions; hypothesis `hH` for all Legendre facts.

## Library/earlier results used
`AnalysisBase.Domains.rect_*` (RectangleCalculus), `Lagrangian.lean` (`DpH_neg_DvL`, `H_neg_DvL`), `Perspective.lean`
(`contDiffOn_Fj`, `contDiffOn_Fm`), `ReferencePotential.lean`. No new definitions.

## Build
`cd examples/AlmadehBakaryanGomesUcer2026 && python3 <main>/tools/mfg.py with-slot --purpose ABGU-LINKING-FORWARD -- lake build Papers.AlmadehBakaryanGomesUcer2026.LinkingForward`
Result: no errors (exit 0). The repository-wide `mfg.py check` was not run (build slot held by a landing for a long time).
