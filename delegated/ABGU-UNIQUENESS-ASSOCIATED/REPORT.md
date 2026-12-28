# Report: ABGU-UNIQUENESS-ASSOCIATED

## Result
`RankingMFPChallenge.Theorems.uniqueness_associated` (Theorem 1.2) is proved, with exactly the challenge's signature, no `sorry`, no new axioms, in
`examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/UniquenessAssociated.lean` (366 lines).
Declarations: `uniqAssoc_contDiffOn_FjAlong`, `uniqAssoc_contDiffOn_FmAlong`, `uniqAssoc_openRect_subset_closedRect`, `uniqAssoc_equation_partials`, `uniqAssoc_dFj`, `uniqAssoc_dFm`, `uniqAssoc_dPhi`, `uniqAssoc_partialT_sub`, `uniqAssoc_partialX_sub`, `uniqAssoc_difference_equation`, `uniqAssoc_monoIntegrand`, `uniqAssoc_monoIntegrand_eq`, `uniqAssoc_integral_monoIntegrand_eq_zero`, `uniqAssoc_monoIntegrand_eq_zero`, `Theorems.uniqueness_associated`. Statements are in `PROPOSAL.md`.

## Build
`cd examples/AlmadehBakaryanGomesUcer2026 && python3 <main>/tools/mfg.py with-slot --purpose "ABGU-UNIQUENESS-ASSOCIATED" -- lake build Papers.AlmadehBakaryanGomesUcer2026.UniquenessAssociated`
Result: `Built Papers.AlmadehBakaryanGomesUcer2026.UniquenessAssociated (15s)`, `Build completed successfully (9060 jobs).` Only warnings are the "consider adding `module`" ones that every file has. `python3 tools/mfg.py preflight`: no problems. I did NOT run the full package `lake build` or `mfg.py check` (long slot waits); only the module.

## Integrability of the witnesses (the open question)
Not a hypothesis and not needed: `F_j`, `F_m` along a `C²` function with `φ_x > 0` are `C¹` on the closed rectangle (`uniqAssoc_contDiffOn_FjAlong/FmAlong`, from `contDiffOn_Fj/Fm` and `rect_contDiffOn_partials`). The witnesses `a`, `b` are identified by uniqueness of derivatives with the continuous within-rectangle partials (`uniqAssoc_equation_partials`), so the IBP lemmas are applied to the `C¹` differences directly. The definition `IsClassicalPotential` needs no change.

## Deviations from the paper (minor)
- Step (3): the paper rewrites the integrand via `L`, `D_vL` and `v^i` and checks nonnegativity by hand with the strict tangent inequality. I used the already-proved `perspective_monotone_nonneg_paper` and `perspective_monotone_eq_zero_iff_paper` (Perspective.lean), which are exactly that monotonicity, stated for the perspective function (`j = -φ_t`, `m = φ_x`). Same mathematics, one lemma instead of the algebra.
- Step (4): the paper says `F_j¹ = F_j²` then the PDE gives `φ¹_x = φ²_x`; in Lean this is done by `fderivWithin_congr` (the difference of the `F`'s is identically 0 on the closed rectangle, so its partials vanish), then `φ_t` equality from `v¹ = v²` and `m¹ = m²`.
- The paper's "suppose distinct, contradiction" is replaced by a direct proof of equality.

## Library/Mathlib used
`rect_ibp_zero_boundary_fst/snd`, `rect_ibp_self_snd`, `rect_frontier_eq`, `rect_eq_zero_of_integral_eq_zero`, `rect_is_const_of_partials_eq_zero`, `rect_contDiffOn_partials`, `rect_continuousOn_partials`, `rect_hasDerivAt_interior`; `contDiffOn_Fj/Fm`, `perspective_monotone_*_paper`; Mathlib `fderivWithin_fun_sub`, `fderivWithin_congr`. No reusable math was missing from the library. New definitions: `uniqAssoc_dFj`, `uniqAssoc_dFm`, `uniqAssoc_dPhi`, `uniqAssoc_monoIntegrand` (bookkeeping).

## Notes / uncertainties
- `hdata` (Assumption 2) is unused in the proof (linter warning), as the statement is fixed by the challenge; the boundary condition is used only as `φ₁ = φ₂` on `∂Ω`.
- A few lines exceed 100 columns by byte count (unicode); not rewrapped, to avoid another slot wait.
