# Report: GPV-ELEMENTARY-CONTRACT

## Notes and Challenges Written

Wrote all six vault notes under `vault/AnalysisBase/Lp/` and the matching challenge module covering all ten proved theorems in `lean/AnalysisBase/Lp/RegularityInequalities.lean`:

- [Log-Density-Lp-Split-Bound.md](~/WorkLocal/lean4mfg/delegated/GPV-ELEMENTARY-CONTRACT/vault/AnalysisBase/Lp/Log-Density-Lp-Split-Bound.md) → `exists_integral_abs_log_rpow_le`
- [ConcaveOn-Log-Rpow.md](~/WorkLocal/lean4mfg/delegated/GPV-ELEMENTARY-CONTRACT/vault/AnalysisBase/Lp/ConcaveOn-Log-Rpow.md) → `concaveOn_Ici_log_rpow`, `exists_pos_concaveOn_log_rpow`
- [Log-Inverse-Density-Sublevel-Lp-Bound.md](~/WorkLocal/lean4mfg/delegated/GPV-ELEMENTARY-CONTRACT/vault/AnalysisBase/Lp/Log-Inverse-Density-Sublevel-Lp-Bound.md) → `exists_setIntegral_log_inv_rpow_le`, `exists_setIntegral_log_inv_rpow_le_of_log_integral_inv_le`
- [Density-Power-Lq-Holder-Interpolation.md](~/WorkLocal/lean4mfg/delegated/GPV-ELEMENTARY-CONTRACT/vault/AnalysisBase/Lp/Density-Power-Lq-Holder-Interpolation.md) → `integral_rpow_mul_le_rpow_mul_rpow_of_kappa`, `integral_rpow_mul_le_of_sobolev_bound`
- [Density-Power-Iterated-Holder-Interpolation.md](~/WorkLocal/lean4mfg/delegated/GPV-ELEMENTARY-CONTRACT/vault/AnalysisBase/Lp/Density-Power-Iterated-Holder-Interpolation.md) → `integral_rpow_mul_le_rpow_mul_rpow_iterated`
- [Weighted-Ratio-Density-Lp-Bound.md](~/WorkLocal/lean4mfg/delegated/GPV-ELEMENTARY-CONTRACT/vault/AnalysisBase/Lp/Weighted-Ratio-Density-Lp-Bound.md) → `integral_mul_rpow_le_rpow_mul_rpow`, `integral_mul_rpow_le_add_integral`
- [RegularityInequalities.lean](~/WorkLocal/lean4mfg/delegated/GPV-ELEMENTARY-CONTRACT/Challenges/AnalysisBase/Lp/RegularityInequalities.lean) & [RegularityInequalities.json](~/WorkLocal/lean4mfg/delegated/GPV-ELEMENTARY-CONTRACT/Challenges/AnalysisBase/Lp/RegularityInequalities.json) (all 10 targets).

## Results Left Out / Blocked Definitions / Additional Declarations

None. Every public theorem in `RegularityInequalities.lean` is covered by the six notes and uses only Mathlib types and predicates.

## Build Verification

- `lake build Challenges.AnalysisBase.Lp.RegularityInequalities`: succeeded (9050 jobs, only expected `sorry` warnings and standard `imports Mathlib` notice).

## Vacuity, Fidelity, and Uncertainties

- **Vacuity & Fidelity:** Every integral inequality assumes integrability of its right-hand integrands and proves integrability of its left-hand integrand, avoiding vacuous Bochner integrals. Standing hypotheses from `GPV` that are needed for truth ($p > 1$ in Lemma 9.3, $p > 1$ and $\theta \ge 0$ in Lemma 4.24) are explicit in the Lean statements and documented in each note's `Fidelity` section.
- **Sources:** `GPV` is present in `bibliography/mfgv10_nn.bib` (and `paper_registry/GomesPimentelVoskanyan2016.toml`).
- **Uncertainties:** None.
