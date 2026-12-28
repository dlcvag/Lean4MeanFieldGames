# Report: GPV-FP-INTEGRABILITY

## Summary

Formalized **Corollary 4.7**, **Proposition 4.8**, and **Proposition 4.10** of Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016) (`GomesPimentelVoskanyan2016.pdf`, Chapter 4, §4.2, printed pp. 37–39) in `lean/PDEBase/FokkerPlanck/IntegrabilityEstimates.lean`.

**Corollary 4.6** (p. 37, inequality (4.10)) was already formalized on `main` as `PDEBase.FokkerPlanck.fokker_planck_grad_log_l2_bound` in `lean/PDEBase/FokkerPlanck/EntropyDissipation.lean`, so it was dropped here rather than duplicated.

## Declarations

- `PDEBase.FokkerPlanck.fokker_planck_entropy_fisher_bound` (Corollary 4.7, inequality (4.11), p. 37):
  integrated entropy–Fisher information bound for positive `C^{2,1}` spatially periodic solutions of `m_t + div_x (b m) = Δ_x m` on `ℝ^d × [0, T]`, proved from `fokker_planck_log_entropy_dissipation` (inequality (4.9)), pointwise Young's inequality, and 1D FTC over `[0, T]`.
- `PDEBase.FokkerPlanck.fokker_planck_power_gradient_bound` (Proposition 4.8, pp. 37–38, smooth positive unit-mass form as in Remark 4.9):
  for `0 < α < 1`, constructs `C = max (α / (2 * (1 - α))) (α ^ 2 / 4) > 0` (depending only on `α`) such that `∫_0^T ∫_{euclideanCell d} ‖D (m^(α/2))‖² ≤ C + C ∫_0^T ∫_{euclideanCell d} ‖b‖² m^α`, proved from `fokker_planck_entropy_dissipation` with `φ(z) = z^α`, Cauchy–Schwarz and Young, mass conservation (`φ(z) = z`), and `z^α ≤ α z + (1 - α)` for `z > 0`.
- `PDEBase.FokkerPlanck.torus_sobolev_subquadratic_power_bound` (Proposition 4.10, pp. 38–39):
  for `d ≥ 3` (`2* = 2d / (d - 2)`) and `0 < r < 2`, proves `eLpNorm (Torus.value u) (ENNReal.ofReal (2 * d / (d - 2))) (torusMeasure d) ≤ ENNReal.ofReal C * (ENNReal.ofReal (Real.sqrt (∑ i, ‖Torus.gradient i u‖²)) + eLpNorm (Torus.value u) (ENNReal.ofReal r) (torusMeasure d))` for all `u : AnalysisBase.Sobolev.Torus.W1p d 2`, using `AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical`, Hölder interpolation between `L^r(𝕋^d)` and `L^{2*}(𝕋^d)` (for all `0 < r < 2`), and weighted AM–GM.

No new structures or public definitions were introduced.

## Verification

- `lake build PDEBase.FokkerPlanck.IntegrabilityEstimates check_axioms`: passed (0 errors, 0 linter warnings).
- `lake exe check_axioms PDEBase.FokkerPlanck.IntegrabilityEstimates`: `check_axioms: OK (587 declarations)`.
- `python3 tools/mfg.py check`: passed.
