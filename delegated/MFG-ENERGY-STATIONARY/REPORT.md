# Report: `MFG-ENERGY-STATIONARY`

## 1. What Was Stated and Proved

All three target results from D. Gomes, E. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems* (`GPV`), Section 6.1, printed p. 62 (PDF offset `0`: printed p. 62 = PDF p. 62) were stated in `docs/proposals/MFG-ENERGY-STATIONARY.md` and proved with matching signatures in `lean/MFG/StationaryExistence/FirstOrderEnergy.lean` under namespace `MFG.StationaryExistence`:

1. **`MFG.StationaryExistence.ergodicConstant_le_sSup`** (proposed note `Stationary-MFG-Ergodic-Constant-Upper-Bound`, `GPV` Proposition 6.1, printed p. 62):
   For `0 ≤ ε`, `V u m : SmoothPeriodic d`, `F : ℝ → ℝ` with `∀ x, 0 < m x` and `∀ s > 0, 0 ≤ F s`, and a classical solution of the stationary Hamilton–Jacobi equation `-ε Δu + ½|Du|² + V = F(m) + Hbar`, proves `Hbar ≤ sSup (Set.range V)` by attaining a global minimum of periodic `u` via compactness of `[0, 1]^d` and applying the first- and second-order coordinate-line derivative conditions.
2. **`MFG.StationaryExistence.stationary_first_order_energy_bound`** (proposed note `Stationary-MFG-First-Order-Energy-Bound`, `GPV` Proposition 6.3, printed p. 62):
   For `V u m : SmoothPeriodic d`, `F : ℝ → ℝ` continuous on `(0, ∞)`, `∀ x, 0 < m x`, unit mass `(∫ x in euclideanCell d, m x) = 1`, pointwise Hamilton–Jacobi and Fokker–Planck equations `(6.1)`, uniform potential bound `∀ x, |V x| ≤ MV`, and coupling growth condition `(6.4)` with constant `CF`, proves
   `∫ x in euclideanCell d, (½ |Du x|² (1 + m x) + ½ (m x * F (m x))) ≤ CF + 2 * MV`
   via the private Lasry–Lions multiplier identity `stationary_first_order_identity` (`GPV` eq. `(6.6)`), testing the Hamilton–Jacobi equation against `m - 1` and the Fokker–Planck equation against `-u` and integrating by parts over `euclideanCell d`.
3. **`MFG.StationaryExistence.abs_ergodicConstant_le`** (proposed note `Stationary-MFG-Ergodic-Constant-Bound`, `GPV` Corollary 6.4, printed p. 62, proof on pp. 62–63):
   Under the hypotheses of Proposition 6.3 together with `0 ≤ ε` and `∀ s > 0, 0 ≤ F s`, proves the two-sided bound `|Hbar| ≤ 2 * CF + 3 * MV` by combining `ergodicConstant_le_sSup`, `stationary_first_order_energy_bound`, and cell integration of the Hamilton–Jacobi equation.

## 2. What Mathlib and the Library Already Had

- **In `lean/AnalysisBase/Domains/` (`Torus.lean`, `TorusModel.lean`, `TorusWeakDerivative.lean`):**
  `SmoothPeriodic`, `partialDeriv`, `euclideanCell`, `integrableOn_euclideanCell`, `integral_partialDeriv_eq_zero`, `periodic_cell_integration_by_parts`, `hasDerivAt_line`, `integral_lift`, `torusSection_mem_cell`, `SmoothPeriodic.toTorus_lift`, `SmoothPeriodic.continuous_partialDeriv`, and `IsPeriodic.partialDeriv`.
- **In Mathlib:**
  `IsCompact.exists_isMinOn`, `IsCompact.bddAbove_image`, `IsLocalMin.hasDerivAt_eq_zero`, `exists_deriv_eq_slope`, `le_csSup`, `csSup_le`, and Bochner integral linearity/monotonicity (`integral_add`, `integral_sub`, `integral_finsetSum`, `integral_mono`, `integral_nonneg`).
- **Not previously in Mathlib or `lean/`:**
  None of the three stationary MFG a priori estimates existed in Mathlib or `lean/`.

## 3. What Was Left Out

Nothing was left out. All three results compile cleanly with zero `sorry` and zero non-standard axioms.

## 4. New Public Definitions

None. Following `TASK.md`, all hypotheses and PDEs are written explicitly as parameters and pointwise identities using existing `AnalysisBase.Domains` primitives (`SmoothPeriodic`, `partialDeriv`, `euclideanCell`), with no new public `def` or `structure` needing owner approval.

## 5. Design Notes and Uncertainties

- **General viscosity `ε ≥ 0`:** Rather than hardcoding `ε = 1`, the equations include `(ε : ℝ)` matching `GPV` eq. `(6.1)` and the remark at the bottom of printed p. 61 that the Section 6.1 estimates apply for every `ε ≥ 0` (and Proposition 6.3 holds for arbitrary `ε : ℝ` since `-ε Δu` and `-ε Δm` cancel identically after integration by parts).
- **Non-vacuous integrals and suprema:** Relaxing smoothness of `F` on `(0, ∞)` to `ContinuousOn F (Set.Ioi 0)` ensures that `x ↦ F (m x)` and `x ↦ m x * F (m x)` are continuous on `EuclideanSpace ℝ (Fin d)` whenever `m > 0`, making every integral over `euclideanCell d` genuinely integrable. Likewise, `Set.range V` for `V : SmoothPeriodic d` is proved nonempty and bounded above for every `d : ℕ` (including `d = 0`), so `sSup (Set.range V)` is never a junk value.
- **No sign assumption needed on `CF` in Corollary 6.4:** Because `0 ≤ ∫ F(m) ≤ 2 * CF + 2 * MV` holds under `F ≥ 0` and `(6.4)`, the PDE system automatically forces `0 ≤ CF + MV`, so `MV ≤ 2 * CF + 3 * MV` holds even if `CF < 0`.
