# Report: `TRAN-LAX-OLEINIK-SEMIGROUP`

## Summary

All three items requested in `TASK.md` from Chapter 7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, Definition 7.3, lines 161–168; Lemma 7.4, lines 178–192), have been stated in `docs/proposals/TRAN-LAX-OLEINIK-SEMIGROUP.md` and proved without `sorry` in `lean/PDEBase/Control/LaxOleinikSemigroup.lean` (namespace `PDEBase.Control`).

## What Was Stated and Proved

1. **Definition 7.3** (`chapter-weakkam.tex`, lines 161–168):
   - `laxOleinikSemigroup L t u₀ x := cauchyValue L u₀ x t` (`PDEBase.Control.CauchyValue`).
   - `laxOleinikSemigroup_zero`: `laxOleinikSemigroup L 0 u₀ x = u₀ x`.
   - `laxOleinikSemigroup_isPeriodic`: `ℤⁿ`-periodicity of `laxOleinikSemigroup L t u₀` under `IsPeriodicTonelli L θ` and `IsPeriodic u₀`.
   - `laxOleinikSemigroup_continuous`: continuity of `x ↦ laxOleinikSemigroup L t u₀ x` for `t ≥ 0` and continuous `ℤⁿ`-periodic `u₀`.
2. **Lemma 7.4** (`chapter-weakkam.tex`, lines 178–192), all five properties:
   - `laxOleinikSemigroup_add`: semigroup property `T_{t+s}⁻ v = T_t⁻ (T_s⁻ v)` for `t, s ≥ 0`.
   - `laxOleinikSemigroup_mono`: monotonicity `v ≤ w → T_t⁻ v ≤ T_t⁻ w` for `t ≥ 0`.
   - `laxOleinikSemigroup_add_const`: commutation with constants `T_t⁻ (v + c) = T_t⁻ v + c` for `t ≥ 0`.
   - `laxOleinikSemigroup_tendstoUniformly_zero`: `TendstoUniformly (fun t => laxOleinikSemigroup L t v) v (𝓝[≥] 0)`.
   - `laxOleinikSemigroup_uniformContinuous_time`: uniform continuity of `t ↦ T_t⁻ v` on `[0, ∞)` in the uniform norm.
3. **Sup-norm contraction (Item 3):**
   - `laxOleinikSemigroup_iSup_abs_sub_le`: `⨆ x, |T_t⁻ v x - T_t⁻ w x| ≤ ⨆ y, |v y - w y|` for `t ≥ 0`, proved directly from monotonicity and commutation with constants.

## Proof Arguments (Lemma 7.4 Has No Proof in the Book)

The book states Lemma 7.4 without proof (citing the viscosity theory of the Cauchy problem). We proved every property directly from `cauchyValue` and `IsPeriodicTonelli`:
- **Periodicity:** Shifting the terminal point `x` by an integer vector `k` shifts every path by `k`, leaving `L(γ, γ')` and `u₀(γ(0))` unchanged.
- **Semigroup property:** Applied `cauchyValue_dpp` at split time `s ≤ t + s` and proved equality of the two `sInf` sets via the time-shift `ω₁(τ) = ω(τ + s)` and piecewise extension `ω(τ) = if τ ≤ s then 0 else ω₁(τ - s)`.
- **Monotonicity, constants, and contraction:** Direct from `le_csInf` and `cauchyValue_le_action`.
- **Uniform convergence `T_t⁻ v → v` as `t → 0⁺`:**
  1. For `Kv`-Lipschitz bounded `w`, the constant velocity `ω = 0` gives `T_t⁻ w x - w x ≤ K t`, while completing the square pointwise in `r` via `hL.quadratic_bounds` gives `(Kv) ‖ω r‖ - (K + Kv² / θ) ≤ L(γ(r), ω(r))` (using only `L¹` integrability of `ω`), yielding `-(K + Kv² / θ) t ≤ T_t⁻ w x - w x`.
  2. For general continuous `ℤⁿ`-periodic `v`, `v` is bounded and uniformly continuous on `ℝⁿ`; mollifying with `bumpKernel volume r` (`AnalysisBase.Lp.BumpKernel`) gives a globally Lipschitz bounded `w` within `ε / 3` of `v` uniformly, and the sup-norm contraction yields `|T_t⁻ v x - v x| < ε` for small `t ≥ 0`.
- **Uniform continuity in time:** For `0 ≤ s₁ ≤ s₂`, `T_{s₂}⁻ v = T_{s₁}⁻ (T_{s₂ - s₁}⁻ v)`, so sup-norm contraction gives `|T_{s₂}⁻ v x - T_{s₁}⁻ v x| ≤ sup_z |T_{s₂ - s₁}⁻ v z - v z|`, which is small when `s₂ - s₁ < δ` by uniform convergence at `0`.
- **Continuity in `x`:** At `t = 0`, `T_0⁻ u₀ = u₀`. For `t > 0` and `0 < s = dist y x < t`, the semigroup property `T_t⁻ u₀ y = T_s⁻ (T_{t-s}⁻ u₀) y` tested with the constant velocity `s⁻¹ • (y - x)` (of unit norm) gives `T_t⁻ u₀ y - T_t⁻ u₀ x ≤ (θ⁻¹ + K) s + |T_{t-s}⁻ u₀ x - T_t⁻ u₀ x|`, which tends to `0` as `y → x` by uniform continuity in time (and symmetrically for `T_t⁻ u₀ x - T_t⁻ u₀ y`).

## Reuse of Existing Library & Mathlib

- `PDEBase.Control.cauchyValue`, `cauchyValue_zero`, `cauchyValue_le_action`, `cauchyValue_dpp`, `CauchyAdmissible`, `cauchyAdmissible_zero`, `cauchyAction` (`CauchyValue.lean`).
- `PDEBase.Control.IsPeriodicTonelli`, `IsPeriodicTonelli.quadratic_bounds`, `IsPeriodicTonelli.lower_bound`, `IsPeriodicTonelli.continuous_L`, `exists_bound_of_periodic` (`PeriodicActionCompactness.lean`).
- `AnalysisBase.Domains.IsPeriodic` (`Torus.lean`).
- `AnalysisBase.Lp.bumpKernel`, `bumpKernel_contDiff`, `bumpKernel_nonneg`, `tsupport_bumpKernel`, `integral_bumpKernel`, `hasCompactSupport_bumpKernel` (`BumpKernel.lean`).

## New Definitions (Require Owner Approval)

1. `PDEBase.Control.laxOleinikSemigroup` in `lean/PDEBase/Control/LaxOleinikSemigroup.lean` (never under `Spec/`).

## Misprints Found

None found in `chapter-weakkam.tex`, lines 161–192.

## Remaining Work / Uncertainties

None.

## Verification

- `lake build PDEBase.Control.LaxOleinikSemigroup check_axioms`: passed (0 errors).
- `lake exe check_axioms PDEBase.Control.LaxOleinikSemigroup`: `check_axioms: OK (302 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23503 declarations in 1062 modules)`, `check_axioms: OK (18790 declarations)`, `coherence: 986 notes, 0 problems`).
