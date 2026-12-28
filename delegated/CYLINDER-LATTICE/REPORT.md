# Report: CYLINDER-LATTICE (`CylinderLattice.lean`)

## What Was Done

1. **Proposals (`docs/proposals/CYLINDER-LATTICE.md`)**:
   - Wrote readable mathematical statements, bibliography citations (`evansgariepy2015`, Section 4.2.2, Theorem 4.4, printed p. 153 / PDF p. 169; `brezisFunctionalAnalysisSobolev2010`, Section 8.2, Corollary 8.11, printed p. 215 / PDF p. 230, and Section 9.1, Proposition 9.5, printed p. 270 / PDF p. 285), and exact Lean signatures in namespace `AnalysisBase.Sobolev` for the four required notes:
     - `Cylinder-Time-Positive-Part` (`cylinder_time_positive_part`)
     - `Cylinder-Space-Positive-Part` (`cylinder_space_positive_part`)
     - `Cylinder-Weak-Derivative-Zero-On-Zero-Set` (`cylinder_weak_derivative_zero_on_zero_set`)
     - `Cylinder-Sobolev-Max` (`cylinder_sobolev_max`)
   - All four proposed signatures use only reviewed `Spec/` definitions (`Cylinder.HasWeakTimeDeriv`, `Cylinder.HasWeakSpaceDeriv`, `Cylinder.cylinderMeasure`, `Cylinder.SobolevGraph`) and Mathlib.
   - Documented the additional public theorem `negative_part_sobolev` (whose statement uses `sliceTrace` from `CylinderTraceTheorem.lean` and matches Packet L of `GU_STAGE4_PLAN.md` for Gomes–Üçer 2026, lines 1728–1731).

2. **Formal Proofs (`lean/AnalysisBase/Sobolev/CylinderLattice.lean`)**:
   - **`hasWeakTimeDeriv_comp_smooth_zero`**: Proved the smooth chain rule for weak time derivatives on `(0, T) × 𝕋^d` without assuming any spatial regularity. For `T ≤ 0`, `cylinderMeasure d T = 0` makes the identity immediate; for `0 < T`, replaced `f` a.e. by its canonical representative `canonicalRep T f g`, which is absolutely continuous on `[0, T]` for a.e. `x ∈ 𝕋^d`, composed with a Lipschitz `C^∞` function `F` satisfying `F 0 = 0`, and integrated by parts in time on `[0, T]` using `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`.
   - **`hasWeakSpaceDeriv_comp_smooth_zero`**: Proved the smooth chain rule for weak spatial derivatives on `(0, T) × 𝕋^d` without assuming any time regularity. Constructed the Bochner spatial convolution `cylAverage` on `CylinderLp d T 1` via `Lp.compMeasurePreserving`, showed its a.e. agreement with slicewise torus convolution `smoothConvolution`, applied the slicewise smooth chain rule and integration by parts on `𝕋^d` (`composeTest` and `periodic_cell_integration_by_parts_c1` from `TorusLattice.lean`), and passed to the `L^1` limit along the approximate identity `torusSmoothKernel d n`.
   - **`cylinder_time_positive_part` & `cylinder_space_positive_part`**: Approximated `t ↦ max(t, 0)` by the `C^∞` family `t ↦ t * Real.smoothTransition ((n + 1) * t)` with uniformly bounded derivative converging pointwise to `1_{(0, ∞)}`, deduced the positive-part weak derivative formulas (`hasWeakTimeDeriv_posPart` and `hasWeakSpaceDeriv_posPart`) by dominated convergence in `L^1`, and obtained the formulas for `f⁻ = max(-f, 0)` and `|f| = f⁺ + f⁻`.
   - **`cylinder_weak_derivative_zero_on_zero_set`**: Deduced a.e. vanishing of weak time and spatial derivatives on `{z | f z = 0}` from uniqueness of weak derivatives (`HasWeakTimeDeriv.unique`, `HasWeakSpaceDeriv.unique`) applied to `f = f⁺ - f⁻`.
   - **`cylinderSobolevPosPart` & `cylinder_sobolev_max`**: Constructed the positive-part map on `Cylinder.SobolevGraph d T p` for all `1 ≤ p ≤ ∞` (`[Fact (1 ≤ p)]`) and proved the pointwise maximum formula via `max(u, v) = u + (v - u)⁺`.
   - **`sliceTrace_comp_continuous` & `negative_part_sobolev`**: Proved that if `v.1 none =ᵐ Φ ∘ u.1 none` for continuous `Φ : ℝ → ℝ`, then `sliceTrace hT p hs v =ᵐ Φ ∘ sliceTrace hT p hs u` at every `s ∈ Icc 0 T` (`0 < T`) by continuity of `canonicalRep` on `[0, T]` and density of `Ioo 0 T` in `Icc 0 T`, and combined this with `cylinderSobolevPosPart (-u)` to prove `negative_part_sobolev`.

## Uncertainties and Surprises

- **No cross-regularity needed**: Because `HasWeakTimeDeriv` and `HasWeakSpaceDeriv` are defined on `L^1((0, T) × 𝕋^d)` independently of each other, the time and spatial Stampacchia theorems hold without assuming spatial derivatives in the time theorem or time derivatives in the spatial theorem.
- **Line count and hygiene**: `lean/AnalysisBase/Sobolev/CylinderLattice.lean` is 999 lines (under the 1,000-line limit), with all helper declarations marked `private`, zero `sorry`s, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) verified by `check_axioms` and `mfg.py check`.
