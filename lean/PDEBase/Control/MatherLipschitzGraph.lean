/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.MatherSecondDifference
import PDEBase.HamiltonJacobi.ConvexSolutions

/-!
# The Lipschitz graph theorem on the projected Mather set (Theorem 7.16)

Helper file for `PDEBase.Control.MatherMeasures`: formalizes Theorem 7.16 (`thm: Lipschitz graph
thm 2`, `chapter-weakkam.tex`, lines 577–591, proof lines 594–651) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*: there exists `C` depending only on `L` such
that every continuous periodic cell solution `u` is differentiable at every point `x` of
`projectedMatherSet L`, with
1. `|u(y) - u(x) - ⟪Du(x), y - x⟫| ≤ C |y - x|²` for all `y ∈ ℝⁿ`;
2. `‖Du(x) - Du(y)‖ ≤ C ‖x - y‖` for all `x, y ∈ projectedMatherSet L`.

## Proof outline

1. Differentiability and `Du(x) = D_vL(x, v)` come from
   `differentiableAt_and_gradient_eq_DvL_of_mem_matherSet`.
2. For part (i) with `h = y - x`, when `‖h‖ ≥ 1` the uniform Lipschitz constant `K` from
   `exists_uniform_lipschitz_cellSolution` gives `|u y - u x - ⟪Du x, h⟫| ≤ 2 K ‖h‖ ≤ 2 K ‖h‖²`.
   When `‖h‖ < 1`, comparing `action_inequality_Icc` along `x(s) + (1 + s) h` on `[-1, 0]` and
   `x(s) + (1 - s) h` on `[0, 1]` against calibration of `x(s)`, expanding `L` to first order via
   `exists_taylor_bound_L`, and integrating by parts using the Euler–Lagrange equation
   `d/ds D_vL(x(s), x'(s)) = D_xL(x(s), x'(s))` yields `|u y - u x - ⟪Du x, h⟫| ≤ (M₂ / 2) ‖h‖²`
   (reading line 597 with `h ∈ ℝⁿ` rather than `𝕋ⁿ`, misprint row 77 of `Tran2021.md`).
3. Part (ii) applies part (i) to `(x, z)`, `(y, z)`, and `(x, y)` with
   `z = y - (‖x - y‖ / ‖Du x - Du y‖) (Du x - Du y)`.

## Main declarations

* `PDEBase.Control.lipschitzGraph_projectedMatherSet_aux`: Theorem 7.16.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology intervalIntegral

open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

open AnalysisBase.Domains PDEBase.HamiltonJacobi

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- **Theorem 7.16, the Lipschitz graph theorem** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `thm: Lipschitz graph thm 2`, `chapter-weakkam.tex`, lines 577–591):
differentiability, uniform quadratic Taylor bound from `projectedMatherSet L`, and Lipschitz
continuity of `Du` on `projectedMatherSet L`, with a constant depending only on `L`. -/
theorem lipschitzGraph_projectedMatherSet_aux (hL : IsPeriodicTonelli L θ) :
    ∃ C : ℝ, ∀ (c : ℝ) (u : Euc n → ℝ), Continuous u → IsPeriodic u →
      IsCellSolution (hamOfTonelli L) 0 c u →
        (∀ x ∈ projectedMatherSet L, DifferentiableAt ℝ u x ∧
          ∀ y : Euc n,
            |u y - u x - inner ℝ (gradient u x) (y - x)| ≤ C * ‖y - x‖ ^ 2) ∧
        ∀ x ∈ projectedMatherSet L, ∀ y ∈ projectedMatherSet L,
          ‖gradient u x - gradient u y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := exists_uniform_lipschitz_cellSolution hL
  obtain ⟨R₀, hR₀_nonneg, hR₀⟩ := exists_speed_bound_matherSet hL
  obtain ⟨M₂, hM₂_nonneg, htay⟩ := exists_taylor_bound_L hL hR₀_nonneg
  let C₁ : ℝ := max (2 * (K : ℝ)) (M₂ / 2)
  have hC₁_nonneg : 0 ≤ C₁ := le_trans (by positivity) (le_max_left _ _)
  let C : ℝ := 6 * C₁
  refine ⟨C, fun c u hu_cont hu_per hu => ?_⟩
  have hu_lip : LipschitzWith K u := hK c u hu_cont hu_per hu
  have hu_sub : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c :=
    ⟨⟨K, hu_lip⟩, hu_per, by simpa only [zero_add] using hu.1⟩
  have hpart1 : ∀ x ∈ projectedMatherSet L, DifferentiableAt ℝ u x ∧
      ∀ y : Euc n, |u y - u x - inner ℝ (gradient u x) (y - x)| ≤ C₁ * ‖y - x‖ ^ 2 := by
    intro x hx
    obtain ⟨⟨x', v⟩, hzv, hxx'⟩ := hx
    dsimp only at hxx'
    rw [hxx'] at hzv
    let z : Euc n × Euc n := (x, v)
    obtain ⟨hdiff, hgrad⟩ :=
      differentiableAt_and_gradient_eq_DvL_of_mem_matherSet hL hu_cont hu_per hu hzv
    dsimp only at hdiff hgrad
    refine ⟨hdiff, fun y => ?_⟩
    let h : Euc n := y - x
    change |u y - u x - inner ℝ (gradient u x) h| ≤ C₁ * ‖h‖ ^ 2
    by_cases hh : 1 ≤ ‖h‖
    · have hlip_u : |u y - u x| ≤ (K : ℝ) * ‖h‖ := by
        simpa [Real.dist_eq, dist_eq_norm, h] using hu_lip.dist_le_mul y x
      have hgrad_le : ‖gradient u x‖ ≤ (K : ℝ) := norm_gradient_le_of_lipschitzWith hu_lip x
      have hinn_le : |inner ℝ (gradient u x) h| ≤ (K : ℝ) * ‖h‖ := by
        calc |inner ℝ (gradient u x) h| ≤ ‖gradient u x‖ * ‖h‖ := abs_real_inner_le_norm _ _
          _ ≤ (K : ℝ) * ‖h‖ := by gcongr
      have hsq : ‖h‖ ≤ ‖h‖ ^ 2 := by nlinarith
      calc |u y - u x - inner ℝ (gradient u x) h|
          ≤ |u y - u x| + |inner ℝ (gradient u x) h| := abs_sub _ _
        _ ≤ (K : ℝ) * ‖h‖ + (K : ℝ) * ‖h‖ := add_le_add hlip_u hinn_le
        _ = (2 * (K : ℝ)) * ‖h‖ := by ring
        _ ≤ (2 * (K : ℝ)) * ‖h‖ ^ 2 := by gcongr
        _ ≤ C₁ * ‖h‖ ^ 2 := by gcongr; exact le_max_left _ _
    · have hh_lt : ‖h‖ < 1 := not_le.1 hh
      have hh_le : ‖h‖ ≤ 1 := hh_lt.le
      obtain ⟨γ, ⟨hγ, hγ0, hγd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL z
      have hflow_eq : ∀ s, eulerLagrangeFlow L s z = (γ s, deriv γ s) :=
        eulerLagrangeFlow_eq hL hγ hγ0 hγd0
      have hspeed : ∀ s : ℝ, ‖deriv γ s‖ ≤ R₀ := fun s => by
        have hs := hR₀ z hzv s
        rwa [hflow_eq s] at hs
      have hP_cont : Continuous (fun s => DvL L (γ s) (deriv γ s)) :=
        continuous_iff_continuousAt.2 fun s => (hγ.2 s).continuousAt
      have hDx_cont : Continuous (fun s => DxL L (γ s) (deriv γ s)) := by
        have h1 := (hL.contDiff.continuous_fderiv (by norm_num) |>.comp
          (hγ.1.continuous.prodMk (hγ.1.continuous_deriv le_rfl)))
        have hDx_eq : ∀ s, DxL L (γ s) (deriv γ s) =
            (InnerProductSpace.toDual ℝ (Euc n)).symm
              ((fderiv ℝ (Function.uncurry L) (γ s, deriv γ s)).comp
                ((ContinuousLinearMap.id ℝ (Euc n)).prod (0 : Euc n →L[ℝ] Euc n))) := fun s => by
          have hf : fderiv ℝ (fun y : Euc n => L y (deriv γ s)) (γ s) =
              (fderiv ℝ (Function.uncurry L) (γ s, deriv γ s)).comp
                ((ContinuousLinearMap.id ℝ (Euc n)).prod (0 : Euc n →L[ℝ] Euc n)) := by
            ext v
            change fderiv ℝ (fun y : Euc n => L y (deriv γ s)) (γ s) v =
              fderiv ℝ (Function.uncurry L) (γ s, deriv γ s) (v, 0)
            rw [fderiv_uncurry_L hL, inner_zero_right, add_zero]
            unfold DxL
            rw [inner_gradient_left]
          unfold DxL gradient
          rw [hf]
        simp_rw [hDx_eq]
        exact (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp
          (h1.clm_comp continuous_const)
      have hw_int : ∀ (w : ℝ → ℝ) (w' : ℝ), Continuous w → ∀ a b : ℝ,
          IntervalIntegrable (fun s =>
            inner ℝ (DxL L (γ s) (deriv γ s)) (w s • h) +
            inner ℝ (DvL L (γ s) (deriv γ s)) (w' • h)) volume a b := fun w w' hw a b =>
        (((hDx_cont.inner (hw.smul continuous_const)).add
          (hP_cont.inner continuous_const))).intervalIntegrable a b
      have h_ibp : ∀ (w : ℝ → ℝ) (w' : ℝ), (∀ s, HasDerivAt w w' s) →
          ∀ (a b : ℝ), a ≤ b →
          ∫ s in a..b, (inner ℝ (DxL L (γ s) (deriv γ s)) (w s • h) +
            inner ℝ (DvL L (γ s) (deriv γ s)) (w' • h)) =
          w b * inner ℝ (DvL L (γ b) (deriv γ b)) h -
            w a * inner ℝ (DvL L (γ a) (deriv γ a)) h := by
        intro w w' hw a b hab
        let P : ℝ → Euc n := fun s => DvL L (γ s) (deriv γ s)
        let Ψ : ℝ → ℝ := fun s => w s * inner ℝ (P s) h
        have hΨ_deriv : ∀ s : ℝ, HasDerivAt Ψ
            (w' * inner ℝ (P s) h + w s * inner ℝ (DxL L (γ s) (deriv γ s)) h) s := by
          intro s
          have hP : HasDerivAt P (DxL L (γ s) (deriv γ s)) s := hγ.2 s
          have hinn : HasDerivAt (fun r => inner ℝ (P r) h)
              (inner ℝ (DxL L (γ s) (deriv γ s)) h) s := by
            have := hP.inner ℝ (hasDerivAt_const s h)
            simpa using this
          exact (hw s).mul hinn
        have hΨ_cont : Continuous (fun s =>
            w' * inner ℝ (P s) h + w s * inner ℝ (DxL L (γ s) (deriv γ s)) h) := by
          have hw_cont : Continuous w := continuous_iff_continuousAt.2 fun s =>
            (hw s).continuousAt
          exact (continuous_const.mul (hP_cont.inner continuous_const)).add
            (hw_cont.mul (hDx_cont.inner continuous_const))
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hΨ_deriv s) (hΨ_cont.intervalIntegrable a b)
        rw [← hint]
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [inner_smul_right, inner_smul_right]
        ring
      -- Upper bound via `[-1, 0]` and `γ s + (1 + s) • h`
      have h_up : u y - u x - inner ℝ (gradient u x) h ≤ (M₂ / 2) * ‖h‖ ^ 2 := by
        let γp : ℝ → Euc n := fun s => γ s + (1 + s) • h
        have hlin : ContDiff ℝ 1 (fun s : ℝ => (1 + s) • h) :=
          (contDiff_const.add contDiff_id).smul contDiff_const
        have hact := action_inequality_Icc hL hu_sub (by norm_num : (-1 : ℝ) ≤ 0)
          (hγ.1.add hlin).contDiffOn
        have hcal := isCalibrated_matherSet_aux hL hu_cont hu_per hu hzv
          (by norm_num : (-1 : ℝ) ≤ 0)
        have hcal_eq : u x - u (γ (-1)) = ∫ s in (-1 : ℝ)..0, (L (γ s) (deriv γ s) + c) := by
          simpa [hflow_eq, hγ0, z] using hcal
        have hp0 : γp 0 = y := by simp [γp, hγ0, z, h]
        have hp1 : γp (-1) = γ (-1) := by simp [γp]
        have hd_p : ∀ s ∈ uIcc (-1 : ℝ) 0, derivWithin γp (Icc (-1) 0) s = deriv γ s + h := by
          intro s hs
          have hd_lin : HasDerivAt (fun r : ℝ => (1 + r) • h) h s := by
            have := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).smul_const h
            simpa using this.congr_deriv (by simp : (0 + 1 : ℝ) • h = h)
          have hd_tot : HasDerivAt γp (deriv γ s + h) s :=
            (hγ.1.differentiable one_ne_zero s).hasDerivAt.add hd_lin
          exact hd_tot.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) _
              (by simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using hs))
        have hIp : (∫ s in (-1 : ℝ)..0, (L (γp s) (derivWithin γp (Icc (-1) 0) s) + c)) =
            ∫ s in (-1 : ℝ)..0, (L (γ s + (1 + s) • h) (deriv γ s + h) + c) :=
          intervalIntegral.integral_congr fun s hs => by rw [hd_p s hs]
        change u (γp 0) - u (γp (-1)) ≤
          ∫ s in (-1 : ℝ)..0, (L (γp s) (derivWithin γp (Icc (-1) 0) s) + c) at hact
        rw [hp0, hp1, hIp] at hact
        have hint_p : IntervalIntegrable
            (fun s => L (γ s + (1 + s) • h) (deriv γ s + h) + c) volume (-1) 0 :=
          ((hL.contDiff.continuous.comp ((hγ.1.continuous.add hlin.continuous).prodMk
            ((hγ.1.continuous_deriv le_rfl).add continuous_const))).add
              continuous_const).intervalIntegrable (-1) 0
        have hint_0 : IntervalIntegrable (fun s => L (γ s) (deriv γ s) + c) volume (-1) 0 :=
          ((hL.contDiff.continuous.comp (hγ.1.continuous.prodMk
            (hγ.1.continuous_deriv le_rfl))).add continuous_const).intervalIntegrable (-1) 0
        have h_int_diff : u y - u x ≤
            ∫ s in (-1 : ℝ)..0, (L (γ s + (1 + s) • h) (deriv γ s + h) -
              L (γ s) (deriv γ s)) := by
          have := sub_le_sub hact (le_of_eq hcal_eq.symm)
          rw [← intervalIntegral.integral_sub hint_p hint_0] at this
          calc u y - u x = (u y - u (γ (-1))) - (u x - u (γ (-1))) := by ring
            _ ≤ ∫ s in (-1 : ℝ)..0,
                ((L (γ s + (1 + s) • h) (deriv γ s + h) + c) -
                  (L (γ s) (deriv γ s) + c)) := this
            _ = ∫ s in (-1 : ℝ)..0,
                (L (γ s + (1 + s) • h) (deriv γ s + h) - L (γ s) (deriv γ s)) :=
                intervalIntegral.integral_congr fun s _ => by ring
        have h_tay_int : ∫ s in (-1 : ℝ)..0, (L (γ s + (1 + s) • h) (deriv γ s + h) -
              L (γ s) (deriv γ s)) ≤
            ∫ s in (-1 : ℝ)..0, (inner ℝ (DxL L (γ s) (deriv γ s)) ((1 + s) • h) +
              inner ℝ (DvL L (γ s) (deriv γ s)) ((1 : ℝ) • h) + (M₂ / 2) * ‖h‖ ^ 2) := by
          refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0)
            ((hint_p.sub hint_0).congr fun s _ => by ring)
            ((hw_int (fun s => 1 + s) 1 (continuous_const.add continuous_id) (-1) 0).add
              intervalIntegrable_const)
            fun s hs => ?_
          · have ht := (abs_le.1 (htay (γ s) (deriv γ s) ((1 + s) • h) h (hspeed s) hh_le)).2
            have hmax : max ‖(1 + s) • h‖ ‖h‖ = ‖h‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
              exact max_eq_right (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.2]))
            rw [hmax] at ht
            simp only [one_smul]
            linarith
        have h_ibp_up := h_ibp (fun s => 1 + s) 1
          (fun s => ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).congr_deriv (zero_add 1))
          (-1) 0 (by norm_num)
        simp only [add_zero, add_neg_cancel, zero_mul, one_mul, sub_zero, hγ0,
          hγd0, z] at h_ibp_up
        have hsplit_up : (∫ s in (-1 : ℝ)..0, (inner ℝ (DxL L (γ s) (deriv γ s)) ((1 + s) • h) +
            inner ℝ (DvL L (γ s) (deriv γ s)) ((1 : ℝ) • h) + (M₂ / 2) * ‖h‖ ^ 2)) =
            inner ℝ (DvL L x v) h + (M₂ / 2) * ‖h‖ ^ 2 := by
          rw [intervalIntegral.integral_add
            (hw_int (fun s => 1 + s) 1 (continuous_const.add continuous_id) (-1) 0)
            intervalIntegrable_const, h_ibp_up]
          simp [intervalIntegral.integral_const]
        rw [← hgrad] at hsplit_up
        linarith [h_int_diff, h_tay_int, hsplit_up]
      have h_low : -((M₂ / 2) * ‖h‖ ^ 2) ≤ u y - u x - inner ℝ (gradient u x) h := by
        let γm : ℝ → Euc n := fun s => γ s + (1 - s) • h
        have hlin : ContDiff ℝ 1 (fun s : ℝ => (1 - s) • h) :=
          (contDiff_const.sub contDiff_id).smul contDiff_const
        have hact := action_inequality_Icc hL hu_sub zero_le_one
          (hγ.1.add hlin).contDiffOn
        have hcal := isCalibrated_matherSet_aux hL hu_cont hu_per hu hzv zero_le_one
        have hcal_eq : u (γ 1) - u x = ∫ s in (0 : ℝ)..1, (L (γ s) (deriv γ s) + c) := by
          simpa [hflow_eq, hγ0, z] using hcal
        have hm0 : γm 0 = y := by simp [γm, hγ0, z, h]
        have hm1 : γm 1 = γ 1 := by simp [γm]
        have hd_m : ∀ s ∈ uIcc (0 : ℝ) 1,
            derivWithin γm (Icc 0 1) s = deriv γ s + (-1 : ℝ) • h := by
          intro s hs
          have hd_lin : HasDerivAt (fun r : ℝ => (1 - r) • h) ((-1 : ℝ) • h) s :=
            ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const h |>.congr_deriv
              (by simp)
          have hd_tot : HasDerivAt γm (deriv γ s + (-1 : ℝ) • h) s :=
            (hγ.1.differentiable one_ne_zero s).hasDerivAt.add hd_lin
          exact hd_tot.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc zero_lt_one _ (by simpa [uIcc_of_le zero_le_one] using hs))
        have hIm : (∫ s in (0 : ℝ)..1, (L (γm s) (derivWithin γm (Icc 0 1) s) + c)) =
            ∫ s in (0 : ℝ)..1, (L (γ s + (1 - s) • h) (deriv γ s + (-1 : ℝ) • h) + c) :=
          intervalIntegral.integral_congr fun s hs => by rw [hd_m s hs]
        change u (γm 1) - u (γm 0) ≤
          ∫ s in (0 : ℝ)..1, (L (γm s) (derivWithin γm (Icc 0 1) s) + c) at hact
        rw [hm0, hm1, hIm] at hact
        have hint_m : IntervalIntegrable
            (fun s => L (γ s + (1 - s) • h) (deriv γ s + (-1 : ℝ) • h) + c) volume 0 1 :=
          ((hL.contDiff.continuous.comp ((hγ.1.continuous.add hlin.continuous).prodMk
            ((hγ.1.continuous_deriv le_rfl).add continuous_const))).add
              continuous_const).intervalIntegrable 0 1
        have hint_0 : IntervalIntegrable (fun s => L (γ s) (deriv γ s) + c) volume 0 1 :=
          ((hL.contDiff.continuous.comp (hγ.1.continuous.prodMk
            (hγ.1.continuous_deriv le_rfl))).add continuous_const).intervalIntegrable 0 1
        have h_int_diff : u x - u y ≤
            ∫ s in (0 : ℝ)..1, (L (γ s + (1 - s) • h) (deriv γ s + (-1 : ℝ) • h) -
              L (γ s) (deriv γ s)) := by
          have := sub_le_sub hact (le_of_eq hcal_eq.symm)
          rw [← intervalIntegral.integral_sub hint_m hint_0] at this
          calc u x - u y = (u (γ 1) - u y) - (u (γ 1) - u x) := by ring
            _ ≤ ∫ s in (0 : ℝ)..1,
                ((L (γ s + (1 - s) • h) (deriv γ s + (-1 : ℝ) • h) + c) -
                  (L (γ s) (deriv γ s) + c)) := this
            _ = ∫ s in (0 : ℝ)..1,
                (L (γ s + (1 - s) • h) (deriv γ s + (-1 : ℝ) • h) - L (γ s) (deriv γ s)) :=
                intervalIntegral.integral_congr fun s _ => by ring
        have h_tay_int : ∫ s in (0 : ℝ)..1, (L (γ s + (1 - s) • h) (deriv γ s + (-1 : ℝ) • h) -
              L (γ s) (deriv γ s)) ≤
            ∫ s in (0 : ℝ)..1, (inner ℝ (DxL L (γ s) (deriv γ s)) ((1 - s) • h) +
              inner ℝ (DvL L (γ s) (deriv γ s)) ((-1 : ℝ) • h) + (M₂ / 2) * ‖h‖ ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((hint_m.sub hint_0).congr fun s _ => by ring)
            ((hw_int (fun s => 1 - s) (-1) (continuous_const.sub continuous_id) 0 1).add
              intervalIntegrable_const)
            fun s hs => ?_
          · have hnorm_neg : ‖(-1 : ℝ) • h‖ ≤ 1 := by simpa [norm_smul] using hh_le
            have ht := (abs_le.1 (htay (γ s) (deriv γ s) ((1 - s) • h) ((-1 : ℝ) • h)
              (hspeed s) hnorm_neg)).2
            have hmax : max ‖(1 - s) • h‖ ‖(-1 : ℝ) • h‖ = ‖h‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith [hs.2]), abs_neg, abs_one, one_mul]
              exact max_eq_right (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1]))
            rw [hmax] at ht
            linarith
        have h_ibp_low := h_ibp (fun s => 1 - s) (-1)
          (fun s => ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (zero_sub 1))
          0 1 zero_le_one
        simp only [sub_self, zero_mul, sub_zero, one_mul, zero_sub, hγ0, hγd0, z] at h_ibp_low
        have hsplit_low : (∫ s in (0 : ℝ)..1, (inner ℝ (DxL L (γ s) (deriv γ s)) ((1 - s) • h) +
            inner ℝ (DvL L (γ s) (deriv γ s)) ((-1 : ℝ) • h) + (M₂ / 2) * ‖h‖ ^ 2)) =
            -inner ℝ (DvL L x v) h + (M₂ / 2) * ‖h‖ ^ 2 := by
          rw [intervalIntegral.integral_add
            (hw_int (fun s => 1 - s) (-1) (continuous_const.sub continuous_id) 0 1)
            intervalIntegrable_const, h_ibp_low]
          simp [intervalIntegral.integral_const]
        rw [← hgrad] at hsplit_low
        linarith [h_int_diff, h_tay_int, hsplit_low]
      exact (abs_le.2 ⟨h_low, h_up⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  refine ⟨fun x hx => ⟨(hpart1 x hx).1, fun y => (hpart1 x hx).2 y |>.trans
      (mul_le_mul_of_nonneg_right (by linarith : C₁ ≤ C) (sq_nonneg _))⟩, fun x hx y hy => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp
  by_cases hgrad : gradient u x = gradient u y
  · rw [hgrad, sub_self, norm_zero]
    exact mul_nonneg (by positivity : (0 : ℝ) ≤ C) (norm_nonneg _)
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  let d : Euc n := gradient u x - gradient u y
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hgrad)
  let z : Euc n := y - (‖x - y‖ / ‖d‖) • d
  have hyz : y - z = (‖x - y‖ / ‖d‖) • d := by simp [z]
  have hnorm_yz : ‖z - y‖ = ‖x - y‖ := by
    rw [norm_sub_rev, hyz, norm_smul, Real.norm_of_nonneg (div_nonneg hxy_pos.le hd_pos.le),
      div_mul_cancel₀ _ hd_pos.ne']
  have hnorm_zx : ‖z - x‖ ≤ 2 * ‖x - y‖ := by
    calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by rw [show z - x = (z - y) + (y - x) by abel]
      _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖x - y‖ := by rw [hnorm_yz, norm_sub_rev]
      _ = 2 * ‖x - y‖ := by ring
  have h1 := (hpart1 x hx).2 z
  have h2 := (hpart1 x hx).2 y
  have h3 := (hpart1 y hy).2 z
  have h1' : |u z - u x - inner ℝ (gradient u x) (z - x)| ≤ 4 * C₁ * ‖x - y‖ ^ 2 := by
    calc |u z - u x - inner ℝ (gradient u x) (z - x)|
        ≤ C₁ * ‖z - x‖ ^ 2 := h1
      _ ≤ C₁ * (2 * ‖x - y‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (z - x)]) hnorm_zx)
            hC₁_nonneg
      _ = 4 * C₁ * ‖x - y‖ ^ 2 := by ring
  have h2' : |u y - u x - inner ℝ (gradient u x) (y - x)| ≤ C₁ * ‖x - y‖ ^ 2 := by
    simpa [norm_sub_rev] using h2
  have h3' : |u z - u y - inner ℝ (gradient u y) (z - y)| ≤ C₁ * ‖x - y‖ ^ 2 := by
    simpa [hnorm_yz] using h3
  have hcomb : inner ℝ d (y - z) =
      (u z - u x - inner ℝ (gradient u x) (z - x)) -
        (u y - u x - inner ℝ (gradient u x) (y - x)) -
        (u z - u y - inner ℝ (gradient u y) (z - y)) := by
    have hv1 : y - z = (y - x) - (z - x) := by abel
    have hv2 : z - y = -(y - z) := by abel
    rw [inner_sub_left, hv2, inner_neg_right, hv1, inner_sub_right]
    ring
  have hinn : inner ℝ d (y - z) = ‖x - y‖ * ‖d‖ := by
    rw [hyz, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hd_pos.ne']
  have hle_prod : ‖x - y‖ * ‖d‖ ≤ C * ‖x - y‖ ^ 2 := by
    calc ‖x - y‖ * ‖d‖ = inner ℝ d (y - z) := hinn.symm
      _ ≤ |inner ℝ d (y - z)| := le_abs_self _
      _ ≤ |u z - u x - inner ℝ (gradient u x) (z - x)| +
            |u y - u x - inner ℝ (gradient u x) (y - x)| +
            |u z - u y - inner ℝ (gradient u y) (z - y)| := by
          rw [hcomb]
          calc |((u z - u x - inner ℝ (gradient u x) (z - x)) -
                  (u y - u x - inner ℝ (gradient u x) (y - x))) -
                  (u z - u y - inner ℝ (gradient u y) (z - y))|
              ≤ |(u z - u x - inner ℝ (gradient u x) (z - x)) -
                    (u y - u x - inner ℝ (gradient u x) (y - x))| +
                  |u z - u y - inner ℝ (gradient u y) (z - y)| := abs_sub _ _
            _ ≤ |u z - u x - inner ℝ (gradient u x) (z - x)| +
                  |u y - u x - inner ℝ (gradient u x) (y - x)| +
                  |u z - u y - inner ℝ (gradient u y) (z - y)| := by
                gcongr
                exact abs_sub _ _
      _ ≤ 4 * C₁ * ‖x - y‖ ^ 2 + C₁ * ‖x - y‖ ^ 2 + C₁ * ‖x - y‖ ^ 2 :=
          add_le_add (add_le_add h1' h2') h3'
      _ = C * ‖x - y‖ ^ 2 := by simp [C]; ring
  rw [sq, ← mul_assoc] at hle_prod
  have hle' : ‖x - y‖ * ‖d‖ ≤ ‖x - y‖ * (C * ‖x - y‖) := by
    linarith [hle_prod]
  exact le_of_mul_le_mul_left hle' hxy_pos

end PDEBase.Control

end
