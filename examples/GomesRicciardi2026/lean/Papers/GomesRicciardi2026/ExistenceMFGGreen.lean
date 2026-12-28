/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryMollify
import Papers.GomesRicciardi2026.RelaxedForms

/-!
# Smooth approximation of a test of the class `C^{1,0}` (packet P12, E20)

Record: `docs/proposals/GR-EXISTENCE-MFG.md`. No new definition besides
the kernel family `mollK`.

The tests of the class `𝒞_c^{1,0}((0,T] × Ω̄)` (`TestTimeC1`) are continuous with a continuous time
derivative, but not differentiable in space; the Green formula of `IsAnisoBV` (`green_time`) is
available for `C¹` tests only. To use `eq:distribution` for the clipped source in `teo:ex_mfg`
(2150) one needs the formula for the tests of the class, which follows by mollification.

* `moll_sub_le`: `|F ⋆ ρ (z) - F (z)| ≤ η` if `|F - F(z)| ≤ η` on the support of the kernel at `z`;
* `testTimeC1_time_ibp`: `∫ φ ∂_t ξ = - ∫ φ_t ξ` for `φ ∈ TestTimeC1` and `ξ` smooth with
  compact support;
* `fderiv_moll_time`: `∂_t (φ ⋆ ρ) = φ_t ⋆ ρ`;
* `exists_c1_approx_testTimeC1`: a sequence of `C¹` tests `ψ_k` with `ψ_k → φ` and
  `∂_t ψ_k → φ_t` uniformly on every compact set.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff Pointwise

namespace GomesRicciardiChallenge

section Approx

variable {N : ℕ}

/-- The mollifying kernel of radius `1/(k+1)`. -/
def mollK (N : ℕ) (k : ℕ) : SpaceTime N → ℝ :=
  AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) (1 / ((k : ℝ) + 1))
    (by positivity)

theorem isKernel_mollK (k : ℕ) : IsKernel (mollK N k) (1 / ((k : ℝ) + 1)) :=
  isKernel_bumpKernel _ _

/-- **Mollification error at a point.** -/
theorem moll_sub_le {ρ F : SpaceTime N → ℝ} {s : ℝ} (hρ : IsKernel ρ s) (hF : Continuous F)
    {z : SpaceTime N} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ w : SpaceTime N, ‖w - z‖ ≤ s → |F w - F z| ≤ η) : |moll ρ F z - F z| ≤ η := by
  rw [moll_apply]
  have hρc : Continuous (shiftKernel ρ z) := (contDiff_shiftKernel hρ.smooth z).continuous
  have hcs : HasCompactSupport (shiftKernel ρ z) :=
    hasCompactSupport_shiftKernel hρ.tsupport_sub z
  have hI1 : Integrable (fun w => F w * ρ (z - w)) volume :=
    (hF.mul hρc).integrable_of_hasCompactSupport (hcs.mul_left (f := F))
  have hI2 : Integrable (fun w => ρ (z - w)) volume := hρc.integrable_of_hasCompactSupport hcs
  have h1 : (∫ w, ρ (z - w)) = 1 := by
    rw [integral_sub_left_eq_self (fun x => ρ x) volume z, hρ.integral_one]
  have hI3 : Integrable (fun w => (F w - F z) * ρ (z - w)) volume := by
    have := hI1.sub (hI2.const_mul (F z))
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply]; ring
  have e : (∫ w, F w * ρ (z - w)) - F z = ∫ w, (F w - F z) * ρ (z - w) := by
    have : (∫ w, (F w - F z) * ρ (z - w)) =
        (∫ w, F w * ρ (z - w)) - ∫ w, F z * ρ (z - w) := by
      rw [← integral_sub hI1 (hI2.const_mul (F z))]
      congr 1; funext w; ring
    rw [this, integral_const_mul, h1, mul_one]
  rw [e]
  have hbd : ∀ w, ‖(F w - F z) * ρ (z - w)‖ ≤ η * ρ (z - w) := by
    intro w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg _)]
    by_cases h0 : ρ (z - w) = 0
    · simp [h0]
    · have hmem : z - w ∈ tsupport ρ := subset_closure (Function.mem_support.mpr h0)
      have h2 := hρ.tsupport_sub hmem
      rw [mem_closedBall_zero_iff, norm_sub_rev] at h2
      exact mul_le_mul_of_nonneg_right (h w h2) (hρ.nonneg _)
  calc |∫ w, (F w - F z) * ρ (z - w)| = ‖∫ w, (F w - F z) * ρ (z - w)‖ := by
        rw [Real.norm_eq_abs]
    _ ≤ ∫ w, ‖(F w - F z) * ρ (z - w)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, η * ρ (z - w) := integral_mono hI3.norm (hI2.const_mul η) hbd
    _ = η := by rw [integral_const_mul, h1, mul_one]

/-- **Uniform convergence on compact sets** of the mollification of a continuous function. -/
theorem mollK_tendstoUniformlyOn {F : SpaceTime N → ℝ} (hF : Continuous F)
    {K : Set (SpaceTime N)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∈ K, |moll (mollK N k) F z - F z| ≤ ε := by
  set K1 : Set (SpaceTime N) := K + Metric.closedBall (0 : SpaceTime N) 1 with hK1
  have hK1c : IsCompact K1 := hK.add (isCompact_closedBall 0 1)
  have huc : UniformContinuousOn F K1 := hK1c.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  have ht : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds (lt_min hδ one_pos))] with k hk z hz
  have hk1 : 1 / ((k : ℝ) + 1) < δ := lt_of_lt_of_le hk (min_le_left _ _)
  have hk2 : 1 / ((k : ℝ) + 1) < 1 := lt_of_lt_of_le hk (min_le_right _ _)
  refine moll_sub_le (isKernel_mollK k) hF hε.le ?_
  intro w hw
  have hzK1 : z ∈ K1 := ⟨z, hz, 0, Metric.mem_closedBall_self zero_le_one, add_zero z⟩
  have hwK1 : w ∈ K1 := ⟨z, hz, w - z, by
    rw [mem_closedBall_zero_iff]; exact hw.trans hk2.le, add_sub_cancel z w⟩
  have := hδF w hwK1 z hzK1 (by
    rw [dist_eq_norm]; exact lt_of_le_of_lt hw hk1)
  rw [Real.dist_eq] at this
  exact this.le

/-- **Integration by parts in time** against a smooth compactly supported function:
`∫ φ ∂_t ξ = - ∫ φ_t ξ` for `φ` of the class `C^{1,0}`. -/
theorem testTimeC1_time_ibp (φ : TestTimeC1 N) {ξ : SpaceTime N → ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (hc : HasCompactSupport ξ) :
    ∫ w, φ.toFun w * fderiv ℝ ξ w (1, 0) = -∫ w, φ.dt w * ξ w := by
  have hξd : Differentiable ℝ ξ := hξ.differentiable (by simp)
  have hDc : Continuous (fun w => fderiv ℝ ξ w (1, 0)) :=
    (hξ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupD : Function.support (fun w => fderiv ℝ ξ w (1, 0)) ⊆ tsupport ξ := by
    intro w hw
    have : fderiv ℝ ξ w ≠ 0 := fun h => hw (by simp [h])
    exact support_fderiv_subset ℝ this
  have hcD : HasCompactSupport (fun w => fderiv ℝ ξ w (1, 0)) :=
    HasCompactSupport.of_support_subset_isCompact hc hsupD
  have hI1 : Integrable (fun w => φ.toFun w * fderiv ℝ ξ w (1, 0)) volume :=
    (φ.continuous.mul hDc).integrable_of_hasCompactSupport (hcD.mul_left (f := φ.toFun))
  have hI2 : Integrable (fun w => φ.dt w * ξ w) volume :=
    (φ.continuous_dt.mul hξ.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := φ.dt))
  rw [Measure.volume_eq_prod] at hI1 hI2 ⊢
  rw [integral_prod_symm _ hI1, integral_prod_symm _ hI2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (∫ t, φ.toFun (t, x) * fderiv ℝ ξ (t, x) (1, 0)) = -∫ t, φ.dt (t, x) * ξ (t, x)
  -- one-dimensional integration by parts at fixed `x`
  have hslice : HasCompactSupport (fun t : ℝ => ξ (t, x)) := by
    refine HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_fst) ?_
    intro t ht
    exact ⟨(t, x), subset_closure ht, rfl⟩
  have hcont_ξ : Continuous (fun t : ℝ => ξ (t, x)) := hξ.continuous.comp (by fun_prop)
  have hcont_D : Continuous (fun t : ℝ => fderiv ℝ ξ (t, x) (1, 0)) :=
    hDc.comp (by fun_prop)
  have hcontφ : Continuous (fun t : ℝ => φ.toFun (t, x)) := φ.continuous.comp (by fun_prop)
  have hcontdt : Continuous (fun t : ℝ => φ.dt (t, x)) := φ.continuous_dt.comp (by fun_prop)
  have hDs : HasCompactSupport (fun t : ℝ => fderiv ℝ ξ (t, x) (1, 0)) := by
    refine HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_fst) ?_
    intro t ht
    exact ⟨(t, x), hsupD (show (t, x) ∈ Function.support (fun w => fderiv ℝ ξ w (1, 0)) from ht) |>
      fun h => h, rfl⟩
  have hv : ∀ t ∈ tsupport (fun s : ℝ => φ.toFun (s, x)),
      HasDerivAt (fun s : ℝ => ξ (s, x)) (fderiv ℝ ξ (t, x) (1, 0)) t := fun t _ => by
    have h := (hξd (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact h
  have hu : ∀ t ∈ tsupport (fun s : ℝ => ξ (s, x)),
      HasDerivAt (fun s : ℝ => φ.toFun (s, x)) (φ.dt (t, x)) t := fun t _ => φ.hasDerivAt t x
  have h0 : Tendsto (fun t : ℝ => φ.toFun (t, x) * ξ (t, x)) atBot (𝓝 0) :=
    ((hslice.mul_left (f := fun t : ℝ => φ.toFun (t, x))).is_zero_at_infty).mono_left
      atBot_le_cocompact
  have h1 : Tendsto (fun t : ℝ => φ.toFun (t, x) * ξ (t, x)) atTop (𝓝 0) :=
    ((hslice.mul_left (f := fun t : ℝ => φ.toFun (t, x))).is_zero_at_infty).mono_left
      atTop_le_cocompact
  have := integral_mul_deriv_eq_deriv_mul (u := fun t : ℝ => φ.toFun (t, x))
    (v := fun t : ℝ => ξ (t, x)) (u' := fun t => φ.dt (t, x))
    (v' := fun t => fderiv ℝ ξ (t, x) (1, 0)) hu hv
    ((hcontφ.mul hcont_D).integrable_of_hasCompactSupport
      (hDs.mul_left (f := fun t : ℝ => φ.toFun (t, x))))
    ((hcontdt.mul hcont_ξ).integrable_of_hasCompactSupport
      (hslice.mul_left (f := fun t : ℝ => φ.dt (t, x)))) h0 h1
  simpa using this

/-- The time derivative of the mollification is the mollification of the time derivative. -/
theorem fderiv_moll_time (φ : TestTimeC1 N) {ρ : SpaceTime N → ℝ} {s : ℝ} (hρ : IsKernel ρ s)
    (z : SpaceTime N) : fderiv ℝ (moll ρ φ.toFun) z (1, 0) = moll ρ φ.dt z := by
  rw [fderiv_moll_apply hρ.smooth hρ.compact φ.continuous.locallyIntegrable z (1, 0),
    moll_apply]
  have h := testTimeC1_time_ibp φ (contDiff_shiftKernel hρ.smooth z)
    (hasCompactSupport_shiftKernel hρ.tsupport_sub z)
  simp only [fderiv_shiftKernel hρ.smooth z, shiftKernel, mul_neg, integral_neg, neg_inj] at h
  exact h

/-- **Smooth approximation of a test of the class `C^{1,0}`**: `C¹` tests `ψ_k` with `ψ_k → φ`
and `∂_t ψ_k → φ_t` uniformly on every compact set. -/
theorem exists_c1_approx_testTimeC1 (φ : TestTimeC1 N) :
    ∃ ψ : ℕ → TestC1 N, ∀ K : Set (SpaceTime N), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
        |(ψ k).toFun z - φ.toFun z| ≤ ε ∧ |(ψ k).timeDeriv z - φ.dt z| ≤ ε := by
  refine ⟨fun k => ⟨moll (mollK N k) φ.toFun,
    (moll_contDiff (isKernel_mollK k).smooth (isKernel_mollK k).compact
      φ.continuous.locallyIntegrable).of_le (by simp)⟩, fun K hK ε hε => ?_⟩
  filter_upwards [mollK_tendstoUniformlyOn φ.continuous hK hε,
    mollK_tendstoUniformlyOn φ.continuous_dt hK hε] with k h1 h2 z hz
  refine ⟨h1 z hz, ?_⟩
  have := h2 z hz
  rw [← fderiv_moll_time φ (isKernel_mollK k) z] at this
  exact this

end Approx

end GomesRicciardiChallenge
end
