/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.TerminalExtension
import AnalysisBase.BoundedVariation.CylinderTimeGreen

/-!
# The time derivative of the half mollification of a function of bounded variation

For `u` with `HasAnisotropicBV T u g τ` and averaged traces `a`, `b`, and the terminal value `u_T`,
the time derivative of the half mollification of the extension `υ*` (`extendTerminal`) at a point
`z` with `z.1 > 0` is
`∫ φ_z dτ + ∫_𝕋 (u_T - b) φ_z(T, ·)`, `φ_z = kernelTest K z`
(`main.tex` 2392–2399: `(υ*)_t = τ + (u_T - b) δ_T ⊗ dx`).
Since `τ^s ≥ 0` and `u_T ≥ b`, this gives the bound `eq:upsilon_t.singular.removed`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Domains.Periodization AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The slice `x ↦ H (t, section x)` of a continuous function is bounded. -/
theorem exists_bound_slice {H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hH : Continuous H) (t : ℝ) :
    ∃ C : ℝ, ∀ x : UnitAddTorus (Fin d), |H (t, torusSection d x)| ≤ C := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) => H (t, y) :=
    hH.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) d).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  have hs : torusSection d x ∈ cell d := fun i => torusSection_mem_cell d x i
  have := hC (torusSection d x) (by simpa using norm_le_of_mem_cell hs)
  simpa using this

/-- **The time derivative of the extension, tested against a periodic `C¹` function that
vanishes for large times.** -/
theorem integral_extend_timeDeriv {T b : ℝ} (hT : 0 < T) (hTb : T < b)
    {u : ℝ × UnitAddTorus (Fin d) → ℝ} (hu : Integrable u (cylinderMeasure d T))
    {uT : UnitAddTorus (Fin d) → ℝ} (huT : Integrable uT (torusMeasure d))
    (φ : C1PeriodicTest d) (hφ : ∀ p, b ≤ p.1 → φ p = 0) :
    ∫ q, extendTerminal T u uT q * φ.timeDeriv q ∂cylinderMeasure d b =
      (∫ q, u q * φ.timeDeriv q ∂cylinderMeasure d T) -
        ∫ x, uT x * φ.toCylinder (T, x) ∂torusMeasure d := by
  set f := extendTerminal T u uT with hf
  obtain ⟨C, hC⟩ := exists_ae_bound_of_memLp_top (φ.timeDeriv_memLp_top b)
  have hmeas := (φ.timeDeriv_memLp_top b).aestronglyMeasurable
  have hfi : Integrable f (cylinderMeasure d b) := integrable_extendTerminal hT hu huT b
  have hF : Integrable (fun q => f q * φ.timeDeriv q) (cylinderMeasure d b) :=
    hfi.mul_bdd hmeas hC
  obtain ⟨CT, hCT⟩ := exists_ae_bound_of_memLp_top (φ.timeDeriv_memLp_top T)
  have huF : Integrable (fun q => u q * φ.timeDeriv q) (cylinderMeasure d T) :=
    hu.mul_bdd (φ.timeDeriv_memLp_top T).aestronglyMeasurable hCT
  rw [cylinder_fubini hF]
  set g : ℝ → ℝ := fun t => ∫ x, f (t, x) * φ.timeDeriv (t, x) ∂torusMeasure d with hg
  have hgint : IntegrableOn g (Ioo 0 b) := hF.integral_prod_left
  have hg1 : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact hgint.mono_set (Ioc_subset_Ioo_right hTb)
  have hg2 : IntervalIntegrable g volume T b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hTb.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hgint.mono_set (Ioo_subset_Ioo_left hT.le)
  have hb0 : (0 : ℝ) ≤ b := (hT.trans hTb).le
  have hsplit : ∫ t in Ioo 0 b, g t = (∫ t in Ioo 0 T, g t) + ∫ t in Ioo T b, g t := by
    have h1 : ∫ t in Ioo 0 b, g t = ∫ t in (0 : ℝ)..b, g t := by
      rw [intervalIntegral.integral_of_le hb0, integral_Ioc_eq_integral_Ioo]
    have h2 : ∫ t in Ioo 0 T, g t = ∫ t in (0 : ℝ)..T, g t := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    have h3 : ∫ t in Ioo T b, g t = ∫ t in T..b, g t := by
      rw [intervalIntegral.integral_of_le hTb.le, integral_Ioc_eq_integral_Ioo]
    rw [h1, h2, h3, intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
  have hA : ∫ t in Ioo 0 T, g t = ∫ q, u q * φ.timeDeriv q ∂cylinderMeasure d T := by
    rw [cylinder_fubini huF]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [hg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [hf, extendTerminal_of_mem ht.1 ht.2]
  have hmono : (volume.restrict (Ioo T b)).prod (torusMeasure d) ≤ cylinderMeasure d b :=
    Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hT.le) le_rfl) le_rfl
  have hint : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => uT z.2 * φ.timeDeriv z)
      ((volume.restrict (Ioo T b)).prod (torusMeasure d)) := by
    have h1 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => (1 : ℝ) * uT z.2)
        ((volume.restrict (Ioo T b)).prod (torusMeasure d)) :=
      Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (g := uT) (integrable_const (1 : ℝ)) huT
    simp only [one_mul] at h1
    exact h1.mul_bdd (hmeas.mono_measure hmono) (hC.filter_mono (ae_mono hmono))
  have hftc : ∀ x : UnitAddTorus (Fin d),
      ∫ t in Ioo T b, φ.timeDeriv (t, x) = -φ.toCylinder (T, x) := by
    intro x
    set y := torusSection d x with hy
    have hder : ∀ t ∈ uIcc T b, HasDerivAt (fun t => φ (t, y)) (fderiv ℝ φ (t, y) (1, 0)) t := by
      intro t _
      have := ((φ.contDiff.differentiable (by simp)) (t, y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
      exact this
    have hci : Continuous fun t : ℝ => fderiv ℝ φ (t, y) (1, 0) :=
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_id.prodMk continuous_const)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hci.intervalIntegrable _ _)
    rw [hφ (b, y) le_rfl, zero_sub] at h
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hTb.le]
    exact h
  have hB : ∫ t in Ioo T b, g t = -∫ x, uT x * φ.toCylinder (T, x) ∂torusMeasure d := by
    have hg' : ∀ t ∈ Ioo T b, g t = ∫ x, uT x * φ.timeDeriv (t, x) ∂torusMeasure d := by
      intro t ht
      simp only [hg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [hf, extendTerminal_of_ge hT ht.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioo hg',
      integral_integral_swap (f := fun t x => uT x * φ.timeDeriv (t, x)) hint, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [integral_const_mul, hftc x, mul_neg]
  rw [hsplit, hA, hB, sub_eq_add_neg]

theorem kernelTest_eq_zero_left {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) (hKt : ∀ v, v.1 ≤ 0 → K v = 0)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : 0 ≤ z.1) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (hp : p.1 ≤ 0) : kernelTest hK hKc z p = 0 := by
  rw [kernelTest_apply, periodizeX]
  refine (tsum_congr fun n => ?_).trans tsum_zero
  exact hKt _ (by simp only [Prod.fst_sub]; linarith)

theorem kernelTest_nonneg {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) (hK0 : ∀ v, 0 ≤ K v) (z p : ℝ × EuclideanSpace ℝ (Fin d)) :
    0 ≤ kernelTest hK hKc z p :=
  tsum_nonneg fun _ => hK0 _

/-- **The time derivative of the half mollification of the extension** (`main.tex` 2392–2399):
for `z` with `z.1 > 0`, with `φ = kernelTest K z`,
`∂ₜ (halfMollify K υ*) z = ∫ φ dτ + ∫_𝕋 u_T φ(T,·) - ∫_𝕋 b φ(T,·)`,
that is, `(υ*)_t = τ + (u_T - b) δ_T ⊗ dx` tested against `K(·; z)`. -/
theorem fderiv_halfMollify_time {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))} (hBV : HasAnisotropicBV T u g τ)
    {a b : UnitAddTorus (Fin d) → ℝ} (htr : HasTimeTraces T u a b)
    {uT : UnitAddTorus (Fin d) → ℝ} (huT : Integrable uT (torusMeasure d))
    {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hKt : ∀ v, v.1 ≤ 0 → K v = 0) {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : 0 < z.1) :
    fderiv ℝ (halfMollify K (extendTerminal T u uT)) z (1, 0) =
      (∫ᵛ q, (kernelTest hK hKc z).toCylinder q ∂•τ) +
        (∫ x, uT x * (kernelTest hK hKc z).toCylinder (T, x) ∂torusMeasure d) -
        ∫ x, b x * (kernelTest hK hKc z).toCylinder (T, x) ∂torusMeasure d := by
  obtain ⟨hT, hu, hg, hτ, htime, -⟩ := hBV
  obtain ⟨ρ, hρ⟩ := exists_support_radius hKc
  set b' : ℝ := max T (z.1 + ρ + 1) + 1 with hb'def
  have hTb : T < b' := by have := le_max_left T (z.1 + ρ + 1); linarith
  have hb' : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), b' - z.1 - 1 < v.1 → K v = 0 := by
    intro v hv
    apply hρ
    have h1 := le_max_right T (z.1 + ρ + 1)
    have h2 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
    have h3 := le_abs_self v.1
    linarith
  have hfl := locallyIntegrable_extendTerminal hT hu huT
  set φ := kernelTest hK hKc z with hφ
  rw [fderiv_halfMollify_apply hK hKc hfl, integral_fderiv_kernel_eq hK hKc hKt hz hb'
    (integrable_extendTerminal hT hu huT b')]
  have h1 : ∫ q, extendTerminal T u uT q * fderiv ℝ φ (cylinderSection d q) (1, 0)
      ∂cylinderMeasure d b' = (∫ q, u q * φ.timeDeriv q ∂cylinderMeasure d T) -
        ∫ x, uT x * φ.toCylinder (T, x) ∂torusMeasure d :=
    integral_extend_timeDeriv hT hTb hu huT φ (kernelTest_eq_zero hK hKc hb')
  obtain ⟨-, -, hbint, haint, hgreen⟩ := time_green hT hu hτ htime htr φ
  have h0 : ∫ x, a x * φ.toCylinder (0, x) ∂torusMeasure d = 0 := by
    have : ∀ x : UnitAddTorus (Fin d), φ.toCylinder (0, x) = 0 := fun x =>
      kernelTest_eq_zero_left hK hKc hKt hz.le _ le_rfl
    simp [this]
  rw [h1]
  rw [h0, sub_zero] at hgreen
  linarith

/-- **The bound on the time derivative** (`main.tex` 2395–2399,
`eq:upsilon_t.singular.removed`): if `K ≥ 0`, `b ≤ u_T` a.e. and `I₀` is a lower bound for the
pairing `∫ φ dτ` of the test with the time derivative `τ` (for the paper: `I₀` is the pairing with
the absolutely continuous part, `τ^s ≥ 0`), then `∂ₜ (halfMollify K υ*) z ≥ I₀`. -/
theorem fderiv_halfMollify_time_ge {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))} (hBV : HasAnisotropicBV T u g τ)
    {a b : UnitAddTorus (Fin d) → ℝ} (htr : HasTimeTraces T u a b)
    {uT : UnitAddTorus (Fin d) → ℝ} (huT : Integrable uT (torusMeasure d))
    (hbu : ∀ᵐ x ∂torusMeasure d, b x ≤ uT x)
    {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hKt : ∀ v, v.1 ≤ 0 → K v = 0) (hK0 : ∀ v, 0 ≤ K v)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : 0 < z.1) {I₀ : ℝ}
    (hI : I₀ ≤ ∫ᵛ q, (kernelTest hK hKc z).toCylinder q ∂•τ) :
    I₀ ≤ fderiv ℝ (halfMollify K (extendTerminal T u uT)) z (1, 0) := by
  rw [fderiv_halfMollify_time hBV htr huT hK hKc hKt hz]
  set φ := kernelTest hK hKc z with hφ
  obtain ⟨hT, hu, -, hτ, htime, -⟩ := hBV
  obtain ⟨-, -, hbint, -, -⟩ := time_green hT hu hτ htime htr φ
  have hc : Continuous fun y : ℝ × EuclideanSpace ℝ (Fin d) => φ y := φ.contDiff.continuous
  obtain ⟨C, hC⟩ := exists_bound_slice hc T
  have hmeas : AEStronglyMeasurable (fun x : UnitAddTorus (Fin d) => φ.toCylinder (T, x))
      (torusMeasure d) :=
    (hc.measurable.comp (measurable_const.prodMk (torusSection_measurable d))).aestronglyMeasurable
  have huTint : Integrable (fun x => uT x * φ.toCylinder (T, x)) (torusMeasure d) :=
    huT.mul_bdd hmeas (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hC x)
  have hle : ∫ x, b x * φ.toCylinder (T, x) ∂torusMeasure d ≤
      ∫ x, uT x * φ.toCylinder (T, x) ∂torusMeasure d := by
    refine integral_mono_ae hbint huTint ?_
    filter_upwards [hbu] with x hx
    exact mul_le_mul_of_nonneg_right hx (kernelTest_nonneg hK hKc hK0 z _)
  linarith

end

end AnalysisBase.BoundedVariation
