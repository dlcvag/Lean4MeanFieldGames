/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifierTime

/-!
# The trace of the half mollification at `t = 0`

`main.tex` 2336–2371 (`eq:upsilon-mollified-at-t.equals.zero` and the estimate after it).
If the half kernel is `K = -∂ₜ Φ`, with `Φ` smooth, supported in space, and vanishing for `t ≥ T`,
then at the points `z = (0, x)`

`halfMollify K υ z = ∫ φ_z dτ + ∫_𝕋 a · φ_z(0, ·)`,  `φ_z = periodizeX (Φ(· - z))`,

by Green's formula `time_green`. Since `|∫ φ_z dτ|` is at most `sup|φ_z|` times the variation of `τ`
on the strip `(0,τ₀)` where `φ_z` lives, this gives the paper's bound
`|υ_{ξ,τ}(0,x) - ∫ a ζ̄_ξ| ≤ ‖ζ̄‖_∞ ξ^{-d} |τ|((0,τ)×𝕋)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Domains.Periodization AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The periodization of a function supported in a ball of radius `r < 1/2` around `x` is
bounded by the same constant: at most one lattice translate contributes. -/
theorem abs_periodizeX_le {H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {r C : ℝ} (hr : r < 1 / 2) (hH0 : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), r < ‖p.2 - x‖ → H p = 0)
    (hC : ∀ p, |H p| ≤ C) (p : ℝ × EuclideanSpace ℝ (Fin d)) : |periodizeX H p| ≤ C := by
  by_cases hex : ∃ n : Fin d → ℤ, H (p.1, p.2 + shift n) ≠ 0
  · obtain ⟨n, hn⟩ := hex
    have h1 : ‖p.2 + shift n - x‖ ≤ r := not_lt.1 fun h => hn (hH0 _ h)
    have hsingle : ∀ m : Fin d → ℤ, m ≠ n → H (p.1, p.2 + shift m) = 0 := by
      intro m hm
      by_contra hm'
      have h2 : ‖p.2 + shift m - x‖ ≤ r := not_lt.1 fun h => hm' (hH0 _ h)
      have h3 : ‖shift n - shift m‖ ≤ 2 * r := by
        calc ‖shift n - shift m‖ = ‖(p.2 + shift n - x) - (p.2 + shift m - x)‖ := by
              congr 1; abel
          _ ≤ ‖p.2 + shift n - x‖ + ‖p.2 + shift m - x‖ := norm_sub_le _ _
          _ ≤ 2 * r := by linarith
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (Ne.symm hm)
      have h4 : (1 : ℝ) ≤ |(n i : ℝ) - m i| := by
        have : 1 ≤ |n i - m i| := Int.one_le_abs (sub_ne_zero.2 hi)
        exact_mod_cast this
      have h5 : |(n i : ℝ) - m i| ≤ ‖shift n - shift m‖ := by
        simpa [shift] using PiLp.norm_apply_le (shift n - shift m) i
      linarith
    unfold periodizeX
    rw [tsum_eq_single n hsingle]
    exact hC _
  · push Not at hex
    have : periodizeX H p = 0 := by
      unfold periodizeX
      exact (tsum_congr hex).trans tsum_zero
    rw [this, abs_zero]
    exact (abs_nonneg _).trans (hC p)

/-- The variation integral of a bounded test that is supported in a time strip. -/
theorem abs_integral_vec_le {T : ℝ} {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hτ : τ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
    {φ : ℝ × UnitAddTorus (Fin d) → ℝ} {C r : ℝ} (hC : ∀ z, |φ z| ≤ C)
    (hr : ∀ z : ℝ × UnitAddTorus (Fin d), r ≤ z.1 → φ z = 0) :
    |∫ᵛ z, φ z ∂•τ| ≤ C * (τ.variation (Prod.fst ⁻¹' Ioo 0 r)).toReal := by
  have h1 := VectorMeasure.norm_integral_le_integral_norm (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := τ) (f := φ)
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  set S : Set (ℝ × UnitAddTorus (Fin d)) := Prod.fst ⁻¹' Ioo 0 r with hS
  have hSm : MeasurableSet S := measurable_fst measurableSet_Ioo
  have hae : ∀ᵐ z ∂τ.variation, z ∈ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) :=
    mem_ae_iff.mpr hτ
  have h2 : ∫ z, ‖φ z‖ ∂τ.variation ≤ ∫ z, S.indicator (fun _ => C) z ∂τ.variation := by
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun z => show (0 : ℝ) ≤ ‖φ z‖ from norm_nonneg _)
      ((integrable_const C).indicator hSm) ?_
    filter_upwards [hae] with z hz
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS, Real.norm_eq_abs]; exact hC z
    · rw [indicator_of_notMem hzS]
      have : φ z = 0 := by
        apply hr
        by_contra h
        exact hzS ⟨hz.1.1, not_le.1 h⟩
      simp [this]
  rw [integral_indicator_const _ hSm, smul_eq_mul] at h2
  have h3 : ‖∫ᵛ z, φ z ∂•τ‖ ≤ ∫ z, ‖φ z‖ ∂τ.variation :=
    h1.trans (by
      have := integral_nonneg (μ := τ.variation) (f := fun z => ‖φ z‖) fun z => norm_nonneg (φ z)
      nlinarith)
  rw [← Real.norm_eq_abs]
  refine h3.trans (h2.trans ?_)
  simp only [Measure.real]
  rw [mul_comm]

/-- A point far from the origin in space is far from the origin after translation by `z`. -/
theorem lt_norm_snd_sub {R : ℝ} {p z : ℝ × EuclideanSpace ℝ (Fin d)} (hp : R + ‖z‖ < ‖p.2‖) :
    R < ‖(p - z).2‖ := by
  have h1 := norm_sub_norm_le p.2 z.2
  have h2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le _
  simp only [Prod.snd_sub]
  linarith

/-- The spatially supported function `Φ`, translated to `z` and periodized, as a periodic `C¹`
test (for `Φ` smooth with `Φ p = 0` for `‖p.2‖ > R`). -/
def shiftTest {Φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {R : ℝ}
    (hΦR : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → Φ p = 0)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : C1PeriodicTest d where
  toFun := periodizeX (fun w => Φ (w - z))
  contDiff := by
    exact (contDiff_periodizeX (R := R + ‖z‖) (hΦ.comp (contDiff_id.sub contDiff_const))
      fun p hp => hΦR _ (lt_norm_snd_sub hp)).of_le (by exact_mod_cast le_top)
  periodic := periodizeX_periodic

theorem shiftTest_apply {Φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {R : ℝ}
    (hΦR : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → Φ p = 0)
    (z p : ℝ × EuclideanSpace ℝ (Fin d)) :
    shiftTest hΦ hΦR z p = periodizeX (fun w => Φ (w - z)) p := rfl

/-- The time derivative of the test `shiftTest Φ z` is minus the kernel test when `∂ₜ Φ = -K`. -/
theorem fderiv_shiftTest_time {Φ K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {R : ℝ} (hΦR : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → Φ p = 0)
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hΦK : ∀ p, fderiv ℝ Φ p (1, 0) = -K p) (z p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (shiftTest hΦ hΦR z) p (1, 0) = -kernelTest hK hKc z p := by
  have hR' : ∀ q : ℝ × EuclideanSpace ℝ (Fin d), R + ‖z‖ < ‖q.2‖ → Φ (q - z) = 0 :=
    fun q hq => hΦR _ (lt_norm_snd_sub hq)
  have hG : ContDiff ℝ ∞ (fun w => Φ (w - z)) := hΦ.comp (contDiff_id.sub contDiff_const)
  have h := fderiv_periodizeX hG hR' p (1, 0)
  simp only [fderiv_shift_sub, hΦK] at h
  rw [show fderiv ℝ (shiftTest hΦ hΦR z) p (1, 0) = periodizeX (fun w => -K (w - z)) p from h]
  rw [kernelTest_apply]
  unfold periodizeX
  exact tsum_neg

/-- **The trace identity** (`eq:upsilon-mollified-at-t.equals.zero`, `main.tex` 2336–2371). If
`K = -∂ₜ Φ`, then at `z = (0, x)`, with `φ = shiftTest Φ z`,
`halfMollify K f z = ∫ φ dτ + ∫_𝕋 a · φ(0, ·)`, for any `f` equal to `u` on `0 < t < T`. -/
theorem halfMollify_trace_identity {T : ℝ} {u : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))} (hBV : HasAnisotropicBV T u g τ)
    {a b : UnitAddTorus (Fin d) → ℝ} (htr : HasTimeTraces T u a b)
    {K Φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hKt : ∀ v, v.1 ≤ 0 → K v = 0) (hKT : ∀ v : ℝ × EuclideanSpace ℝ (Fin d), T ≤ v.1 → K v = 0)
    (hΦ : ContDiff ℝ ∞ Φ) {R : ℝ}
    (hΦR : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → Φ p = 0)
    (hΦT : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), T ≤ p.1 → Φ p = 0)
    (hΦK : ∀ p, fderiv ℝ Φ p (1, 0) = -K p) (x : EuclideanSpace ℝ (Fin d))
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : ∀ q : ℝ × UnitAddTorus (Fin d), 0 < q.1 → q.1 < T →
      f q = u q) :
    halfMollify K f (0, x) =
      (∫ᵛ q, (shiftTest hΦ hΦR (0, x)).toCylinder q ∂•τ) +
        ∫ y, a y * (shiftTest hΦ hΦR (0, x)).toCylinder (0, y) ∂torusMeasure d := by
  obtain ⟨hT, hu, -, hτ, htime, -⟩ := hBV
  set z : ℝ × EuclideanSpace ℝ (Fin d) := (0, x) with hz
  set φ := shiftTest hΦ hΦR z with hφ
  have hae : ∀ᵐ q ∂cylinderMeasure d T, 0 < q.1 ∧ q.1 < T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hfu : f =ᵐ[cylinderMeasure d T] u := by
    filter_upwards [hae] with q hq using hf q hq.1 hq.2
  have hfint : Integrable f (cylinderMeasure d T) := hu.congr hfu.symm
  have hH := halfMollify_eq_integral_test hK hKc hKt (z := z) (by simp [hz]) (b := T)
    (fun v hv => hKT v (by simpa [hz] using hv)) hfint
  have hφt : ∀ q, φ.timeDeriv q = -(kernelTest hK hKc z).toCylinder q := fun q =>
    fderiv_shiftTest_time hΦ hΦR hK hKc hΦK z _
  have hint : ∫ q, u q * φ.timeDeriv q ∂cylinderMeasure d T =
      -halfMollify K f z := by
    rw [hH, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hfu] with q hq
    rw [hφt, hq]; ring
  obtain ⟨-, -, hbint, haint, hgreen⟩ := time_green hT hu hτ htime htr φ
  have hφT : ∀ y : UnitAddTorus (Fin d), φ.toCylinder (T, y) = 0 := by
    intro y
    change periodizeX (fun w => Φ (w - z)) (T, torusSection d y) = 0
    unfold periodizeX
    refine (tsum_congr fun n => ?_).trans tsum_zero
    exact hΦT _ (by simp [hz])
  simp only [hφT, mul_zero, integral_zero] at hgreen
  rw [hint] at hgreen
  linarith

end

end AnalysisBase.BoundedVariation
