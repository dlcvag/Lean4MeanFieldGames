/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ExistenceMFGGreen

/-!
# The Green formula in time against a test of the class `C^{1,0}` (packet P12, E20)

Record: `docs/proposals/GR-EXISTENCE-MFG.md`. No new definition.

`IsAnisoBV.green_time` is the integration by parts for `C¹` tests. `green_time_testTimeC1` is the
same identity for a test of the class `𝒞_c^{1,0}((0,T] × Ω̄)` (`TestTimeC1`), which is only
continuous with a continuous time derivative: by `exists_c1_approx_testTimeC1` the test is the
limit, uniformly on the closed cylinder, together with its time derivative, of `C¹` tests, and
every term of the
identity is continuous for this convergence (`tendsto_integral_mul_comp`). This is the Green formula
that the paper uses without comment at 2150.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

section GreenBV

variable {N : ℕ}

/-- **Continuity of an integral against `L¹` for uniform convergence on a compact set.** -/
theorem tendsto_integral_mul_comp {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {p : X → SpaceTime N} (hpm : Measurable p) {K : Set (SpaceTime N)} (hK : IsCompact K)
    (hp : ∀ᵐ x ∂ν, p x ∈ K) {w : X → ℝ} (hw : Integrable w ν)
    {F : ℕ → SpaceTime N → ℝ} {G : SpaceTime N → ℝ} (hFc : ∀ k, Continuous (F k))
    (hGc : Continuous G)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ z ∈ K, |F k z - G z| ≤ ε) :
    Tendsto (fun k => ∫ x, w x * F k (p x) ∂ν) atTop (𝓝 (∫ x, w x * G (p x) ∂ν)) := by
  have hint : ∀ H : SpaceTime N → ℝ, Continuous H → Integrable (fun x => w x * H (p x)) ν := by
    intro H hH
    obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
    exact hw.mul_bdd (c := c) ((hH.measurable.comp hpm).aestronglyMeasurable)
      (by filter_upwards [hp] with x hx using hc _ hx)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set M : ℝ := ∫ x, |w x| ∂ν with hM
  have hM0 : 0 ≤ M := integral_nonneg fun x => abs_nonneg _
  have hε : 0 < δ / (2 * (M + 1)) := by positivity
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hconv _ hε)
  refine ⟨k0, fun k hk => ?_⟩
  rw [Real.dist_eq, ← integral_sub (hint _ (hFc k)) (hint _ hGc)]
  have hb : |∫ x, (w x * F k (p x) - w x * G (p x)) ∂ν| ≤
      δ / (2 * (M + 1)) * M := by
    calc |∫ x, (w x * F k (p x) - w x * G (p x)) ∂ν|
        = ‖∫ x, (w x * F k (p x) - w x * G (p x)) ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖w x * F k (p x) - w x * G (p x)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x, δ / (2 * (M + 1)) * |w x| ∂ν := by
        refine integral_mono_ae ((((hint _ (hFc k)).sub (hint _ hGc))).norm)
          (hw.abs.const_mul _) ?_
        filter_upwards [hp] with x hx
        have h1 := hk0 k hk (p x) hx
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        calc |w x| * |F k (p x) - G (p x)| ≤ |w x| * (δ / (2 * (M + 1))) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = δ / (2 * (M + 1)) * |w x| := mul_comm _ _
      _ = δ / (2 * (M + 1)) * M := by rw [integral_const_mul]
  have : δ / (2 * (M + 1)) * M < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact lt_of_le_of_lt hb this

/-- **The Green formula in time for a test of the class `𝒞_c^{1,0}((0,T] × Ω̄)`.** -/
theorem green_time_testTimeC1 {a b : Point N} {T : ℝ} (hT : 0 < T)
    {u : SpaceTime N → ℝ} {g : SpaceTime N → Point N} {τ : SignedMeasure (SpaceTime N)}
    {u0 uEnd : Point N → ℝ} {uLat : SpaceTime N → ℝ}
    (hv : IsAnisoBV a b T u g τ u0 uEnd uLat) (φ : TestTimeC1 N) :
    (∫ z, u z * φ.dt z ∂(cylMeasure a b T)) =
      -(integralSigned τ φ.toFun) + (∫ x, uEnd x * φ.toFun (T, x) ∂(boxMeasure a b))
        - ∫ x, u0 x * φ.toFun (0, x) ∂(boxMeasure a b) := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_c1_approx_testTimeC1 φ
  set K := closedCylinder a b T with hKdef
  have hK : IsCompact K := isCompact_closedCylinder a b T
  have hbv := hv.toHasBoxBV
  have hτvar : τ.variation (cylinder a b T)ᶜ = 0 := hbv.variation_compl_eq_zero
  set J := τ.toJordanDecomposition with hJ
  have hvar : τ.variation = J.posPart + J.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have hP : J.posPart (cylinder a b T)ᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_right le_rfl) _).trans (by rw [← hvar, hτvar])) bot_le
  have hM : J.negPart (cylinder a b T)ᶜ = 0 := le_antisymm
    ((Measure.le_iff'.1 (Measure.le_add_left le_rfl) _).trans (by rw [← hvar, hτvar])) bot_le
  have hcarry : ∀ ν : Measure (SpaceTime N), ν (cylinder a b T)ᶜ = 0 → ∀ᵐ z ∂ν, z ∈ K := by
    intro ν hν
    rw [ae_iff]
    exact measure_mono_null (fun z hz => fun h => hz (cylinder_subset_closedCylinder a b T h)) hν
  have hμK : ∀ᵐ z ∂(cylMeasure a b T), z ∈ K := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact cylinder_subset_closedCylinder a b T hz
  have hνT : ∀ᵐ x ∂(boxMeasure a b), ((T, x) : SpaceTime N) ∈ K := by
    filter_upwards [ae_boxOpen a b] with x hx
    exact ⟨⟨hT.le, le_rfl⟩, boxOpen_subset a b hx⟩
  have hν0 : ∀ᵐ x ∂(boxMeasure a b), ((0, x) : SpaceTime N) ∈ K := by
    filter_upwards [ae_boxOpen a b] with x hx
    exact ⟨⟨le_rfl, hT.le⟩, boxOpen_subset a b hx⟩
  have hFc : ∀ k, Continuous (ψ k).toFun := fun k => (ψ k).smooth.continuous
  have hFt : ∀ k, Continuous (fun z => (ψ k).timeDeriv z) := fun k =>
    ((ψ k).smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c1 : Tendsto (fun k => ∫ z, u z * (ψ k).timeDeriv z ∂(cylMeasure a b T)) atTop
      (𝓝 (∫ z, u z * φ.dt z ∂(cylMeasure a b T))) :=
    tendsto_integral_mul_comp (p := id) measurable_id hK hμK hv.integrable_u hFt
      φ.continuous_dt (fun ε hε => (hψ K hK ε hε).mono fun k h z hz => (h z hz).2)
  have hconv1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
      |(ψ k).toFun z - φ.toFun z| ≤ ε := fun ε hε =>
    (hψ K hK ε hε).mono fun k h z hz => (h z hz).1
  have c2 : Tendsto (fun k => integralSigned τ (ψ k).toFun) atTop
      (𝓝 (integralSigned τ φ.toFun)) := by
    have hpos := tendsto_integral_mul_comp (ν := J.posPart) (p := id) measurable_id hK
      (hcarry _ hP) (integrable_const (1 : ℝ)) hFc φ.continuous hconv1
    have hneg := tendsto_integral_mul_comp (ν := J.negPart) (p := id) measurable_id hK
      (hcarry _ hM) (integrable_const (1 : ℝ)) hFc φ.continuous hconv1
    simpa [integralSigned, hJ] using hpos.sub hneg
  have c3 : Tendsto (fun k => ∫ x, uEnd x * (ψ k).toFun (T, x) ∂(boxMeasure a b)) atTop
      (𝓝 (∫ x, uEnd x * φ.toFun (T, x) ∂(boxMeasure a b))) :=
    tendsto_integral_mul_comp (p := fun x => ((T, x) : SpaceTime N))
      (measurable_const.prodMk measurable_id) hK hνT hv.integrable_uEnd hFc φ.continuous hconv1
  have c4 : Tendsto (fun k => ∫ x, u0 x * (ψ k).toFun (0, x) ∂(boxMeasure a b)) atTop
      (𝓝 (∫ x, u0 x * φ.toFun (0, x) ∂(boxMeasure a b))) :=
    tendsto_integral_mul_comp (p := fun x => ((0, x) : SpaceTime N))
      (measurable_const.prodMk measurable_id) hK hν0 hv.integrable_u0 hFc φ.continuous hconv1
  have lim := ((c2.neg).add c3).sub c4
  exact tendsto_nhds_unique c1 (lim.congr fun k => (hv.green_time (ψ k)).symm)

end GreenBV

end GomesRicciardiChallenge
end
