/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Cylinder
import AnalysisBase.Sobolev.CylinderGreen
import AnalysisBase.Sobolev.TorusDensity
/-!
# Smooth test density, test multipliers, and smooth chain rule on the space-time cylinder
Proves `Cylinder-Test-Multiplier`, `Cylinder-Smooth-Chain-Rule`, and `Cylinder-Sobolev-Test-Density`
on the space-time cylinder `(0, T) × 𝕋^d`.
-/
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
namespace AnalysisBase.Sobolev
noncomputable section
/-! ## Section 1: Test-function multiplier rule (`Cylinder-Test-Multiplier`) -/
private def c1PeriodicTestMul {d : ℕ} (φ ψ : C1PeriodicTest d) : C1PeriodicTest d where
  toFun p := φ p * ψ p
  contDiff := φ.contDiff.mul ψ.contDiff
  periodic t x k := by simp [φ.periodic t x k, ψ.periodic t x k]
private theorem c1PeriodicTestMul_fderiv_apply {d : ℕ} (φ ψ : C1PeriodicTest d)
    (z : ℝ × UnitAddTorus (Fin d)) (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (c1PeriodicTestMul φ ψ) (cylinderSection d z) v =
      fderiv ℝ φ (cylinderSection d z) v * ψ.toCylinder z +
        φ.toCylinder z * fderiv ℝ ψ (cylinderSection d z) v := by
  have h := fderiv_fun_mul (φ.contDiff.differentiable (by decide) (cylinderSection d z))
    (ψ.contDiff.differentiable (by decide) (cylinderSection d z))
  have hv := congrArg (fun L => L v) h
  simp only [c1PeriodicTestMul, C1PeriodicTest.toCylinder, Function.comp_apply, add_apply,
    smul_apply, smul_eq_mul] at hv ⊢
  linarith [hv]
private theorem weak_mul_c1_step {d : ℕ} {T : ℝ} {f g φc dφ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (hg : Integrable g (cylinderMeasure d T))
    (hφc : MemLp φc ⊤ (cylinderMeasure d T)) (hdφ : MemLp dφ ⊤ (cylinderMeasure d T)) :
    Integrable (fun z => φc z * f z) (cylinderMeasure d T) ∧
      Integrable (fun z => dφ z * f z + φc z * g z) (cylinderMeasure d T) ∧
      ∀ {ψc dψ : ℝ × UnitAddTorus (Fin d) → ℝ},
        MemLp ψc ⊤ (cylinderMeasure d T) → MemLp dψ ⊤ (cylinderMeasure d T) →
        (∫ z, g z * (φc z * ψc z) ∂cylinderMeasure d T =
          -∫ z, f z * (dφ z * ψc z + φc z * dψ z) ∂cylinderMeasure d T) →
        (∫ z, (dφ z * f z + φc z * g z) * ψc z ∂cylinderMeasure d T) =
          -∫ z, (φc z * f z) * dψ z ∂cylinderMeasure d T := by
  have hφf : Integrable (fun z => φc z * f z) (cylinderMeasure d T) := by
    simpa [mul_comm] using integrable_mul_test hf hφc
  have hφ'f : Integrable (fun z => dφ z * f z) (cylinderMeasure d T) := by
    simpa [mul_comm] using integrable_mul_test hf hdφ
  have hφg : Integrable (fun z => φc z * g z) (cylinderMeasure d T) := by
    simpa [mul_comm] using integrable_mul_test hg hφc
  refine ⟨hφf, hφ'f.add hφg, fun {ψc dψ} hψc hdψ htest => ?_⟩
  have h1 := integrable_mul_test hφ'f hψc
  have h2 : Integrable (fun z => g z * (φc z * ψc z)) (cylinderMeasure d T) :=
    (integrable_mul_test hφg hψc).congr (Eventually.of_forall fun _ => by dsimp; ring)
  have h3 : Integrable (fun z => f z * (dφ z * ψc z)) (cylinderMeasure d T) :=
    h1.congr (Eventually.of_forall fun _ => by dsimp; ring)
  have h4 : Integrable (fun z => f z * (φc z * dψ z)) (cylinderMeasure d T) :=
    (integrable_mul_test hφf hdψ).congr (Eventually.of_forall fun _ => by dsimp; ring)
  have h_lhs : (∫ z, (dφ z * f z + φc z * g z) * ψc z ∂cylinderMeasure d T) =
      (∫ z, (dφ z * f z) * ψc z ∂cylinderMeasure d T) +
        ∫ z, g z * (φc z * ψc z) ∂cylinderMeasure d T := by
    rw [← integral_add h1 h2]
    exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp; ring)
  have h_rhs : (∫ z, f z * (dφ z * ψc z + φc z * dψ z) ∂cylinderMeasure d T) =
      (∫ z, (dφ z * f z) * ψc z ∂cylinderMeasure d T) +
        ∫ z, (φc z * f z) * dψ z ∂cylinderMeasure d T := by
    simp_rw [mul_add]; rw [integral_add h3 h4]
    congr 1 <;> exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  linarith
/-- Product rule for a weak time derivative multiplied by a classical `C¹` periodic test. -/
theorem hasWeakTimeDeriv_mul_c1PeriodicTest {d : ℕ} {T : ℝ}
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ} (φ : C1PeriodicTest d)
    (hfg : HasWeakTimeDeriv (T := T) f g) :
    HasWeakTimeDeriv (T := T) (fun z => φ.toCylinder z * f z)
      (fun z => φ.timeDeriv z * f z + φ.toCylinder z * g z) := by
  obtain ⟨h1, h2, h3⟩ := weak_mul_c1_step hfg.1 hfg.2.1
    (φ.toCylinder_memLp_top T) (φ.timeDeriv_memLp_top T)
  refine ⟨h1, h2, fun ψ hψ => h3 (ψ.toCylinder_memLp_top T) (ψ.timeDeriv_memLp_top T) ?_⟩
  have htest := hfg.2.2 (c1PeriodicTestMul φ ψ)
    ⟨fun x => by simp [c1PeriodicTestMul, hψ.1 x], fun x => by simp [c1PeriodicTestMul, hψ.2 x]⟩
  simp_rw [C1PeriodicTest.timeDeriv, c1PeriodicTestMul_fderiv_apply] at htest; exact htest
/-- Product rule for a weak spatial derivative multiplied by a classical `C¹` periodic test. -/
theorem hasWeakSpaceDeriv_mul_c1PeriodicTest {d : ℕ} {T : ℝ} {i : Fin d}
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ} (φ : C1PeriodicTest d)
    (hfg : HasWeakSpaceDeriv (T := T) i f g) :
    HasWeakSpaceDeriv (T := T) i (fun z => φ.toCylinder z * f z)
      (fun z => φ.spaceDeriv i z * f z + φ.toCylinder z * g z) := by
  obtain ⟨h1, h2, h3⟩ := weak_mul_c1_step hfg.1 hfg.2.1
    (φ.toCylinder_memLp_top T) (φ.spaceDeriv_memLp_top T i)
  refine ⟨h1, h2, fun ψ => h3 (ψ.toCylinder_memLp_top T) (ψ.spaceDeriv_memLp_top T i) ?_⟩
  have htest := hfg.2.2 (c1PeriodicTestMul φ ψ)
  simp_rw [C1PeriodicTest.spaceDeriv, c1PeriodicTestMul_fderiv_apply] at htest; exact htest
/-- **Evans, §5.2.3, Theorem 1(iv) on the cylinder (`Cylinder-Test-Multiplier`):**
multiplying a weak time or spatial derivative pair `(f, g)` by a periodic `C¹` test `φ`
produces a weak time or spatial derivative given by the Leibniz rule. -/
theorem cylinder_test_multiplier {d : ℕ} {T : ℝ} (φ : C1PeriodicTest d) :
    (∀ {f g : ℝ × UnitAddTorus (Fin d) → ℝ},
      HasWeakTimeDeriv (T := T) f g → HasWeakTimeDeriv (T := T) (fun z => φ.toCylinder z * f z)
          (fun z => φ.timeDeriv z * f z + φ.toCylinder z * g z)) ∧
    (∀ (i : Fin d) {f g : ℝ × UnitAddTorus (Fin d) → ℝ}, HasWeakSpaceDeriv (T := T) i f g →
        HasWeakSpaceDeriv (T := T) i (fun z => φ.toCylinder z * f z)
          (fun z => φ.spaceDeriv i z * f z + φ.toCylinder z * g z)) :=
  ⟨fun {_ _} hfg => hasWeakTimeDeriv_mul_c1PeriodicTest φ hfg,
    fun _ {_ _} hfg => hasWeakSpaceDeriv_mul_c1PeriodicTest φ hfg⟩
/-! ## Section 2: Space-time smoothing of cylinder functions -/
private theorem cylinderSection_ae_mem_compact (d : ℕ) (T : ℝ) :
    ∃ K : Set (ℝ × EuclideanSpace ℝ (Fin d)), IsCompact K ∧
      ∀ᵐ z ∂cylinderMeasure d T, cylinderSection d z ∈ K := by
  let K₀ : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  have hK₀ : IsCompact ((WithLp.toLp 2) '' K₀) := (isCompact_univ_pi fun _ => isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
  refine ⟨Icc (0 : ℝ) T ×ˢ ((WithLp.toLp 2) '' K₀), isCompact_Icc.prod hK₀, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
    with z hz using ⟨⟨hz.1.le, hz.2.le⟩, WithLp.ofLp (torusSection d z.2),
      fun i _ => ⟨(torusSection_mem_cell d z.2 i).1.le, (torusSection_mem_cell d z.2 i).2⟩, rfl⟩
private def reflectShiftTest {d : ℕ} (Ψ : C1PeriodicTest d)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : C1PeriodicTest d where
  toFun q := Ψ (p - q)
  contDiff := Ψ.contDiff.comp (contDiff_const.sub contDiff_id)
  periodic s k y := by
    change Ψ (p.1 - s, p.2 - (y + WithLp.toLp 2 (fun i => (k i : ℝ)))) = Ψ (p.1 - s, p.2 - y)
    have hsub : p.2 - (y + WithLp.toLp 2 (fun i => (k i : ℝ))) =
        (p.2 - y) + WithLp.toLp 2 (fun i => (((-k) i : ℤ) : ℝ)) := by
      ext i; simp [sub_eq_add_neg, add_assoc, add_comm]
    rw [hsub]; exact Ψ.periodic (p.1 - s) (-k) (p.2 - y)
@[simp] private theorem reflectShiftTest_toCylinder {d : ℕ} (Ψ : C1PeriodicTest d)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (z : ℝ × UnitAddTorus (Fin d)) :
    (reflectShiftTest Ψ p).toCylinder z = Ψ (p - cylinderSection d z) := rfl
private theorem reflectShiftTest_fderiv {d : ℕ} (Ψ : C1PeriodicTest d)
    (p q : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (reflectShiftTest Ψ p) q = -fderiv ℝ Ψ (p - q) := by
  simpa [reflectShiftTest, Function.comp_def] using
    (((Ψ.contDiff.differentiable (by decide) (p - q)).hasFDerivAt).comp q
      ((hasFDerivAt_const p q).sub (hasFDerivAt_id q))).fderiv
private def smoothCylFun {d : ℕ} (T : ℝ) (Ψ : C1PeriodicTest d)
    (h : ℝ × UnitAddTorus (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, h z * Ψ (p - cylinderSection d z) ∂cylinderMeasure d T
private theorem hasFDerivAt_smoothCylFun_and_contDiff {d : ℕ} {T : ℝ}
    (Ψ : C1PeriodicTest d) {h : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hh : Integrable h (cylinderMeasure d T)) :
    ContDiff ℝ 1 (smoothCylFun T Ψ h) ∧ ∀ p₀ : ℝ × EuclideanSpace ℝ (Fin d),
      Integrable (fun z => h z • fderiv ℝ Ψ (p₀ - cylinderSection d z)) (cylinderMeasure d T) ∧
      HasFDerivAt (smoothCylFun T Ψ h)
        (∫ z, h z • fderiv ℝ Ψ (p₀ - cylinderSection d z) ∂cylinderMeasure d T) p₀ := by
  let F (p : ℝ × EuclideanSpace ℝ (Fin d)) (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
    h z * Ψ (p - cylinderSection d z)
  let F' (p : ℝ × EuclideanSpace ℝ (Fin d)) (z : ℝ × UnitAddTorus (Fin d)) :
      (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ := h z • fderiv ℝ Ψ (p - cylinderSection d z)
  have hΨ_fderiv_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) => fderiv ℝ Ψ q) :=
    Ψ.contDiff.continuous_fderiv (by decide)
  have hF_meas (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      AEStronglyMeasurable (F p) (cylinderMeasure d T) :=
    hh.aestronglyMeasurable.mul ((Ψ.contDiff.continuous.measurable.comp
      (measurable_const.sub (cylinderSection_measurable d))).aestronglyMeasurable)
  have hF_int (p : ℝ × EuclideanSpace ℝ (Fin d)) : Integrable (F p) (cylinderMeasure d T) :=
    integrable_mul_test hh ((reflectShiftTest Ψ p).toCylinder_memLp_top T)
  have hF'_meas (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      AEStronglyMeasurable (F' p) (cylinderMeasure d T) :=
    hh.aestronglyMeasurable.smul ((hΨ_fderiv_cont.measurable.comp
      (measurable_const.sub (cylinderSection_measurable d))).aestronglyMeasurable)
  obtain ⟨K_cyl, hK_cyl, hae_K⟩ := cylinderSection_ae_mem_compact d T
  have h_local (p₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
      ∃ C : ℝ, ∀ᵐ z ∂cylinderMeasure d T, ∀ p ∈ Metric.closedBall p₀ 1, ‖F' p z‖ ≤ C * ‖h z‖ := by
    let K_sub := (fun x : (ℝ × EuclideanSpace ℝ (Fin d)) × (ℝ × EuclideanSpace ℝ (Fin d)) =>
      x.1 - x.2) '' (Metric.closedBall p₀ 1 ×ˢ K_cyl)
    obtain ⟨C, hC⟩ := (((isCompact_closedBall p₀ 1).prod hK_cyl).image
      (continuous_fst.sub continuous_snd)).bddAbove_image hΨ_fderiv_cont.norm.continuousOn
    refine ⟨max C 0, ?_⟩
    filter_upwards [hae_K] with z hz p hp
    dsimp [F']; rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hC ⟨p - cylinderSection d z, ⟨(p, cylinderSection d z), ⟨hp, hz⟩, rfl⟩, rfl⟩).trans
        (le_max_left _ _)) (norm_nonneg _)
  have h_step (p₀ : ℝ × EuclideanSpace ℝ (Fin d)) : Integrable (F' p₀) (cylinderMeasure d T) ∧
        HasFDerivAt (smoothCylFun T Ψ h) (∫ z, F' p₀ z ∂cylinderMeasure d T) p₀ ∧
        ContinuousAt (fun p => ∫ z, F' p z ∂cylinderMeasure d T) p₀ := by
    obtain ⟨C, hbound⟩ := h_local p₀
    have hbound_int : Integrable (fun z => C * ‖h z‖) (cylinderMeasure d T) := hh.norm.const_mul C
    have h_diff : ∀ᵐ z ∂cylinderMeasure d T, ∀ p ∈ Metric.closedBall p₀ 1,
        HasFDerivAt (fun x => F x z) (F' p z) p := Eventually.of_forall fun z p _ => by
      simpa [F, F', Function.comp_def] using
        (((Ψ.contDiff.differentiable (by decide) (p - cylinderSection d z)).hasFDerivAt).comp p
          ((hasFDerivAt_id p).sub (hasFDerivAt_const _ p))).const_mul (h z)
    have hF'_int : Integrable (F' p₀) (cylinderMeasure d T) := by
      refine Integrable.mono' hbound_int (hF'_meas p₀) ?_
      filter_upwards [hbound] with z hz using hz p₀ (Metric.mem_closedBall_self zero_le_one)
    refine ⟨hF'_int, hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.closedBall_mem_nhds p₀ zero_lt_one) (Eventually.of_forall hF_meas)
      (hF_int p₀) (hF'_meas p₀) hbound hbound_int h_diff,
      continuousAt_of_dominated (Eventually.of_forall hF'_meas) ?_ hbound_int ?_⟩
    · exact eventually_iff_exists_mem.mpr ⟨Metric.closedBall p₀ 1,
        Metric.closedBall_mem_nhds p₀ zero_lt_one,
        fun p hp => by filter_upwards [hbound] with z hz using hz p hp⟩
    · exact Eventually.of_forall fun z => (Continuous.const_smul
        (hΨ_fderiv_cont.comp (continuous_id.sub continuous_const)) (h z)).continuousAt
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun p₀ => (h_step p₀).2.1.differentiableAt, ?_⟩,
    fun p₀ => ⟨(h_step p₀).1, (h_step p₀).2.1⟩⟩
  rw [continuous_iff_continuousAt]; intro p₀
  rw [show fderiv ℝ (smoothCylFun T Ψ h) = fun p => ∫ z, F' p z ∂cylinderMeasure d T from
    funext fun p => (h_step p).2.1.fderiv]
  exact (h_step p₀).2.2
private def smoothCylTest {d : ℕ} (T : ℝ) (Ψ : C1PeriodicTest d)
    {h : ℝ × UnitAddTorus (Fin d) → ℝ} (hh : Integrable h (cylinderMeasure d T)) :
    C1PeriodicTest d where
  toFun := smoothCylFun T Ψ h
  contDiff := (hasFDerivAt_smoothCylFun_and_contDiff Ψ hh).1
  periodic t k x := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only; congr 1
    have hsub : (t, x + WithLp.toLp 2 (fun i => (k i : ℝ))) - cylinderSection d z =
        (t - z.1, (x - torusSection d z.2) + WithLp.toLp 2 (fun i => (k i : ℝ))) := by
      ext <;> simp [cylinderSection, sub_add_eq_add_sub]
    rw [hsub]; exact Ψ.periodic (t - z.1) k (x - torusSection d z.2)
private theorem fderiv_smoothCylFun_apply {d : ℕ} {T : ℝ} (Ψ : C1PeriodicTest d)
    {h : ℝ × UnitAddTorus (Fin d) → ℝ} (hh : Integrable h (cylinderMeasure d T))
    (p v : ℝ × EuclideanSpace ℝ (Fin d)) : fderiv ℝ (smoothCylFun T Ψ h) p v =
      ∫ z, h z * (fderiv ℝ Ψ (p - cylinderSection d z) v) ∂cylinderMeasure d T := by
  obtain ⟨hint, hfderiv⟩ := (hasFDerivAt_smoothCylFun_and_contDiff Ψ hh).2 p
  rw [hfderiv.fderiv]
  simpa [ContinuousLinearMap.apply_apply, smul_eq_mul] using
    ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint).symm
private theorem fderiv_smoothCylFun_time_eq {d : ℕ} {T : ℝ} (Ψ : C1PeriodicTest d)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ} (hfg : HasWeakTimeDeriv (T := T) f g)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (hp : (reflectShiftTest Ψ p).InteriorTime T) :
    fderiv ℝ (smoothCylFun T Ψ f) p (1, 0) = smoothCylFun T Ψ g p := by
  rw [fderiv_smoothCylFun_apply Ψ hfg.1 p (1, 0)]
  have heq : (fun z => f z * (fderiv ℝ Ψ (p - cylinderSection d z) (1, 0))) =
      fun z => -(f z * (reflectShiftTest Ψ p).timeDeriv z) := by
    ext z; change _ = -(f z * fderiv ℝ (reflectShiftTest Ψ p) (cylinderSection d z) (1, 0))
    rw [reflectShiftTest_fderiv, neg_apply]; ring
  rw [heq, integral_neg, ← hfg.2.2 (reflectShiftTest Ψ p) hp]; rfl
private theorem fderiv_smoothCylFun_space_eq {d : ℕ} {T : ℝ} (Ψ : C1PeriodicTest d)
    {i : Fin d} {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : HasWeakSpaceDeriv (T := T) i f g) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (smoothCylFun T Ψ f) p (0, EuclideanSpace.single i 1) = smoothCylFun T Ψ g p := by
  rw [fderiv_smoothCylFun_apply Ψ hfg.1 p (0, EuclideanSpace.single i 1)]
  have heq : (fun z => f z * (fderiv ℝ Ψ (p - cylinderSection d z)
        (0, EuclideanSpace.single i 1))) =
      fun z => -(f z * (reflectShiftTest Ψ p).spaceDeriv i z) := by
    ext z; change _ = -(f z * fderiv ℝ (reflectShiftTest Ψ p) (cylinderSection d z) _)
    rw [reflectShiftTest_fderiv, neg_apply]; ring
  rw [heq, integral_neg, ← hfg.2.2 (reflectShiftTest Ψ p)]; rfl
private def timeScale (T r : ℝ) : ℝ := 1 - 2 * r / T
private def timeDilate (T r t : ℝ) : ℝ := r + timeScale T r * t
private def dilatePoint {d : ℕ} (T r : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) := (timeDilate T r p.1, p.2)
private def dilateTest {d : ℕ} (T r : ℝ) (φ : C1PeriodicTest d) : C1PeriodicTest d where
  toFun p := φ (dilatePoint T r p)
  contDiff := φ.contDiff.comp
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
  periodic t k x := φ.periodic (timeDilate T r t) k x
private theorem dilateTest_timeDeriv {d : ℕ} (T r : ℝ) (φ : C1PeriodicTest d)
    (z : ℝ × UnitAddTorus (Fin d)) : (dilateTest T r φ).timeDeriv z =
      timeScale T r * fderiv ℝ φ (dilatePoint T r (cylinderSection d z)) (1, 0) := by
  have h1 := (dilateTest T r φ).hasDerivAt_time z.2 z.1
  have ht0 := (hasDerivAt_const z.1 r).add ((hasDerivAt_id z.1).const_mul (timeScale T r))
  rw [zero_add, mul_one] at ht0
  have h2 := (φ.contDiff.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt z.1
    (ht0.prodMk (hasDerivAt_const z.1 (torusSection d z.2)))
  have hsmul : ((timeScale T r, (0 : EuclideanSpace ℝ (Fin d))) : ℝ × EuclideanSpace ℝ (Fin d)) =
      timeScale T r • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) := by ext <;> simp
  rw [← smul_eq_mul, ← map_smul, ← hsmul]; exact h1.unique h2
private theorem dilateTest_spaceDeriv {d : ℕ} (T r : ℝ) (φ : C1PeriodicTest d)
    (i : Fin d) (z : ℝ × UnitAddTorus (Fin d)) : (dilateTest T r φ).spaceDeriv i z =
      fderiv ℝ φ (dilatePoint T r (cylinderSection d z)) (0, EuclideanSpace.single i 1) := by
  change fderiv ℝ (dilateTest T r φ) (z.1, torusSection d z.2) (0, EuclideanSpace.single i 1) = _
  rw [← (dilateTest T r φ).partialDeriv_slice]
  have h := (φ.contDiff.differentiable (by decide)
    (timeDilate T r z.1, torusSection d z.2)).hasFDerivAt.comp (torusSection d z.2)
    (hasFDerivAt_prodMk_right (timeDilate T r z.1) (torusSection d z.2))
  exact congrArg (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
    A (EuclideanSpace.single i 1)) h.fderiv
private def timeBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) where
  rIn := r / 2; rOut := r; rIn_pos := half_pos hr; rIn_lt_rOut := half_lt_self hr
private def timeKernel (r : ℝ) (hr : 0 < r) : ℝ → ℝ := (timeBump r hr).normed volume
private theorem timeKernel_contDiff {r : ℝ} (hr : 0 < r) : ContDiff ℝ 1 (timeKernel r hr) :=
  (timeBump r hr).contDiff_normed (n := 1)
private theorem timeKernel_nonneg {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 ≤ timeKernel r hr s :=
  (timeBump r hr).nonneg_normed s
private theorem timeKernel_integral {r : ℝ} (hr : 0 < r) : ∫ s, timeKernel r hr s = 1 :=
  (timeBump r hr).integral_normed
private theorem timeKernel_eq_zero_of_le_abs {r : ℝ} (hr : 0 < r) {s : ℝ}
    (hs : r ≤ |s|) : timeKernel r hr s = 0 := by
  apply Function.notMem_support.mp
  rw [timeKernel, (timeBump r hr).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
  exact not_lt_of_ge hs
private def spaceTimeKernel {d : ℕ} (r : ℝ) (hr : 0 < r) (n : ℕ) : C1PeriodicTest d :=
  C1PeriodicTest.separated (timeKernel r hr) (timeKernel_contDiff hr)
    (TorusDensity.torusSmoothKernel d n)
private def approxTest {d : ℕ} (T r : ℝ) (hr : 0 < r) (n : ℕ)
    {h : ℝ × UnitAddTorus (Fin d) → ℝ} (hh : Integrable h (cylinderMeasure d T)) :
    C1PeriodicTest d := dilateTest T r (smoothCylTest T (spaceTimeKernel r hr n) hh)
private def approxOp {d : ℕ} (T r : ℝ) (hr : 0 < r) (n : ℕ)
    (h : ℝ × UnitAddTorus (Fin d) → ℝ) (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  smoothCylFun T (spaceTimeKernel r hr n) h (dilatePoint T r (cylinderSection d z))
private theorem approxTest_spaceDeriv {d : ℕ} (T r : ℝ) (hr : 0 < r) (n : ℕ)
    {i : Fin d} {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : HasWeakSpaceDeriv (T := T) i f g) (z : ℝ × UnitAddTorus (Fin d)) :
    (approxTest T r hr n hfg.1).spaceDeriv i z = approxOp T r hr n g z := by
  dsimp [approxTest, approxOp]; rw [dilateTest_spaceDeriv]
  exact fderiv_smoothCylFun_space_eq (spaceTimeKernel r hr n) hfg
    (dilatePoint T r (cylinderSection d z))
private theorem timeDilate_mem_Icc {T r t : ℝ} (hr : 0 < r) (hrT : 2 * r < T)
    (ht : t ∈ Icc 0 T) : timeDilate T r t ∈ Icc r (T - r) := by
  have hT : 0 < T := by linarith
  have hscale_nonneg : 0 ≤ timeScale T r := by
    unfold timeScale; rw [sub_nonneg, div_le_iff₀ hT]; linarith
  have hscale_mul : timeScale T r * T = T - 2 * r := by
    unfold timeScale; rw [sub_mul, one_mul, div_mul_cancel₀ _ hT.ne']
  exact ⟨by unfold timeDilate; linarith [mul_nonneg hscale_nonneg ht.1],
    by unfold timeDilate; linarith [mul_le_mul_of_nonneg_left ht.2 hscale_nonneg]⟩
private theorem approxTest_timeDeriv_of_mem_Icc {d : ℕ} {T r : ℝ} (hr : 0 < r)
    (hrT : 2 * r < T) (n : ℕ) {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : HasWeakTimeDeriv (T := T) f g) {z : ℝ × UnitAddTorus (Fin d)} (hz : z.1 ∈ Icc 0 T) :
    (approxTest T r hr n hfg.1).timeDeriv z = timeScale T r * approxOp T r hr n g z := by
  dsimp [approxTest, approxOp]; rw [dilateTest_timeDeriv]; congr 1
  apply fderiv_smoothCylFun_time_eq (spaceTimeKernel r hr n) hfg
  have ht := timeDilate_mem_Icc hr hrT hz
  refine ⟨fun x => ?_, fun x => ?_⟩
  · dsimp [reflectShiftTest, spaceTimeKernel, dilatePoint, cylinderSection]
    rw [sub_zero, timeKernel_eq_zero_of_le_abs hr (ht.1.trans (le_abs_self _)), zero_mul]
  · dsimp [reflectShiftTest, spaceTimeKernel, dilatePoint, cylinderSection]
    have habs : r ≤ |timeDilate T r z.1 - T| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2]
    rw [timeKernel_eq_zero_of_le_abs hr habs, zero_mul]
private instance torusNegInvariant (d : ℕ) : (torusMeasure d).IsNegInvariant :=
  ⟨(measurePreserving_pi (fun _ : Fin d => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle)
    (fun _ => Measure.measurePreserving_neg AddCircle.haarAddCircle)).map_eq⟩
private def kernelWeight {d : ℕ} (T r : ℝ) (hr : 0 < r) (n : ℕ)
    (z w : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  timeKernel r hr (timeDilate T r z.1 - w.1) *
    (TorusDensity.torusSmoothKernel d n).toTorus (z.2 - w.2)
private theorem spaceTimeKernel_dilate_eq_kernelWeight {d : ℕ} (T r : ℝ) (hr : 0 < r) (n : ℕ)
    (z w : ℝ × UnitAddTorus (Fin d)) :
    spaceTimeKernel r hr n (dilatePoint T r (cylinderSection d z) - cylinderSection d w) =
      kernelWeight T r hr n z w := by
  have hq (a : UnitAddTorus (Fin d)) : torusQuotient d (torusSection d a) = a :=
    (cellEquiv d).symm_apply_apply a
  dsimp [spaceTimeKernel, kernelWeight, dilatePoint, cylinderSection]; congr 1
  rw [← (TorusDensity.torusSmoothKernel d n).toTorus_lift]
  change (TorusDensity.torusSmoothKernel d n).toTorus
    (torusQuotient d (torusSection d z.2) - torusQuotient d (torusSection d w.2)) = _
  rw [hq, hq]
private theorem approxOp_eq_integral_kernelWeight {d : ℕ} (T r : ℝ) (hr : 0 < r) (n : ℕ)
    (h : ℝ × UnitAddTorus (Fin d) → ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    approxOp T r hr n h z = ∫ w, h w * kernelWeight T r hr n z w ∂cylinderMeasure d T := by
  dsimp [approxOp, smoothCylFun]; simp_rw [spaceTimeKernel_dilate_eq_kernelWeight]
private theorem kernelWeight_nonneg {d : ℕ} (T r : ℝ) (hr : 0 < r) (n : ℕ)
    (z w : ℝ × UnitAddTorus (Fin d)) : 0 ≤ kernelWeight T r hr n z w :=
  mul_nonneg (timeKernel_nonneg hr _) ((TorusDensity.torusSmoothKernel_properties d n).1 _)
private theorem integrable_kernelWeight_right {d : ℕ} (T r : ℝ) (hr : 0 < r) (n : ℕ)
    (z : ℝ × UnitAddTorus (Fin d)) : Integrable (kernelWeight T r hr n z) (cylinderMeasure d T) :=
  integrable_mul_test (integrable_const (1 : ℝ)) ((reflectShiftTest (spaceTimeKernel r hr n)
      (dilatePoint T r (cylinderSection d z))).toCylinder_memLp_top T) |>.congr
    (Eventually.of_forall fun w => by simp [one_mul, spaceTimeKernel_dilate_eq_kernelWeight])
private theorem integral_timeKernel_Ioo {T r : ℝ} (hr : 0 < r) (hrT : 2 * r < T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ s in Ioo 0 T, timeKernel r hr (timeDilate T r t - s) = 1 := by
  have htd := timeDilate_mem_Icc hr hrT ht
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_sub_left_eq_self _ volume, timeKernel_integral hr]
  · intro s hs; apply timeKernel_eq_zero_of_le_abs hr
    have hs' : s ≤ 0 ∨ T ≤ s := by by_contra! h; exact hs ⟨h.1, h.2⟩
    rcases hs' with hs0 | hsT
    · rw [abs_of_nonneg (by linarith [htd.1])]; linarith [htd.1]
    · rw [abs_of_nonpos (by linarith [htd.2])]; linarith [htd.2]
private theorem integral_kernelWeight_right {d : ℕ} {T r : ℝ} (hr : 0 < r) (hrT : 2 * r < T)
    (n : ℕ) {z : ℝ × UnitAddTorus (Fin d)} (hz : z.1 ∈ Icc 0 T) :
    ∫ w, kernelWeight T r hr n z w ∂cylinderMeasure d T = 1 := by
  unfold cylinderMeasure kernelWeight
  rw [integral_prod_mul (fun s => timeKernel r hr (timeDilate T r z.1 - s))
    (fun y => (TorusDensity.torusSmoothKernel d n).toTorus (z.2 - y)),
    integral_timeKernel_Ioo hr hrT hz, integral_sub_left_eq_self _ (torusMeasure d),
    (TorusDensity.torusSmoothKernel_properties d n).2, mul_one]
private theorem lintegral_kernelWeight_left_le {d : ℕ} {T r : ℝ} (hr : 0 < r) (hrT : 2 * r < T)
    (n : ℕ) (w : ℝ × UnitAddTorus (Fin d)) :
    ∫⁻ z, ENNReal.ofReal (kernelWeight T r hr n z w) ∂cylinderMeasure d T ≤
      ENNReal.ofReal (timeScale T r)⁻¹ := by
  have hT : 0 < T := by linarith
  have hscale : 0 < timeScale T r := by unfold timeScale; rw [sub_pos, div_lt_iff₀ hT]; linarith
  unfold cylinderMeasure kernelWeight; simp_rw [ENNReal.ofReal_mul (timeKernel_nonneg hr _)]
  have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal (timeKernel r hr (timeDilate T r t - w.1))) :=
    ENNReal.measurable_ofReal.comp ((timeKernel_contDiff hr).continuous.measurable.comp
      ((measurable_const.add (measurable_const.mul measurable_id)).sub measurable_const))
  have hm2 : Measurable (fun x : UnitAddTorus (Fin d) =>
      ENNReal.ofReal ((TorusDensity.torusSmoothKernel d n).toTorus (x - w.2))) :=
    ENNReal.measurable_ofReal.comp
      ((TorusDensity.continuous_toTorus _).measurable.comp (measurable_id.sub measurable_const))
  rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
  have h2 : ∫⁻ x, ENNReal.ofReal
      ((TorusDensity.torusSmoothKernel d n).toTorus (x - w.2)) ∂torusMeasure d = 1 := by
    rw [lintegral_sub_right_eq_self
      (fun x => ENNReal.ofReal ((TorusDensity.torusSmoothKernel d n).toTorus x)),
      ← ofReal_integral_eq_lintegral_ofReal
        ((TorusDensity.continuous_toTorus _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall (TorusDensity.torusSmoothKernel_properties d n).1),
      (TorusDensity.torusSmoothKernel_properties d n).2, ENNReal.ofReal_one]
  rw [h2, mul_one]; refine (setLIntegral_le_lintegral (Ioo 0 T) _).trans ?_
  have hshift : (fun t : ℝ => ENNReal.ofReal (timeKernel r hr (timeDilate T r t - w.1))) =
      fun t : ℝ => ENNReal.ofReal
        (timeKernel r hr (timeScale T r * (t + (r - w.1) / timeScale T r))) := by
    ext t; congr 2; unfold timeDilate; rw [mul_add, mul_div_cancel₀ _ hscale.ne']; ring
  rw [hshift, lintegral_add_right_eq_self
    (fun t : ℝ => ENNReal.ofReal (timeKernel r hr (timeScale T r * t))),
    ← ofReal_integral_eq_lintegral_ofReal ((show Integrable (timeKernel r hr) volume from
        (timeBump r hr).integrable_normed).comp_mul_left' hscale.ne')
      (Eventually.of_forall fun _ => timeKernel_nonneg hr _),
    Measure.integral_comp_mul_left, timeKernel_integral hr, smul_eq_mul, mul_one,
    abs_of_pos (inv_pos.mpr hscale)]
private theorem continuous_kernelWeight {d : ℕ} (T r : ℝ) (hr : 0 < r) (n : ℕ) :
    Continuous (Function.uncurry (kernelWeight (d := d) T r hr n)) := by
  change Continuous (fun p : (ℝ × UnitAddTorus (Fin d)) × (ℝ × UnitAddTorus (Fin d)) =>
    timeKernel r hr (r + timeScale T r * p.1.1 - p.2.1) *
      (TorusDensity.torusSmoothKernel d n).toTorus (p.1.2 - p.2.2))
  exact ((timeKernel_contDiff hr).continuous.comp
    ((continuous_const.add (continuous_const.mul (continuous_fst.comp continuous_fst))).sub
      (continuous_fst.comp continuous_snd))).mul ((TorusDensity.continuous_toTorus _).comp
      ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)))
private theorem eLpNorm_approxOp_le {d : ℕ} {T r : ℝ} (hr : 0 < r) (hrT : 2 * r < T) (n : ℕ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {v : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hv : MemLp v p (cylinderMeasure d T)) : eLpNorm (approxOp T r hr n v) p (cylinderMeasure d T) ≤
      ENNReal.ofReal (timeScale T r)⁻¹ ^ p.toReal⁻¹ * eLpNorm v p (cylinderMeasure d T) := by
  let μ := cylinderMeasure d T
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hv_int : Integrable v μ := hv.integrable (Fact.out : 1 ≤ p)
  have h_app_meas : AEStronglyMeasurable (approxOp T r hr n v) μ :=
    ((approxTest T r hr n hv_int).toCylinder_memLp_top T).aestronglyMeasurable
  have h_pt : ∀ᵐ z ∂μ, ‖approxOp T r hr n v z‖ₑ ^ p.toReal ≤
      ∫⁻ w, ENNReal.ofReal (kernelWeight T r hr n z w) * ‖v w‖ₑ ^ p.toReal ∂μ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with z hz
    let m (w : ℝ × UnitAddTorus (Fin d)) : ℝ≥0∞ := ENNReal.ofReal (kernelWeight T r hr n z w)
    have hm_meas : Measurable m := ENNReal.measurable_ofReal.comp
      ((continuous_kernelWeight T r hr n).comp (continuous_const.prodMk continuous_id)).measurable
    let ν : Measure (ℝ × UnitAddTorus (Fin d)) := μ.withDensity m
    have hν_univ : ν univ = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_kernelWeight_right T r hr n z)
          (Eventually.of_forall (kernelWeight_nonneg T r hr n z)),
        integral_kernelWeight_right hr hrT n (Ioo_subset_Icc_self hz), ENNReal.ofReal_one]
    have hv_ν : AEStronglyMeasurable v ν :=
      hv.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous μ m)
    have h1 : ‖approxOp T r hr n v z‖ₑ ≤ eLpNorm v 1 ν := by
      rw [approxOp_eq_integral_kernelWeight, eLpNorm_one_eq_lintegral_enorm hv_ν,
        lintegral_withDensity_eq_lintegral_mul₀ hm_meas.aemeasurable hv.aestronglyMeasurable.enorm]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
      rw [Pi.mul_apply, enorm_mul,
        Real.enorm_eq_ofReal (kernelWeight_nonneg T r hr n z w), mul_comm]
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p) hv_ν
    simp only [hν_univ, ENNReal.one_rpow, mul_one] at h2
    have h3 : ‖approxOp T r hr n v z‖ₑ ^ p.toReal ≤ (eLpNorm v p ν) ^ p.toReal :=
      ENNReal.rpow_le_rpow (h1.trans h2) hp_pos.le
    rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hv_ν, one_div,
      ENNReal.rpow_inv_rpow hp_pos.ne', lintegral_withDensity_eq_lintegral_mul₀ hm_meas.aemeasurable
        (hv.aestronglyMeasurable.enorm.pow_const p.toReal)] at h3
  have h_int_le := lintegral_mono_ae h_pt
  have h_prod_meas : AEMeasurable
      (fun p_zw : (ℝ × UnitAddTorus (Fin d)) × (ℝ × UnitAddTorus (Fin d)) =>
        ENNReal.ofReal (kernelWeight T r hr n p_zw.1 p_zw.2) * ‖v p_zw.2‖ₑ ^ p.toReal) (μ.prod μ) :=
    (ENNReal.measurable_ofReal.comp (continuous_kernelWeight T r hr n).measurable).aemeasurable.mul
      ((hv.aestronglyMeasurable.enorm.pow_const p.toReal).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  rw [lintegral_lintegral_swap h_prod_meas] at h_int_le
  have h_swap_le :
      (∫⁻ w, ∫⁻ z, ENNReal.ofReal (kernelWeight T r hr n z w) * ‖v w‖ₑ ^ p.toReal ∂μ ∂μ) ≤
        ENNReal.ofReal (timeScale T r)⁻¹ * ∫⁻ w, ‖v w‖ₑ ^ p.toReal ∂μ := by
    rw [← lintegral_const_mul'' _ (hv.aestronglyMeasurable.enorm.pow_const p.toReal)]
    refine lintegral_mono fun w => ?_
    have hm_z : Measurable (fun z => ENNReal.ofReal (kernelWeight T r hr n z w)) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_kernelWeight T r hr n).comp (continuous_id.prodMk continuous_const)).measurable
    rw [lintegral_mul_const'' _ hm_z.aemeasurable]
    exact mul_le_mul_left (lintegral_kernelWeight_left_le hr hrT n w) _
  have h_tot := h_int_le.trans h_swap_le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp h_app_meas,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hv.aestronglyMeasurable, one_div,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp_pos.le)]
  exact ENNReal.rpow_le_rpow h_tot (inv_nonneg.mpr hp_pos.le)
private theorem torusSmoothKernel_integral_dist_tendsto (d : ℕ) : Tendsto (fun n : ℕ =>
      ∫ a, (TorusDensity.torusSmoothKernel d n).toTorus a * dist a 0 ∂torusMeasure d)
      atTop (𝓝 0) := by
  have h0 : (TorusDensity.torusSmoothPeak d).toTorus 0 = 1 := by
    have h := (TorusDensity.torusSmoothPeak d).toTorus_lift 0
    rw [show torusQuotient d 0 = 0 from by ext i; simp [torusQuotient]] at h
    simpa [TorusDensity.torusSmoothPeak] using h
  have hlt (a : UnitAddTorus (Fin d)) (_ : a ∈ (univ : Set _)) (ha : a ≠ 0) :
      (TorusDensity.torusSmoothPeak d).toTorus a < (TorusDensity.torusSmoothPeak d).toTorus 0 := by
    rw [h0]; change Real.exp (∑ i : Fin d, (Real.cos (2 * Real.pi * (torusSection d a) i) - 1)) < 1
    rw [Real.exp_lt_one_iff]
    have hex : ∃ i : Fin d, Real.cos (2 * Real.pi * (torusSection d a) i) ≠ 1 := by
      by_contra! h; apply ha
      have ha' : torusQuotient d (torusSection d a) = a := (cellEquiv d).symm_apply_apply a
      rw [← ha']; ext i; apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (h i)
      exact ⟨n, by simpa only [zsmul_eq_mul, mul_one] using
        (by nlinarith [Real.pi_pos] : (n : ℝ) = (torusSection d a) i)⟩
    obtain ⟨i, hi⟩ := hex
    simpa using Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) =>
        sub_nonpos.mpr (Real.cos_le_one (2 * Real.pi * (torusSection d a) j)))
      ⟨i, Finset.mem_univ _, sub_neg.mpr (lt_of_le_of_ne (Real.cos_le_one _) hi)⟩
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := torusMeasure d) (g := fun a : UnitAddTorus (Fin d) => dist a 0)
    (x₀ := (0 : UnitAddTorus (Fin d))) isCompact_univ
    (TorusDensity.continuous_toTorus (TorusDensity.torusSmoothPeak d)).continuousOn
    hlt (fun a _ => (Real.exp_pos _).le) (by simp [h0]) (by simp)
    (continuous_id.dist continuous_const).continuousOn
  simpa only [setIntegral_univ, dist_self, TorusDensity.torusSmoothKernel,
    SmoothPeriodic.toTorus, mul_assoc, integral_const_mul, smul_eq_mul] using h
private theorem norm_approxOp_sub_le_of_continuous {d : ℕ} {T r : ℝ}
    (hr : 0 < r) (hrT : 2 * r < T) (n : ℕ) {w : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hw_cont : Continuous w) {M η δ : ℝ} (hM0 : 0 ≤ M) (hwM : ∀ y, ‖w y‖ ≤ M)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hrδ : 2 * r < δ) (hw_uc : ∀ y z, dist y z < δ → ‖w y - w z‖ ≤ η / 2)
    {z : ℝ × UnitAddTorus (Fin d)} (hz : z.1 ∈ Icc 0 T) :
    ‖approxOp T r hr n w z - w z‖ ≤ η / 2 + (2 * M / δ) *
      ∫ a, (TorusDensity.torusSmoothKernel d n).toTorus a * dist a 0 ∂torusMeasure d := by
  have hT : 0 < T := by linarith
  let μ := cylinderMeasure d T
  have hm_int : Integrable (kernelWeight T r hr n z) μ := integrable_kernelWeight_right T r hr n z
  have hw_int : Integrable w μ :=
    (integrable_const M).mono' hw_cont.aestronglyMeasurable (Eventually.of_forall hwM)
  have hwm_int : Integrable (fun y => w y * kernelWeight T r hr n z y) μ :=
    integrable_mul_test hw_int ((reflectShiftTest (spaceTimeKernel r hr n)
      (dilatePoint T r (cylinderSection d z))).toCylinder_memLp_top T) |>.congr
      (Eventually.of_forall fun y => by simp [spaceTimeKernel_dilate_eq_kernelWeight])
  have h_sub_eq : approxOp T r hr n w z - w z =
      ∫ y, (w y - w z) * kernelWeight T r hr n z y ∂μ := by
    have h_int_sub : (∫ y, (w y - w z) * kernelWeight T r hr n z y ∂μ) =
        (∫ y, w y * kernelWeight T r hr n z y ∂μ) - ∫ y, w z * kernelWeight T r hr n z y ∂μ := by
      rw [← integral_sub hwm_int (hm_int.const_mul (w z))]
      exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
    rw [h_int_sub, ← approxOp_eq_integral_kernelWeight, integral_const_mul,
      integral_kernelWeight_right hr hrT n hz, mul_one]
  obtain ⟨C_d, hC_d⟩ := (HasCompactSupport.of_compactSpace
    (fun a : UnitAddTorus (Fin d) => (2 * M / δ) * dist a 0)).exists_bound_of_continuous
    (continuous_const.mul (continuous_id.dist continuous_const))
  have h_part2 : Integrable (fun y : ℝ × UnitAddTorus (Fin d) =>
      ((2 * M / δ) * dist (z.2 - y.2) 0) * kernelWeight T r hr n z y) μ :=
    hm_int.bdd_mul ((continuous_const.mul ((continuous_const.sub continuous_snd).dist
      continuous_const)).aestronglyMeasurable) (Eventually.of_forall fun y => hC_d (z.2 - y.2))
  have h_split : (fun y : ℝ × UnitAddTorus (Fin d) =>
      (η / 2 + (2 * M / δ) * dist (z.2 - y.2) 0) * kernelWeight T r hr n z y) =
      fun y => (η / 2) * kernelWeight T r hr n z y +
        ((2 * M / δ) * dist (z.2 - y.2) 0) * kernelWeight T r hr n z y := by ext y; ring
  have hdist_int : Integrable (fun y : ℝ × UnitAddTorus (Fin d) =>
      (η / 2 + (2 * M / δ) * dist (z.2 - y.2) 0) * kernelWeight T r hr n z y) μ := by
    rw [h_split]; exact (hm_int.const_mul (η / 2)).add h_part2
  have h_rhs_int :
      (∫ y, (η / 2 + (2 * M / δ) * dist (z.2 - y.2) 0) * kernelWeight T r hr n z y ∂μ) =
        η / 2 + (2 * M / δ) *
          ∫ a, (TorusDensity.torusSmoothKernel d n).toTorus a * dist a 0 ∂torusMeasure d := by
    rw [h_split, integral_add (hm_int.const_mul (η / 2)) h_part2,
      integral_const_mul, integral_kernelWeight_right hr hrT n hz, mul_one]
    congr 1
    have h_p2_eq : (fun y : ℝ × UnitAddTorus (Fin d) =>
        ((2 * M / δ) * dist (z.2 - y.2) 0) * kernelWeight T r hr n z y) =
        fun y => timeKernel r hr (timeDilate T r z.1 - y.1) *
          ((2 * M / δ) * ((TorusDensity.torusSmoothKernel d n).toTorus (z.2 - y.2) *
            dist (z.2 - y.2) 0)) := by ext y; dsimp [kernelWeight]; ring
    rw [h_p2_eq]; unfold μ cylinderMeasure
    rw [integral_prod_mul (fun s => timeKernel r hr (timeDilate T r z.1 - s))
      (fun y => (2 * M / δ) *
        ((TorusDensity.torusSmoothKernel d n).toTorus (z.2 - y) * dist (z.2 - y) 0)),
      integral_timeKernel_Ioo hr hrT hz, one_mul, integral_const_mul, integral_sub_left_eq_self
        (fun a => (TorusDensity.torusSmoothKernel d n).toTorus a * dist a 0) (torusMeasure d)]
  rw [h_sub_eq, ← h_rhs_int]
  refine norm_integral_le_of_norm_le hdist_int (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (kernelWeight_nonneg T r hr n z y)]
  by_cases htk : timeKernel r hr (timeDilate T r z.1 - y.1) = 0
  · simp [kernelWeight, htk]
  · refine mul_le_mul_of_nonneg_right ?_ (kernelWeight_nonneg T r hr n z y)
    have hlt_r : |timeDilate T r z.1 - y.1| < r := by
      by_contra! hge; exact htk (timeKernel_eq_zero_of_le_abs hr hge)
    have htd_diff : |timeDilate T r z.1 - z.1| ≤ r := by
      have heq : timeDilate T r z.1 - z.1 = r - (2 * r / T) * z.1 := by
        unfold timeDilate timeScale; ring
      rw [heq, abs_le]
      have h2r : (0 : ℝ) ≤ 2 * r := by linarith
      have h0 : 0 ≤ (2 * r / T) * z.1 := mul_nonneg (div_nonneg h2r hT.le) hz.1
      have h1 : (2 * r / T) * z.1 ≤ 2 * r := by
        simpa [div_mul_cancel₀ _ hT.ne'] using mul_le_mul_of_nonneg_left hz.2 (div_nonneg h2r hT.le)
      constructor <;> linarith
    have hyz1 : dist y.1 z.1 < δ := by
      rw [Real.dist_eq]
      calc |y.1 - z.1| = |(y.1 - timeDilate T r z.1) + (timeDilate T r z.1 - z.1)| := by ring_nf
        _ ≤ |y.1 - timeDilate T r z.1| + |timeDilate T r z.1 - z.1| := abs_add_le _ _
        _ = |timeDilate T r z.1 - y.1| + |timeDilate T r z.1 - z.1| := by rw [abs_sub_comm]
        _ < r + r := add_lt_add_of_lt_of_le hlt_r htd_diff
        _ < δ := by linarith
    have hdist_sub : dist (z.2 - y.2) 0 = dist y.2 z.2 := by
      rw [dist_eq_norm, sub_zero, dist_comm, dist_eq_norm]
    have h2M_nonneg : (0 : ℝ) ≤ 2 * M := by linarith
    by_cases hyz2 : dist y.2 z.2 < δ
    · have hyz : dist y z < δ := by rw [Prod.dist_eq]; exact max_lt hyz1 hyz2
      linarith [hw_uc y z hyz, mul_nonneg (div_nonneg h2M_nonneg hδ.le)
        (dist_nonneg : 0 ≤ dist (z.2 - y.2) 0)]
    · have hge : δ ≤ dist (z.2 - y.2) 0 := by rw [hdist_sub]; exact le_of_not_gt hyz2
      have h2M : 2 * M ≤ (2 * M / δ) * dist (z.2 - y.2) 0 := by
        simpa [div_mul_cancel₀ _ hδ.ne'] using
          mul_le_mul_of_nonneg_left hge (div_nonneg h2M_nonneg hδ.le)
      linarith [norm_sub_le (w y) (w z), hwM y, hwM z]
/-! ## Section 3: Density of `C¹` periodic tests (`Cylinder-Sobolev-Test-Density`) -/
private def radSeq (T : ℝ) (k : ℕ) : ℝ := T / (4 * ((k : ℝ) + 1))
private theorem radSeq_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < radSeq T k :=
  div_pos hT (by positivity)
private theorem two_mul_radSeq_lt {T : ℝ} (hT : 0 < T) (k : ℕ) : 2 * radSeq T k < T := by
  unfold radSeq
  have hk : (1 : ℝ) < 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [show 2 * (T / (4 * ((k : ℝ) + 1))) = T / (2 * ((k : ℝ) + 1)) by
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring]
  exact (div_lt_div_of_pos_left hT zero_lt_one hk).trans_eq (div_one T)
private theorem timeScale_radSeq_eq {T : ℝ} (hT : 0 < T) (k : ℕ) :
    timeScale T (radSeq T k) = 1 - (2 * ((k : ℝ) + 1))⁻¹ := by
  unfold timeScale radSeq; field_simp [hT.ne']; ring
private theorem half_le_timeScale_radSeq {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (1 / 2 : ℝ) ≤ timeScale T (radSeq T k) := by
  rw [timeScale_radSeq_eq hT k]
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) k] :
    (2 : ℝ) ≤ 2 * ((k : ℝ) + 1))]
private theorem inv_timeScale_radSeq_le_two {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (timeScale T (radSeq T k))⁻¹ ≤ 2 := by
  have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (half_le_timeScale_radSeq hT k)
  norm_num at h; exact h
private def approxSeq {d : ℕ} (T : ℝ) (hT : 0 < T) (k : ℕ)
    (h : ℝ × UnitAddTorus (Fin d) → ℝ) : ℝ × UnitAddTorus (Fin d) → ℝ :=
  approxOp T (radSeq T k) (radSeq_pos hT k) k h
private theorem eLpNorm_approxSeq_le {d : ℕ} {T : ℝ} (hT : 0 < T) (k : ℕ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {v : ℝ × UnitAddTorus (Fin d) → ℝ} (hv : MemLp v p (cylinderMeasure d T)) :
    eLpNorm (approxSeq T hT k v) p (cylinderMeasure d T) ≤
      2 * eLpNorm v p (cylinderMeasure d T) := by
  refine (eLpNorm_approxOp_le (radSeq_pos hT k) (two_mul_radSeq_lt hT k) k hp hv).trans ?_
  gcongr
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (inv_timeScale_radSeq_le_two hT k))
    (by positivity)).trans ((ENNReal.rpow_le_rpow_of_exponent_le (by simp)
      (inv_le_one_of_one_le₀ hp1)).trans_eq (by simp [ENNReal.ofReal_ofNat]))
private theorem approxSeq_sub {d : ℕ} {T : ℝ} (hT : 0 < T) (k : ℕ)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (hg : Integrable g (cylinderMeasure d T)) :
    approxSeq T hT k (f - g) = approxSeq T hT k f - approxSeq T hT k g := by
  ext z
  let ψ := reflectShiftTest (spaceTimeKernel (radSeq T k) (radSeq_pos hT k) k)
    (dilatePoint T (radSeq T k) (cylinderSection d z))
  change ∫ w, (f w - g w) * ψ.toCylinder w ∂cylinderMeasure d T =
    (∫ w, f w * ψ.toCylinder w ∂cylinderMeasure d T) -
      ∫ w, g w * ψ.toCylinder w ∂cylinderMeasure d T
  rw [← integral_sub (integrable_mul_test hf (ψ.toCylinder_memLp_top T))
    (integrable_mul_test hg (ψ.toCylinder_memLp_top T))]
  exact integral_congr_ae (Eventually.of_forall fun _ => by simp [sub_mul])
private theorem tendsto_approxSeq_eLpNorm_of_hasCompactSupport {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hw_supp : HasCompactSupport w) (hw_cont : Continuous w) :
    Tendsto (fun k : ℕ => eLpNorm (approxSeq T hT k w - w) p (cylinderMeasure d T))
      atTop (𝓝 0) := by
  let μ := cylinderMeasure d T
  have h_ae_bound : ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
      ∀ᵐ z ∂μ, ‖(approxSeq T hT k w - w) z‖ ≤ η := by
    intro η hη
    obtain ⟨M₀, hM₀⟩ := hw_supp.exists_bound_of_continuous hw_cont
    let M : ℝ := max M₀ 0
    have hwM (y : ℝ × UnitAddTorus (Fin d)) : ‖w y‖ ≤ M := (hM₀ y).trans (le_max_left _ _)
    obtain ⟨δ, hδ, hw_uc⟩ := Metric.uniformContinuous_iff.mp
      (hw_supp.uniformContinuous_of_continuous hw_cont) (η / 2) (half_pos hη)
    have hrad_lim : Tendsto (fun k : ℕ => 2 * radSeq T k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (2 * T / 4) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 ((2 * T / 4) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
      simpa [radSeq, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h1
    have hdist_lim : Tendsto (fun k : ℕ => (2 * M / δ) *
        ∫ a, (TorusDensity.torusSmoothKernel d k).toTorus a * dist a 0 ∂torusMeasure d)
        atTop (𝓝 0) := by
      simpa using (torusSmoothKernel_integral_dist_tendsto d).const_mul (2 * M / δ)
    filter_upwards [hrad_lim.eventually (gt_mem_nhds hδ),
      hdist_lim.eventually (gt_mem_nhds (half_pos hη))] with k hk_r hk_d
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with z hz
    have hle := norm_approxOp_sub_le_of_continuous (radSeq_pos hT k) (two_mul_radSeq_lt hT k) k
      hw_cont (le_max_right _ _) hwM hη.le hδ hk_r
      (fun y z hyz => (hw_uc hyz).le) (Ioo_subset_Icc_self hz)
    dsimp [approxSeq] at hle ⊢; linarith
  have h_bound_lim : Tendsto (fun η : ℝ => μ univ ^ p.toReal⁻¹ * ENNReal.ofReal η)
      (𝓝[>] 0) (𝓝 0) := by
    have hμ_fin : μ univ ^ p.toReal⁻¹ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ)
    simpa using (ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto 0)
      (Or.inr hμ_fin)).mono_left nhdsWithin_le_nhds
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨δ, hδ, hδ_mem⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (h_bound_lim.eventually (ge_mem_nhds hε)))
  have hη_ε : μ univ ^ p.toReal⁻¹ * ENNReal.ofReal (δ / 2) ≤ ε :=
    hδ_mem (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      (half_pos hδ)
  have hw_int : Integrable w μ := hw_cont.integrable_of_hasCompactSupport hw_supp
  filter_upwards [h_ae_bound (δ / 2) (half_pos hδ)] with k hk
  have hm : AEStronglyMeasurable (approxSeq T hT k w - w) μ :=
    (((approxTest T (radSeq T k) (radSeq_pos hT k) k hw_int).toCylinder_memLp_top
      T).aestronglyMeasurable).sub hw_cont.aestronglyMeasurable
  exact (eLpNorm_le_of_ae_bound hm hk).trans (by simpa [one_div] using hη_ε)
private theorem tendsto_approxSeq_eLpNorm {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {h : ℝ × UnitAddTorus (Fin d) → ℝ} (hh : MemLp h p (cylinderMeasure d T)) :
    Tendsto (fun k : ℕ => eLpNorm (approxSeq T hT k h - h) p (cylinderMeasure d T))
      atTop (𝓝 0) := by
  let μ := cylinderMeasure d T
  have : μ.Regular := inferInstance
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  let δ : ℝ≥0∞ := ε / 4
  have hδ0 : δ ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  obtain ⟨w, hw_supp, hw_diff, hw_cont, hw_lp⟩ := hh.exists_hasCompactSupport_eLpNorm_sub_le hp hδ0
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp
    (tendsto_approxSeq_eLpNorm_of_hasCompactSupport (p := p) hT hw_supp hw_cont)) δ hδ0.bot_lt]
    with k hk
  have h_decomp : approxSeq T hT k h - h =
      (approxSeq T hT k (h - w) + (approxSeq T hT k w - w)) - (h - w) := by
    rw [approxSeq_sub hT k (hh.integrable (Fact.out : 1 ≤ p)) (hw_lp.integrable (Fact.out : 1 ≤ p))]
    ext z; simp [Pi.sub_apply]
  rw [h_decomp]
  calc eLpNorm ((approxSeq T hT k (h - w) + (approxSeq T hT k w - w)) - (h - w)) p μ ≤
        eLpNorm (approxSeq T hT k (h - w)) p μ +
          eLpNorm (approxSeq T hT k w - w) p μ + eLpNorm (h - w) p μ :=
      (eLpNorm_sub_le (Fact.out : 1 ≤ p)).trans
        (add_le_add_left (eLpNorm_add_le (Fact.out : 1 ≤ p)) _)
    _ ≤ 2 * eLpNorm (h - w) p μ + δ + eLpNorm (h - w) p μ := by
      gcongr; exact eLpNorm_approxSeq_le hT k hp (hh.sub hw_lp)
    _ ≤ 2 * δ + δ + δ := by gcongr
    _ = ε := by
      dsimp [δ]
      rw [show 2 * (ε / 4) + ε / 4 + ε / 4 = 4 * (ε / 4) by
        calc 2 * (ε / 4) + ε / 4 + ε / 4 = (2 + 1 + 1) * (ε / 4) := by ring
          _ = 4 * (ε / 4) := by norm_num]
      exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
private theorem tendsto_timeScale_approxSeq_eLpNorm {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {h : ℝ × UnitAddTorus (Fin d) → ℝ} (hh : MemLp h p (cylinderMeasure d T)) :
    Tendsto (fun k : ℕ => eLpNorm ((fun z => timeScale T (radSeq T k) * approxSeq T hT k h z) - h)
      p (cylinderMeasure d T)) atTop (𝓝 0) := by
  let μ := cylinderMeasure d T
  have h_le (k : ℕ) : eLpNorm ((fun z => timeScale T (radSeq T k) * approxSeq T hT k h z) - h) p μ ≤
        eLpNorm (approxSeq T hT k h - h) p μ +
          ENNReal.ofReal ((2 * ((k : ℝ) + 1))⁻¹) * eLpNorm h p μ := by
    have h_eq : (fun z => timeScale T (radSeq T k) * approxSeq T hT k h z) - h =
        (timeScale T (radSeq T k) • (approxSeq T hT k h - h)) +
          ((timeScale T (radSeq T k) - 1) • h) := by
      ext z; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h_eq]; refine (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_timeScale_radSeq hT k))]
      have hts_le : timeScale T (radSeq T k) ≤ 1 := by
        rw [timeScale_radSeq_eq hT k]
        linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))]
      exact (mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hts_le) _).trans_eq
        (one_mul _)
    · rw [eLpNorm_const_smul, timeScale_radSeq_eq hT k, sub_sub_cancel_left, enorm_neg,
        Real.enorm_eq_ofReal (by positivity)]
  have h_inv_lim : Tendsto (fun k : ℕ => (2 * ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp
      ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
  have h_zero : Tendsto (fun k : ℕ => eLpNorm (approxSeq T hT k h - h) p μ +
      ENNReal.ofReal ((2 * ((k : ℝ) + 1))⁻¹) * eLpNorm h p μ) atTop (𝓝 0) := by
    simpa using (tendsto_approxSeq_eLpNorm hT hp hh).add
      (ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto 0).comp h_inv_lim)
        (Or.inr hh.eLpNorm_ne_top))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero (fun _ => zero_le) h_le
private theorem tendsto_approxTest_timeDeriv_eLpNorm {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ} (hfg : HasWeakTimeDeriv (T := T) f g)
    (hg : MemLp g p (cylinderMeasure d T)) : Tendsto (fun k => eLpNorm
      ((approxTest T (radSeq T k) (radSeq_pos hT k) k hfg.1).timeDeriv - g)
      p (cylinderMeasure d T)) atTop (𝓝 0) := by
  refine (tendsto_timeScale_approxSeq_eLpNorm hT hp hg).congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioo)] with z hz
  simp only [Pi.sub_apply]
  rw [approxTest_timeDeriv_of_mem_Icc (radSeq_pos hT k) (two_mul_radSeq_lt hT k) k hfg
    (Ioo_subset_Icc_self hz)]; rfl
private theorem tendsto_approxTest_spaceDeriv_eLpNorm {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {i : Fin d}
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ} (hfg : HasWeakSpaceDeriv (T := T) i f g)
    (hg : MemLp g p (cylinderMeasure d T)) : Tendsto (fun k => eLpNorm
      ((approxTest T (radSeq T k) (radSeq_pos hT k) k hfg.1).spaceDeriv i - g)
      p (cylinderMeasure d T)) atTop (𝓝 0) := by
  refine (tendsto_approxSeq_eLpNorm hT hp hg).congr fun k => ?_
  congr 1; ext z; simp only [Pi.sub_apply]
  rw [approxTest_spaceDeriv T (radSeq T k) (radSeq_pos hT k) k hfg z]; rfl
/-- **Evans, §5.3.3, Theorem 3 on the cylinder (`Cylinder-Sobolev-Test-Density`):**
for `1 ≤ p < ∞` and `u : SobolevGraph d T p`, there is a sequence of periodic `C¹` tests `φ_k`
whose values, time derivatives, and spatial derivatives converge in `L^p(cylinderMeasure d T)`
to the respective coordinates of `u`. -/
theorem cylinder_sobolev_test_density {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : SobolevGraph d T p) : ∃ φ : ℕ → C1PeriodicTest d, Tendsto (fun k => eLpNorm
        ((φ k).toCylinder - (valueMap d T p u : ℝ × UnitAddTorus (Fin d) → ℝ))
        p (cylinderMeasure d T)) atTop (𝓝 0) ∧ Tendsto (fun k => eLpNorm
        ((φ k).timeDeriv - (timeDerivativeMap d T p u : ℝ × UnitAddTorus (Fin d) → ℝ))
        p (cylinderMeasure d T)) atTop (𝓝 0) ∧ ∀ i : Fin d, Tendsto (fun k => eLpNorm
        ((φ k).spaceDeriv i - (spaceDerivativeMap d T p i u : ℝ × UnitAddTorus (Fin d) → ℝ))
        p (cylinderMeasure d T)) atTop (𝓝 0) := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨fun _ => C1PeriodicTest.one d, ?_, ?_, fun _ => ?_⟩
    all_goals
      have hμ : cylinderMeasure d T = 0 := by simp [cylinderMeasure, Ioo_eq_empty_of_le hT]
      simp [hμ]
  · obtain ⟨ht, hx⟩ := (mem_weakGraph_iff u.1).mp u.2
    exact ⟨fun k => approxTest T (radSeq T k) (radSeq_pos hT k) k ht.1,
      tendsto_approxSeq_eLpNorm hT hp (Lp.memLp (valueMap d T p u)),
      tendsto_approxTest_timeDeriv_eLpNorm hT hp ht (Lp.memLp (timeDerivativeMap d T p u)),
      fun i => tendsto_approxTest_spaceDeriv_eLpNorm hT hp (hx i)
        (Lp.memLp (spaceDerivativeMap d T p i u))⟩
/-! ## Section 4: Smooth chain rule (`Cylinder-Smooth-Chain-Rule`) -/
private def c1PeriodicTestComp {d : ℕ} (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    (φ : C1PeriodicTest d) : C1PeriodicTest d where
  toFun := G ∘ φ; contDiff := hG.comp φ.contDiff; periodic t k x := congrArg G (φ.periodic t k x)
private theorem c1PeriodicTestComp_fderiv_apply {d : ℕ} (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    (φ : C1PeriodicTest d) (z : ℝ × UnitAddTorus (Fin d)) (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (c1PeriodicTestComp G hG φ) (cylinderSection d z) v =
      deriv G (φ.toCylinder z) * fderiv ℝ φ (cylinderSection d z) v := by
  have h := ((hG.differentiable (by decide) _).hasDerivAt.comp_hasFDerivAt
    (cylinderSection d z) (φ.contDiff.differentiable (by decide) _).hasFDerivAt).fderiv
  simpa [C1PeriodicTest.toCylinder, c1PeriodicTestComp, mul_comm] using congrArg (fun L => L v) h
private theorem tendsto_integral_mul_of_tendsto_eLpNorm_one {d : ℕ} {T : ℝ}
    {u : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ} {v ψ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ k, MemLp (u k) 1 (cylinderMeasure d T)) (hv : MemLp v 1 (cylinderMeasure d T))
    (hψ : MemLp ψ ⊤ (cylinderMeasure d T))
    (hlim : Tendsto (fun k => eLpNorm (u k - v) 1 (cylinderMeasure d T)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, u k z * ψ z ∂cylinderMeasure d T) atTop
      (𝓝 (∫ z, v z * ψ z ∂cylinderMeasure d T)) := by
  have hLp : Tendsto (fun k => (hu k).toLp (u k)) atTop (𝓝 (hv.toLp v)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr hlim
  have hpair := ((testPairing (p := 1) ψ hψ).continuous.tendsto (hv.toLp v)).comp hLp
  simp_rw [Function.comp_def, testPairing_apply] at hpair
  have hv_eq : (∫ z, (hv.toLp v) z * ψ z ∂cylinderMeasure d T) =
      ∫ z, v z * ψ z ∂cylinderMeasure d T :=
    integral_congr_ae ((MemLp.coeFn_toLp hv).mul (ae_eq_refl ψ))
  rw [hv_eq] at hpair
  exact hpair.congr fun k => integral_congr_ae ((MemLp.coeFn_toLp (hu k)).mul (ae_eq_refl ψ))
private theorem tendsto_eLpNorm_one_of_norm_le {d : ℕ} {T M : ℝ} (hM : 0 ≤ M)
    {w₁ w₂ : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ}
    (hw₁ : ∀ k, AEStronglyMeasurable (w₁ k) (cylinderMeasure d T))
    (hw₂ : ∀ k, AEStronglyMeasurable (w₂ k) (cylinderMeasure d T))
    (hle : ∀ k z, ‖w₁ k z‖ ≤ M * ‖w₂ k z‖)
    (hlim : Tendsto (fun k => eLpNorm (w₂ k) 1 (cylinderMeasure d T)) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (w₁ k) 1 (cylinderMeasure d T)) atTop (𝓝 0) := by
  have h_bound (k : ℕ) : eLpNorm (w₁ k) 1 (cylinderMeasure d T) ≤
      ENNReal.ofReal M * eLpNorm (w₂ k) 1 (cylinderMeasure d T) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hw₁ k), eLpNorm_one_eq_lintegral_enorm (hw₂ k),
      ← lintegral_const_mul'' _ (hw₂ k).enorm]
    exact lintegral_mono fun z => by
      simpa [← ofReal_norm, ENNReal.ofReal_mul hM] using ENNReal.ofReal_le_ofReal (hle k z)
  have h_zero : Tendsto (fun k => ENNReal.ofReal M * eLpNorm (w₂ k) 1 (cylinderMeasure d T))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero
    (fun _ => zero_le) h_bound
private theorem weak_eq_comp_c1_of_approx {d : ℕ} {T C : ℝ} {G : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) (hG' : ∀ s, ‖deriv G s‖ ≤ C) {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (hg : Integrable g (cylinderMeasure d T))
    {u v : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ} (hu : ∀ k, Integrable (u k) (cylinderMeasure d T))
    (hv : ∀ k, Integrable (v k) (cylinderMeasure d T))
    (hu_lim : Tendsto (fun k => eLpNorm (u k - f) 1 (cylinderMeasure d T)) atTop (𝓝 0))
    (hv_lim : Tendsto (fun k => eLpNorm (v k - g) 1 (cylinderMeasure d T)) atTop (𝓝 0)) :
    Integrable (fun z => G (f z)) (cylinderMeasure d T) ∧
      Integrable (fun z => deriv G (f z) * g z) (cylinderMeasure d T) ∧
      ∀ {ψ₁ ψ₂ : ℝ × UnitAddTorus (Fin d) → ℝ},
        MemLp ψ₁ ⊤ (cylinderMeasure d T) → MemLp ψ₂ ⊤ (cylinderMeasure d T) →
        (∀ k, ∫ z, (deriv G (u k z) * v k z) * ψ₁ z ∂cylinderMeasure d T =
          -∫ z, G (u k z) * ψ₂ z ∂cylinderMeasure d T) →
        ∫ z, (deriv G (f z) * g z) * ψ₁ z ∂cylinderMeasure d T =
          -∫ z, G (f z) * ψ₂ z ∂cylinderMeasure d T := by
  let μ := cylinderMeasure d T
  let M : ℝ≥0 := Real.toNNReal (max C 0)
  have hM0 : (0 : ℝ) ≤ M := NNReal.coe_nonneg M
  have hG_norm (s : ℝ) : ‖deriv G s‖ ≤ (M : ℝ) := by
    rw [Real.coe_toNNReal (max C 0) (le_max_right C 0)]; exact (hG' s).trans (le_max_left C 0)
  have hLip : LipschitzWith M G :=
    lipschitzWith_of_nnnorm_deriv_le (hG.differentiable (by decide)) hG_norm
  have hLip_norm (a b : ℝ) : ‖G a - G b‖ ≤ (M : ℝ) * ‖a - b‖ := by
    simpa [dist_eq_norm] using hLip.dist_le_mul a b
  have hG_int {w : ℝ × UnitAddTorus (Fin d) → ℝ} (hw : Integrable w μ) :
      Integrable (fun z => G (w z)) μ := by
    refine ((hw.norm.const_mul (M : ℝ)).add (integrable_const ‖G 0‖)).mono'
      (hG.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    have h0 := hLip_norm (w z) 0; rw [sub_zero] at h0
    calc ‖G (w z)‖ = ‖(G (w z) - G 0) + G 0‖ := by ring_nf
      _ ≤ ‖G (w z) - G 0‖ + ‖G 0‖ := norm_add_le _ _
      _ ≤ (M : ℝ) * ‖w z‖ + ‖G 0‖ := add_le_add_left h0 _
  have hD : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hprod_int {w₁ w₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
      (hw₁ : Integrable w₁ μ) (hw₂ : Integrable w₂ μ) :
      Integrable (fun z => deriv G (w₁ z) * w₂ z) μ := (hw₂.norm.const_mul (M : ℝ)).mono'
      ((hD.comp_aestronglyMeasurable hw₁.aestronglyMeasurable).mul hw₂.aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hG_norm (w₁ z)) (norm_nonneg _))
  refine ⟨hG_int hf, hprod_int hf hg, fun {ψ₁ ψ₂} hψ₁ hψ₂ h_eq => ?_⟩
  obtain ⟨ns, hns, hae_u⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hu_lim).exists_seq_tendsto_ae
  have hGu_lim : Tendsto
      (fun k => eLpNorm ((fun z => G (u (ns k) z)) - (fun z => G (f z))) 1 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_one_of_norm_le hM0
      (fun k => ((hG_int (hu (ns k))).sub (hG_int hf)).aestronglyMeasurable)
      (fun k => ((hu (ns k)).sub hf).aestronglyMeasurable)
      (fun k z => hLip_norm (u (ns k) z) (f z)) (hu_lim.comp hns.tendsto_atTop)
  have h_rhs_lim : Tendsto (fun k => -∫ z, G (u (ns k) z) * ψ₂ z ∂μ) atTop
      (𝓝 (-∫ z, G (f z) * ψ₂ z ∂μ)) := Tendsto.neg (tendsto_integral_mul_of_tendsto_eLpNorm_one
      (fun k => memLp_one_iff_integrable.mpr (hG_int (hu (ns k))))
      (memLp_one_iff_integrable.mpr (hG_int hf)) hψ₂ hGu_lim)
  have h_diff_lim : Tendsto
      (fun k => ∫ z, (deriv G (u (ns k) z) * (v (ns k) - g) z) * ψ₁ z ∂μ) atTop (𝓝 0) := by
    have h_eLp : Tendsto
        (fun k => eLpNorm ((fun z => deriv G (u (ns k) z) * (v (ns k) - g) z) - 0) 1 μ)
        atTop (𝓝 0) := by
      simp_rw [sub_zero]
      exact tendsto_eLpNorm_one_of_norm_le hM0
        (fun k => (hprod_int (hu (ns k)) ((hv (ns k)).sub hg)).aestronglyMeasurable)
        (fun k => ((hv (ns k)).sub hg).aestronglyMeasurable) (fun k z => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hG_norm (u (ns k) z)) (norm_nonneg _))
        (hv_lim.comp hns.tendsto_atTop)
    simpa using tendsto_integral_mul_of_tendsto_eLpNorm_one
      (fun k => memLp_one_iff_integrable.mpr (hprod_int (hu (ns k)) ((hv (ns k)).sub hg)))
      (memLp_const 0) hψ₁ h_eLp
  have h_dom_lim : Tendsto (fun k => ∫ z, (deriv G (u (ns k) z) * g z) * ψ₁ z ∂μ) atTop
      (𝓝 (∫ z, (deriv G (f z) * g z) * ψ₁ z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => (M : ℝ) * ‖g z * ψ₁ z‖)
      (fun k => (integrable_mul_test (hprod_int (hu (ns k)) hg) hψ₁).aestronglyMeasurable)
      ((integrable_mul_test hg hψ₁).norm.const_mul (M : ℝ))
      (fun k => Eventually.of_forall fun z => by
        rw [mul_assoc, norm_mul]
        exact mul_le_mul_of_nonneg_right (hG_norm (u (ns k) z)) (norm_nonneg _)) ?_
    filter_upwards [hae_u] with z hz
    exact ((hD.continuousAt.tendsto.comp hz).mul_const (g z)).mul_const (ψ₁ z)
  have h_lhs_lim : Tendsto (fun k => ∫ z, (deriv G (u (ns k) z) * v (ns k) z) * ψ₁ z ∂μ) atTop
      (𝓝 (∫ z, (deriv G (f z) * g z) * ψ₁ z ∂μ)) := by
    have h_add := h_diff_lim.add h_dom_lim; rw [zero_add] at h_add
    refine h_add.congr fun k => ?_
    rw [← integral_add (integrable_mul_test (hprod_int (hu (ns k)) ((hv (ns k)).sub hg)) hψ₁)
      (integrable_mul_test (hprod_int (hu (ns k)) hg) hψ₁)]
    exact integral_congr_ae (Eventually.of_forall fun _ => by simp [Pi.sub_apply]; ring)
  exact tendsto_nhds_unique h_lhs_lim (h_rhs_lim.congr fun k => (h_eq (ns k)).symm)
/-- Chain rule for a weak time derivative composed with a scalar `C¹` function with globally
bounded derivative. -/
theorem hasWeakTimeDeriv_comp_c1 {d : ℕ} {T : ℝ} {G : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) {C : ℝ} (hC : ∀ s, ‖deriv G s‖ ≤ C)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ} (hfg : HasWeakTimeDeriv (T := T) f g) :
    HasWeakTimeDeriv (T := T) (fun z => G (f z)) (fun z => deriv G (f z) * g z) := by
  rcases le_or_gt T 0 with hT | hT
  · have hμ : cylinderMeasure d T = 0 := by simp [cylinderMeasure, Ioo_eq_empty_of_le hT]
    refine ⟨by simp [hμ], by simp [hμ], fun _ _ => by simp [hμ]⟩
  · let φ (k : ℕ) : C1PeriodicTest d := approxTest T (radSeq T k) (radSeq_pos hT k) k hfg.1
    obtain ⟨hGf, hbg, h_eq⟩ := weak_eq_comp_c1_of_approx hG hC hfg.1 hfg.2.1
      (fun k => ((φ k).toCylinder_memLp_top T).integrable le_top)
      (fun k => ((φ k).timeDeriv_memLp_top T).integrable le_top)
      (tendsto_approxSeq_eLpNorm hT ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hfg.1))
      (tendsto_approxTest_timeDeriv_eLpNorm hT ENNReal.one_ne_top hfg
        (memLp_one_iff_integrable.mpr hfg.2.1))
    refine ⟨hGf, hbg, fun ψ hψ => h_eq (ψ.toCylinder_memLp_top T) (ψ.timeDeriv_memLp_top T)
      fun k => ?_⟩
    have hc1 := (CylinderGreen.hasWeakTimeDeriv_c1 hT.le (c1PeriodicTestComp G hG (φ k))).2.2 ψ hψ
    simp_rw [C1PeriodicTest.timeDeriv, c1PeriodicTestComp_fderiv_apply] at hc1; exact hc1
/-- Chain rule for a weak spatial derivative composed with a scalar `C¹` function with globally
bounded derivative. -/
theorem hasWeakSpaceDeriv_comp_c1 {d : ℕ} {T : ℝ} {i : Fin d} {G : ℝ → ℝ}
    (hG : ContDiff ℝ 1 G) {C : ℝ} (hC : ∀ s, ‖deriv G s‖ ≤ C)
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ} (hfg : HasWeakSpaceDeriv (T := T) i f g) :
    HasWeakSpaceDeriv (T := T) i (fun z => G (f z)) (fun z => deriv G (f z) * g z) := by
  rcases le_or_gt T 0 with hT | hT
  · have hμ : cylinderMeasure d T = 0 := by simp [cylinderMeasure, Ioo_eq_empty_of_le hT]
    refine ⟨by simp [hμ], by simp [hμ], fun _ => by simp [hμ]⟩
  · let φ (k : ℕ) : C1PeriodicTest d := approxTest T (radSeq T k) (radSeq_pos hT k) k hfg.1
    obtain ⟨hGf, hbg, h_eq⟩ := weak_eq_comp_c1_of_approx hG hC hfg.1 hfg.2.1
      (fun k => ((φ k).toCylinder_memLp_top T).integrable le_top)
      (fun k => ((φ k).spaceDeriv_memLp_top T i).integrable le_top)
      (tendsto_approxSeq_eLpNorm hT ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hfg.1))
      (tendsto_approxTest_spaceDeriv_eLpNorm hT ENNReal.one_ne_top hfg
        (memLp_one_iff_integrable.mpr hfg.2.1))
    refine ⟨hGf, hbg, fun ψ => h_eq (ψ.toCylinder_memLp_top T) (ψ.spaceDeriv_memLp_top T i)
      fun k => ?_⟩
    have hc1 := (CylinderGreen.hasWeakSpaceDeriv_c1 T (c1PeriodicTestComp G hG (φ k)) i).2.2 ψ
    simp_rw [C1PeriodicTest.spaceDeriv, c1PeriodicTestComp_fderiv_apply] at hc1; exact hc1
/-- **Evans–Gariepy, Theorem 4.4(ii) on the cylinder (`Cylinder-Smooth-Chain-Rule`):**
if `G : ℝ → ℝ` is `C¹` with globally bounded derivative, then composing a weak time or spatial
derivative pair `(f, g)` with `G` yields the weak time or spatial derivative `(G' ∘ f) g`. -/
theorem cylinder_smooth_chain_rule {d : ℕ} {T : ℝ}
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {C : ℝ} (hC : ∀ s, ‖deriv G s‖ ≤ C) :
    (∀ {f g : ℝ × UnitAddTorus (Fin d) → ℝ}, HasWeakTimeDeriv (T := T) f g →
        HasWeakTimeDeriv (T := T) (fun z => G (f z)) (fun z => deriv G (f z) * g z)) ∧
    (∀ (i : Fin d) {f g : ℝ × UnitAddTorus (Fin d) → ℝ}, HasWeakSpaceDeriv (T := T) i f g →
        HasWeakSpaceDeriv (T := T) i (fun z => G (f z)) (fun z => deriv G (f z) * g z)) :=
  ⟨fun {_ _} hfg => hasWeakTimeDeriv_comp_c1 hG hC hfg,
    fun _ {_ _} hfg => hasWeakSpaceDeriv_comp_c1 hG hC hfg⟩
end
end AnalysisBase.Sobolev
