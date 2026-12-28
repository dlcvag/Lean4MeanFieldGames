/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.BoundedVariation.DeformationRigidClassical
import AnalysisBase.BoundedVariation.DeformationRigidMollify
import AnalysisBase.BoundedVariation.DeformationRigidLimit
import AnalysisBase.Sobolev.BoxSobolevMollifier

/-!
# Zero deformation implies local rigidity

An integrable field with zero total deformation on an open set `Ω` agrees almost everywhere on a
small ball around each point of `Ω` with a rigid displacement.

The mollifications `ρₙ ⋆ ũ` of the extension by zero are smooth, satisfy the weak form on the
ball (`bdKerMol_weak`), hence have zero symmetric gradient there, hence are rigid there
(`bdKer_rigid_of_symGrad_zero`); they converge to `u` in `L¹`, and `L¹` limits of rigid
displacements are rigid (`bdKer_ae_rigid_of_tendsto`).

* `bdKer_local_rigid`: the statement.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Convolution

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

theorem bdKer_norm_le_sum (y : E d) : ‖y‖ ≤ ∑ a, ‖y a‖ := by
  calc ‖y‖ = ‖∑ a, (EuclideanSpace.basisFun (Fin d) ℝ).repr y a •
        EuclideanSpace.basisFun (Fin d) ℝ a‖ := by
        rw [OrthonormalBasis.sum_repr]
    _ ≤ ∑ a, ‖(EuclideanSpace.basisFun (Fin d) ℝ).repr y a •
        EuclideanSpace.basisFun (Fin d) ℝ a‖ := norm_sum_le _ _
    _ = ∑ a, ‖y a‖ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [norm_smul]

theorem bdKer_enorm_le_sum (y : E d) : ‖y‖ₑ ≤ ∑ a, ‖y a‖ₑ := by
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖y‖ ≤ ENNReal.ofReal (∑ a, ‖y a‖) :=
        ENNReal.ofReal_le_ofReal (bdKer_norm_le_sum y)
    _ = ∑ a, ENNReal.ofReal ‖y a‖ :=
        ENNReal.ofReal_sum_of_nonneg fun a _ => norm_nonneg _
    _ = ∑ a, ‖y a‖ₑ := by simp only [ofReal_norm]

/-- The mollifications converge to the extension by zero in `L¹(E d)`. -/
theorem bdKerMol_tendsto {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (a : Fin d) :
    Tendsto (fun n => eLpNorm (fun x => bdKerMol Ω u n a x - bdKerExt Ω u a x) 1 volume)
      atTop (𝓝 0) := by
  obtain ⟨hs, hsupp, hint, hnn⟩ := AnalysisBase.Lp.mollifier_props (E d) volume
  have := AnalysisBase.Sobolev.BoxSobolev.mollifier_tendsto_lp_of_haar (μ := volume)
    (p := 1) le_rfl ENNReal.one_ne_top (ρ := AnalysisBase.Lp.mollifier (E d) volume) hs hsupp
    hint hnn (f := bdKerExt Ω u a) (memLp_one_iff_integrable.2 (integrable_bdKerExt hΩ hu a))
  exact this.2.2.2

/-- **Local rigidity.** A field with zero total deformation on an open set agrees almost
everywhere on a ball around each point with a rigid displacement. -/
theorem bdKer_local_rigid {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (h0 : deformationVariation Ω u = 0) {x₀ : E d}
    (hx₀ : x₀ ∈ Ω) :
    ∃ R : ℝ, 0 < R ∧ Metric.ball x₀ R ⊆ Ω ∧
      ∃ r : E d → E d, IsRigidMotion r ∧ u =ᵐ[volume.restrict (Metric.ball x₀ R)] r := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  set R : ℝ := ε / 2 with hRdef
  have hR : 0 < R := by positivity
  have hball : Metric.ball x₀ (2 * R) ⊆ Ω := by
    have : 2 * R = ε := by rw [hRdef]; ring
    rwa [this]
  have hVΩ : Metric.ball x₀ R ⊆ Ω := (Metric.ball_subset_ball (by linarith)).trans hball
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hR
  set v : ℕ → E d → E d := fun n x => WithLp.toLp 2 fun a => bdKerMol Ω u n a x with hvdef
  have hn : ∀ m : ℕ, 1 / (((m + N : ℕ) : ℝ) + 1) ≤ R := by
    intro m
    refine le_trans ?_ hN.le
    gcongr
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrigid : ∀ m : ℕ, ∃ (c : E d) (B : E d →L[ℝ] E d), (∀ x y, ⟪B x, y⟫ = -⟪x, B y⟫) ∧
      ∀ x ∈ Metric.ball x₀ R, v (m + N) x = c + B x := fun m =>
    bdKer_rigid_of_symGrad_zero hR (v := v (m + N))
      (fun a => by simpa [hvdef] using bdKerMol_contDiff hΩ hu (m + N) a)
      (fun a b x hx => by
        simpa [hvdef, coordDeriv] using bdKerMol_symGrad_zero hΩ hu h0 hball (hn m) a b hx)
  choose c B hB hv using hrigid
  have hu' : Integrable u (volume.restrict (Metric.ball x₀ R)) :=
    hu.mono_measure (Measure.restrict_mono hVΩ le_rfl)
  have hlim : Tendsto (fun m : ℕ => eLpNorm (fun x => (c m + B m x) - u x) 1
      (volume.restrict (Metric.ball x₀ R))) atTop (𝓝 0) := by
    have hcomp : ∀ a, Tendsto (fun m : ℕ => eLpNorm (fun x => bdKerMol Ω u (m + N) a x -
        bdKerExt Ω u a x) 1 volume) atTop (𝓝 0) := fun a =>
      (bdKerMol_tendsto hΩ hu a).comp (tendsto_add_atTop_nat N)
    have hsum : Tendsto (fun m : ℕ => ∑ a, eLpNorm (fun x => bdKerMol Ω u (m + N) a x -
        bdKerExt Ω u a x) 1 volume) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun a _ => hcomp a
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun m => bot_le)
      (fun m => ?_)
    have hKm : ∀ a, AEStronglyMeasurable (fun x => bdKerMol Ω u (m + N) a x -
        bdKerExt Ω u a x) volume := fun a =>
      ((bdKerMol_contDiff hΩ hu (m + N) a).continuous.aestronglyMeasurable).sub
        (integrable_bdKerExt hΩ hu a).aestronglyMeasurable
    have hwm : AEStronglyMeasurable (fun x => (c m + B m x) - u x)
        (volume.restrict (Metric.ball x₀ R)) :=
      (by fun_prop : Continuous fun x => c m + B m x).aestronglyMeasurable.sub
        hu'.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm hwm]
    simp_rw [eLpNorm_one_eq_lintegral_enorm (hKm _)]
    calc ∫⁻ x in Metric.ball x₀ R, ‖(c m + B m x) - u x‖ₑ
        ≤ ∫⁻ x in Metric.ball x₀ R, ∑ a, ‖bdKerMol Ω u (m + N) a x - bdKerExt Ω u a x‖ₑ := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx => ?_
          refine (bdKer_enorm_le_sum _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
          have h1 := hv m x hx
          have h2 : (Ω.indicator u x) = u x := Set.indicator_of_mem (hVΩ hx) _
          have h3 : (v (m + N) x) a = bdKerMol Ω u (m + N) a x := by simp [hvdef]
          have : (c m + B m x - u x) a = bdKerMol Ω u (m + N) a x - bdKerExt Ω u a x := by
            rw [← h3, h1]
            simp [bdKerExt, h2]
          rw [this]
      _ = ∑ a, ∫⁻ x in Metric.ball x₀ R, ‖bdKerMol Ω u (m + N) a x - bdKerExt Ω u a x‖ₑ :=
          lintegral_finsetSum' _ fun a _ =>
            AEMeasurable.restrict (f := fun x => ‖bdKerMol Ω u (m + N) a x -
              bdKerExt Ω u a x‖ₑ) (hKm a).enorm
      _ ≤ ∑ a, ∫⁻ x, ‖bdKerMol Ω u (m + N) a x - bdKerExt Ω u a x‖ₑ :=
          Finset.sum_le_sum fun a _ => setLIntegral_le_lintegral _ _
  obtain ⟨r, hr, hae⟩ := bdKer_ae_rigid_of_tendsto (V := Metric.ball x₀ R)
    Metric.isOpen_ball.measurableSet Metric.isBounded_ball
    (w := fun m x => c m + B m x) (fun m => ⟨c m, B m, hB m, fun _ => rfl⟩) hu' hlim
  exact ⟨R, hR, hVΩ, r, hr, hae⟩

end AnalysisBase.BoundedVariation
