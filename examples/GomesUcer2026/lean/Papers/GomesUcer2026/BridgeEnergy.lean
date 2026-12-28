/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.HalfMollifierShiftBound
import Papers.GomesUcer2026.BridgeRegularity

/-!
# The shifted energy bound, and `SolutionRegularity`

The fourth conjunct of `FourBounds` integrates `m(z) ‖g(z + (s,y))‖^α` over the torus cylinder of
height `T - s`, shifting `g` forwards. The challenge's `shifted_energy_bounded` integrates
`m(t - s, fract(x - y)) ‖Du(t,x)‖_∞^α` over `(s,T) × [0,1)^d`, shifting `m` backwards modulo one.
They are the same integral: `Θ(t,x) = (t - s, [x] - [y])` is measure preserving from the second
region onto the first (`measurePreserving_chalShift`), the integrand of the challenge is the one of
the proofs composed with `Θ` (`shiftedEnergy_eq`), and the supremum norm is below the Euclidean
norm, so the same constant serves (`shiftedEnergy_of_lean`). Piece D5 of
`docs/proposals/GU-BRIDGE.md`; `solutionRegularity_of_lean` assembles all five fields.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.BoundedVariation
open AnalysisBase.Sobolev.CylinderGluing (cylinderMeasure_sub_le cylinderMeasure_sub_eq)

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

/-- `(t,x) ↦ (t - s, [x] - [y])` carries `(s,T) × [0,1)^d` onto the cylinder of height `T - s`
measure-preservingly. -/
theorem measurePreserving_chalShift (T s : ℝ) (y : Fin d → ℝ) :
    MeasurePreserving (fun z : ℝ × (Fin d → ℝ) => (z.1 - s, cubeQ d z.2 - cubeQ d y))
      (volume.restrict (Ioo s T ×ˢ cubeIco d)) (cylinderMeasure d (T - s)) := by
  have h1 : MeasurePreserving (fun t : ℝ => t - s) (volume.restrict (Ioo s T))
      (volume.restrict (Ioo 0 (T - s))) := by
    have := (measurePreserving_sub_right (volume : Measure ℝ) s).restrict_preimage
      (measurableSet_Ioo (a := (0 : ℝ)) (b := T - s))
    have e : (fun t : ℝ => t - s) ⁻¹' Ioo 0 (T - s) = Ioo s T := by
      ext t
      simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rwa [e] at this
  have h2 : MeasurePreserving (fun x : Fin d → ℝ => cubeQ d x - cubeQ d y)
      (volume.restrict (cubeIco d)) (torusMeasure d) :=
    (measurePreserving_sub_right (torusMeasure d) (cubeQ d y)).comp (cubeQ_measurePreserving d)
  have e : (volume : Measure (ℝ × (Fin d → ℝ))).restrict (Ioo s T ×ˢ cubeIco d) =
      (volume.restrict (Ioo s T)).prod (volume.restrict (cubeIco d)) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  rw [e]
  exact h1.prod h2

/-- The challenge's shifted energy is the energy of the proofs, composed with `Θ`. -/
theorem shiftedEnergy_eq (α : ℝ) (m : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g : ℝ × UnitAddTorus (Fin d) → E d) (s : ℝ) (y : Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) :
    shiftedEnergy α (fun z => m (cylQ d z)) (fun z i => g (cylQ d z) i) s y z =
      (fun w : ℝ × UnitAddTorus (Fin d) =>
        m w * ‖WithLp.ofLp (g (w.1 + s, w.2 + cubeQ d y))‖ ^ α)
        (z.1 - s, cubeQ d z.2 - cubeQ d y) := by
  have e : (z.1 - s + s, cubeQ d z.2 - cubeQ d y + cubeQ d y) = cylQ d z := by
    simp [cylQ_apply]
  simp only [shiftedEnergy, cylQ_shift, e]

/-- **The shifted energy bound of the challenge, from that of the proofs** with the same
constant. -/
theorem shiftedEnergy_of_lean {T α β K : ℝ} (hα : 0 ≤ α) {m : ℝ × UnitAddTorus (Fin d) → ℝ}
    {g : ℝ × UnitAddTorus (Fin d) → E d}
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hg : MemLp g (ENNReal.ofReal α) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z)
    (hK : ∀ s ∈ Icc (0 : ℝ) T, ∀ y : UnitAddTorus (Fin d),
      Integrable (fun z => m z * ‖g (z.1 + s, z.2 + y)‖ ^ α) (cylinderMeasure d (T - s)) ∧
        (∫ z, m z * ‖g (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ K) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ y : Point d,
      Integrable (shiftedEnergy α (fun z => m (cylQ d z)) (fun z i => g (cylQ d z) i) s y)
          ((volume : Measure (SpaceTime d)).restrict (Ioo s T ×ˢ UnitCube d)) ∧
        (∫ z, shiftedEnergy α (fun z => m (cylQ d z)) (fun z i => g (cylQ d z) i) s y z
          ∂((volume : Measure (SpaceTime d)).restrict (Ioo s T ×ˢ UnitCube d))) ≤ K := by
  intro s hs y
  obtain ⟨hI, hle⟩ := hK s hs (cubeQ d y)
  have hmono : cylinderMeasure d (T - s) ≤ cylinderMeasure d T := cylinderMeasure_sub_le hs.1
  set L : ℝ × UnitAddTorus (Fin d) → ℝ :=
    fun w => m w * ‖WithLp.ofLp (g (w.1 + s, w.2 + cubeQ d y))‖ ^ α with hL
  have hgs : AEStronglyMeasurable (fun w : ℝ × UnitAddTorus (Fin d) =>
      g (w.1 + s, w.2 + cubeQ d y)) (cylinderMeasure d (T - s)) :=
    aestronglyMeasurable_shifted hs.1 (cubeQ d y) hg.aestronglyMeasurable
  have hnorm : AEStronglyMeasurable (fun w : ℝ × UnitAddTorus (Fin d) =>
      ‖WithLp.ofLp (g (w.1 + s, w.2 + cubeQ d y))‖ ^ α) (cylinderMeasure d (T - s)) :=
    ((((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp_aestronglyMeasurable hgs).norm
      ).aemeasurable.pow_const α).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable L (cylinderMeasure d (T - s)) :=
    (hm.aestronglyMeasurable.mono_measure hmono).mul hnorm
  have hm0' : ∀ᵐ w ∂cylinderMeasure d (T - s), 0 ≤ m w := ae_mono hmono hm0
  have hdom : ∀ᵐ w ∂cylinderMeasure d (T - s),
      L w ≤ m w * ‖g (w.1 + s, w.2 + cubeQ d y)‖ ^ α := by
    filter_upwards [hm0'] with w hw
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (norm_ofLp_le _) hα) hw
  have hdom' : ∀ᵐ w ∂cylinderMeasure d (T - s),
      ‖L w‖ ≤ m w * ‖g (w.1 + s, w.2 + cubeQ d y)‖ ^ α := by
    filter_upwards [hm0', hdom] with w hw hd
    rw [hL]
    simp only
    rw [Real.norm_of_nonneg (mul_nonneg hw (Real.rpow_nonneg (norm_nonneg _) _))]
    exact hd
  have hIL : Integrable L (cylinderMeasure d (T - s)) := hI.mono' hmeas hdom'
  have hΘ := measurePreserving_chalShift (d := d) T s y
  have hfun : shiftedEnergy α (fun z => m (cylQ d z)) (fun z i => g (cylQ d z) i) s y =
      L ∘ (fun z : ℝ × (Fin d → ℝ) => (z.1 - s, cubeQ d z.2 - cubeQ d y)) :=
    funext (shiftedEnergy_eq α m g s y)
  rw [hfun]
  refine ⟨hΘ.integrable_comp_of_integrable hIL, ?_⟩
  have hint := integral_map (μ := (volume : Measure (ℝ × (Fin d → ℝ))).restrict
    (Ioo s T ×ˢ cubeIco d)) (φ := fun z : ℝ × (Fin d → ℝ) => (z.1 - s, cubeQ d z.2 - cubeQ d y))
    hΘ.aemeasurable (f := L) (by rw [hΘ.map_eq]; exact hmeas)
  rw [hΘ.map_eq] at hint
  have : (∫ z, (L ∘ fun z : ℝ × (Fin d → ℝ) => (z.1 - s, cubeQ d z.2 - cubeQ d y)) z
      ∂((volume : Measure (SpaceTime d)).restrict (Ioo s T ×ˢ UnitCube d))) =
      ∫ w, L w ∂cylinderMeasure d (T - s) := hint.symm
  rw [this]
  exact (integral_mono_ae hIL hI hdom).trans hle

/-- **`FourBounds ⇒ SolutionRegularity`.** -/
theorem solutionRegularity_of_lean {T α β : ℝ} (hα : 0 ≤ α)
    {m : ℝ × UnitAddTorus (Fin d) → ℝ} {g : ℝ × UnitAddTorus (Fin d) → E d}
    {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) (h : FourBounds T α β m g τ) :
    SolutionRegularity T α β (fun z => m (cylQ d z)) (fun z i => g (cylQ d z) i)
      (signedToCube d τ) := by
  obtain ⟨hm, hg, ⟨n, hn0, hn, hneg⟩, K, hK0, hK⟩ := h
  obtain ⟨hs1, hs2⟩ := timeDeriv_of_lean hn0 hn hneg
  refine ⟨(cylQ_memLp_iff (T := T) m _).2 hm, fun i => ?_, hs1, hs2, K,
    shiftedEnergy_of_lean hα hm hg hm0 hK⟩
  exact (cylQ_memLp_iff (T := T) (fun w => g w i) _).2 (memLp_piLp_iff.1 hg i)

end

end Papers.GomesUcer2026
