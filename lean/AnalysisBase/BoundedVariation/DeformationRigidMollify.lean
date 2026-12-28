/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.BoundedVariation.DeformationRigidWeak
import AnalysisBase.BoundedVariation.DeformationBasic
import AnalysisBase.BoundedVariation.DeformationTensor
import AnalysisBase.Lp.MollifierSequence

/-!
# Mollification preserves the weak form of zero deformation

The mollification `ρ ⋆ ũ` of an integrable function against a compactly supported kernel pairs
with a bounded continuous function `ψ` as `∫ (ρ ⋆ ũ) ψ = ∫ ρ(t) ∫ ũ(y) ψ(y + t) dy dt`.

* `bdKer_integral_conv_mul`: this identity (Fubini), with the integrability of the outer
  integrand.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Convolution

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- **Pairing of a mollification.** For a continuous compactly supported kernel `ρ`, an
integrable `ũ` and a bounded continuous `ψ`,
`∫ (ρ ⋆ ũ) ψ = ∫ ρ(t) ∫ ũ(y) ψ(y + t) dy dt`. -/
theorem bdKer_integral_conv_mul {ρ ũ ψ : E d → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (hũ : Integrable ũ) (hψ : Continuous ψ)
    (hψb : ∃ C, ∀ x, ‖ψ x‖ ≤ C) :
    Integrable (fun t => ρ t * ∫ y, ũ y * ψ (y + t)) ∧
      ∫ x, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ũ) x * ψ x =
        ∫ t, ρ t * ∫ y, ũ y * ψ (y + t) := by
  have hρi : Integrable ρ := hρ.integrable_of_hasCompactSupport hρc
  have h1 : Integrable (fun p : E d × E d =>
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ p.2) (ũ (p.1 - p.2))) (volume.prod volume) :=
    hρi.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hũ
  obtain ⟨C, hC⟩ := hψb
  have hF : Integrable (Function.uncurry fun (x t : E d) => ρ t * ũ (x - t) * ψ x)
      (volume.prod volume) := by
    have := h1.mul_bdd (c := C) (g := fun p : E d × E d => ψ p.1)
      (hψ.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun p => hC p.1)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp [Function.uncurry]
  have hswap := integral_integral_swap hF
  have hL : ∀ x, ∫ t, ρ t * ũ (x - t) * ψ x =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ũ) x * ψ x := by
    intro x
    rw [integral_mul_const, convolution_def]
    simp
  have hR : ∀ t, ∫ x, ρ t * ũ (x - t) * ψ x = ρ t * ∫ y, ũ y * ψ (y + t) := by
    intro t
    have := integral_add_right_eq_self (μ := volume) (fun x => ũ x * ψ (x + t)) (-t)
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    congr 1
    simp only [sub_eq_add_neg]
    simpa using this
  refine ⟨?_, ?_⟩
  · have := hF.integral_prod_right
    simpa [hR] using this
  · simp_rw [hL, hR] at hswap
    exact hswap

/-- The `a`th component of the extension by zero to `E d` of a field on `Ω`. -/
noncomputable def bdKerExt (Ω : Set (E d)) (u : E d → E d) (a : Fin d) (y : E d) : ℝ :=
  Ω.indicator u y a

theorem integrable_bdKerExt {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (a : Fin d) : Integrable (bdKerExt Ω u a) := by
  have h : Integrable (Ω.indicator u) :=
    (integrable_indicator_iff hΩ.measurableSet).2 hu
  exact (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp h

/-- The mollification of the `a`th component of the extension by zero, with the `n`th
standard mollifier. -/
noncomputable def bdKerMol (Ω : Set (E d)) (u : E d → E d) (n : ℕ) (a : Fin d) (x : E d) : ℝ :=
  (AnalysisBase.Lp.mollifier (E d) volume n ⋆[ContinuousLinearMap.lsmul ℝ ℝ] bdKerExt Ω u a) x

theorem bdKerMol_contDiff {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (n : ℕ) (a : Fin d) :
    ContDiff ℝ ∞ (bdKerMol Ω u n a) := by
  obtain ⟨hs, hsupp, -, -⟩ := AnalysisBase.Lp.mollifier_props (E d) volume
  have hc : HasCompactSupport (AnalysisBase.Lp.mollifier (E d) volume n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _)
      (subset_tsupport _ |>.trans (hsupp n))
  exact hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hs n)
    (integrable_bdKerExt hΩ hu a).locallyIntegrable

/-- A test supported in a ball, shifted by at most the radius, is a test in the double ball. -/
theorem bdKer_shift_tsupport {x₀ : E d} {R : ℝ} {ψ : E d → ℝ} (hs : tsupport ψ ⊆ Metric.ball x₀ R)
    {t : E d} (ht : ‖t‖ ≤ R) :
    tsupport (fun y => ψ (y + t)) ⊆ Metric.ball x₀ (2 * R) := by
  have : tsupport (fun y => ψ (y + t)) = (fun y => y + t) ⁻¹' tsupport ψ :=
    tsupport_comp_eq_preimage ψ (Homeomorph.addRight t)
  rw [this]
  intro y hy
  have hy' : y + t ∈ Metric.ball x₀ R := hs hy
  rw [Metric.mem_ball, dist_eq_norm] at hy' ⊢
  calc ‖y - x₀‖ = ‖(y + t - x₀) - t‖ := by congr 1; abel
    _ ≤ ‖y + t - x₀‖ + ‖t‖ := norm_sub_le _ _
    _ < R + R := add_lt_add_of_lt_of_le hy' ht
    _ = 2 * R := by ring

theorem bdKer_coordDeriv_shift {ψ : E d → ℝ} (t : E d) (b : Fin d) (y : E d) :
    coordDeriv (fun y => ψ (y + t)) b y = coordDeriv ψ b (y + t) := by
  simp only [coordDeriv]
  rw [fderiv_comp_add_right]

theorem bdKer_coordDeriv_bounded {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (b : Fin d) : ∃ C, ∀ x, ‖coordDeriv ψ b x‖ ≤ C :=
  (continuous_coordDeriv_of_contDiff (hψ.of_le (by simp)) b).bounded_above_of_compact_support
    (hc.fderiv_apply ℝ _)

/-- **The mollified field satisfies the weak form on a smaller ball.** -/
theorem bdKerMol_weak {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (h0 : deformationVariation Ω u = 0)
    {x₀ : E d} {R : ℝ} (hball : Metric.ball x₀ (2 * R) ⊆ Ω) {n : ℕ} (hn : 1 / ((n : ℝ) + 1) ≤ R)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Metric.ball x₀ R) (a b : Fin d) :
    ∫ x, (bdKerMol Ω u n a x * coordDeriv ψ b x + bdKerMol Ω u n b x * coordDeriv ψ a x) = 0 := by
  obtain ⟨hρs, hρsupp, -, -⟩ := AnalysisBase.Lp.mollifier_props (E d) volume
  set ρ := AnalysisBase.Lp.mollifier (E d) volume n with hρdef
  have hρc : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _)
      (subset_tsupport _ |>.trans (hρsupp n))
  have hρcont : Continuous ρ := (hρs n).continuous
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hDc (c : Fin d) : Continuous (coordDeriv ψ c) := continuous_coordDeriv_of_contDiff hψ1 c
  have hDcs (c : Fin d) : HasCompactSupport (coordDeriv ψ c) := hc.fderiv_apply ℝ _
  have hK : ∀ c, Continuous (bdKerMol Ω u n c) := fun c => (bdKerMol_contDiff hΩ hu n c).continuous
  have hint (c e : Fin d) : Integrable (fun x => bdKerMol Ω u n c x * coordDeriv ψ e x) :=
    ((hK c).mul (hDc e)).integrable_of_hasCompactSupport (hDcs e).mul_left
  -- the pairing identity for each term
  have hM (c e : Fin d) := bdKer_integral_conv_mul (ρ := ρ) (ũ := bdKerExt Ω u c)
    (ψ := coordDeriv ψ e) hρcont hρc (integrable_bdKerExt hΩ hu c) (hDc e)
    (bdKer_coordDeriv_bounded hψ hc e)
  rw [integral_add (hint a b) (hint b a)]
  have e1 : ∫ x, bdKerMol Ω u n a x * coordDeriv ψ b x =
      ∫ t, ρ t * ∫ y, bdKerExt Ω u a y * coordDeriv ψ b (y + t) := (hM a b).2
  have e2 : ∫ x, bdKerMol Ω u n b x * coordDeriv ψ a x =
      ∫ t, ρ t * ∫ y, bdKerExt Ω u b y * coordDeriv ψ a (y + t) := (hM b a).2
  rw [e1, e2, ← integral_add (hM a b).1 (hM b a).1]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  change ρ t * (∫ y, bdKerExt Ω u a y * coordDeriv ψ b (y + t)) +
    ρ t * (∫ y, bdKerExt Ω u b y * coordDeriv ψ a (y + t)) = 0
  by_cases hρt : ρ t = 0
  · simp [hρt]
  have htn : ‖t‖ ≤ R := by
    have : t ∈ tsupport ρ := subset_tsupport _ hρt
    have := hρsupp n this
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans hn
  rw [← mul_add]
  suffices h : (∫ y, bdKerExt Ω u a y * coordDeriv ψ b (y + t)) +
      (∫ y, bdKerExt Ω u b y * coordDeriv ψ a (y + t)) = 0 by rw [h, mul_zero]
  have hψt : ContDiff ℝ ∞ (fun y => ψ (y + t)) := hψ.comp (contDiff_id.add contDiff_const)
  have hct : HasCompactSupport (fun y => ψ (y + t)) :=
    hc.comp_homeomorph (Homeomorph.addRight t)
  have hst : tsupport (fun y => ψ (y + t)) ⊆ Ω := (bdKer_shift_tsupport hs htn).trans hball
  have hw := bdKer_sym_pairing_eq_zero h0 hψt hct hst a b
  have hi (c e : Fin d) : Integrable (fun y => bdKerExt Ω u c y * coordDeriv ψ e (y + t)) := by
    refine (integrable_bdKerExt hΩ hu c).mul_bdd (c := (bdKer_coordDeriv_bounded hψ hc e).choose)
      ?_ (Eventually.of_forall fun y => (bdKer_coordDeriv_bounded hψ hc e).choose_spec _)
    exact ((hDc e).comp (continuous_id.add continuous_const)).aestronglyMeasurable
  rw [← integral_add (hi a b) (hi b a)]
  rw [← hw, ← integral_indicator hΩ.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Ω <;> simp [bdKerExt, hy, bdKer_coordDeriv_shift]

/-- **The mollified field has zero symmetric gradient on the smaller ball.** -/
theorem bdKerMol_symGrad_zero {Ω : Set (E d)} (hΩ : IsOpen Ω) {u : E d → E d}
    (hu : Integrable u (volume.restrict Ω)) (h0 : deformationVariation Ω u = 0)
    {x₀ : E d} {R : ℝ} (hball : Metric.ball x₀ (2 * R) ⊆ Ω) {n : ℕ} (hn : 1 / ((n : ℝ) + 1) ≤ R)
    (a b : Fin d) {x : E d} (hx : x ∈ Metric.ball x₀ R) :
    coordDeriv (bdKerMol Ω u n a) b x + coordDeriv (bdKerMol Ω u n b) a x = 0 := by
  have hf : ∀ c, ContDiff ℝ ∞ (bdKerMol Ω u n c) := fun c => bdKerMol_contDiff hΩ hu n c
  have hG : Continuous (fun x => coordDeriv (bdKerMol Ω u n a) b x +
      coordDeriv (bdKerMol Ω u n b) a x) :=
    (continuous_coordDeriv_of_contDiff ((hf a).of_le (by simp)) b).add
      (continuous_coordDeriv_of_contDiff ((hf b).of_le (by simp)) a)
  have hae : ∀ᵐ y ∂volume, y ∈ Metric.ball x₀ R → (fun x => coordDeriv (bdKerMol Ω u n a) b x +
      coordDeriv (bdKerMol Ω u n b) a x) y = 0 := by
    refine Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hG.locallyIntegrable.locallyIntegrableOn _) fun ψ hψ hc hs => ?_
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hDc (c : Fin d) : Continuous (coordDeriv ψ c) := continuous_coordDeriv_of_contDiff hψ1 c
    have hDcs (c : Fin d) : HasCompactSupport (coordDeriv ψ c) := hc.fderiv_apply ℝ _
    have hK : ∀ c, Continuous (bdKerMol Ω u n c) := fun c => (hf c).continuous
    have hKD : ∀ c e, Continuous (coordDeriv (bdKerMol Ω u n c) e) := fun c e =>
      continuous_coordDeriv_of_contDiff ((hf c).of_le (by simp)) e
    have ibp (c e : Fin d) : ∫ x, bdKerMol Ω u n c x * coordDeriv ψ e x =
        -∫ x, coordDeriv (bdKerMol Ω u n c) e x * ψ x := by
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := bdKerMol Ω u n c) (g := ψ) (v := EuclideanSpace.single e (1 : ℝ))
        (((hKD c e).mul hψ1.continuous).integrable_of_hasCompactSupport hc.mul_left)
        (((hK c).mul (hDc e)).integrable_of_hasCompactSupport (hDcs e).mul_left)
        (((hK c).mul hψ1.continuous).integrable_of_hasCompactSupport hc.mul_left)
        (fun x _ => (hf c).differentiable (by simp) x)
        (fun x _ => hψ.differentiable (by simp) x)
      exact this
    have hw := bdKerMol_weak hΩ hu h0 hball hn hψ hc hs a b
    have hi (c e : Fin d) : Integrable (fun x => bdKerMol Ω u n c x * coordDeriv ψ e x) :=
      ((hK c).mul (hDc e)).integrable_of_hasCompactSupport (hDcs e).mul_left
    have hj (c e : Fin d) : Integrable (fun x => coordDeriv (bdKerMol Ω u n c) e x * ψ x) :=
      ((hKD c e).mul hψ1.continuous).integrable_of_hasCompactSupport hc.mul_left
    rw [integral_add (hi a b) (hi b a), ibp a b, ibp b a] at hw
    have : ∀ x, ψ x • (coordDeriv (bdKerMol Ω u n a) b x + coordDeriv (bdKerMol Ω u n b) a x) =
        coordDeriv (bdKerMol Ω u n a) b x * ψ x + coordDeriv (bdKerMol Ω u n b) a x * ψ x :=
      fun x => by simp only [smul_eq_mul]; ring
    simp_rw [this]
    rw [integral_add (hj a b) (hj b a)]
    linarith
  have hae' : (fun x => coordDeriv (bdKerMol Ω u n a) b x + coordDeriv (bdKerMol Ω u n b) a x)
      =ᵐ[volume.restrict (Metric.ball x₀ R)] fun _ => (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    exact hae
  exact Measure.eqOn_open_of_ae_eq hae' Metric.isOpen_ball hG.continuousOn
    continuousOn_const hx

end AnalysisBase.BoundedVariation
