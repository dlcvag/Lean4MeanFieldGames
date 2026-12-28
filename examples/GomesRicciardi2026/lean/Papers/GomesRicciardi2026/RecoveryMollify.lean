/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryGradient
import Papers.GomesRicciardi2026.Instances
import AnalysisBase.Lp.BumpKernel
import AnalysisBase.BoundedVariation.HalfMollifierJensen

/-!
# Step 2 of the recovery lemma: the mollified inequality (packet P7, paper 1574-1622)

Record: `docs/proposals/GR-RECOVERY-2.md`. Every definition is new and
internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28).

For a kernel `ρ` (smooth, compact support in the closed `ε`-ball) and a point `z` whose closed
`ε`-ball lies in the open extension domain `(0,T') × U`, with `F̄` the extension by zero:

* `moll ρ F = F ⋆ ρ` (`moll_apply`: `∫ F(w) ρ(z-w) dw`), smooth when `F` is locally integrable;
* `fderiv_moll_apply`: `D(F ⋆ ρ)(z) h = ∫ F(w) Dρ(z-w) h dw`;
* `moll_space_deriv`: `∂ᵢ(v̄ ⋆ ρ)(z) = (ḡᵢ ⋆ ρ)(z)` (the weak gradient of the extension, tested
  against
  `ξ(w) = ρ(z-w)`), `moll_time_deriv`: `-∂ₜ(v̄ ⋆ ρ)(z) = ∫ v̄ ξ_t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff Convolution

namespace GomesRicciardiChallenge

variable {N : ℕ}

/-- The mollification `F ⋆ ρ(z) = ∫ F(w) ρ(z - w) dw`. -/
def moll (ρ F : SpaceTime N → ℝ) : SpaceTime N → ℝ :=
  F ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ρ

theorem moll_apply (ρ F : SpaceTime N → ℝ) (z : SpaceTime N) :
    moll ρ F z = ∫ w, F w * ρ (z - w) := by
  unfold moll
  rw [MeasureTheory.convolution_def]
  simp

theorem moll_contDiff {ρ F : SpaceTime N → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hF : LocallyIntegrable F volume) : ContDiff ℝ ∞ (moll ρ F) :=
  hc.contDiff_convolution_right _ hF hρ

theorem fderiv_moll_apply {ρ F : SpaceTime N → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hF : LocallyIntegrable F volume) (z h : SpaceTime N) :
    fderiv ℝ (moll ρ F) z h = ∫ w, F w * fderiv ℝ ρ (z - w) h := by
  have h1 : HasFDerivAt (moll ρ F)
      ((F ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR (SpaceTime N), volume] fderiv ℝ ρ) z) z :=
    hc.hasFDerivAt_convolution_right _ hF (hρ.of_le (by exact_mod_cast le_top)) z
  rw [h1.fderiv, convolution_precompR_apply _ hF (hc.fderiv ℝ)
    ((hρ.continuous_fderiv (by simp))) z h]
  simp [MeasureTheory.convolution_def]


theorem moll_indicator_apply {D : Set (SpaceTime N)} (hD : MeasurableSet D)
    (ρ f : SpaceTime N → ℝ) (z : SpaceTime N) :
    moll ρ (D.indicator f) z = ∫ w, f w * ρ (z - w) ∂(volume.restrict D) := by
  rw [moll_apply, ← integral_indicator hD]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ D <;> simp [Set.indicator, hw]

theorem fderiv_moll_indicator {D : Set (SpaceTime N)} (hD : MeasurableSet D) {ρ f : SpaceTime N → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hf : Integrable f (volume.restrict D))
    (z h : SpaceTime N) :
    fderiv ℝ (moll ρ (D.indicator f)) z h =
      ∫ w, f w * fderiv ℝ ρ (z - w) h ∂(volume.restrict D) := by
  have hF : LocallyIntegrable (D.indicator f) volume :=
    ((integrable_indicator_iff hD).2 hf).locallyIntegrable
  rw [fderiv_moll_apply hρ hc hF, ← integral_indicator hD]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ D <;> simp [Set.indicator, hw]

/-! ### The shifted kernel as a test -/

/-- The test `ξ(w) = ρ(z - w)`. -/
def shiftKernel (ρ : SpaceTime N → ℝ) (z : SpaceTime N) : SpaceTime N → ℝ := fun w => ρ (z - w)

theorem contDiff_shiftKernel {ρ : SpaceTime N → ℝ} (hρ : ContDiff ℝ ∞ ρ) (z : SpaceTime N) :
    ContDiff ℝ ∞ (shiftKernel ρ z) :=
  hρ.comp (contDiff_const.sub contDiff_id)

theorem hasFDerivAt_shiftKernel {ρ : SpaceTime N → ℝ} (hρ : ContDiff ℝ ∞ ρ) (z w : SpaceTime N) :
    HasFDerivAt (shiftKernel ρ z) (-(fderiv ℝ ρ (z - w))) w := by
  have h := ((hρ.differentiable (by simp)).differentiableAt (x := z - w)).hasFDerivAt.comp w
    ((hasFDerivAt_const z w).sub (hasFDerivAt_id w))
  have e : (fderiv ℝ ρ (z - w)).comp ((0 : SpaceTime N →L[ℝ] SpaceTime N) -
      ContinuousLinearMap.id ℝ _) = -(fderiv ℝ ρ (z - w)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  rw [e] at h
  exact h

theorem fderiv_shiftKernel {ρ : SpaceTime N → ℝ} (hρ : ContDiff ℝ ∞ ρ) (z w h : SpaceTime N) :
    fderiv ℝ (shiftKernel ρ z) w h = -(fderiv ℝ ρ (z - w) h) := by
  rw [(hasFDerivAt_shiftKernel hρ z w).fderiv]
  simp

theorem tsupport_shiftKernel_subset {ρ : SpaceTime N → ℝ} {ε : ℝ}
    (h : tsupport ρ ⊆ Metric.closedBall 0 ε) (z : SpaceTime N) :
    tsupport (shiftKernel ρ z) ⊆ Metric.closedBall z ε := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro w hw
  have h1 : z - w ∈ tsupport ρ := subset_closure (by simpa [shiftKernel] using hw)
  have h2 := h h1
  rw [mem_closedBall_zero_iff] at h2
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact h2

theorem hasCompactSupport_shiftKernel {ρ : SpaceTime N → ℝ} {ε : ℝ}
    (h : tsupport ρ ⊆ Metric.closedBall 0 ε) (z : SpaceTime N) :
    HasCompactSupport (shiftKernel ρ z) :=
  (isCompact_closedBall z ε).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_shiftKernel_subset h z)


/-! ### The kernel and the extended pair -/

/-- A mollifying kernel of radius `ε`: smooth, nonnegative, of integral one, with support in the
closed `ε`-ball. -/
structure IsKernel (ρ : SpaceTime N → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  smooth : ContDiff ℝ ∞ ρ
  nonneg : ∀ x, 0 ≤ ρ x
  integral_one : ∫ x, ρ x = 1
  tsupport_sub : tsupport ρ ⊆ Metric.closedBall 0 ε

theorem IsKernel.compact {ρ : SpaceTime N → ℝ} {ε : ℝ} (h : IsKernel ρ ε) :
    HasCompactSupport ρ :=
  (isCompact_closedBall 0 ε).of_isClosed_subset (isClosed_tsupport ρ) h.tsupport_sub

/-- The library's kernel `bumpKernel` is a kernel. -/
theorem isKernel_bumpKernel (ε : ℝ) (hε : 0 < ε) :
    IsKernel (AnalysisBase.Lp.bumpKernel (volume : Measure (SpaceTime N)) ε hε) ε where
  pos := hε
  smooth := AnalysisBase.Lp.bumpKernel_contDiff _ ε hε
  nonneg := AnalysisBase.Lp.bumpKernel_nonneg _ ε hε
  integral_one := AnalysisBase.Lp.integral_bumpKernel _ ε hε
  tsupport_sub := AnalysisBase.Lp.tsupport_bumpKernel _ ε hε

section Extension

variable {lo hi : Point N} {T' : ℝ}

/-- What the mollification uses of an extended pair (all of it is in `RecoveryExtended`): the
inequality for every test, `v̄`, `ᾱ`, `ḡ` integrable, and `ḡ` the weak spatial gradient of `v̄`. -/
structure ExtPair (lo hi : Point N) (T' : ℝ) (Hb : Point N → Point N → ℝ) (vb αb : SpaceTime N → ℝ)
    (gb : SpaceTime N → Point N) (wb : Point N → ℝ) : Prop where
  hj : HJIneq lo hi T' Hb vb αb gb wb
  integrable_v : Integrable vb (cylMeasure lo hi T')
  integrable_alpha : Integrable αb (cylMeasure lo hi T')
  integrable_g : ∀ i, Integrable (fun z => gb z i) (cylMeasure lo hi T')
  weak_grad : ∀ ψ : SpaceTime N → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∀ z ∈ tsupport ψ, z.2 ∈ boxOpen lo hi) → ∀ i : Fin N,
    ∫ z, (vb z * fderiv ℝ ψ z (0, Pi.single i 1) + gb z i * ψ z) ∂(cylMeasure lo hi T') = 0

theorem ball_time_window {ρ : SpaceTime N → ℝ} {ε : ℝ} (hε : 0 < ε) {z : SpaceTime N}
    (hz : Metric.closedBall z ε ⊆ cylinder lo hi T') : ε < z.1 ∧ z.1 + ε < T' := by
  have h1 : ((z.1 - ε, z.2) : SpaceTime N) ∈ Metric.closedBall z ε := by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp [abs_of_pos hε, hε.le]
  have h2 : ((z.1 + ε, z.2) : SpaceTime N) ∈ Metric.closedBall z ε := by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp [abs_of_pos hε, hε.le]
  have a1 := (hz h1).1
  have a2 := (hz h2).1
  exact ⟨by linarith [a1.1], a2.2⟩

theorem kernel_vanishes_outside {ρ : SpaceTime N → ℝ} {ε : ℝ}
    (h : tsupport ρ ⊆ Metric.closedBall 0 ε)
    (z w : SpaceTime N) (hw : w ∉ Metric.closedBall z ε) : ρ (z - w) = 0 := by
  by_contra hne
  exact hw (tsupport_shiftKernel_subset h z (subset_closure (by simpa [shiftKernel] using hne)))

theorem integral_shiftKernel_restrict {ρ : SpaceTime N → ℝ} {ε : ℝ} (hρ : IsKernel ρ ε)
    {D : Set (SpaceTime N)} {z : SpaceTime N} (hz : Metric.closedBall z ε ⊆ D) :
    ∫ w, ρ (z - w) ∂(volume.restrict D) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_sub_left_eq_self ρ volume z]; exact hρ.integral_one
  · intro w hw
    exact kernel_vanishes_outside hρ.tsupport_sub z w (fun h => hw (hz h))

/-- **The spatial gradient of the mollified extension** is the mollification of `ḡ`
(`∇(v̄ ⋆ ρ)(z) = (ḡ ⋆ ρ)(z)`), by the weak identity tested against `ξ(w) = ρ(z-w)`. -/
theorem moll_space_deriv {vb αb : SpaceTime N → ℝ} {gb : SpaceTime N → Point N}
    {Hb : Point N → Point N → ℝ} {wb : Point N → ℝ} (hext : ExtPair lo hi T' Hb vb αb gb wb)
    {ρ : SpaceTime N → ℝ} {ε : ℝ} (hρ : IsKernel ρ ε) {z : SpaceTime N}
    (hz : Metric.closedBall z ε ⊆ cylinder lo hi T') (i : Fin N) :
    fderiv ℝ (moll ρ ((cylinder lo hi T').indicator vb)) z (0, Pi.single i 1) =
      ∫ w, gb w i * ρ (z - w) ∂(cylMeasure lo hi T') := by
  have hξ := contDiff_shiftKernel hρ.smooth z
  have hξc := hasCompactSupport_shiftKernel hρ.tsupport_sub z
  have hξs := tsupport_shiftKernel_subset hρ.tsupport_sub z
  have hw := hext.weak_grad (shiftKernel ρ z) hξ hξc
    (fun w hw' => (hz (hξs hw')).2) i
  have hDm : MeasurableSet (cylinder lo hi T') := measurableSet_cylinder lo hi T'
  have h1 := fderiv_moll_indicator hDm hρ.smooth hρ.compact hext.integrable_v z (0, Pi.single i 1)
  have hD1 : Continuous fun w => fderiv ℝ (shiftKernel ρ z) w (0, Pi.single i 1) :=
    (hξ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI1 := integrable_mul_continuous hext.integrable_v hD1
  have hI2 := integrable_mul_continuous (hext.integrable_g i) hξ.continuous
  rw [integral_add hI1 hI2] at hw
  have e1 : (∫ w, vb w * fderiv ℝ (shiftKernel ρ z) w (0, Pi.single i 1)
      ∂(cylMeasure lo hi T')) = -∫ w, vb w * fderiv ℝ ρ (z - w) (0, Pi.single i 1)
      ∂(cylMeasure lo hi T') := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [fderiv_shiftKernel hρ.smooth]
    ring
  rw [h1]
  change _ = ∫ w, gb w i * shiftKernel ρ z w ∂(cylMeasure lo hi T')
  linarith

/-- **The time derivative of the mollified extension** is `-∫ v̄ ξ_t`, `ξ(w) = ρ(z-w)`. -/
theorem moll_time_deriv {vb : SpaceTime N → ℝ} (hv : Integrable vb (cylMeasure lo hi T'))
    {ρ : SpaceTime N → ℝ} {ε : ℝ} (hρ : IsKernel ρ ε) (z : SpaceTime N) :
    -(fderiv ℝ (moll ρ ((cylinder lo hi T').indicator vb)) z (1, 0)) =
      ∫ w, vb w * fderiv ℝ (shiftKernel ρ z) w (1, 0) ∂(cylMeasure lo hi T') := by
  have hDm : MeasurableSet (cylinder lo hi T') := measurableSet_cylinder lo hi T'
  rw [fderiv_moll_indicator hDm hρ.smooth hρ.compact hv z (1, 0), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [fderiv_shiftKernel hρ.smooth]
  ring


/-- A vector with integrable coordinates (sup norm) is integrable. -/
theorem integrable_pi_of_coord {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → Point N} (hm : ∀ i, AEStronglyMeasurable (fun x => f x i) μ)
    (hi : ∀ i, Integrable (fun x => f x i) μ) : Integrable f μ := by
  refine Integrable.mono' (g := fun x => ∑ i, ‖f x i‖)
    (integrable_finsetSum _ fun i _ => (hi i).norm)
    ((aemeasurable_pi_iff.mpr fun i => (hm i).aemeasurable).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
  intro i
  exact Finset.single_le_sum (f := fun j => ‖f x j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)

/-- `mollified_inequality` with `H(z.2,·)` replaced by an arbitrary convex continuous function `Φ`
of at most `r`-growth. -/
theorem mollified_inequality_phi {a b : Point N} {H : Point N → Point N → ℝ}
    {vb αb : SpaceTime N → ℝ} {Φ : Point N → ℝ}
    {gb : SpaceTime N → Point N} {wb : Point N → ℝ}
    (hext : ExtPair (expLo a b) (expHi a b) T' (foldHam a b H) vb αb gb wb)
    {ρ : SpaceTime N → ℝ} {ε : ℝ} (hρ : IsKernel ρ ε) {z : SpaceTime N}
    (hz : Metric.closedBall z ε ⊆ cylinder (expLo a b) (expHi a b) T')
    {Cg r : ℝ} (hconv : ConvexOn ℝ univ Φ) (hcont : Continuous Φ)
    (hgrow : ∀ p, |Φ p| ≤ Cg * (1 + vnorm p) ^ r)
    (hG : Integrable (fun w => (1 + vnorm (gb w)) ^ r)
      (cylMeasure (expLo a b) (expHi a b) T')) :
    -(fderiv ℝ (moll ρ ((cylinder (expLo a b) (expHi a b) T').indicator vb)) z (1, 0)) +
      Φ (fun i => fderiv ℝ (moll ρ ((cylinder (expLo a b) (expHi a b) T').indicator vb)) z
        (0, Pi.single i 1)) ≤
      moll ρ ((cylinder (expLo a b) (expHi a b) T').indicator αb) z +
        ∫ w, (Φ (gb w) - foldHam a b H w.2 (gb w)) * ρ (z - w)
          ∂(cylMeasure (expLo a b) (expHi a b) T') := by
  set D := cylinder (expLo a b) (expHi a b) T' with hDdef
  set μ := cylMeasure (expLo a b) (expHi a b) T' with hμ
  have hDm : MeasurableSet D := measurableSet_cylinder _ _ _
  have hε := hρ.pos
  have hξ := contDiff_shiftKernel hρ.smooth z
  have hξc := hasCompactSupport_shiftKernel hρ.tsupport_sub z
  have hξs := tsupport_shiftKernel_subset hρ.tsupport_sub z
  obtain ⟨hz1, hz2⟩ := ball_time_window (lo := expLo a b) (hi := expHi a b) (ρ := ρ) hε hz
  -- the test
  have hvan : ∃ δ > 0, ∀ t ≤ δ, ∀ x, shiftKernel ρ z (t, x) = 0 := by
    refine ⟨(z.1 - ε) / 2, by linarith, fun t ht x => ?_⟩
    by_contra hne
    have hmem := hξs (subset_closure (show (t, x) ∈ Function.support (shiftKernel ρ z) from hne))
    rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
    have h3 : dist t z.1 ≤ ε := (le_max_left _ _).trans hmem
    rw [Real.dist_eq] at h3
    have := (abs_le.1 h3).1
    linarith
  set φ := TestTimeC1.ofContDiff (shiftKernel ρ z) (hξ.of_le (by simp)) hvan with hφ
  have hφnn : ∀ w, 0 ≤ φ.toFun w := fun w => hρ.nonneg _
  obtain ⟨hHint, hle⟩ := hext.hj φ hφnn
  have hterm : (∫ x, wb x * φ.toFun (T', x) ∂(boxMeasure (expLo a b) (expHi a b))) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have : shiftKernel ρ z (T', x) = 0 := by
      by_contra hne
      have hmem := hξs (subset_closure (show (T', x) ∈ Function.support (shiftKernel ρ z) from hne))
      rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
      have h3 : dist T' z.1 ≤ ε := (le_max_left _ _).trans hmem
      rw [Real.dist_eq] at h3
      have := (abs_le.1 h3).2
      linarith
    simp only [hφ, TestTimeC1.ofContDiff, this, mul_zero, Pi.zero_apply]
  -- integrabilities
  have hD1 : Continuous fun w => fderiv ℝ (shiftKernel ρ z) w (1, 0) :=
    (hξ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hIv := integrable_mul_continuous hext.integrable_v hD1
  have hIk : Integrable (fun w => ρ (z - w)) μ :=
    (hξ.continuous.integrable_of_hasCompactSupport hξc).integrableOn
  have hgm : AEStronglyMeasurable gb μ :=
    (aemeasurable_pi_iff.mpr fun i => (hext.integrable_g i).aestronglyMeasurable.aemeasurable
      ).aestronglyMeasurable
  have hgi : Integrable (fun w => ρ (z - w) • gb w) μ := by
    refine integrable_pi_of_coord (fun i => ?_) (fun i => ?_)
    · exact (hξ.continuous.aestronglyMeasurable.mono_measure le_rfl).mul
        (hext.integrable_g i).aestronglyMeasurable |>.congr
          (Eventually.of_forall fun w => by simp [shiftKernel])
    · have := integrable_mul_continuous (hext.integrable_g i) hξ.continuous
      refine this.congr (Eventually.of_forall fun w => ?_)
      simp [mul_comm, shiftKernel]
  obtain ⟨Kk, hKk⟩ := hξ.continuous.bounded_above_of_compact_support hξc
  have hKk0 : 0 ≤ Kk := (norm_nonneg _).trans (hKk 0)
  have hΦi : Integrable (fun w => ρ (z - w) * Φ (gb w)) μ := by
    refine Integrable.mono' (hG.const_mul (Kk * Cg)) ?_ (Eventually.of_forall fun w => ?_)
    · exact (hξ.continuous.aestronglyMeasurable).mul (hcont.comp_aestronglyMeasurable hgm)
    · rw [norm_mul]
      calc ‖ρ (z - w)‖ * ‖Φ (gb w)‖ ≤ Kk * (Cg * (1 + vnorm (gb w)) ^ r) :=
            mul_le_mul (hKk w) (by simpa [Real.norm_eq_abs] using hgrow (gb w))
              (norm_nonneg _) hKk0
        _ = Kk * Cg * (1 + vnorm (gb w)) ^ r := by ring
  have hIB : Integrable (fun w => foldHam a b H w.2 (gb w) * ρ (z - w)) μ := hHint
  -- Jensen
  have hk1 : ∫ w, ρ (z - w) ∂μ = 1 := integral_shiftKernel_restrict hρ
    (fun w hw => (hz hw))
  have hJ := AnalysisBase.BoundedVariation.jensen_weighted (ν := μ) (Φ := Φ) hconv hcont
    (k := fun w => ρ (z - w)) (fun w => hρ.nonneg _) (hξ.continuous.measurable) hk1 hIk
    (g := gb) hgm hgi hΦi
  have hp : (∫ w, ρ (z - w) • gb w ∂μ) =
      fun i => fderiv ℝ (moll ρ (D.indicator vb)) z (0, Pi.single i 1) := by
    funext i
    rw [moll_space_deriv hext hρ hz i]
    have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).integral_comp_comm
      hgi
    refine hc.symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [mul_comm]
  rw [hp] at hJ
  -- the time term and the inequality of the class
  have ht := moll_time_deriv hext.integrable_v hρ z
  have hαeq : moll ρ (D.indicator αb) z = ∫ w, αb w * φ.toFun w ∂μ := by
    rw [moll_indicator_apply hDm]; rfl
  have hIv' : Integrable (fun w => vb w * φ.dt w) μ := hIv
  have hHint' : Integrable (fun w => foldHam a b H w.2 (gb w) * φ.toFun w) μ := hHint
  rw [hterm, add_zero, integral_add hIv' hHint'] at hle
  have hsplit : (∫ w, (Φ (gb w) - foldHam a b H w.2 (gb w)) * ρ (z - w) ∂μ) =
      (∫ w, ρ (z - w) * Φ (gb w) ∂μ) - ∫ w, foldHam a b H w.2 (gb w) * ρ (z - w) ∂μ := by
    rw [← integral_sub hΦi hIB]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    ring
  rw [hsplit, hαeq]
  have hφfun : ∀ w, φ.toFun w = ρ (z - w) := fun w => rfl
  have hHeq : (∫ w, foldHam a b H w.2 (gb w) * φ.toFun w ∂μ) =
      ∫ w, foldHam a b H w.2 (gb w) * ρ (z - w) ∂μ := rfl
  have hveq : (∫ w, vb w * φ.dt w ∂μ) =
      ∫ w, vb w * fderiv ℝ (shiftKernel ρ z) w (1, 0) ∂μ := rfl
  linarith

/-- **Step 2, the mollified inequality (`eq:tildeveps` before the error estimate,
paper 1590-1612).** At a point `z` whose closed `ε`-ball lies in the open extension domain and with
`x = z.2 ∈ Ω`: for `u = v̄ ⋆ ρ`,
`-u_t(z) + H(x, ∇u(z)) ≤ (ᾱ ⋆ ρ)(z) + ∫ (H(x,ḡ(w)) - H̄(w.2, ḡ(w))) ρ(z-w) dw`.
This is `mollified_inequality_phi` for `Φ = H(x,·)`. -/
theorem mollified_inequality {a b : Point N} {H : Point N → Point N → ℝ} {vb αb : SpaceTime N → ℝ}
    {gb : SpaceTime N → Point N} {wb : Point N → ℝ}
    (hext : ExtPair (expLo a b) (expHi a b) T' (foldHam a b H) vb αb gb wb)
    {ρ : SpaceTime N → ℝ} {ε : ℝ} (hρ : IsKernel ρ ε) {z : SpaceTime N}
    (hz : Metric.closedBall z ε ⊆ cylinder (expLo a b) (expHi a b) T')
    {Cg r : ℝ} (hconv : ConvexOn ℝ univ (H z.2)) (hcont : Continuous (H z.2))
    (hgrow : ∀ p, |H z.2 p| ≤ Cg * (1 + vnorm p) ^ r)
    (hG : Integrable (fun w => (1 + vnorm (gb w)) ^ r)
      (cylMeasure (expLo a b) (expHi a b) T')) :
    -(fderiv ℝ (moll ρ ((cylinder (expLo a b) (expHi a b) T').indicator vb)) z (1, 0)) +
      H z.2 (fun i => fderiv ℝ (moll ρ ((cylinder (expLo a b) (expHi a b) T').indicator vb)) z
        (0, Pi.single i 1)) ≤
      moll ρ ((cylinder (expLo a b) (expHi a b) T').indicator αb) z +
        ∫ w, (H z.2 (gb w) - foldHam a b H w.2 (gb w)) * ρ (z - w)
          ∂(cylMeasure (expLo a b) (expHi a b) T') :=
  mollified_inequality_phi (Φ := H z.2) hext hρ hz hconv hcont hgrow hG

end Extension

end GomesRicciardiChallenge

end
