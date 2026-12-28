/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderPositivity
import AnalysisBase.BoundedVariation.CylinderBVMax
import AnalysisBase.BoundedVariation.SignedIntegral
import Papers.GomesUcer2026.BridgeMaxToLean
import Papers.GomesUcer2026.BridgeMeasurable
import Papers.GomesUcer2026.Spec.Supplementary

/-!
# The Hamilton–Jacobi inequality in the sense of distributions

Definition 1.1 of the paper asks `-u_t + H(t,x,Du,m) ≤ 0` in the sense of distributions and says
that, by the Lebesgue decomposition, this is `u_t^s ≥ 0` and `-u_t^ac + H ≤ 0` almost everywhere.
Here `F` stands for `H(·,Du,m)`.

* `nonneg_sub_withDensity_iff`: for a signed measure `ν` and an integrable `F`, the measure
  `ν - F μ` is nonnegative exactly when the pair of conditions holds;
* `integral_nonneg_of_compact_tests`: nonnegativity against tests with compact support in `(0,T)`
  gives nonnegativity against tests that vanish at `t = 0` and `t = T`, by a cutoff in time;
* `distributional_iff`: the equivalence, on the cube model;
* `integrable_hamiltonian`: `H(·,Du,m)` is integrable for every solution, since it is `u_t^ac`
  where `m > 0`, and lies between `-C V` and `u_t^ac` where `m = 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

open TimeDependentMFGChallenge TimeDependentMFGChallenge.Cylinder
open TimeDependentMFGChallenge.Periodic TimeDependentMFGChallenge.Hamiltonian

variable {d : ℕ}

/-- `ν - F μ ≥ 0` if and only if the singular part of `ν` is nonnegative and `F` is at most the
density of its absolutely continuous part. -/
theorem nonneg_sub_withDensity_iff {X : Type*} [MeasurableSpace X] (ν : SignedMeasure X)
    (μ : Measure X) [SigmaFinite μ] {F : X → ℝ} (hF : Integrable F μ) :
    0 ≤ ν - μ.withDensityᵥ F ↔
      (∀ A : Set X, MeasurableSet A → 0 ≤ ν.singularPart μ A) ∧
        ∀ᵐ x ∂μ, -ν.rnDeriv μ x + F x ≤ 0 := by
  constructor
  · intro h
    have h0 := negPart_eq_zero_of_nonneg (ν - μ.withDensityᵥ F) fun A hA => by
      have := h A hA
      simpa using this
    have h1 : (ν - μ.withDensityᵥ F).toJordanDecomposition.negPart =
        μ.withDensity fun _ => ENNReal.ofReal (0 : ℝ) := by
      rw [h0]
      simp
    refine ⟨singularPart_nonneg_of_negPart_sub ν μ hF h1, ?_⟩
    filter_upwards [neg_rnDeriv_add_le_of_negPart_sub ν μ hF aemeasurable_const h1] with x hx
    simpa using hx
  · rintro ⟨hs, hac⟩
    rw [← singularPart_sub_withDensityᵥ ν μ hF] at hs
    have h1 := negPart_eq_withDensity_of_singularPart_nonneg _ μ hs
    have h2 : (ν - μ.withDensityᵥ F).toJordanDecomposition.negPart = 0 := by
      rw [h1]
      refine (withDensity_congr_ae ?_).trans withDensity_zero
      filter_upwards [hac, rnDeriv_sub_withDensityᵥ ν μ hF] with x hx hx'
      rw [hx']
      exact ENNReal.ofReal_of_nonpos (by linarith)
    have h3 := SignedMeasure.toSignedMeasure_toJordanDecomposition (ν - μ.withDensityᵥ F)
    intro A hA
    rw [← h3, JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA,
      show (ν - μ.withDensityᵥ F).toJordanDecomposition.negPart.real A = 0 by
        rw [h2]; simp, sub_zero]
    exact measureReal_nonneg

/-- A smooth cutoff in time: `0` for `t ≤ 1/n` and for `t ≥ T - 1/n`, with values in `[0,1]`. -/
def timeCutoff (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (n * t - 1) * Real.smoothTransition (n * (T - t) - 1)

theorem timeCutoff_nonneg (T : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ timeCutoff T n t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem timeCutoff_le_one (T : ℝ) (n : ℕ) (t : ℝ) : timeCutoff T n t ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

theorem contDiff_timeCutoff (T : ℝ) (n : ℕ) : ContDiff ℝ 1 (timeCutoff T n) := by
  have h : ContDiff ℝ ((1 : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff
  exact (h.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (h.comp ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))

theorem tendsto_timeCutoff {T t : ℝ} (ht : t ∈ Ioo 0 T) :
    Tendsto (fun n : ℕ => timeCutoff T n t) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht.1
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (T - t)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 ht.2)
  filter_upwards [h1.eventually_ge_atTop 2, h2.eventually_ge_atTop 2] with n hn1 hn2
  rw [timeCutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The product of a test function and a cutoff in time. -/
def cutTest (T : ℝ) (n : ℕ) (ψ : TestFunction d) : TestFunction d where
  toFun z := timeCutoff T n z.1 * ψ z
  contDiff := ((contDiff_timeCutoff T n).comp contDiff_fst).mul ψ.contDiff
  periodic k t x := by
    change timeCutoff T n t * ψ.toFun (t, _) = timeCutoff T n t * ψ.toFun (t, x)
    rw [ψ.periodic k t x]

theorem cutTest_support {T : ℝ} (n : ℕ) (ψ : TestFunction d) (t : ℝ) (x : Point d)
    (h : cutTest T n ψ (t, x) ≠ 0) :
    1 / ((n : ℝ) + 1) ≤ t ∧ t ≤ T - 1 / ((n : ℝ) + 1) := by
  have h0 : timeCutoff T n t ≠ 0 := left_ne_zero_of_mul h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have a1 : 0 < (n : ℝ) * t - 1 := by
    by_contra hc
    exact left_ne_zero_of_mul h0 (Real.smoothTransition.zero_of_nonpos (not_lt.1 hc))
  have a2 : 0 < (n : ℝ) * (T - t) - 1 := by
    by_contra hc
    exact right_ne_zero_of_mul h0 (Real.smoothTransition.zero_of_nonpos (not_lt.1 hc))
  have key : ∀ s : ℝ, 0 < (n : ℝ) * s - 1 → 1 / ((n : ℝ) + 1) ≤ s := by
    intro s hs
    have hs0 : 0 < s := by
      by_contra hc
      have := mul_nonpos_of_nonneg_of_nonpos hn (not_lt.1 hc)
      linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨key t a1, ?_⟩
  linarith [key (T - t) a2]

/-- **From tests with compact support in time to tests that vanish at both ends.** -/
theorem integral_nonneg_of_compact_tests {T : ℝ} (σ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (hsupp : σ.variation (openCylinder d T)ᶜ = 0)
    (h : ∀ ψ : TestFunction d, (∀ z, 0 ≤ ψ z) →
      (∃ a b : ℝ, 0 < a ∧ b < T ∧ ∀ (t : ℝ) (x : Point d), ψ (t, x) ≠ 0 → a ≤ t ∧ t ≤ b) →
      0 ≤ ∫ᵛ w, (chalTest ψ).toCylinder w ∂•σ)
    (ψ : TestFunction d) (hψ : ∀ z, 0 ≤ ψ z) :
    0 ≤ ∫ᵛ w, (chalTest ψ).toCylinder w ∂•σ := by
  obtain ⟨M, hM0, hM⟩ := test_bound (chalTest ψ) T
  have hint : ∀ φ : TestFunction d, σ.Integrable (chalTest φ).toCylinder :=
    fun φ => signed_integrable_test hsupp _
  have hval : ∀ (n : ℕ) (w : ℝ × UnitAddTorus (Fin d)), (chalTest (cutTest T n ψ)).toCylinder w =
      timeCutoff T n w.1 * (chalTest ψ).toCylinder w := fun n w => by
    rw [chalTest_toCylinder, chalTest_toCylinder]
    rfl
  have hlim : ∀ ρ : Measure (ℝ × UnitAddTorus (Fin d)), IsFiniteMeasure ρ →
      ρ (openCylinder d T)ᶜ = 0 →
      Tendsto (fun n : ℕ => ∫ w, (chalTest (cutTest T n ψ)).toCylinder w ∂ρ) atTop
        (𝓝 (∫ w, (chalTest ψ).toCylinder w ∂ρ)) := by
    intro ρ _ hρ
    have hmem : ∀ᵐ w ∂ρ, w ∈ openCylinder d T := mem_ae_iff.2 hρ
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (measurable_toCylinder _).aestronglyMeasurable) (integrable_const M) ?_ ?_
    · intro n
      filter_upwards [hmem] with w hw
      rw [hval, Real.norm_eq_abs, abs_mul, abs_of_nonneg (timeCutoff_nonneg T n _)]
      calc timeCutoff T n w.1 * |(chalTest ψ).toCylinder w| ≤ 1 * M :=
            mul_le_mul (timeCutoff_le_one T n _) (hM w.1 ⟨hw.1.1.le, hw.1.2.le⟩ w.2)
              (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · filter_upwards [hmem] with w hw
      have := (tendsto_timeCutoff hw.1).mul_const ((chalTest ψ).toCylinder w)
      rw [one_mul] at this
      simpa only [hval] using this
  have hJ := hsupp
  have hvar : σ.variation =
      σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    rfl
  rw [hvar, Measure.add_apply, add_eq_zero] at hJ
  have hT := (hlim _ inferInstance hJ.1).sub (hlim _ inferInstance hJ.2)
  rw [integral_signed_eq_jordan σ (hint ψ)]
  refine ge_of_tendsto' hT fun n => ?_
  rw [← integral_signed_eq_jordan σ (hint _)]
  refine h _ (fun z => mul_nonneg (timeCutoff_nonneg T n _) (hψ z))
    ⟨1 / ((n : ℝ) + 1), T - 1 / ((n : ℝ) + 1), by positivity, ?_, cutTest_support n ψ⟩
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The pairing of a test function with `u_t - F dxdt`, read on the torus cylinder. -/
theorem integral_test_sub {T : ℝ} {ν : SignedMeasure (SpaceTime d)} (hcar : CarriedByCell T ν)
    {F : STField d} (hF : Integrable F (cylMeasure T d)) (ψ : TestFunction d) :
    (∫ᵛ w, (chalTest ψ).toCylinder w ∂•(signedToTorus d ν -
        (cylinderMeasure d T).withDensityᵥ fun w => F (cylSecIco d w))) =
      integralSigned ν ψ.toFun - ∫ z, F z * ψ z ∂cylMeasure T d := by
  have hF' : Integrable (fun w => F (cylSecIco d w)) (cylinderMeasure d T) :=
    (cylSecIco_integrable_iff (T := T) F).2 hF
  have hνeq : signedToCube d (signedToTorus d ν) = ν := signedToCube_signedToTorus hcar
  have hI := signed_integrable_test (variation_signedToTorus_eq_zero hcar) (chalTest ψ)
  obtain ⟨M, -, hM⟩ := test_bound (chalTest ψ) T
  have hmem : ∀ᵐ w ∂cylinderMeasure d T, w ∈ openCylinder d T :=
    mem_ae_iff.2 (measure_openCylinder_compl d T)
  obtain ⟨hD, hDe⟩ := integral_withDensityᵥ_eq_integral_mul hF'
    (measurable_toCylinder (chalTest ψ)).aestronglyMeasurable (C := M) (by
      filter_upwards [hmem] with w hw
      exact hM w.1 ⟨hw.1.1.le, hw.1.2.le⟩ w.2)
  have hfun : (chalTest ψ).toCylinder = fun w => ψ.toFun (cylSecIco d w) :=
    funext (chalTest_toCylinder ψ)
  rw [VectorMeasure.integral_sub_vectorMeasure hI hD, hDe]
  congr 1
  · rw [integral_signed_eq_jordan _ hI]
    conv_rhs => rw [← hνeq]
    unfold integralSigned signedToCube
    rw [jordan_integral_map _ (measurableEmbedding_cylSecIco d) ψ.toFun, hfun]
  · rw [integral_cell_eq (T := T) (fun z => F z * ψ z), hfun]
    exact integral_congr_ae (Eventually.of_forall fun w => mul_comm _ _)

/-- **The distributional inequality is the pair of conditions**, for an integrable `F`. -/
theorem distributional_iff {T : ℝ} (hT : 0 < T) {ν : SignedMeasure (SpaceTime d)}
    (hcar : CarriedByCell T ν) {F : STField d} (hF : Integrable F (cylMeasure T d)) :
    (∀ φ : TestFunction d, (∀ z, 0 ≤ φ z) →
      (∃ a b : ℝ, 0 < a ∧ b < T ∧ ∀ (t : ℝ) (x : Point d), φ (t, x) ≠ 0 → a ≤ t ∧ t ≤ b) →
      (∫ z, F z * φ z ∂(cylMeasure T d)) ≤ integralSigned ν φ.toFun) ↔
      SingularPartNonneg ν ∧ ∀ᵐ z ∂cylMeasure T d, -(timeDerivAC ν z) + F z ≤ 0 := by
  have hF' : Integrable (fun w => F (cylSecIco d w)) (cylinderMeasure d T) :=
    (cylSecIco_integrable_iff (T := T) F).2 hF
  have hτ := variation_signedToTorus_eq_zero hcar
  have hνeq : signedToCube d (signedToTorus d ν) = ν := signedToCube_signedToTorus hcar
  set σ : SignedMeasure (ℝ × UnitAddTorus (Fin d)) := signedToTorus d ν -
    (cylinderMeasure d T).withDensityᵥ fun w => F (cylSecIco d w) with hσ
  have hsupp : σ.variation (openCylinder d T)ᶜ = 0 := by
    have h1 := (VectorMeasure.variation_apply_eq_zero
      (AnalysisBase.BoundedVariation.measurableSet_openCylinder_compl d T)).1 hτ
    have h2 := (VectorMeasure.variation_apply_eq_zero
      (AnalysisBase.BoundedVariation.measurableSet_openCylinder_compl d T)).1
        (withDensityᵥ_variation_null hF')
    refine (VectorMeasure.variation_apply_eq_zero
      (AnalysisBase.BoundedVariation.measurableSet_openCylinder_compl d T)).2 fun t hts ht => ?_
    rw [hσ, sub_apply, h1 t hts ht, h2 t hts ht, sub_zero]
  have hpair : 0 ≤ σ ↔
      SingularPartNonneg ν ∧ ∀ᵐ z ∂cylMeasure T d, -(timeDerivAC ν z) + F z ≤ 0 := by
    rw [hσ, nonneg_sub_withDensity_iff _ _ hF']
    refine and_congr ?_ ?_
    · rw [← singularPartNonneg_signedToCube_iff (T := T) (signedToTorus d ν) hτ, hνeq]
      rfl
    · refine Iff.trans ?_ (cylSecIco_ae_iff (T := T) fun z => -(timeDerivAC ν z) + F z ≤ 0)
      refine eventually_congr ?_
      filter_upwards [rnDeriv_signedToTorus_dict hcar] with w hw
      rw [hw]
  rw [← hpair]
  constructor
  · intro h
    refine AnalysisBase.Sobolev.CylinderPositivity.signedMeasure_nonneg_of_test_nonneg hT σ hsupp
      fun φ _ hφ => ?_
    obtain ⟨ψ, rfl⟩ := exists_chalTest_eq φ
    refine integral_nonneg_of_compact_tests σ hsupp (fun φ' h0 hs => ?_) ψ fun z => ?_
    · rw [hσ, integral_test_sub hcar hF]
      exact sub_nonneg.2 (h φ' h0 hs)
    · rw [← chalTest_toCylinder_cylQ ψ z]
      exact hφ _
  · intro h φ h0 _
    have h1 : 0 ≤ ∫ᵛ w, (chalTest φ).toCylinder w ∂•σ := by
      rw [integral_signed_eq_jordan σ (signed_integrable_test hsupp _),
        negPart_eq_zero_of_nonneg σ fun A hA => by simpa using h A hA, integral_zero_measure,
        sub_zero]
      refine integral_nonneg fun w => ?_
      rw [chalTest_toCylinder]
      exact h0 _
    rw [hσ, integral_test_sub hcar hF] at h1
    exact sub_nonneg.1 h1

/-- **`H(·,Du,m)` is integrable for a solution of the Hamilton–Jacobi conditions.** It is `u_t^ac`
where `m > 0`. Where `m = 0`, it is at most `u_t^ac`, and at least `-C V` by Assumption 2. -/
theorem integrable_hamiltonian {T : ℝ} {Hc : SpaceTime d → Point d → ℝ → ℝ}
    {DpH : SpaceTime d → Point d → ℝ → Point d} {m₀ uT : Field d}
    (hset : ProblemSetting T Hc DpH m₀ uT) (hpow : HypothesisPowerGrowth T Hc DpH)
    {m : STField d} {Du : STGradient d} {ν : SignedMeasure (SpaceTime d)}
    (hm0 : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z)
    (hm : AEStronglyMeasurable m (cylMeasure T d))
    (hDu : ∀ i, AEStronglyMeasurable (fun z => Du z i) (cylMeasure T d))
    (hle : ∀ᵐ z ∂cylMeasure T d, -(timeDerivAC ν z) + Hc z (Du z) (m z) ≤ 0)
    (heq : ∀ᵐ z ∂cylMeasure T d, 0 < m z → -(timeDerivAC ν z) + Hc z (Du z) (m z) = 0) :
    Integrable (fun z => Hc z (Du z) (m z)) (cylMeasure T d) := by
  have hβ := hpow.hβ
  have hC := hpow.hC
  have : IsFiniteMeasure (cylMeasure T d) := by
    change IsFiniteMeasure (volume.restrict (Ioo 0 T ×ˢ cubeIco d))
    rw [← (cylSecIco_measurePreserving d T).map_eq]
    infer_instance
  have hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (betaConj hpow.β) :=
    ENNReal.one_le_ofReal.2 (bp_gt_one hpow.hβ).le
  have hDm : AEMeasurable Du (cylMeasure T d) :=
    aemeasurable_pi_iff.2 fun i => (hDu i).aemeasurable
  have hmeas : AEStronglyMeasurable (fun z => Hc z (Du z) (m z)) (cylMeasure T d) := by
    obtain ⟨g, hg, hae⟩ := exists_measurable_version_H hset
    have hm' : AEMeasurable (fun z => (⟨max (m z) 0, le_max_right _ _⟩ : {m : ℝ // 0 ≤ m}))
        (cylMeasure T d) :=
      Measurable.comp_aemeasurable
        (g := fun t : ℝ => (⟨max t 0, le_max_right _ _⟩ : {m : ℝ // 0 ≤ m}))
        (measurable_id.max measurable_const).subtype_mk hm.aemeasurable
    have := hg.comp_aemeasurable (aemeasurable_id.prodMk (hDm.prodMk hm'))
    refine this.aestronglyMeasurable.congr ?_
    filter_upwards [hae, hm0] with z hz h0
    change g z (Du z, ⟨max (m z) 0, _⟩) = _
    rw [hz _ _ (le_max_right _ _), max_eq_left h0]
  have hV : Integrable hpow.V (cylMeasure T d) := hpow.V_memLp.integrable hq
  have hν : Integrable (fun z => timeDerivAC ν z) (cylMeasure T d) :=
    (SignedMeasure.integrable_rnDeriv ν volume).restrict
  refine ((hV.const_mul hpow.C).add hν.abs).mono' hmeas ?_
  filter_upwards [hpow.H_lower, hpow.V_ge_one, hm0, hle, heq] with z hz hV1 h0 h2 h3
  have hCV : 0 ≤ hpow.C * hpow.V z := mul_nonneg hC.le (by linarith)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  rcases h0.eq_or_lt with h | h
  · have hl := hz (Du z) (m z) h0
    rw [← h, Real.zero_rpow (by linarith), zero_add] at hl
    rw [← h] at h2 ⊢
    have hp : 0 ≤ ‖Du z‖ ^ hpow.α / hpow.C := by positivity
    rw [abs_le]
    constructor
    · linarith [abs_nonneg (timeDerivAC ν z)]
    · linarith [le_abs_self (timeDerivAC ν z)]
  · rw [show Hc z (Du z) (m z) = timeDerivAC ν z by linarith [h3 h]]
    exact le_add_of_nonneg_left hCV

end

end Papers.GomesUcer2026
