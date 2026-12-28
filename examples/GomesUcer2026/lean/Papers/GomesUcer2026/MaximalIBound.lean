/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalInitial
import Papers.GomesUcer2026.BasicLift
import AnalysisBase.Lp.TestPositivity
import AnalysisBase.BoundedVariation.CylinderBVStablePrimitive
import AnalysisBase.BoundedVariation.CylinderBVProduct

/-!
# An upper bound for the class `𝒮(m)`: the hypothesis of `lub-lemma`

Gomes and Üçer, Lemma `lub-lemma` (`main.tex` 1339-1346) is stated for a family of measurable
functions and gives a measurable limit `f*` with no word on finiteness. The paper does not state an
upper bound for `𝒮(m)`. It is proved here from the Hamilton-Jacobi inequality and the terminal
condition, in the manner of `uplus-initial:mfgsolution` (`main.tex` 2888-2905) but at all times:

For `m ≥ 0`, `m ∈ L^β`, `u ∈ 𝒮(m)` (data `(Du, u_t, u(0), u(T))`) and `K` with
`u_T ≤ K`,
`u(t,x) ≤ K + ∫₀ᵀ C (m^{β-1} + V)(s,x) ds` for almost every `(t,x)`.

Proof. From `-u_t^ac + H(Du,m) ≤ 0` and the lower bound of `H`, `-u_t^ac ≤ w = C (m^{β-1} + V)`
(`neg_rnDeriv_le`); with `u_t^s ≥ 0`, `∫ ψ dτ ≥ -∫ ψ w` for `ψ ≥ 0`. For a nonnegative test `φ`
vanishing at both faces put `ψ = ∫₀ᵗ φ` (`primTest`, `ψ ≥ 0`, `ψ_t = φ`, `ψ(0) = 0`,
`ψ(T,x) = Φ(x) = ∫₀ᵀ φ(s,x) ds`). The Green formula gives
`∫ u φ = ∫ u(T) Φ - ∫ ψ dτ ≤ K ∫ Φ + ∫ ψ w ≤ ∫ Φ (K + W)`, `W(x) = ∫₀ᵀ w(s,x) ds`, that is
`∫ (K + W - u) φ ≥ 0`, and `ae_nonneg_of_cylinder_tests` gives the pointwise bound.

This bound is independent of `u` and discharges the hypothesis `hB` of `exists_seq_sup` and
`exists_max_element`.

New definition: `subsolutionBound` (for the owner's approval).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Fubini

variable {X : Type*} [MeasurableSpace X]

theorem integrable_bdd_mul' {μ : Measure X} {f g : X → ℝ} (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hb : ∀ᵐ z ∂μ, ‖f z‖ ≤ C) :
    Integrable (fun z => f z * g z) μ := by
  have := hg.bdd_mul hf hb
  first
    | exact this
    | exact this.congr (Eventually.of_forall fun z => by simp [mul_comm])

end Fubini

section Slice

variable {d : ℕ} {T : ℝ}

/-- Fubini on the cylinder: a function of the torus variable times a function on the cylinder. -/
theorem integral_cyl_eq (G : UnitAddTorus (Fin d) → ℝ) (H : Q d → ℝ)
    (h : Integrable (fun z : Q d => G z.2 * H z) (cylinderMeasure d T)) :
    ∫ z, G z.2 * H z ∂cylinderMeasure d T =
      ∫ x, G x * (∫ t in Ioo 0 T, H (t, x)) ∂torusMeasure d := by
  have h' : Integrable (fun z : Q d => G z.2 * H z)
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := h
  change ∫ z, G z.2 * H z ∂(volume.restrict (Ioo 0 T)).prod (torusMeasure d) = _
  rw [integral_prod_symm _ h']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [integral_const_mul]

/-- The slice of the time primitive of a test. -/
theorem primTest_toCylinder_eq (φ : C1PeriodicTest d) (z : Q d) :
    (primTest φ).toCylinder z = ∫ s in (0 : ℝ)..z.1, φ.toCylinder (s, z.2) :=
  primFun_eq φ z.1 (torusSection d z.2)

theorem primTest_toCylinder_nonneg (φ : C1PeriodicTest d) (hφ : ∀ z, 0 ≤ φ.toCylinder z)
    {z : Q d} (hz : 0 ≤ z.1) : 0 ≤ (primTest φ).toCylinder z := by
  rw [primTest_toCylinder_eq]
  exact intervalIntegral.integral_nonneg hz fun s _ => hφ _

theorem primTest_toCylinder_mono (φ : C1PeriodicTest d) (hφ : ∀ z, 0 ≤ φ.toCylinder z)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x : UnitAddTorus (Fin d)) :
    (primTest φ).toCylinder (t, x) ≤ (primTest φ).toCylinder (T, x) := by
  rw [primTest_toCylinder_eq, primTest_toCylinder_eq]
  have hc : Continuous fun s => φ.toCylinder (s, x) :=
    (continuous_toCylinder φ).comp (continuous_id.prodMk continuous_const)
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t T)
  have : 0 ≤ ∫ s in t..T, φ.toCylinder (s, x) :=
    intervalIntegral.integral_nonneg htT fun s _ => hφ _
  simp only at h ⊢
  linarith

end Slice

section Bound

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- The a-priori upper bound `K + ∫₀ᵀ C (m^{β-1} + V)(s,x) ds` for the class `𝒮(m)`. -/
def subsolutionBound (m : Q d → ℝ) (K : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  K + ∫ t in Ioo 0 T, D.C * (‖m (t, x)‖ ^ (β - 1) + D.V (t, x))

variable {D} {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

include D in
/-- The potential `C (m^{β-1} + V)` integrates over time to an integrable function of `x`. -/
theorem integrable_subsolutionBound (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (K : ℝ) : Integrable (subsolutionBound D m K) (torusMeasure d) := by
  have hβ := D.hβ
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact (bp_gt_one hβ).le
  have hw : MemLp (fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z)) (ENNReal.ofReal (bp β))
      (cylinderMeasure d T) := ((memLp_pow_of_memLp hβ hm).add D.potential).const_mul D.C
  have hwint' : Integrable (fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z))
      ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hw.integrable hq1
  exact (integrable_const K).add hwint'.integral_prod_right

include D in
/-- **The upper bound for `𝒮(m)`** (see the module docstring). -/
theorem upper_bound_of_subsolution (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) {K : ℝ} (hK : ∀ x, terminalValue D x ≤ K)
    (hBV : HasAnisotropicBV T u gr τ) (htr : HasTimeTraces T u a bT)
    (hsing : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A)
    (hj : ∀ᵐ z ∂cylinderMeasure d T,
      -(τ.rnDeriv (cylinderMeasure d T) z) + D.H z (gr z) (Real.toNNReal (m z)) ≤ 0)
    (hterm : ∀ᵐ x ∂torusMeasure d, bT x ≤ terminalValue D x) :
    ∀ᵐ z ∂cylinderMeasure d T, u z ≤ subsolutionBound D m K z.2 := by
  have hβ := D.hβ
  have hT := D.hT
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact (bp_gt_one hβ).le
  set μ := cylinderMeasure d T with hμ
  set w : Q d → ℝ := fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z) with hwdef
  have hw : MemLp w (ENNReal.ofReal (bp β)) μ :=
    ((memLp_pow_of_memLp hβ hm).add D.potential).const_mul D.C
  have hwint : Integrable w μ := hw.integrable hq1
  have hwint' : Integrable w ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hwint
  set W : UnitAddTorus (Fin d) → ℝ := fun x => ∫ t in Ioo 0 T, w (t, x) with hWdef
  have hWint : Integrable W (torusMeasure d) := hwint'.integral_prod_right
  have hSB : ∀ x, subsolutionBound D m K x = K + W x := fun x => rfl
  have hw0 : ∀ᵐ z ∂μ, 0 ≤ w z := by
    filter_upwards [D.potential_one] with z hz
    exact mul_nonneg D.hC.le (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith))
  have hn : ∀ᵐ z ∂μ, -(τ.rnDeriv μ z) ≤ w z := by
    have h1 := neg_rnDeriv_le D hm0 hj
    filter_upwards [h1, hm0] with z hz hz0
    simpa only [hwdef, Real.norm_eq_abs, abs_of_nonneg hz0] using hz
  obtain ⟨a', b', htr', -, hgreen⟩ := bv_time_trace_green u gr τ hBV
  obtain ⟨-, hbe⟩ := hasTimeTraces_unique htr htr'
  have hb'K : ∀ᵐ x ∂torusMeasure d, b' x ≤ K := by
    filter_upwards [hbe, hterm] with x h1 h2
    rw [← h1]; exact h2.trans (hK x)
  have hrn : Integrable (τ.rnDeriv μ) μ := SignedMeasure.integrable_rnDeriv τ _
  have hτ0 : τ.variation (openCylinder d T)ᶜ = 0 := hBV.2.2.2.1
  have hu : Integrable u μ := hBV.2.1
  have hWc : Integrable (fun z : Q d => W z.2) μ := hWint.comp_snd _
  -- the test inequality
  have key : ∀ φ : C1PeriodicTest d, φ.InteriorTime T → (∀ z, 0 ≤ φ.toCylinder z) →
      0 ≤ ∫ z, (subsolutionBound D m K z.2 - u z) * φ.toCylinder z ∂μ := by
    intro φ _ hφ0
    set ψ := primTest φ with hψ
    have hφc : Continuous φ.toCylinder := continuous_toCylinder φ
    have hψc : Continuous ψ.toCylinder := continuous_toCylinder ψ
    obtain ⟨Mφ, hMφ⟩ := exists_bound_toCylinder φ T
    obtain ⟨Mψ, hMψ⟩ := exists_bound_toCylinder ψ T
    have hslab := ae_mem_Ioo_cyl d T
    have hφb : ∀ᵐ z ∂μ, ‖φ.toCylinder z‖ ≤ Mφ := by
      filter_upwards [hslab] with z hz
      exact hMφ z ⟨hz.1.le, hz.2.le⟩
    have hφint : Integrable φ.toCylinder μ :=
      (integrable_const Mφ).mono' hφc.aestronglyMeasurable hφb
    -- the primitive
    set Φ : UnitAddTorus (Fin d) → ℝ := fun x => ψ.toCylinder (T, x) with hΦ
    have hΦc : Continuous Φ := hψc.comp (continuous_const.prodMk continuous_id)
    have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => primTest_toCylinder_nonneg φ hφ0 hT.le
    have hΦsl : ∀ x, Φ x = ∫ t in Ioo 0 T, φ.toCylinder (t, x) := by
      intro x
      simp only [hΦ]
      rw [primTest_toCylinder_eq, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo]
    obtain ⟨MΦ, hMΦ⟩ : ∃ M, ∀ x, ‖Φ x‖ ≤ M :=
      ⟨Mψ, fun x => hMψ (T, x) ⟨hT.le, le_rfl⟩⟩
    -- the cut-off primitive
    set ψt : Q d → ℝ := fun z => ψ.toCylinder (clampT T z.1, z.2) with hψt
    have hψtc : Continuous ψt :=
      hψc.comp (((continuous_clampT T).comp continuous_fst).prodMk continuous_snd)
    have hψt0 : ∀ z, 0 ≤ ψt z := fun z =>
      primTest_toCylinder_nonneg φ hφ0 (clampT_mem hT.le z.1).1
    have hψtb : ∀ z, ψt z ≤ Mψ := fun z => by
      have := hMψ (clampT T z.1, z.2) (clampT_mem hT.le z.1)
      exact (le_abs_self _).trans (by simpa using this)
    have hψtΦ : ∀ᵐ z ∂μ, ψt z ≤ Φ z.2 := by
      filter_upwards [hslab] with z hz
      simp only [hψt, hΦ, clampT_of_mem (T := T) ⟨hz.1.le, hz.2.le⟩]
      exact primTest_toCylinder_mono φ hφ0 hz.1.le hz.2.le z.2
    have hψteq : ∀ᵐ z ∂τ.variation, ψt z = ψ.toCylinder z := by
      filter_upwards [ae_mem_Ioo_variation hτ0] with z hz
      simp only [hψt, clampT_of_mem (T := T) ⟨hz.1.le, hz.2.le⟩]
    -- Green
    obtain ⟨hgi1, hgi2, hgi3, hgi4, hg⟩ := hgreen ψ
    have hψt_td : ψ.timeDeriv = φ.toCylinder := funext fun z => primTest_timeDeriv φ z
    have hψ0 : ∀ x, ψ.toCylinder (0, x) = 0 := fun x => by
      rw [primTest_toCylinder_eq]; simp
    rw [hψt_td] at hg hgi2
    simp only [hψ0, mul_zero, integral_zero, sub_zero] at hg
    -- lower bound on `∫ ψ dτ`
    have hlow : (∫ z, ψt z * τ.rnDeriv μ z ∂μ) ≤ ∫ᵛ z, ψt z ∂•τ :=
      integral_mul_rnDeriv_le μ τ hsing hψtc.measurable hψt0 (C := Mψ) hψtb
    have hψtτ : ∫ᵛ z, ψt z ∂•τ = ∫ᵛ z, ψ.toCylinder z ∂•τ :=
      VectorMeasure.integral_congr_ae hψteq
    have hψtb' : ∀ z, ‖ψt z‖ ≤ Mψ := fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψt0 z)]; exact hψtb z
    have i1 : Integrable (fun z => ψt z * τ.rnDeriv μ z) μ :=
      integrable_bdd_mul' hrn hψtc.aestronglyMeasurable (Eventually.of_forall hψtb')
    have i2 : Integrable (fun z => ψt z * w z) μ :=
      integrable_bdd_mul' hwint hψtc.aestronglyMeasurable (Eventually.of_forall hψtb')
    have hmono1 : (∫ z, -(ψt z * w z) ∂μ) ≤ ∫ z, ψt z * τ.rnDeriv μ z ∂μ := by
      refine integral_mono_ae i2.neg i1 ?_
      filter_upwards [hn] with z hz
      have := hψt0 z
      nlinarith
    rw [integral_neg] at hmono1
    -- `∫ ψt w ≤ ∫ Φ w`
    have hΦb : ∀ z : Q d, ‖Φ z.2‖ ≤ MΦ := fun z => hMΦ z.2
    have hΦm : AEStronglyMeasurable (fun z : Q d => Φ z.2) μ :=
      (hΦc.comp continuous_snd).aestronglyMeasurable
    have i3 : Integrable (fun z : Q d => Φ z.2 * w z) μ :=
      integrable_bdd_mul' hwint hΦm (Eventually.of_forall hΦb)
    have hmono2 : (∫ z, ψt z * w z ∂μ) ≤ ∫ z, Φ z.2 * w z ∂μ := by
      refine integral_mono_ae i2 i3 ?_
      filter_upwards [hψtΦ, hw0] with z h1 h2
      exact mul_le_mul_of_nonneg_right h1 h2
    have hF1 : ∫ z, Φ z.2 * w z ∂μ = ∫ x, Φ x * W x ∂torusMeasure d :=
      integral_cyl_eq (T := T) Φ w i3
    -- the terminal term
    have hb'Φ : Integrable (fun x => b' x * Φ x) (torusMeasure d) := by
      simpa [hΦ] using hgi3
    have hΦint : Integrable Φ (torusMeasure d) :=
      (integrable_const MΦ).mono' hΦc.aestronglyMeasurable (Eventually.of_forall hMΦ)
    have hbK : (∫ x, b' x * Φ x ∂torusMeasure d) ≤ ∫ x, K * Φ x ∂torusMeasure d := by
      refine integral_mono_ae hb'Φ (hΦint.const_mul K) ?_
      filter_upwards [hb'K] with x hx
      exact mul_le_mul_of_nonneg_right hx (hΦ0 x)
    -- the right-hand side
    have hφΦ : ∫ z, φ.toCylinder z ∂μ = ∫ x, Φ x ∂torusMeasure d := by
      have := integral_cyl_eq (T := T) (fun _ => (1 : ℝ)) φ.toCylinder
        (by simpa using hφint)
      simp only [one_mul] at this
      rw [this]
      exact integral_congr_ae (Eventually.of_forall fun x => (hΦsl x).symm)
    have i4 : Integrable (fun z : Q d => W z.2 * φ.toCylinder z) μ := by
      have := integrable_bdd_mul' hWc hφc.aestronglyMeasurable hφb
      exact this.congr (Eventually.of_forall fun z => mul_comm _ _)
    have hF2 : ∫ z, W z.2 * φ.toCylinder z ∂μ = ∫ x, W x * Φ x ∂torusMeasure d := by
      rw [integral_cyl_eq (T := T) W φ.toCylinder i4]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hΦsl x]
    have iu : Integrable (fun z => u z * φ.toCylinder z) μ := hgi2
    have hsplit : ∫ z, (subsolutionBound D m K z.2 - u z) * φ.toCylinder z ∂μ =
        K * (∫ z, φ.toCylinder z ∂μ) + (∫ z, W z.2 * φ.toCylinder z ∂μ) -
          ∫ z, u z * φ.toCylinder z ∂μ := by
      have e : (fun z : Q d => (subsolutionBound D m K z.2 - u z) * φ.toCylinder z) =
          fun z => (K * φ.toCylinder z + W z.2 * φ.toCylinder z) - u z * φ.toCylinder z := by
        funext z; simp only [hSB]; ring
      have iKW : Integrable (fun z => K * φ.toCylinder z + W z.2 * φ.toCylinder z) μ :=
        (hφint.const_mul K).add i4
      rw [e, integral_sub iKW iu, integral_add (hφint.const_mul K) i4, integral_const_mul]
    rw [hsplit, hF2, hφΦ]
    -- the Green identity
    have hΦΦ : (∫ x, b' x * ψ.toCylinder (T, x) ∂torusMeasure d) =
        ∫ x, b' x * Φ x ∂torusMeasure d := rfl
    rw [hΦΦ] at hg
    have hcomm : (∫ x, Φ x * W x ∂torusMeasure d) = ∫ x, W x * Φ x ∂torusMeasure d :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    have hKΦ : (∫ x, K * Φ x ∂torusMeasure d) = K * ∫ x, Φ x ∂torusMeasure d :=
      integral_const_mul _ _
    rw [hψtτ] at hlow
    linarith
  have hI : Integrable (fun z : Q d => subsolutionBound D m K z.2 - u z) μ :=
    ((integrable_const K).add hWc).sub hu
  have := AnalysisBase.Lp.TestPositivity.ae_nonneg_of_cylinder_tests hT hI
    (fun φ hφ hφ0 => key φ hφ hφ0)
  filter_upwards [this] with z hz
  linarith

include D in
/-- **The hypothesis `hB` of `exists_seq_sup`, discharged**: a single function bounds every element
of `𝒮(m)` from above almost everywhere (for `m ∈ L^β`, `m ≥ 0`). -/
theorem exists_bound_subsolutionClass (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z) :
    ∃ B : Q d → ℝ, ∀ u ∈ SubsolutionClassCyl D m, ∀ᵐ z ∂cylinderMeasure d T, u z ≤ B z := by
  obtain ⟨K, -, hK⟩ := exists_bound_uT D
  refine ⟨fun z => subsolutionBound D m K z.2, ?_⟩
  rintro u ⟨gr, τ, a, bT, hBV, htr, -, -, hsing, hj, hterm⟩
  exact upper_bound_of_subsolution hm hm0 (fun x => (le_abs_self _).trans (hK x)) hBV htr hsing hj
    hterm

end Bound

end

end Papers.GomesUcer2026
