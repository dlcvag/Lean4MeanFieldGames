/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Perspective
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Operator
import Papers.AlmadehBakaryanGomesUcer2026.Existence.OperatorBounds
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Monotone
import Papers.AlmadehBakaryanGomesUcer2026.Existence.ReferenceEnergy

/-!
# A priori estimates for the regularized problem

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Proposition 3.19
(`Estimates`, lines 1206-1303): with `hlower : HypothesisLLowerBound H` (Assumption 4,
`κ = hlower.κ`) there is a constant `C`, independent of `ε ∈ (0,1]` and of the solution `ψ` of the
regularized inequality, such that
`∫_Ω |ψ_t + φ⁰_t|^κ / |ψ_x + φ⁰_x + ε|^{κ-1} ≤ C`, `‖ψ_t‖_{L¹} ≤ C` and `‖ψ_x‖_{L¹} ≤ C`.

The proof follows the paper. The steps and their lemmas:

* test the inequality with `w = 0`: `est_perspective_part_le`;
* Step 1, the potential term: `est_step1` (`∫ ψ ψ_x = 0` from the library's
  `RectW1p0.integral_derivSnd_mul_value_eq_zero`, and `∫ (ψ + φ⁰) ψ_x ≥ -T/2`, with the integrals
  of `φ⁰_x` and `φ⁰ φ⁰_x` computed in `est_integral_partialX_phi0` and
  `est_integral_phi0_mul_partialX`);
* Step 2, the energy estimate: the pointwise Euler identity and tangent inequality
  (`est_pointwise_perspective_le`), the reference energy (Remark 3.18,
  `refEnergy_finite_energy`), Assumption 4 (`est_energy_le_perspective`), and the bound
  `∫ (ψ_x + φ⁰_x + ε) ≤ 2T` (`est_integral_density`): `est_energy_bound`;
* Step 3, the `L¹` bounds: `est_L1_Wx`, and `est_L1_Wt` (Young's inequality
  `est_young_pointwise`).

The derivative bounds are stated for the maps `Wt`, `Wx` of `Existence.Operator`, so that the
compactness step (`RectW1p0.memBV_and_variation_le` and the Poincaré inequality) can use them
directly.

The paper needs `ε ≤ 1` (`ε < 1` in the paper's relation is not needed, `ε ≤ 1` suffices): it uses
`∫ (ψ_x + φ⁰_x + ε) ≤ 2T` and the reference energy for `s = ε ∈ [0,1]`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev
open scoped ENNReal

namespace RankingMFPChallenge.Existence

/-! ## 1. Calculus of the reference potential `φ⁰` -/

section Phi0

variable {m₀ mT : ℝ → ℝ} {T : ℝ}

/-- The derivative of the primitive of a function continuous on `[0,1]`, at interior points. -/
theorem est_hasDerivAt_primitive {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => ∫ u in (0 : ℝ)..y, f u) (f x) x := by
  have hsub : uIcc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc le_rfl hx.2.le
  exact intervalIntegral.integral_hasDerivAt_right (hf.mono hsub).intervalIntegrable
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- `x ↦ φ⁰(t, x)` has derivative `(T-t)/T m₀(x) + t/T m_T(x)` at interior points. -/
theorem est_hasDerivAt_phi0 (hdata : HypothesisData m₀ mT) (t : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => phi0 T m₀ mT (t, y)) ((T - t) / T * m₀ x + t / T * mT x) x := by
  have h0 := (est_hasDerivAt_primitive hdata.contDiffOn_initial.continuousOn hx).const_mul
    ((T - t) / T)
  have h1 := (est_hasDerivAt_primitive hdata.contDiffOn_terminal.continuousOn hx).const_mul
    (t / T)
  exact h0.add h1

/-- The integrals over a vertical slice `t = const`: `∫₀¹ φ⁰_x dx = 1` and
`∫₀¹ φ⁰ φ⁰_x dx = 1/2` (by the fundamental theorem of calculus, with `φ⁰(t,0) = 0` and
`φ⁰(t,1) = 1`). -/
theorem est_slice_phi0_x (hT : 0 < T) (hdata : HypothesisData m₀ mT) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ x in Ioo (0 : ℝ) 1, partialX T (phi0 T m₀ mT) (t, x) = 1) ∧
    (∫ x in Ioo (0 : ℝ) 1, phi0 T m₀ mT (t, x) * partialX T (phi0 T m₀ mT) (t, x) = 1 / 2) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hD : ∀ x ∈ Icc (0 : ℝ) 1,
      partialX T (phi0 T m₀ mT) (t, x) = (T - t) / T * m₀ x + t / T * mT x :=
    fun x hx => partialX_phi0 hT hdata ⟨ht, hx⟩
  have hDc : ContinuousOn (fun x => (T - t) / T * m₀ x + t / T * mT x) (Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul hdata.contDiffOn_initial.continuousOn).add
      (continuousOn_const.mul hdata.contDiffOn_terminal.continuousOn)
  have hφc : ContinuousOn (fun x => phi0 T m₀ mT (t, x)) (Icc (0 : ℝ) 1) :=
    (contDiffOn_phi0 (T := T) hdata).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht, hx⟩)
  constructor
  · have e1 : ∫ x in Ioo (0 : ℝ) 1, partialX T (phi0 T m₀ mT) (t, x) =
        ∫ x in Ioo (0 : ℝ) 1, ((T - t) / T * m₀ x + t / T * mT x) :=
      setIntegral_congr_fun measurableSet_Ioo (fun x hx => hD x (Ioo_subset_Icc_self hx))
    rw [e1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h01,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01 hφc
        (fun x hx => est_hasDerivAt_phi0 hdata t hx) (hDc.intervalIntegrable_of_Icc h01)]
    simp [phi0_at_one_x hT hdata t, phi0_at_zero_x T m₀ mT t]
  · have e2 : ∫ x in Ioo (0 : ℝ) 1, phi0 T m₀ mT (t, x) * partialX T (phi0 T m₀ mT) (t, x) =
        ∫ x in Ioo (0 : ℝ) 1,
          phi0 T m₀ mT (t, x) * ((T - t) / T * m₀ x + t / T * mT x) :=
      setIntegral_congr_fun measurableSet_Ioo
        (fun x hx => by simp only [hD x (Ioo_subset_Icc_self hx)])
    have hder : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun y => phi0 T m₀ mT (t, y) * phi0 T m₀ mT (t, y) / 2)
          (phi0 T m₀ mT (t, x) * ((T - t) / T * m₀ x + t / T * mT x)) x := by
      intro x hx
      have h := est_hasDerivAt_phi0 (T := T) hdata t hx
      exact ((h.mul h).div_const 2).congr_deriv (by ring)
    have hFc : ContinuousOn (fun y => phi0 T m₀ mT (t, y) * phi0 T m₀ mT (t, y) / 2)
        (Icc (0 : ℝ) 1) := (hφc.mul hφc).div_const 2
    have hint : IntervalIntegrable
        (fun x => phi0 T m₀ mT (t, x) * ((T - t) / T * m₀ x + t / T * mT x)) volume 0 1 :=
      (hφc.mul hDc).intervalIntegrable_of_Icc h01
    rw [e2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h01,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01 hFc hder hint]
    simp [phi0_at_one_x hT hdata t, phi0_at_zero_x T m₀ mT t]

/-- `Ω = (0,T) × (0,1)` as a product measure. -/
theorem est_rect_eq_prod :
    rectMeasure 0 T 0 1 = (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [rectMeasure, Measure.volume_eq_prod, Measure.prod_restrict]

/-- Fubini on `Ω`: if every slice `t = const`, `t ∈ [0,T]`, of a function continuous on `Ω̄` has
integral `c`, the integral over `Ω` is `T c`. -/
theorem est_integral_of_slice (hT : 0 < T) {f : SpaceTime → ℝ}
    (hf : ContinuousOn f (closedRect T)) {c : ℝ}
    (hc : ∀ t ∈ Icc (0 : ℝ) T, ∫ x in Ioo (0 : ℝ) 1, f (t, x) = c) :
    ∫ z, f z ∂(rectMeasure 0 T 0 1) = T * c := by
  have hint : Integrable f (rectMeasure 0 T 0 1) :=
    (memLp_of_continuousOn hf 1).integrable le_rfl
  rw [est_rect_eq_prod] at hint ⊢
  rw [integral_prod f hint]
  have h : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ∫ x, f (t, x) ∂(volume.restrict (Ioo (0 : ℝ) 1)) = c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hc t (Ioo_subset_Icc_self ht)
  rw [integral_congr_ae h, integral_const, smul_eq_mul]
  congr 1
  show ((volume.restrict (Ioo (0 : ℝ) T)) univ).toReal = T
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le]

/-- `∫_Ω φ⁰_x = T` (the paper uses `∫ φ⁰_x = T` in Step 2 and Step 3). -/
theorem est_integral_partialX_phi0 (hT : 0 < T) (hdata : HypothesisData m₀ mT) :
    ∫ z, partialX T (phi0 T m₀ mT) z ∂(rectMeasure 0 T 0 1) = T := by
  have h := est_integral_of_slice hT (continuousOn_partialX_phi0 hT hdata) (c := 1)
    (fun t ht => (est_slice_phi0_x hT hdata ht).1)
  rw [h, mul_one]

/-- `∫_Ω φ⁰ φ⁰_x = T/2` (Step 1: `∫ (φ⁰²/2)_x = ∫₀ᵀ (1/2 - 0) dt`). -/
theorem est_integral_phi0_mul_partialX (hT : 0 < T) (hdata : HypothesisData m₀ mT) :
    ∫ z, phi0 T m₀ mT z * partialX T (phi0 T m₀ mT) z ∂(rectMeasure 0 T 0 1) = T / 2 := by
  have h := est_integral_of_slice hT
    (((contDiffOn_phi0 (T := T) hdata).continuousOn).mul (continuousOn_partialX_phi0 hT hdata))
    (c := 1 / 2) (fun t ht => (est_slice_phi0_x hT hdata ht).2)
  have h' : ∫ z, phi0 T m₀ mT z * partialX T (phi0 T m₀ mT) z ∂(rectMeasure 0 T 0 1) =
      T * (1 / 2) := h
  rw [h']; ring

/-- `φ⁰ ≥ 0` on `Ω̄` (as `m₀, m_T > 0`; Step 1). -/
theorem est_phi0_nonneg (hT : 0 < T) (hdata : HypothesisData m₀ mT) {z : SpaceTime}
    (hz : z ∈ closedRect T) : 0 ≤ phi0 T m₀ mT z := by
  unfold phi0
  have h1 : 0 ≤ (T - z.1) / T := div_nonneg (sub_nonneg.mpr hz.1.2) hT.le
  have h2 : 0 ≤ z.1 / T := div_nonneg hz.1.1 hT.le
  have hI : ∀ m : ℝ → ℝ, (∀ y ∈ Icc (0 : ℝ) 1, 0 < m y) → 0 ≤ ∫ y in (0 : ℝ)..z.2, m y :=
    fun m hm => intervalIntegral.integral_nonneg hz.2.1
      (fun u hu => (hm u ⟨hu.1, hu.2.trans hz.2.2⟩).le)
  exact add_nonneg (mul_nonneg h1 (hI m₀ hdata.initial_pos))
    (mul_nonneg h2 (hI mT hdata.terminal_pos))

end Phi0

/-! ## 2. Pointwise inequalities -/

section Pointwise

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T : ℝ}

/-- **Step 2, the pointwise inequality** (lines 1253-1272): with `F̃_j = -F_j(x, J, M)`,
`F̃_m = F_m(x, J, M)`, `J = -(ψ_t + φ⁰_t)` and `M = ψ_x + φ⁰_x + ε`, Euler's identity gives
`F̃_j (ψ_t + φ⁰_t) + F̃_m M = F(x, J, M)` and the tangent inequality (Lemma 2.2) gives
`F̃_j φ⁰_t + F̃_m (φ⁰_x + ε) ≤ F(x, -φ⁰_t, φ⁰_x + ε)`; hence
`F(x, J, M) ≤ F̃_j ψ_t + F̃_m ψ_x + F(x, -φ⁰_t, φ⁰_x + ε)`. -/
theorem est_pointwise_perspective_le (hH : HypothesisH H DpH) {z : SpaceTime}
    (hx : z.2 ∈ Icc (0 : ℝ) 1) (hpx : 0 < partialX T (phi0 T m₀ mT) z) (a b ε : ℝ)
    (hε : 0 < ε) (hM : 0 < b + ε + partialX T (phi0 T m₀ mT) z) :
    perspective H z.2 (-(a + partialT T (phi0 T m₀ mT) z))
        (b + ε + partialX T (phi0 T m₀ mT) z) ≤
      Ftj H T m₀ mT z.1 z.2 a (b + ε) * a + Ftm H T m₀ mT z.1 z.2 a (b + ε) * b +
        perspective H z.2 (-(partialT T (phi0 T m₀ mT) z))
          (partialX T (phi0 T m₀ mT) z + ε) := by
  simp only [Ftj, Ftm, Prod.mk.eta]
  have e : -(a + partialT T (phi0 T m₀ mT) z) = -a - partialT T (phi0 T m₀ mT) z := by ring
  rw [e]
  have heul := perspective_euler_paper hH hx (-a - partialT T (phi0 T m₀ mT) z) hM
  have htan := perspective_tangent_le_paper hH hx (-a - partialT T (phi0 T m₀ mT) z)
    (-(partialT T (phi0 T m₀ mT) z)) hM (add_pos hpx hε)
  rw [← heul]
  nlinarith [htan]

/-- **Step 2, Assumption 4** (lines 1281-1290): for `M > 0`,
`|J|^κ / M^{κ-1} ≤ c F(x, J, M) + c² M`, from `F(x,J,M) = M L(x, J/M)` and
`L(x,v) ≥ |v|^κ / c - c`. -/
theorem est_energy_le_perspective (hH : HypothesisH H DpH) (hlower : HypothesisLLowerBound H)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (J : ℝ) {M : ℝ} (hM : 0 < M) :
    |J| ^ hlower.κ / M ^ (hlower.κ - 1) ≤
      hlower.c * perspective H x J M + hlower.c ^ 2 * M := by
  have hc := hlower.c_pos
  have hL := hlower.bound x hx (J / M)
  have hP := perspective_eq_mul_lagrangian hH hx J hM
  have hM0 : M ≠ 0 := hM.ne'
  have e : M * |J / M| ^ hlower.κ = |J| ^ hlower.κ / M ^ (hlower.κ - 1) := by
    rw [abs_div, abs_of_pos hM, Real.div_rpow (abs_nonneg J) hM.le, Real.rpow_sub_one hM0,
      div_div_eq_mul_div]
    ring
  have h1 := mul_le_mul_of_nonneg_left hL hM.le
  rw [← hP] at h1
  have h2 : M * (|J / M| ^ hlower.κ / hlower.c - hlower.c) =
      (|J| ^ hlower.κ / M ^ (hlower.κ - 1)) / hlower.c - M * hlower.c := by
    rw [← e]; ring
  rw [h2] at h1
  have h3 := (div_le_iff₀ hc).1
    (show (|J| ^ hlower.κ / M ^ (hlower.κ - 1)) / hlower.c ≤ perspective H x J M + M * hlower.c
      by linarith)
  nlinarith [h3]

/-- **Step 3, Young's inequality** (lines 1294-1298):
`|J| ≤ (1/κ) |J|^κ / M^{κ-1} + ((κ-1)/κ) M` for `M > 0`, `κ > 1` (the weighted
arithmetic-geometric mean inequality with the weights `1/κ` and `(κ-1)/κ`). -/
theorem est_young_pointwise {κ : ℝ} (hκ : 1 < κ) {M : ℝ} (hM : 0 < M) (J : ℝ) :
    |J| ≤ (1 / κ) * (|J| ^ κ / M ^ (κ - 1)) + ((κ - 1) / κ) * M := by
  have hκ0 : 0 < κ := by linarith
  have hw : 1 / κ + (κ - 1) / κ = 1 := by
    have := hκ0.ne'
    field_simp <;> ring
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / κ) (w₂ := (κ - 1) / κ)
    (p₁ := |J| ^ κ / M ^ (κ - 1)) (p₂ := M) (le_of_lt (one_div_pos.2 hκ0))
    (div_nonneg (by linarith) hκ0.le)
    (div_nonneg (Real.rpow_nonneg (abs_nonneg J) κ) (Real.rpow_nonneg hM.le _)) hM.le hw
  have hpos : 0 < M ^ ((κ - 1) / κ) := Real.rpow_pos_of_pos hM _
  have e : (|J| ^ κ / M ^ (κ - 1)) ^ (1 / κ) * M ^ ((κ - 1) / κ) = |J| := by
    rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg J) κ) (Real.rpow_nonneg hM.le _),
      ← Real.rpow_mul (abs_nonneg J), ← Real.rpow_mul hM.le, mul_one_div_cancel hκ0.ne',
      Real.rpow_one, show (κ - 1) * (1 / κ) = (κ - 1) / κ by ring]
    exact div_mul_cancel₀ _ hpos.ne'
  rw [e] at h
  exact h

end Pointwise

/-! ## 3. The integrals of the derivatives of `ψ` -/

section Integrals

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T ε : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- `∫_Ω ψ_x = 0` for `ψ ∈ W^{1,q}_0(Ω)` (the library's zero-trace integration by parts with
`ζ = 1`). -/
theorem est_integral_Wx_eq_zero (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) :
    ∫ z, Wx hT q w z ∂(rectMeasure 0 T 0 1) = 0 := by
  have h := (RectW1p0.ibp_snd (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) w
    (ζ := fun _ => (1 : ℝ)) contDiffOn_const).2.2
  have e : ∀ z : SpaceTime, fderivWithin ℝ (fun _ : SpaceTime => (1 : ℝ))
      (Icc 0 T ×ˢ Icc 0 1) z ((0 : ℝ), (1 : ℝ)) = 0 := by
    intro z; simp
  simp only [e, mul_zero, mul_one, integral_zero, neg_zero] at h
  exact h

/-- `ψ_x ∈ L¹(Ω)`. -/
theorem est_integrable_Wx (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) :
    Integrable (fun z => Wx hT q w z) (rectMeasure 0 T 0 1) := by
  have h := (Lp.memLp (RectW1p0.derivSndMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)).integrable
    (Fact.out : 1 ≤ ENNReal.ofReal q)
  exact h

/-- `ψ_t ∈ L¹(Ω)`. -/
theorem est_integrable_Wt (hT : 0 < T) (w : W hT (ENNReal.ofReal q)) :
    Integrable (fun z => Wt hT q w z) (rectMeasure 0 T 0 1) := by
  have h := (Lp.memLp (RectW1p0.derivFstMap hT (zero_lt_one : (0 : ℝ) < 1) (ENNReal.ofReal q) w)).integrable
    (Fact.out : 1 ≤ ENNReal.ofReal q)
  exact h

/-- `φ⁰_x ∈ L¹(Ω)`. -/
theorem est_integrable_partialX (hT : 0 < T) (hdata : HypothesisData m₀ mT) :
    Integrable (fun z => partialX T (phi0 T m₀ mT) z) (rectMeasure 0 T 0 1) :=
  (memLp_of_continuousOn (continuousOn_partialX_phi0 hT hdata) 1).integrable le_rfl

/-- **The mass of the density** (line 1301): `∫_Ω (ψ_x + φ⁰_x + ε) = T (1 + ε)`, which is `≤ 2T`
for `ε ≤ 1`. The integrand is integrable. -/
theorem est_integral_density (hT : 0 < T) (hdata : HypothesisData m₀ mT)
    (w : W hT (ENNReal.ofReal q)) (ε : ℝ) :
    Integrable (fun z => Wx hT q w z + partialX T (phi0 T m₀ mT) z + ε) (rectMeasure 0 T 0 1) ∧
      ∫ z, (Wx hT q w z + partialX T (phi0 T m₀ mT) z + ε) ∂(rectMeasure 0 T 0 1) =
        T + T * ε := by
  have h1 := est_integrable_Wx hT w
  have h2 := est_integrable_partialX (m₀ := m₀) (mT := mT) hT hdata
  have h12 : Integrable (fun z => Wx hT q w z + partialX T (phi0 T m₀ mT) z)
      (rectMeasure 0 T 0 1) := h1.add h2
  have h123 : Integrable (fun z => Wx hT q w z + partialX T (phi0 T m₀ mT) z + ε)
      (rectMeasure 0 T 0 1) := h12.add (integrable_const ε)
  refine ⟨h123, ?_⟩
  rw [integral_add h12 (integrable_const ε), integral_add h1 h2,
    est_integral_Wx_eq_zero hT w, est_integral_partialX_phi0 hT hdata, integral_const,
    refEnergy_rect_real_univ hT, smul_eq_mul]
  ring

/-- **Step 1** (lines 1223-1248): for `ψ ∈ M₀⁺`, `∫_Ω (ψ + φ⁰) ψ_x ≥ -T/2`.
`∫ ψ ψ_x = 0` is the library's `RectW1p0.integral_derivSnd_mul_value_eq_zero`; then
`∫ φ⁰ ψ_x = ∫ φ⁰ (ψ_x + φ⁰_x) - ∫ φ⁰ φ⁰_x ≥ -T/2`, as `φ⁰ ≥ 0`, `ψ_x + φ⁰_x ≥ 0`. -/
theorem est_step1 (hdata : HypothesisData m₀ mT) (hg : HypothesisLGrowth H) (hT : 0 < T)
    (hq : hg.l + 1 ≤ q) {ψ : W hT (ENNReal.ofReal q)}
    (hψ : ψ ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT) :
    -(T / 2) ≤ ∫ z, (Wv hT q ψ z + phi0 T m₀ mT z) * Wx hT q ψ z ∂(rectMeasure 0 T 0 1) := by
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : openRect T ⊆ closedRect T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have h2q : 2 ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal (two_le_of_growth hg hq)
  obtain ⟨hi1, hz⟩ := RectW1p0.integral_derivSnd_mul_value_eq_zero (hab := hT)
    (hcd := (zero_lt_one : (0 : ℝ) < 1)) (q := ENNReal.ofReal q) h2q ψ
  have hφ : ContDiffOn ℝ 1 (phi0 T m₀ mT) (Icc 0 T ×ˢ Icc 0 1) :=
    (contDiffOn_phi0 (T := T) hdata).of_le (by norm_num)
  obtain ⟨hi2, -, -⟩ := RectW1p0.ibp_snd (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) ψ hφ
  have iWvWx : Integrable (fun z => Wx hT q ψ z * Wv hT q ψ z) (rectMeasure 0 T 0 1) := hi1
  have iWxφ : Integrable (fun z => Wx hT q ψ z * phi0 T m₀ mT z) (rectMeasure 0 T 0 1) := hi2
  have iφpx : Integrable (fun z => phi0 T m₀ mT z * partialX T (phi0 T m₀ mT) z)
      (rectMeasure 0 T 0 1) :=
    (memLp_of_continuousOn (((contDiffOn_phi0 (T := T) hdata).continuousOn).mul
      (continuousOn_partialX_phi0 hT hdata)) 1).integrable le_rfl
  have hz' : ∫ z, Wx hT q ψ z * Wv hT q ψ z ∂(rectMeasure 0 T 0 1) = 0 := hz
  have hnn : 0 ≤ ∫ z, phi0 T m₀ mT z * (Wx hT q ψ z + partialX T (phi0 T m₀ mT) z)
      ∂(rectMeasure 0 T 0 1) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem hopen, hψ] with z hz h
    exact mul_nonneg (est_phi0_nonneg hT hdata (hsub hz)) h
  have hsplit : ∫ z, phi0 T m₀ mT z * (Wx hT q ψ z + partialX T (phi0 T m₀ mT) z)
        ∂(rectMeasure 0 T 0 1) =
      (∫ z, Wx hT q ψ z * phi0 T m₀ mT z ∂(rectMeasure 0 T 0 1)) +
        ∫ z, phi0 T m₀ mT z * partialX T (phi0 T m₀ mT) z ∂(rectMeasure 0 T 0 1) := by
    have e : (fun z => phi0 T m₀ mT z * (Wx hT q ψ z + partialX T (phi0 T m₀ mT) z)) =
        fun z => Wx hT q ψ z * phi0 T m₀ mT z + phi0 T m₀ mT z * partialX T (phi0 T m₀ mT) z :=
      funext fun z => by ring
    rw [e, integral_add iWxφ iφpx]
  have hrank : ∫ z, (Wv hT q ψ z + phi0 T m₀ mT z) * Wx hT q ψ z ∂(rectMeasure 0 T 0 1) =
      (∫ z, Wx hT q ψ z * Wv hT q ψ z ∂(rectMeasure 0 T 0 1)) +
        ∫ z, Wx hT q ψ z * phi0 T m₀ mT z ∂(rectMeasure 0 T 0 1) := by
    have e : (fun z => (Wv hT q ψ z + phi0 T m₀ mT z) * Wx hT q ψ z) =
        fun z => Wx hT q ψ z * Wv hT q ψ z + Wx hT q ψ z * phi0 T m₀ mT z :=
      funext fun z => by ring
    rw [e, integral_add iWvWx iWxφ]
  rw [hrank, hz']
  rw [est_integral_phi0_mul_partialX hT hdata] at hsplit
  linarith

/-- **Testing with `w = 0`** (lines 1210-1222), with the regularizing term dropped and Step 1:
for a solution `ψ ∈ M₀⁺` of the regularized inequality,
`∫ F̃_j ψ_t + ∫ F̃_m ψ_x ≤ T/2`. -/
theorem est_perspective_part_le (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) (hε : 0 < ε)
    {ψ : W hT (ENNReal.ofReal q)} (hψ : ψ ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
    (hvi : ∀ w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
      0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε ψ (w - ψ)) :
    (∫ z, Ftj H T m₀ mT z.1 z.2 (Wt hT q ψ z) (Wx hT q ψ z + ε) * Wt hT q ψ z
        ∂(rectMeasure 0 T 0 1)) +
      (∫ z, Ftm H T m₀ mT z.1 z.2 (Wt hT q ψ z) (Wx hT q ψ z + ε) * Wx hT q ψ z
        ∂(rectMeasure 0 T 0 1)) ≤ T / 2 := by
  have h0 := hvi 0 (zero_mem_admissibleSet hT _ hdata)
  rw [zero_sub, map_neg, regOperator_apply_of_mem hH hdata hg hT hq hε hψ ψ] at h0
  have hreg : 0 ≤ RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1))
      (one_lt_of_growth hg hq) ψ ψ := by
    rw [RectW1p0.regularizer_self]
    positivity
  have h3 := est_step1 hdata hg hT hq hψ
  have h4 := mul_nonneg hε.le hreg
  linarith

end Integrals

/-! ## 4. Combining the pointwise bounds -/

section Combine

/-- Integrating `e ≤ c (f₁ + f₂ + R) + c² M` (Step 2): `e` is integrable (it is measurable and
nonnegative) and `∫ e ≤ c (∫ f₁ + ∫ f₂ + ∫ R) + c² ∫ M`. -/
theorem est_energy_combine {μ : Measure SpaceTime} {f1 f2 R M e : SpaceTime → ℝ} {c : ℝ}
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable R μ) (h4 : Integrable M μ)
    (hm : AEStronglyMeasurable e μ) (h0 : ∀ z, 0 ≤ e z)
    (hb : ∀ᵐ z ∂μ, e z ≤ c * (f1 z + f2 z + R z) + c ^ 2 * M z) :
    Integrable e μ ∧ ∫ z, e z ∂μ ≤
      c * ((∫ z, f1 z ∂μ) + (∫ z, f2 z ∂μ) + ∫ z, R z ∂μ) + c ^ 2 * ∫ z, M z ∂μ := by
  have i12 : Integrable (fun z => f1 z + f2 z) μ := h1.add h2
  have i123 : Integrable (fun z => f1 z + f2 z + R z) μ := i12.add h3
  have ic : Integrable (fun z => c * (f1 z + f2 z + R z)) μ := i123.const_mul c
  have iM : Integrable (fun z => c ^ 2 * M z) μ := h4.const_mul _
  have iR : Integrable (fun z => c * (f1 z + f2 z + R z) + c ^ 2 * M z) μ := ic.add iM
  have he : Integrable e μ := by
    refine iR.mono' hm ?_
    filter_upwards [hb] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]
    exact hz
  refine ⟨he, (integral_mono_ae he iR hb).trans (le_of_eq ?_)⟩
  rw [integral_add ic iM, integral_const_mul, integral_const_mul, integral_add i12 h3,
    integral_add h1 h2]

/-- Integrating `g ≤ B + k₁ e + k₂ M` (Step 3). -/
theorem est_integral_combine2 {μ : Measure SpaceTime} [IsFiniteMeasure μ]
    {g e M : SpaceTime → ℝ} {B k1 k2 : ℝ}
    (hg : Integrable g μ) (he : Integrable e μ) (hM : Integrable M μ)
    (hb : ∀ᵐ z ∂μ, g z ≤ B + k1 * e z + k2 * M z) :
    ∫ z, g z ∂μ ≤ μ.real univ * B + k1 * ∫ z, e z ∂μ + k2 * ∫ z, M z ∂μ := by
  have ie : Integrable (fun z => k1 * e z) μ := he.const_mul k1
  have iM : Integrable (fun z => k2 * M z) μ := hM.const_mul k2
  have iB : Integrable (fun z => B + k1 * e z) μ := (integrable_const B).add ie
  have iR : Integrable (fun z => B + k1 * e z + k2 * M z) μ := iB.add iM
  refine (integral_mono_ae hg iR hb).trans (le_of_eq ?_)
  rw [integral_add iB iM, integral_add (integrable_const B) ie, integral_const_mul,
    integral_const_mul, integral_const, smul_eq_mul]

end Combine

/-! ## 5. Proposition 3.19 -/

section Estimates

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T ε : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-- **Step 2, the energy estimate** (lines 1249-1303), for a given `c̃` as in Remark 3.18: for
`ε ∈ (0,1]` and a solution `ψ ∈ M₀⁺` of the regularized inequality, the energy density
`|ψ_t + φ⁰_t|^κ / |ψ_x + φ⁰_x + ε|^{κ-1}` is integrable and its integral is at most
`c (T/2 + c̃) + 2 c² T`, `c = hlower.c`. (The paper's last rearrangement writes the bound as
`C(c, c̃, T)`; keeping the factors in `c·(F-integral) + c²·(mass)` gives this constant.) -/
theorem est_energy_bound (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hlower : HypothesisLLowerBound H) (hT : 0 < T)
    (hq : hg.l + 1 ≤ q) {cTilde : ℝ}
    (hR : ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun z : SpaceTime => perspective H z.2 (-(partialT T (phi0 T m₀ mT) z))
        (partialX T (phi0 T m₀ mT) z + s)) (rectMeasure 0 T 0 1) ∧
      ∫ z, perspective H z.2 (-(partialT T (phi0 T m₀ mT) z))
        (partialX T (phi0 T m₀ mT) z + s) ∂(rectMeasure 0 T 0 1) ≤ cTilde)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {ψ : W hT (ENNReal.ofReal q)}
    (hψ : ψ ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
    (hvi : ∀ w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
      0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε ψ (w - ψ)) :
    Integrable (fun z => |Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| ^ hlower.κ /
        |Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε| ^ (hlower.κ - 1))
      (rectMeasure 0 T 0 1) ∧
    ∫ z, |Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| ^ hlower.κ /
        |Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε| ^ (hlower.κ - 1)
        ∂(rectMeasure 0 T 0 1) ≤ hlower.c * (T / 2 + cTilde) + 2 * hlower.c ^ 2 * T := by
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : openRect T ⊆ closedRect T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hc := hlower.c_pos
  -- integrability of the pieces of the right-hand side
  have hW1 : Integrable (fun z => Ftj H T m₀ mT z.1 z.2 (Wt hT q ψ z) (Wx hT q ψ z + ε) *
      Wt hT q ψ z) (rectMeasure 0 T 0 1) :=
    (integrable_Gj_mul hH hdata hg hT hq hε ψ ψ).congr (by
      filter_upwards [Gj_ae_eq_Ftj (ε := ε) (m₀ := m₀) (mT := mT) (q := q) hT H hψ] with z hz
      simp only [hz])
  have hW2 : Integrable (fun z => Ftm H T m₀ mT z.1 z.2 (Wt hT q ψ z) (Wx hT q ψ z + ε) *
      Wx hT q ψ z) (rectMeasure 0 T 0 1) :=
    (integrable_Gm_mul hH hdata hg hT hq hε ψ ψ).congr (by
      filter_upwards [Gm_ae_eq_Ftm (ε := ε) (m₀ := m₀) (mT := mT) (q := q) hT H hψ] with z hz
      simp only [hz])
  obtain ⟨hRint, hRle⟩ := hR ε ⟨hε.le, hε1⟩
  obtain ⟨hMint, hMval⟩ := est_integral_density hT hdata ψ ε
  -- the pointwise bound
  have hbound : ∀ᵐ z ∂(rectMeasure 0 T 0 1),
      |Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| ^ hlower.κ /
        |Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε| ^ (hlower.κ - 1) ≤
      hlower.c *
        (Ftj H T m₀ mT z.1 z.2 (Wt hT q ψ z) (Wx hT q ψ z + ε) * Wt hT q ψ z +
          Ftm H T m₀ mT z.1 z.2 (Wt hT q ψ z) (Wx hT q ψ z + ε) * Wx hT q ψ z +
          perspective H z.2 (-(partialT T (phi0 T m₀ mT) z))
            (partialX T (phi0 T m₀ mT) z + ε)) +
        hlower.c ^ 2 * (Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε) := by
    filter_upwards [ae_restrict_mem hopen, hψ] with z hz h
    have hx : z.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz.2
    have hpx := partialX_phi0_pos hT hdata (hsub hz)
    have h' : 0 ≤ Wx hT q ψ z + partialX T (phi0 T m₀ mT) z := h
    have hMpos : 0 < Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε := by linarith
    have hMpos' : 0 < Wx hT q ψ z + ε + partialX T (phi0 T m₀ mT) z := by linarith
    have eM : Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε =
        Wx hT q ψ z + ε + partialX T (phi0 T m₀ mT) z := by ring
    have h1 := est_energy_le_perspective hH hlower hx
      (-(Wt hT q ψ z + partialT T (phi0 T m₀ mT) z)) hMpos'
    have h2 := est_pointwise_perspective_le (T := T) (m₀ := m₀) (mT := mT) hH hx hpx
      (Wt hT q ψ z) (Wx hT q ψ z) ε hε hMpos'
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    rw [abs_neg] at h1
    rw [abs_of_pos hMpos, eM]
    linarith
  -- measurability
  have hWt : AEMeasurable (fun z => Wt hT q ψ z) (rectMeasure 0 T 0 1) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  have hWx : AEMeasurable (fun z => Wx hT q ψ z) (rectMeasure 0 T 0 1) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  have hpt : AEMeasurable (fun z => partialT T (phi0 T m₀ mT) z) (rectMeasure 0 T 0 1) :=
    (aestronglyMeasurable_of_continuousOn (continuousOn_partialT_phi0 hT hdata)).aemeasurable
  have hpx : AEMeasurable (fun z => partialX T (phi0 T m₀ mT) z) (rectMeasure 0 T 0 1) :=
    (aestronglyMeasurable_of_continuousOn (continuousOn_partialX_phi0 hT hdata)).aemeasurable
  have hmeas : AEMeasurable (fun z => |Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| ^ hlower.κ /
      |Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε| ^ (hlower.κ - 1)) (rectMeasure 0 T 0 1) :=
    ((continuous_abs.measurable.comp_aemeasurable (hWt.add hpt)).pow_const hlower.κ).div
      ((continuous_abs.measurable.comp_aemeasurable
        ((hWx.add hpx).add aemeasurable_const)).pow_const _)
  obtain ⟨hint, hI⟩ := est_energy_combine hW1 hW2 hRint hMint hmeas.aestronglyMeasurable
    (fun z => by positivity) hbound
  refine ⟨hint, ?_⟩
  rw [hMval] at hI
  have hA := est_perspective_part_le hH hdata hg hT hq hε hψ hvi
  have hB := mul_le_mul_of_nonneg_left (add_le_add hA hRle) hc.le
  have hC : T + T * ε ≤ 2 * T := by nlinarith
  have hD := mul_le_mul_of_nonneg_left hC (sq_nonneg hlower.c)
  nlinarith [hI, hB, hD]

/-- **Step 3, the `x`-derivative** (lines 1285-1288): `‖ψ_x‖_{L¹} ≤ 2T`, from
`|ψ_x| ≤ ψ_x + 2 φ⁰_x` (as `ψ_x + φ⁰_x ≥ 0`), `∫ ψ_x = 0` and `∫ φ⁰_x = T`. -/
theorem est_L1_Wx (hdata : HypothesisData m₀ mT) (hT : 0 < T)
    {ψ : W hT (ENNReal.ofReal q)} (hψ : ψ ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT) :
    ∫ z, |Wx hT q ψ z| ∂(rectMeasure 0 T 0 1) ≤ 2 * T := by
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : openRect T ⊆ closedRect T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have h1 := est_integrable_Wx hT ψ
  have h2 := est_integrable_partialX (m₀ := m₀) (mT := mT) hT hdata
  have h2' : Integrable (fun z => 2 * partialX T (phi0 T m₀ mT) z) (rectMeasure 0 T 0 1) :=
    h2.const_mul 2
  have h12 : Integrable (fun z => Wx hT q ψ z + 2 * partialX T (phi0 T m₀ mT) z)
      (rectMeasure 0 T 0 1) := h1.add h2'
  have hmono : ∫ z, |Wx hT q ψ z| ∂(rectMeasure 0 T 0 1) ≤
      ∫ z, (Wx hT q ψ z + 2 * partialX T (phi0 T m₀ mT) z) ∂(rectMeasure 0 T 0 1) := by
    refine integral_mono_ae h1.abs h12 ?_
    filter_upwards [ae_restrict_mem hopen, hψ] with z hz h
    have hpx := partialX_phi0_pos hT hdata (hsub hz)
    have h' : 0 ≤ Wx hT q ψ z + partialX T (phi0 T m₀ mT) z := h
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [integral_add h1 h2', integral_const_mul, est_integral_Wx_eq_zero hT ψ,
    est_integral_partialX_phi0 hT hdata] at hmono
  linarith

/-- **Step 3, the `t`-derivative** (lines 1289-1303): if `∫ (energy) ≤ E` and `|φ⁰_t| ≤ Bt` on
`Ω̄`, then `‖ψ_t‖_{L¹} ≤ Bt T + E/κ + ((κ-1)/κ) 2T`, by the triangle inequality and Young's
inequality `est_young_pointwise`. -/
theorem est_L1_Wt (hdata : HypothesisData m₀ mT) (hlower : HypothesisLLowerBound H)
    (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {ψ : W hT (ENNReal.ofReal q)} (hψ : ψ ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
    {Bt E : ℝ} (hBt : ∀ z ∈ closedRect T, |partialT T (phi0 T m₀ mT) z| ≤ Bt)
    (hint : Integrable (fun z => |Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| ^ hlower.κ /
        |Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε| ^ (hlower.κ - 1))
      (rectMeasure 0 T 0 1))
    (hE : ∫ z, |Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| ^ hlower.κ /
        |Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε| ^ (hlower.κ - 1)
        ∂(rectMeasure 0 T 0 1) ≤ E) :
    ∫ z, |Wt hT q ψ z| ∂(rectMeasure 0 T 0 1) ≤
      Bt * T + (1 / hlower.κ) * E + ((hlower.κ - 1) / hlower.κ) * (2 * T) := by
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : openRect T ⊆ closedRect T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hκ := hlower.one_lt_κ
  have hκ0 : 0 < hlower.κ := by linarith
  obtain ⟨hMint, hMval⟩ := est_integral_density hT hdata ψ ε
  have hb : ∀ᵐ z ∂(rectMeasure 0 T 0 1), |Wt hT q ψ z| ≤ Bt + (1 / hlower.κ) *
      (|Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| ^ hlower.κ /
        |Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε| ^ (hlower.κ - 1)) +
      ((hlower.κ - 1) / hlower.κ) * (Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε) := by
    filter_upwards [ae_restrict_mem hopen, hψ] with z hz h
    have hpx := partialX_phi0_pos hT hdata (hsub hz)
    have h' : 0 ≤ Wx hT q ψ z + partialX T (phi0 T m₀ mT) z := h
    have hMpos : 0 < Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε := by linarith
    have hy := est_young_pointwise hκ hMpos (Wt hT q ψ z + partialT T (phi0 T m₀ mT) z)
    have htri : |Wt hT q ψ z| ≤ |Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| +
        |partialT T (phi0 T m₀ mT) z| := by
      calc |Wt hT q ψ z| = |(Wt hT q ψ z + partialT T (phi0 T m₀ mT) z) -
            partialT T (phi0 T m₀ mT) z| := by rw [add_sub_cancel_right]
        _ ≤ _ := abs_sub _ _
    have hB := hBt z (hsub hz)
    rw [abs_of_pos hMpos]
    linarith
  have key := est_integral_combine2 (est_integrable_Wt hT ψ).abs hint hMint hb
  rw [hMval, refEnergy_rect_real_univ hT] at key
  have hE' := mul_le_mul_of_nonneg_left hE (le_of_lt (one_div_pos.2 hκ0))
  have hC : T + T * ε ≤ 2 * T := by nlinarith
  have hD := mul_le_mul_of_nonneg_left hC (div_nonneg (by linarith) hκ0.le :
    (0 : ℝ) ≤ (hlower.κ - 1) / hlower.κ)
  nlinarith [key, hE', hD]

/-- **Proposition 3.19** (`Estimates`, lines 1206-1303). Under Assumptions 1-4 and
`l + 1 ≤ q` there is a constant `C`, chosen before `ε` and `ψ`, such that for every
`ε ∈ (0, 1]` and every `ψ ∈ M₀⁺` with `⟨A_ε ψ, w - ψ⟩ ≥ 0` for all `w ∈ M₀⁺` (a solution of the
regularized variational inequality),

* `|ψ_t + φ⁰_t|^κ / |ψ_x + φ⁰_x + ε|^{κ-1}` is integrable with integral `≤ C`,
* `‖ψ_t‖_{L¹(Ω)} ≤ C` and `‖ψ_x‖_{L¹(Ω)} ≤ C`.

`κ = hlower.κ`, and `ψ_t`, `ψ_x` are the derivative maps `Wt`, `Wx` of `W = W^{1,q}_0(Ω)`.
The paper's `ε < 1` is replaced by `ε ≤ 1`. -/
theorem exists_uniform_estimates (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hlower : HypothesisLLowerBound H) (hT : 0 < T)
    (hq : hg.l + 1 ≤ q) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ ψ ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
        (∀ w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
          0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) ε ψ (w - ψ)) →
        Integrable (fun z => |Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| ^ hlower.κ /
            |Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε| ^ (hlower.κ - 1))
          (rectMeasure 0 T 0 1) ∧
        (∫ z, |Wt hT q ψ z + partialT T (phi0 T m₀ mT) z| ^ hlower.κ /
            |Wx hT q ψ z + partialX T (phi0 T m₀ mT) z + ε| ^ (hlower.κ - 1)
            ∂(rectMeasure 0 T 0 1) ≤ C) ∧
        (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wt hT q ψ z| ≤ C) ∧
        (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, |Wx hT q ψ z| ≤ C) := by
  obtain ⟨cTilde, -, hR⟩ := refEnergy_finite_energy hH hT hdata
  obtain ⟨Bt, hBt0, hBt⟩ := refEnergy_abs_partialT_le hT hdata
  refine ⟨max (hlower.c * (T / 2 + cTilde) + 2 * hlower.c ^ 2 * T)
    (max (Bt * T + (1 / hlower.κ) * (hlower.c * (T / 2 + cTilde) + 2 * hlower.c ^ 2 * T) +
      ((hlower.κ - 1) / hlower.κ) * (2 * T)) (2 * T)), fun ε hε hε1 ψ hψ hvi => ?_⟩
  obtain ⟨hint, hE⟩ := est_energy_bound hH hdata hg hlower hT hq hR hε hε1 hψ hvi
  have hWt := est_L1_Wt hdata hlower hT hε hε1 hψ hBt hint hE
  have hWx := est_L1_Wx hdata hT hψ
  exact ⟨hint, hE.trans (le_max_left _ _), hWt.trans (le_max_of_le_right (le_max_left _ _)),
    hWx.trans (le_max_of_le_right (le_max_right _ _))⟩

end Estimates

end RankingMFPChallenge.Existence
end
