/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.LimitExtract
import Papers.GomesUcer2026.LimitShift

/-!
# The four bounds pass to the limit (`main.tex` lines 2059-2061 and 2110-2125)

`four_bounds_limit`: for the limit `(m, u)` of `extract_limits`,
`m ∈ L^β`, `Du ∈ L^α`, the negative part of the time measure `(u_t)^-` has density in `L^{β′}`,
and `∫_0^{T-s} ∫ m |Du^{[s,y]}|^α ≤ C` for all shifts `(s,y)` with one constant `C`.

The last bound follows the paper: first `ε' → 0` for fixed `ε` against the weight
`|Du_ε^{[s,y]}|^α ∈ L^{β′}` (`integral_le_of_weak_limit`, with `shifted_cross_estimate` at
`δ = ε' ≤ ε`), then `ε → 0` for the truncation `min(m, N)` by weak lower semicontinuity
(`truncated_energy_le`, from `weighted_power_lowerSemicontinuous`), then `N → ∞` by monotone
convergence.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation AnalysisBase.Sobolev.CylinderGluing

namespace Papers.GomesUcer2026

noncomputable section

/-- All four bounds of `weak.exists`, with the exact negative-part and shift quantifiers. -/
def FourBounds {d : ℕ} (T α β : ℝ) (m : Q d → ℝ) (g : Q d → E d)
    (τ : SignedMeasure (Q d)) : Prop :=
  MemLp m (ENNReal.ofReal β) (cylinderMeasure d T) ∧
    MemLp g (ENNReal.ofReal α) (cylinderMeasure d T) ∧
    (∃ n : Q d → ℝ, (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ n z) ∧
      MemLp n (ENNReal.ofReal (bp β)) (cylinderMeasure d T) ∧
      τ.toJordanDecomposition.negPart =
        (cylinderMeasure d T).withDensity (fun z => ENNReal.ofReal (n z))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ y : UnitAddTorus (Fin d),
      Integrable (fun z => m z * ‖g (z.1 + s, z.2 + y)‖ ^ α) (cylinderMeasure d (T - s)) ∧
      (∫ z, m z * ‖g (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ C

section Four

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- The negative Jordan part of the limit time measure has an `L^{β′}` density
(`main.tex` 2059-2061, by `positive_density_of_domination` applied to `-τ`). -/
theorem negPart_density [Fact (1 ≤ ENNReal.ofReal α)] [Fact (1 ≤ ENNReal.ofReal (bp β))]
    {mn : ℕ → CylinderLp d T b} {un : ℕ → SobolevGraph d T g} (L : Limits D mn un) :
    ∃ n : Q d → ℝ, (∀ᵐ z ∂cylinderMeasure d T, 0 ≤ n z) ∧
      MemLp n (ENNReal.ofReal (bp β)) (cylinderMeasure d T) ∧
      L.τ.toJordanDecomposition.negPart =
        (cylinderMeasure d T).withDensity (fun z => ENNReal.ofReal (n z)) := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := Fact.out
  have hdom : -L.τ ≤ (cylinderMeasure d T).withDensityᵥ (L.negative_time : Q d → ℝ) := by
    rw [VectorMeasure.le_iff]
    intro A hA
    have := (VectorMeasure.le_iff.1 L.time_domination) A hA
    simp only [VectorMeasure.coe_zero, Pi.zero_apply, VectorMeasure.coe_add,
      Pi.add_apply] at this
    simp only [VectorMeasure.coe_neg, Pi.neg_apply]
    linarith
  obtain ⟨h, hh, hmem, hpos⟩ := positive_density_of_domination hq1 (-L.τ)
    (L.negative_time : Q d → ℝ) (Lp.memLp _) L.negative_nonneg hdom
  refine ⟨h, hh.mono fun z hz => hz.1, hmem, ?_⟩
  rw [← JordanDecomposition.neg_posPart, ← SignedMeasure.toJordanDecomposition_neg]
  exact hpos

/-- **The four bounds in the limit** (`main.tex` 2110-2125). -/
theorem four_bounds_limit [Fact (1 ≤ ENNReal.ofReal α)] [Fact (1 ≤ ENNReal.ofReal (bp β))]
    (hAB : Alternative D) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (mn : ℕ → CylinderLp d T b) (un : ℕ → SobolevGraph d T g)
    (hsol : ∀ n, Regularized D (ε n) (mn n) (un n)) (L : Limits D mn un) :
    FourBounds T α β (L.m : Q d → ℝ) (L.grad : Q d → E d) L.τ := by
  classical
  set μ := cylinderMeasure d T with hμ
  haveI hcj2 : b.HolderConjugate (ENNReal.ofReal (bp β)) := by
    rw [D.hb]; exact holder_bp D.hβ
  obtain ⟨Cx, hCx, hX⟩ := shifted_cross_estimate D hAB
  refine ⟨memLp_m D L.m, Lp.memLp L.grad, negPart_density D L, Cx, hCx.le, ?_⟩
  intro s hs y
  have hs0 : 0 ≤ s := hs.1
  have hα0 : 0 < α := by linarith [D.hα]
  -- first limit: `ε' → 0` for fixed `ε`
  have step1 : ∀ n, (∫ z, L.m z * ‖dx (un (L.k n)) (z.1 + s, z.2 + y)‖ ^ α
      ∂cylinderMeasure d (T - s)) ≤ Cx := by
    intro n
    refine integral_le_of_weak_limit (q := ENNReal.ofReal (bp β)) hs0 L.mass_weak
      (W := fun z => ‖dx (un (L.k n)) (z.1 + s, z.2 + y)‖ ^ α)
      (memLp_shifted hs0 y (memLp_norm_dx_pow D (un (L.k n)))) ?_
    have hev : ∀ᶠ n' in atTop, ε (L.k n') < ε (L.k n) :=
      (hε0.comp L.strict.tendsto_atTop).eventually (gt_mem_nhds (hε (L.k n)).1)
    filter_upwards [hev] with n' hn'
    exact (hX (ε (L.k n)) (ε (L.k n')) (hε _).1 hn'.le (hε _).2 (mn (L.k n')) (mn (L.k n))
      (un (L.k n')) (un (L.k n)) (hsol _) (hsol _) s hs y).2
  -- integrability of `m |Du_n^{[s,y]}|^α` on the shorter cylinder (Hölder)
  have hint1 : ∀ n, Integrable (fun z => L.m z * ‖dx (un (L.k n)) (z.1 + s, z.2 + y)‖ ^ α)
      (cylinderMeasure d (T - s)) := fun n => by
    have := holder_bp D.hβ
    exact ((memLp_m D L.m).mono_measure (cylinderMeasure_sub_le hs0)).integrable_mul
      (memLp_shifted hs0 y (memLp_norm_dx_pow D (un (L.k n))))
  -- second limit: `ε → 0` for the truncation
  have hmmeas : AEStronglyMeasurable (L.m : Q d → ℝ) μ := Lp.aestronglyMeasurable L.m
  have step2 : ∀ N : ℕ,
      (∫ z, min (L.m z) N * ‖L.grad (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤ Cx ∧
      Integrable (fun z => min (L.m z) N * ‖L.grad (z.1 + s, z.2 + y)‖ ^ α)
        (cylinderMeasure d (T - s)) := by
    intro N
    refine truncated_energy_le D.hα hs0 y (fun n => dxL D (un (L.k n))) L.grad
      L.gradient_weak hmmeas L.m_nonneg N (fun n => ?_)
    have hae : ∀ᵐ z ∂cylinderMeasure d (T - s),
        dxL D (un (L.k n)) (z.1 + s, z.2 + y) = dx (un (L.k n)) (z.1 + s, z.2 + y) :=
      ae_shifted D hs0 y (dxL_ae D (un (L.k n)))
    have hm0 : ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ L.m z :=
      (ae_mono (cylinderMeasure_sub_le hs0)) L.m_nonneg
    calc (∫ z, min (L.m z) N * ‖dxL D (un (L.k n)) (z.1 + s, z.2 + y)‖ ^ α
          ∂cylinderMeasure d (T - s))
        = ∫ z, min (L.m z) N * ‖dx (un (L.k n)) (z.1 + s, z.2 + y)‖ ^ α
          ∂cylinderMeasure d (T - s) := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with z hz
          rw [hz]
      _ ≤ ∫ z, L.m z * ‖dx (un (L.k n)) (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s) := by
          refine integral_mono_of_nonneg ?_ (hint1 n) ?_
          · filter_upwards [hm0] with z hz
            exact mul_nonneg (le_min hz (Nat.cast_nonneg N)) (by positivity)
          · filter_upwards [hm0] with z hz
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ Cx := step1 n
  -- `N → ∞` by monotone convergence
  set μs := cylinderMeasure d (T - s) with hμs
  set Fv : Q d → ℝ := fun z => ‖L.grad (z.1 + s, z.2 + y)‖ ^ α with hFv
  have hFv0 : ∀ z, 0 ≤ Fv z := fun z => by positivity
  have hmeasFv : AEStronglyMeasurable Fv μs :=
    ((aestronglyMeasurable_shifted hs0 y (Lp.aestronglyMeasurable L.grad)).norm.aemeasurable.pow_const
      α).aestronglyMeasurable
  have hmeasM : AEStronglyMeasurable (L.m : Q d → ℝ) μs :=
    hmmeas.mono_measure (cylinderMeasure_sub_le hs0)
  have hm0 : ∀ᵐ z ∂μs, 0 ≤ L.m z := (ae_mono (cylinderMeasure_sub_le hs0)) L.m_nonneg
  have hfin : ∀ N : ℕ, (∫⁻ z, ENNReal.ofReal (min (L.m z) N * Fv z) ∂μs) ≤ ENNReal.ofReal Cx := by
    intro N
    obtain ⟨h1, h2⟩ := step2 N
    rw [← ofReal_integral_eq_lintegral_ofReal h2]
    · exact ENNReal.ofReal_le_ofReal h1
    · filter_upwards [hm0] with z hz
      exact mul_nonneg (le_min hz (Nat.cast_nonneg N)) (hFv0 z)
  have hsup : (∫⁻ z, ENNReal.ofReal (L.m z * Fv z) ∂μs) ≤ ENNReal.ofReal Cx := by
    have hae : ∀ᵐ z ∂μs, ENNReal.ofReal (L.m z * Fv z) =
        ⨆ N : ℕ, ENNReal.ofReal (min (L.m z) N * Fv z) := by
      filter_upwards [hm0] with z hz
      refine le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (hFv0 z)))
      obtain ⟨N, hN⟩ := exists_nat_ge (L.m z)
      refine le_iSup_of_le N (le_of_eq ?_)
      rw [min_eq_left hN]
    rw [lintegral_congr_ae hae, lintegral_iSup']
    · exact iSup_le hfin
    · intro N
      exact (((hmeasM.aemeasurable.min aemeasurable_const).mul
        hmeasFv.aemeasurable).ennreal_ofReal)
    · refine Eventually.of_forall fun z N N' hNN' => ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min le_rfl (Nat.cast_le.2 hNN')) (hFv0 z))
  have hmeas : AEStronglyMeasurable (fun z => L.m z * Fv z) μs := hmeasM.mul hmeasFv
  have hnn : 0 ≤ᵐ[μs] fun z => L.m z * Fv z := by
    filter_upwards [hm0] with z hz
    exact mul_nonneg hz (hFv0 z)
  have hI : Integrable (fun z => L.m z * Fv z) μs := by
    refine ⟨hmeas, ?_⟩
    have : (∫⁻ z, ‖L.m z * Fv z‖ₑ ∂μs) = ∫⁻ z, ENNReal.ofReal (L.m z * Fv z) ∂μs := by
      refine lintegral_congr_ae ?_
      filter_upwards [hnn] with z hz
      rw [Real.enorm_of_nonneg hz]
    rw [hasFiniteIntegral_iff_enorm, this]
    exact lt_of_le_of_lt hsup ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
  rwa [ENNReal.toReal_ofReal hCx.le] at this

end Four

end

end Papers.GomesUcer2026
