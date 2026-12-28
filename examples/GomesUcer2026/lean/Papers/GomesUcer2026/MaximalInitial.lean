/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalDefs
import AnalysisBase.Lp.TestPositivityTorus
import AnalysisBase.BoundedVariation.CylinderBVProduct

/-!
# The initial trace of an element of `𝒰(m)` is bounded above

Gomes and Üçer, Proposition `prop:uinitial.and.m.bound:mfgsolution`, second estimate
(`main.tex` 2888-2905): the Green formula for `u` against a time-independent nonnegative test `φ`,
the inequality `-u_t ≤ C (m^{β-1} + V)` "in the sense of measures", and the pointwise consequence
"since this holds for all `φ ∈ C^∞(𝕋ᵈ; ℝ⁺₀)` ... we must have ... a.e." (the new library lemma
`AnalysisBase.Lp.TestPositivity.ae_le_of_integral_mul_le`).

* `initial_sub_terminal_le`: `a(x) - b(x) ≤ ∫_0^T C (m^{β-1} + V)(t,x) dt` a.e., for the traces
  `a`, `b` of an MFG-solution.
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

section Initial

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- **The upper bound for `u(0,·) - u(T,·)`** (`main.tex` 2888-2905). For an MFG-solution with
`m ∈ L^β` and traces `a`, `bT`: `W(x) = ∫_0^T C (m^{β-1} + V)(t,x) dt` is integrable and
`a(x) - bT(x) ≤ W(x)` for almost every `x`. -/
theorem initial_sub_terminal_le (hsol : IsMFGSolutionCyl D m u gr τ a bT)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    Integrable (fun x => ∫ t in Ioo 0 T, D.C * (‖m (t, x)‖ ^ (β - 1) + D.V (t, x)))
      (torusMeasure d) ∧
    ∀ᵐ x ∂torusMeasure d,
      a x - bT x ≤ ∫ t in Ioo 0 T, D.C * (‖m (t, x)‖ ^ (β - 1) + D.V (t, x)) := by
  have hβ := D.hβ
  have hbp1 : 1 < bp β := bp_gt_one hβ
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact hbp1.le
  set w : Q d → ℝ := fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z) with hwdef
  have hpow : MemLp (fun z => ‖m z‖ ^ (β - 1)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    memLp_pow_of_memLp hβ hm
  have hw : MemLp w (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    (hpow.add D.potential).const_mul D.C
  have hwint : Integrable w (cylinderMeasure d T) := hw.integrable hq1
  have hwint' : Integrable w ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hwint
  set W : UnitAddTorus (Fin d) → ℝ := fun x => ∫ t in Ioo 0 T, w (t, x) with hWdef
  have hWint : Integrable W (torusMeasure d) := hwint'.integral_prod_right
  refine ⟨hWint, ?_⟩
  -- the pointwise bound on the absolutely continuous part
  have hn : ∀ᵐ z ∂cylinderMeasure d T, -(τ.rnDeriv (cylinderMeasure d T) z) ≤ w z := by
    have h1 := neg_rnDeriv_le D hsol.density_nonneg hsol.hj_le
    filter_upwards [h1, hsol.density_nonneg] with z hz hz0
    simpa only [hwdef, Real.norm_eq_abs, abs_of_nonneg hz0] using hz
  -- the Green formula
  obtain ⟨a', b', htr, -, hgreen⟩ := bv_time_trace_green u gr τ hsol.value_bv
  obtain ⟨hae, hbe⟩ := hasTimeTraces_unique hsol.traces htr
  have hrn : Integrable (τ.rnDeriv (cylinderMeasure d T)) (cylinderMeasure d T) :=
    SignedMeasure.integrable_rnDeriv τ _
  have key : ∀ θ : SmoothPeriodic d, (∀ x, 0 ≤ θ.toTorus x) →
      ∫ x, (a' x - b' x) * θ.toTorus x ∂torusMeasure d ≤
        ∫ x, W x * θ.toTorus x ∂torusMeasure d := by
    intro θ hθ
    obtain ⟨C, hC⟩ := exists_bound_toTorus θ
    have hθm : Measurable θ.toTorus := measurable_toTorus θ
    set φ := C1PeriodicTest.separated (fun _ => (1 : ℝ)) contDiff_const θ with hφ
    obtain ⟨-, -, hbi, hai, hg⟩ := hgreen φ
    have hφc : ∀ z, φ.toCylinder z = θ.toTorus z.2 := fun z => by simp [hφ]
    have hφt : φ.timeDeriv = 0 := funext fun z => by simp [hφ]
    rw [hφt] at hg
    simp only [Pi.zero_apply, mul_zero, integral_zero, zero_add] at hg
    simp only [hφc] at hg
    -- `∫ θ dτ = ∫ b' θ - ∫ a' θ`
    have hlow : (∫ z, θ.toTorus z.2 * τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T) ≤
        ∫ᵛ z, θ.toTorus z.2 ∂•τ :=
      integral_mul_rnDeriv_le (cylinderMeasure d T) τ hsol.hj_singular_nonneg
        (hθm.comp measurable_snd) (fun z => hθ z.2) (C := C)
        (fun z => (le_abs_self _).trans (by simpa using hC z.2))
    have hθb : ∀ z : Q d, ‖θ.toTorus z.2‖ ≤ C := fun z => hC z.2
    have i1 : Integrable (fun z => θ.toTorus z.2 * τ.rnDeriv (cylinderMeasure d T) z)
        (cylinderMeasure d T) :=
      hrn.bdd_mul ((hθm.comp measurable_snd).aestronglyMeasurable) (Eventually.of_forall hθb)
        |>.congr (Eventually.of_forall fun z => by simp)
    have i2 : Integrable (fun z => θ.toTorus z.2 * w z) (cylinderMeasure d T) :=
      hwint.bdd_mul ((hθm.comp measurable_snd).aestronglyMeasurable) (Eventually.of_forall hθb)
        |>.congr (Eventually.of_forall fun z => by simp)
    have hmono : (∫ z, -(θ.toTorus z.2 * w z) ∂cylinderMeasure d T) ≤
        ∫ z, θ.toTorus z.2 * τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T := by
      refine integral_mono_ae i2.neg i1 ?_
      filter_upwards [hn] with z hz
      have := hθ z.2
      nlinarith
    rw [integral_neg] at hmono
    -- Fubini
    have hfub : ∫ z, θ.toTorus z.2 * w z ∂cylinderMeasure d T =
        ∫ x, W x * θ.toTorus x ∂torusMeasure d := by
      have : Integrable (fun z => θ.toTorus z.2 * w z) ((volume.restrict (Ioo 0 T)).prod
          (torusMeasure d)) := i2
      change ∫ z, θ.toTorus z.2 * w z ∂(volume.restrict (Ioo 0 T)).prod (torusMeasure d) = _
      rw [integral_prod_symm _ this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hWdef, integral_const_mul]
      rw [mul_comm]
    have hai' : Integrable (fun x => a' x * θ.toTorus x) (torusMeasure d) := by
      simpa [hφc] using hai
    have hbi' : Integrable (fun x => b' x * θ.toTorus x) (torusMeasure d) := by
      simpa [hφc] using hbi
    have hsplit : ∫ x, (a' x - b' x) * θ.toTorus x ∂torusMeasure d =
        (∫ x, a' x * θ.toTorus x ∂torusMeasure d) - ∫ x, b' x * θ.toTorus x ∂torusMeasure d := by
      rw [← integral_sub hai' hbi']
      exact integral_congr_ae (Eventually.of_forall fun x => by simp [sub_mul])
    rw [hsplit]
    rw [hfub] at hmono
    linarith
  have hfi : Integrable (fun x => a' x - b' x) (torusMeasure d) := htr.2.2.1.sub htr.2.2.2.1
  have hmain := AnalysisBase.Lp.TestPositivity.ae_le_of_integral_mul_le hfi hWint key
  filter_upwards [hmain, hae, hbe] with x hx h1 h2
  rw [h1, h2]
  exact hx

/-- **`uplus-initial:mfgsolution`** (`main.tex` 2890-2905): `∫ (u(0,·)⁺)^{β′} ≤ C`, with the
explicit constant `2^{β′} (K^{β′} + T^{β′-1} ∫ (C (m^{β-1} + V))^{β′})`, where `|u_T| ≤ K`; it
depends on
`m` and the data, not on `u`. -/
theorem integral_posPart_initial_le (hsol : IsMFGSolutionCyl D m u gr τ a bT)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |terminalValue D x| ≤ K) :
    ∫ x, (max (a x) 0) ^ bp β ∂torusMeasure d ≤
      2 ^ bp β * (K ^ bp β + T ^ (bp β - 1) *
        ∫ z, (D.C * (‖m z‖ ^ (β - 1) + D.V z)) ^ bp β ∂cylinderMeasure d T) := by
  have hβ := D.hβ
  have hbp1 : 1 < bp β := bp_gt_one hβ
  have hbp0 : 0 ≤ bp β := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact hbp1.le
  set w : Q d → ℝ := fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z) with hwdef
  have hpow : MemLp (fun z => ‖m z‖ ^ (β - 1)) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    memLp_pow_of_memLp hβ hm
  have hw : MemLp w (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    (hpow.add D.potential).const_mul D.C
  have hwnn : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ w z := by
    filter_upwards [D.potential_one] with z h1
    have := D.hC
    have := Real.rpow_nonneg (norm_nonneg (m z)) (β - 1)
    simp only [hwdef]; positivity
  have hwint : Integrable w (cylinderMeasure d T) := hw.integrable hq1
  have hwp : Integrable (fun z => w z ^ bp β) (cylinderMeasure d T) := by
    have hint := hw.integrable_norm_rpow (by simpa using (by linarith : (0 : ℝ) < bp β))
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hbp0] at hint
    refine hint.congr ?_
    filter_upwards [hwnn] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz]
  have hwint' : Integrable w ((volume.restrict (Ioo 0 T)).prod (torusMeasure d)) := hwint
  have hwp' : Integrable (fun z => w z ^ bp β)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) := hwp
  obtain ⟨hWint, hmain⟩ := initial_sub_terminal_le D hsol hm
  set R : UnitAddTorus (Fin d) → ℝ := fun x =>
    2 ^ bp β * (K ^ bp β + T ^ (bp β - 1) * ∫ r in Ioo (0 : ℝ) T, w (r, x) ^ bp β) with hR
  have hRint : Integrable R (torusMeasure d) := by
    refine (integrable_const _ |>.add ?_).const_mul _
    exact (hwp'.integral_prod_right).const_mul _
  have hFQ : ∫ x, (∫ r in Ioo (0 : ℝ) T, w (r, x) ^ bp β) ∂torusMeasure d =
      ∫ z, w z ^ bp β ∂cylinderMeasure d T :=
    (integral_prod_symm _ hwp').symm
  refine le_trans (integral_mono_of_nonneg ?_ hRint ?_) ?_
  · exact Eventually.of_forall fun x => Real.rpow_nonneg (le_max_right _ _) _
  · filter_upwards [hmain, hsol.terminal_le, hwint'.prod_left_ae, hwp'.prod_left_ae,
      ae_ae_time hwnn] with x hx1 hx2 hx3 hx4 hx5
    have hΦ0 : 0 ≤ ∫ r in Ioo (0 : ℝ) T, w (r, x) := integral_nonneg_of_ae hx5
    have hJ := time_jensen D.hT hbp1 hx5 hx3.aestronglyMeasurable hx4
    have hmax : max (a x) 0 ≤ K + ∫ r in Ioo (0 : ℝ) T, w (r, x) := by
      refine max_le ?_ (by linarith)
      have := (le_abs_self (terminalValue D x)).trans (hK x)
      simp only [hwdef] at hx1 hΦ0 ⊢
      linarith
    have h1 := Real.rpow_le_rpow (le_max_right _ _) hmax hbp0
    have h2 := add_rpow_le_two hK0 hΦ0 hbp0
    have h3 : (2 : ℝ) ^ bp β * (∫ r in Ioo (0 : ℝ) T, w (r, x)) ^ bp β ≤
        2 ^ bp β * (T ^ (bp β - 1) * ∫ r in Ioo (0 : ℝ) T, w (r, x) ^ bp β) :=
      mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg (by norm_num) _)
    rw [hR]
    simp only []
    nlinarith [h1, h2, h3]
  · rw [hR]
    simp only []
    rw [integral_const_mul, integral_add (integrable_const _)
      ((hwp'.integral_prod_right).const_mul _), integral_const_mul, hFQ]
    have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
    simp only [integral_const, hν1, one_smul]
    exact le_rfl

end Initial

end

end Papers.GomesUcer2026
