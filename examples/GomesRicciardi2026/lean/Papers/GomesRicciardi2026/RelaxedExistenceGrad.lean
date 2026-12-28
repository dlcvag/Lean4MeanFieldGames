/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceAlpha

/-!
# The bounds on the gradient, the time derivative and the values (packet P9, paper 1907–1932)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition. The
only extra hypothesis is `LateralHolder` (proved by `lateralHolder`), through `smooth_bounds`.

`smooth_bounds_grad`: for `E ∈ ℝ` there is `K` such that every `v ∈ C¹(Q̄_T)` with `v(T) = u_T` and
`𝓘(v) ≤ E` satisfies

* `∫∫ |∇v|^r ≤ K` (1907–1912),
* `∫∫ |v_t| ≤ K` (1913–1923),
* `∫∫ |v| ≤ K` (1924–1932).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Grad

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C Cd : ℝ}

/-- `|∇v|^r` is integrable on the cylinder for a `C¹` pair. -/
theorem C1Cyl.integrable_vnorm_grad_rpow (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (v : C1Cyl a b T) : Integrable (fun z => vnorm (v.grad z) ^ r) (cylMeasure a b T) := by
  have hg : ContinuousOn (fun z : SpaceTime (n + 1) => v.grad z) (cylinder a b T) := by
    refine continuousOn_pi.mpr fun i => ?_
    exact (v.continuousOn_der_apply (0, Pi.single i 1)).mono
      (cylinder_subset_closedCylinder a b T)
  have hvn : Continuous (fun p : Point (n + 1) => vnorm p) := by
    unfold vnorm
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_apply i))
  have hc : ContinuousOn (fun z : SpaceTime (n + 1) => vnorm (v.grad z) ^ r) (cylinder a b T) :=
    ((Real.continuous_rpow_const (by linarith [hp.r_gt] : (0 : ℝ) ≤ r)).comp hvn).comp_continuousOn
      hg
  refine Integrable.of_bound (hc.aestronglyMeasurable (measurableSet_cylinder a b T))
    (Real.sqrt ((n + 1 : ℕ) * (‖v‖ * ‖v‖)) ^ r) ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
  have h0 : 0 ≤ vnorm (v.grad z) ^ r := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (v.vnorm_grad_le z) (by linarith [hp.r_gt])

theorem smooth_bounds_grad (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hLH : LateralHolder a b T H uT q) (E : ℝ) :
    ∃ K : ℝ, ∀ v : C1Cyl a b T, v ∈ termSet a b T uT → primalI f H m0 j v ≤ E →
      (∫ z, vnorm (v.grad z) ^ r ∂(cylMeasure a b T)) ≤ K ∧
      (∫ z, |v.dt z| ∂(cylMeasure a b T)) ≤ K ∧ (∫ z, |v.val z| ∂(cylMeasure a b T)) ≤ K := by
  classical
  have hT := hp.time_pos
  have hq := hp.q_gt
  have he1 : 1 ≤ conjExp q := (one_lt_conjExp hq).le
  have hC := hp.C_pos
  obtain ⟨K1, hK1⟩ := smooth_bounds hp hpos hLH E
  set μ := cylMeasure a b T with hμ
  set ν := boxMeasure a b with hν
  set a1 : ℝ := μ.real univ ^ (1 - 1 / conjExp q) with ha1
  have ha10 : 0 ≤ a1 := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hμr : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  set Iu : ℝ := ∫ x, |uT x| ∂ν with hIu
  have hIu0 : 0 ≤ Iu := integral_nonneg fun x => abs_nonneg _
  -- the constants
  set D : ℝ := a1 * K1 + Iu + K1 + C * μ.real univ with hD
  refine ⟨max (C * (D + C * μ.real univ)) (max (Iu + K1 + 2 * (C * μ.real univ + a1 * K1))
    (T * (Iu + (Iu + K1 + 2 * (C * μ.real univ + a1 * K1))))), ?_⟩
  intro v hv hE
  obtain ⟨hM, -, hB⟩ := hK1 v hv hE
  set S := clipSrc f H v with hSdef
  have hS : MemLp S (ENNReal.ofReal (conjExp q)) μ := clipSrc_memLp hp v
  have hq1 : (1 : ENNReal) ≤ ENNReal.ofReal (conjExp q) :=
    ENNReal.one_le_ofReal.mpr he1
  have hSI : Integrable S μ := hS.integrable hq1
  have hSabs := integral_abs_le_eLpNorm he1 hS
  have hIS : ∫ z, |S z| ∂μ ≤ a1 * K1 := by
    have h1 : (eLpNorm S (ENNReal.ofReal (conjExp q)) μ).toReal * a1 ≤ K1 * a1 :=
      mul_le_mul_of_nonneg_right hM ha10
    calc ∫ z, |S z| ∂μ ≤ (eLpNorm S (ENNReal.ofReal (conjExp q)) μ).toReal * a1 := hSabs
      _ ≤ K1 * a1 := h1
      _ = a1 * K1 := mul_comm _ _
  -- the initial values
  have hI0 : ∫ x, |v.val (0, x)| ∂ν ≤ K1 := by
    have : 0 ≤ ∫ z, |v.val z| ∂(lateralMeasure a b T) := integral_nonneg fun z => abs_nonneg _
    linarith
  have hI00 : 0 ≤ ∫ x, |v.val (0, x)| ∂ν := integral_nonneg fun z => abs_nonneg _
  -- `∫ v_t = ∫ (u_T - v(0))`
  have hdtI : Integrable v.dt μ :=
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      v.continuousOn_dt_Icc
  have hvt : ∫ z, v.dt z ∂μ ≤ Iu + K1 := by
    have h := v.integral_weight_dt hT (ψ := fun _ => (1 : ℝ)) measurable_const (B := 1)
      (fun _ => by simp)
    simp only [one_mul] at h
    rw [h]
    have hv0c : ContinuousOn (fun x => v.val (0, x)) (Icc a b) :=
      v.continuousOn_val_Icc.comp (Continuous.prodMk_right 0).continuousOn
        (fun x hx => ⟨⟨le_rfl, hT.le⟩, hx⟩)
    have hv0I : Integrable (fun x => v.val (0, x)) ν :=
      AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b hv0c
    have huT : Integrable uT ν := by
      refine AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b ?_
      rw [← boxClosed_eq_Icc]; exact hp.uT_c1.continuousOn
    have hvTI : Integrable (fun x => v.val (T, x)) ν := by
      refine AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b ?_
      exact v.continuousOn_val_Icc.comp (Continuous.prodMk_right T).continuousOn
        (fun x hx => ⟨⟨hT.le, le_rfl⟩, hx⟩)
    have hTT : ∫ x, v.val (T, x) ∂ν = ∫ x, uT x ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [ae_boxOpen a b] with x hx
      exact hv x (boxOpen_subset a b hx)
    rw [integral_sub hvTI hv0I, hTT]
    have h1 : ∫ x, uT x ∂ν ≤ Iu :=
      integral_mono huT huT.abs fun x => le_abs_self _
    have h2 : -∫ x, v.val (0, x) ∂ν ≤ ∫ x, |v.val (0, x)| ∂ν := by
      rw [← integral_neg]
      exact integral_mono hv0I.neg hv0I.abs fun x => neg_le_abs _
    linarith
  -- pointwise facts
  have hlow : ∀ z ∈ cylinder a b T, -(C + |S z|) ≤ v.dt z := by
    intro z hz
    have h1 := le_clipSrc (f := f) (H := H) v z
    have h2 := H_ge_neg hp hz.2 (v.grad z)
    have h3 := le_abs_self (S z)
    rw [hSdef]; linarith
  -- `∫ |v_t|`
  have hdtabs : ∫ z, |v.dt z| ∂μ ≤ Iu + K1 + 2 * (C * μ.real univ + a1 * K1) := by
    have hneg : Integrable (fun z => max (-(v.dt z)) 0) μ := hdtI.neg_part
    have hsplit : ∫ z, |v.dt z| ∂μ = (∫ z, v.dt z ∂μ) + 2 * ∫ z, max (-(v.dt z)) 0 ∂μ := by
      have : ∀ z, |v.dt z| = v.dt z + 2 * max (-(v.dt z)) 0 := fun z => by
        rcases le_total 0 (v.dt z) with h | h
        · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
      simp_rw [this]
      rw [integral_add hdtI (hneg.const_mul 2), integral_const_mul]
    have hnegle : ∫ z, max (-(v.dt z)) 0 ∂μ ≤ C * μ.real univ + a1 * K1 := by
      have hup : Integrable (fun z => C + |S z|) μ := (integrable_const C).add hSI.abs
      have h1 : ∫ z, max (-(v.dt z)) 0 ∂μ ≤ ∫ z, (C + |S z|) ∂μ := by
        refine integral_mono_ae hneg hup ?_
        filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
        refine max_le ?_ (by positivity)
        have := hlow z hz; linarith
      rw [integral_add (integrable_const C) hSI.abs, integral_const] at h1
      simp only [smul_eq_mul] at h1
      have : μ.real univ * C = C * μ.real univ := mul_comm _ _
      linarith
    rw [hsplit]
    linarith
  -- `∫ |∇v|^r`
  have hgrad : ∫ z, vnorm (v.grad z) ^ r ∂μ ≤ C * (D + C * μ.real univ) := by
    have hA : Integrable (fun z => |S z| + v.dt z) μ := hSI.abs.add hdtI
    have hA' : Integrable (fun z => |S z| + v.dt z + C) μ := hA.add (integrable_const C)
    have hup : Integrable (fun z => C * (|S z| + v.dt z + C)) μ := hA'.const_mul C
    have h1 : ∫ z, vnorm (v.grad z) ^ r ∂μ ≤ ∫ z, C * (|S z| + v.dt z + C) ∂μ := by
      refine integral_mono_ae (v.integrable_vnorm_grad_rpow hp) hup ?_
      filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
      have h1 := (hp.H_growth z.2 hz.2 (v.grad z)).1
      have h2 := le_clipSrc (f := f) (H := H) v z
      have h3 := le_abs_self (S z)
      have h4 : vnorm (v.grad z) ^ r ≤ C * (H z.2 (v.grad z) + C) := by
        have : C⁻¹ * vnorm (v.grad z) ^ r ≤ H z.2 (v.grad z) + C := by linarith
        calc vnorm (v.grad z) ^ r = C * (C⁻¹ * vnorm (v.grad z) ^ r) := by
              field_simp
          _ ≤ C * (H z.2 (v.grad z) + C) := mul_le_mul_of_nonneg_left this hC.le
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [hSdef] at h3
      linarith
    rw [integral_const_mul, integral_add hA (integrable_const C),
      integral_add hSI.abs hdtI, integral_const] at h1
    simp only [smul_eq_mul] at h1
    have h5 : C * (∫ z, |S z| ∂μ + ∫ z, v.dt z ∂μ + μ.real univ * C) ≤
        C * (D + C * μ.real univ) := by
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      have : μ.real univ * C = C * μ.real univ := mul_comm _ _
      have hCμ := mul_nonneg hC.le hμr
      rw [hD]; linarith
    linarith
  -- `∫ |v|`
  have hval := v.integral_abs_val_le hT
  have hvT : ∫ x, |v.val (T, x)| ∂ν = Iu := by
    refine integral_congr_ae ?_
    filter_upwards [ae_boxOpen a b] with x hx
    rw [hv x (boxOpen_subset a b hx)]
  rw [hvT] at hval
  have hfin : T * (Iu + ∫ z, |v.dt z| ∂μ) ≤
      T * (Iu + (Iu + K1 + 2 * (C * μ.real univ + a1 * K1))) :=
    mul_le_mul_of_nonneg_left (by linarith) hT.le
  exact ⟨le_trans hgrad (le_max_left _ _),
    le_trans hdtabs (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (hval.trans hfin) (le_trans (le_max_right _ _) (le_max_right _ _))⟩

end Grad

end GomesRicciardiChallenge
end
