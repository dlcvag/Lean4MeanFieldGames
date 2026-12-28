/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceSobolev
import Papers.GomesRicciardi2026.RelaxedExistenceLimit

/-!
# The minimizing sequence is bounded in `L^s(0,T; W^{1,s}(Ω))` (packet P9, paper 1977–1982)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. One new definition,
`lateralExp`.

`smooth_cylW1p_bound`: with `s = min{1*, r}`, `1* = (n+2)/(n+1)`, the `L^s(Q_T)` norms of `v` and of
the spatial gradient of a `C¹` pair `v ∈ 𝓘` with `𝓘(v) ≤ E` are bounded by a constant depending
on `E` and the data only. `v` is bounded in `L^{1*}` by `smooth_sobolev` and the bounds of
`smooth_bounds_grad` (`v ∈ W^{1,1}(Q_T)`), `∇v` in `L^r`; the measure is finite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

/-- The exponent `s = min{1*, r}` of the lateral step (1983), `1* = (n+2)/(n+1)`. -/
def lateralExp (n : ℕ) (r : ℝ) : ENNReal :=
  min (ENNReal.ofReal (((n : ℝ) + 2) / ((n : ℝ) + 1))) (ENNReal.ofReal r)

theorem one_lt_lateralExp (n : ℕ) {r : ℝ} (hr : 1 < r) : 1 < lateralExp n r := by
  refine lt_min ((ENNReal.one_lt_ofReal).2 ?_) ((ENNReal.one_lt_ofReal).2 hr)
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem lateralExp_ne_top (n : ℕ) (r : ℝ) : lateralExp n r ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)

section Bound

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C Cd : ℝ}

/-- `|p_j| ≤ |p|`. -/
theorem abs_le_vnorm {N : ℕ} (p : Point N) (j : Fin N) : |p j| ≤ vnorm p := by
  unfold vnorm
  refine Real.abs_le_sqrt ?_
  have : p j * p j ≤ ∑ i, p i * p i :=
    Finset.single_le_sum (f := fun i => p i * p i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  simpa [dotProduct, sq] using this

theorem vnorm_le_one_add_rpow {N : ℕ} {r : ℝ} (hr : 1 ≤ r) (p : Point N) :
    vnorm p ≤ 1 + vnorm p ^ r := by
  have h0 : 0 ≤ vnorm p := Real.sqrt_nonneg _
  by_cases h1 : vnorm p ≤ 1
  · have : 0 ≤ vnorm p ^ r := Real.rpow_nonneg h0 _
    linarith
  · have := Real.self_le_rpow_of_one_le (not_le.1 h1).le hr
    linarith

/-- **Boundedness in `L^s(Q_T)`** (1983): see the file header. -/
theorem smooth_cylW1p_bound (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hLH : LateralHolder a b T H uT q) (E : ℝ) :
    ∃ B : ℝ, ∀ v : C1Cyl a b T, v ∈ termSet a b T uT → primalI f H m0 j v ≤ E →
      (eLpNorm v.val (lateralExp n r) (cylMeasure a b T)).toReal ≤ B ∧
      ∀ i, (eLpNorm (fun z => v.grad z i) (lateralExp n r) (cylMeasure a b T)).toReal ≤ B := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  have hr := hp.r_gt
  obtain ⟨CS, hCS, hSob⟩ := smooth_sobolev (a := a) (b := b) (T := T) hab hT
  obtain ⟨K, hK⟩ := smooth_bounds_grad hp hpos hLH E
  set μ := cylMeasure a b T with hμ
  set s := lateralExp n r with hs
  set qS : ENNReal := ENNReal.ofReal (((n : ℝ) + 2) / ((n : ℝ) + 1)) with hqS
  have hsq : s ≤ qS := min_le_left _ _
  have hsr : s ≤ ENNReal.ofReal r := min_le_right _ _
  have hs1 := one_lt_lateralExp n hr
  have hs0 : s ≠ 0 := (zero_lt_one.trans hs1).ne'
  have hstop := lateralExp_ne_top n r
  have hqtop : qS ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq0 : qS ≠ 0 := (zero_lt_one.trans (lt_of_lt_of_le hs1 hsq)).ne'
  -- exponents
  set e1 : ℝ := 1 / s.toReal - 1 / qS.toReal with he1
  have he1n : 0 ≤ e1 := by
    rw [he1, sub_nonneg]
    exact one_div_le_one_div_of_le (ENNReal.toReal_pos hs0 hstop) (ENNReal.toReal_mono hqtop hsq)
  set rr : ENNReal := ENNReal.ofReal r with hrr
  have hrtop : rr ≠ ⊤ := ENNReal.ofReal_ne_top
  set e2 : ℝ := 1 / s.toReal - 1 / rr.toReal with he2
  have he2n : 0 ≤ e2 := by
    rw [he2, sub_nonneg]
    exact one_div_le_one_div_of_le (ENNReal.toReal_pos hs0 hstop) (ENNReal.toReal_mono hrtop hsr)
  have hμfin : μ univ ≠ ⊤ := measure_ne_top _ _
  set mu : ℝ := μ.real univ with hmu
  have hmu0 : 0 ≤ mu := measureReal_nonneg
  set K' : ℝ := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set ρ0 : ℝ := K' + K' + ((n + 1 : ℕ) : ℝ) * (mu + K') with hρ0
  have hρ0n : 0 ≤ ρ0 := by positivity
  refine ⟨max (ENNReal.ofReal CS * ENNReal.ofReal ρ0 * μ univ ^ e1).toReal
      (ENNReal.ofReal (K' ^ r⁻¹) * μ univ ^ e2).toReal, fun v hv hEv => ?_⟩
  obtain ⟨hKr, hKt, hKv⟩ := hK v hv hEv
  have hKr' : (∫ z, vnorm (v.grad z) ^ r ∂μ) ≤ K' := hKr.trans (le_max_left _ _)
  have hKt' : (∫ z, |v.dt z| ∂μ) ≤ K' := hKt.trans (le_max_left _ _)
  have hKv' : (∫ z, |v.val z| ∂μ) ≤ K' := hKv.trans (le_max_left _ _)
  have hgint : ∀ i, Integrable (fun z => v.grad z i) μ := fun i =>
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      (v.continuousOn_grad_Icc i)
  have hgr : ∀ i, (∫ z, |v.grad z i| ∂μ) ≤ mu + K' := fun i => by
    have hI : Integrable (fun z => (1 : ℝ) + vnorm (v.grad z) ^ r) μ :=
      (integrable_const 1).add (v.integrable_vnorm_grad_rpow hp)
    have h1 : (∫ z, |v.grad z i| ∂μ) ≤ ∫ z, ((1 : ℝ) + vnorm (v.grad z) ^ r) ∂μ :=
      integral_mono (hgint i).abs hI fun z => (abs_le_vnorm _ i).trans
        (vnorm_le_one_add_rpow hr.le _)
    rw [integral_add (integrable_const 1) (v.integrable_vnorm_grad_rpow hp)] at h1
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    linarith
  have hsum : (∑ i : Fin (n + 1), ∫ z, |v.grad z i| ∂μ) ≤ ((n + 1 : ℕ) : ℝ) * (mu + K') := by
    calc (∑ i : Fin (n + 1), ∫ z, |v.grad z i| ∂μ) ≤ ∑ _i : Fin (n + 1), (mu + K') :=
          Finset.sum_le_sum fun i _ => hgr i
      _ = ((n + 1 : ℕ) : ℝ) * (mu + K') := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hρ : ((∫ z, |v.val z| ∂μ) + (∫ z, |v.dt z| ∂μ) +
      ∑ i : Fin (n + 1), ∫ z, |v.grad z i| ∂μ) ≤ ρ0 := by
    rw [hρ0]; linarith
  constructor
  · -- the value
    have h1 : eLpNorm v.val s μ ≤ ENNReal.ofReal CS * ENNReal.ofReal ρ0 * μ univ ^ e1 := by
      calc eLpNorm v.val s μ ≤ eLpNorm v.val qS μ * μ univ ^ e1 :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ hsq v.measurable_val.aestronglyMeasurable
        _ ≤ (ENNReal.ofReal CS * ENNReal.ofReal ρ0) * μ univ ^ e1 := by
            gcongr
            exact (hSob v).trans (by gcongr)
    have hne : ENNReal.ofReal CS * ENNReal.ofReal ρ0 * μ univ ^ e1 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg he1n hμfin)
    exact (ENNReal.toReal_mono hne h1).trans (le_max_left _ _)
  · intro i
    have hmeas : AEStronglyMeasurable (fun z => v.grad z i) μ := (hgint i).aestronglyMeasurable
    have h1 : eLpNorm (fun z => v.grad z i) s μ ≤ ENNReal.ofReal (K' ^ r⁻¹) * μ univ ^ e2 := by
      calc eLpNorm (fun z => v.grad z i) s μ ≤ eLpNorm (fun z => v.grad z i) rr μ *
            μ univ ^ e2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hsr hmeas
        _ ≤ ENNReal.ofReal (K' ^ r⁻¹) * μ univ ^ e2 := by
            gcongr
            refine (eLpNorm_mono hmeas fun z => ?_).trans (eLpNorm_grad_toLp_le hr v hKr')
            rw [norm_toLp_eq_vnorm, Real.norm_eq_abs]
            exact abs_le_vnorm _ i
    have hne : ENNReal.ofReal (K' ^ r⁻¹) * μ univ ^ e2 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg he2n hμfin)
    exact (ENNReal.toReal_mono hne h1).trans (le_max_right _ _)

end Bound

end GomesRicciardiChallenge
end
