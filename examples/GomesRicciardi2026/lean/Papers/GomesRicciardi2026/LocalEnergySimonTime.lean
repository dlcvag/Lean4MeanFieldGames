/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LocalEnergyLateral
import Papers.GomesRicciardi2026.RelaxedExistenceTime
import Papers.GomesRicciardi2026.DualityMain
import Papers.GomesRicciardi2026.RelaxedExistenceBounds

/-!
# `u^n_t` is bounded in `L¹(Q_T)` (packet P15, `lem81`, paper 2247; tacit step)

Record: `docs/proposals/GR-UNIQUENESS-PAPER-WAY.md`. No new definition.

The paper says (2246-2247) "`u^n` is uniformly bounded in `L¹([0,T];W^{1,r}(Ω))` and `u^n_t` is
uniformly bounded in `L¹([0,T];L¹(Ω))`" and does not derive the second bound in `lem81`. It derives
the same bound for the minimizing sequence in the proof of `pro:ex_relax` (1900-1918): with
`|v_t| = v_t + 2 (v_t)^-`, `∫ v_t = ∫ (u_T - v(0))`, `(v_t)^- ≤ |α^n| + C` (from
`-v_t + H ≤ α^n` and
`H ≥ -C`) and a bound of `‖v^n(0)‖_{L¹}`. Here `‖v^n(0)‖_{L¹}` is obtained as in 1880-1895: split
by `A_n = {v^n(0) ≥ 0}`; on `A_n` by the weighted time identity (`C1Cyl.integral_weight_dt`), on the
complement by `m₀ ≥ 1/C` and the convergence of `∫ v^n(0) m₀` (`strong_recovery`).

* `dt_L1_bound`: `∃ B, ∀ k, ∫∫ |(v k)_t| ≤ B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ENNReal

namespace GomesRicciardiChallenge

section DtBound

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ}
  {q r C Cd : ℝ}

/-- **The time derivatives of the recovery sequence are bounded in `L¹(Q_T)`** (see the file
header). -/
theorem dt_L1_bound (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    {α : SpaceTime (n + 1) → ℝ}
    (hα : MemLp α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    {v : ℕ → C1Cyl a b T} {S : ℕ → SpaceTime (n + 1) → ℝ}
    (hvT : ∀ k, v k ∈ termSet a b T uT)
    (hHJ : ∀ k, ∀ z ∈ cylinder a b T, -((v k).dt z) + H z.2 ((v k).grad z) ≤ S k z)
    (hSmem : ∀ k, MemLp (S k) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hS1 : Tendsto (fun k => eLpNorm (fun z => S k z - α z) (ENNReal.ofReal (conjExp q))
      (cylMeasure a b T)) atTop (𝓝 0))
    {I0 : ℝ} (hI : Tendsto (fun k => ∫ x, (v k).val (0, x) * m0 x ∂(boxMeasure a b)) atTop
      (𝓝 I0)) :
    ∃ B : ℝ, ∀ k, ∫ z, |(v k).dt z| ∂(cylMeasure a b T) ≤ B := by
  classical
  have hT := hp.time_pos
  have hq := hp.q_gt
  have hCd := hpos.C_pos
  have hC := hp.C_pos
  set μ := cylMeasure a b T with hμ
  set ν := boxMeasure a b with hν
  have hq1 : 1 ≤ ENNReal.ofReal (conjExp q) := ENNReal.one_le_ofReal.2 (one_lt_conjExp hq).le
  have hcm : μ = (volume.restrict (Ioo 0 T)).prod ν := by
    rw [hμ, hν]; exact AnalysisBase.Domains.boxCylinderMeasure_eq_prod a b T
  have hμfin : IsFiniteMeasure μ := by
    rw [hcm]; infer_instance
  have hνe : ν = volume.restrict (Icc a b) := AnalysisBase.Domains.boxMeasure_eq_restrict_Icc a b
  have hνfin : IsFiniteMeasure ν := by
    rw [hνe]
    exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  -- the bound of `∫ |S k|`
  have hSint : ∀ k, Integrable (S k) μ := fun k => (hSmem k).integrable hq1
  have hαint : Integrable α μ := hα.integrable hq1
  have hSα := tendsto_integral_abs_of_eLpNorm (μ := μ) (one_lt_conjExp hq).le
    (fun k => (hSmem k).aestronglyMeasurable.sub hα.aestronglyMeasurable) hS1
  obtain ⟨B0, hB0⟩ := hSα.bddAbove_range
  have hSabs : ∀ k, ∫ z, |S k z| ∂μ ≤ B0 + ∫ z, |α z| ∂μ := by
    intro k
    have hi1 : Integrable (fun z => |S k z - α z|) μ := ((hSint k).sub hαint).abs
    have h1 : ∫ z, |S k z| ∂μ ≤ ∫ z, (|S k z - α z| + |α z|) ∂μ :=
      integral_mono ((hSint k).abs) (hi1.add hαint.abs)
        (fun z => by
          have := abs_sub_abs_le_abs_sub (S k z) (α z)
          linarith)
    rw [integral_add hi1 hαint.abs] at h1
    have h2 : ∫ z, |S k z - α z| ∂μ ≤ B0 := hB0 ⟨k, rfl⟩
    linarith
  -- the bound of `|I_k|`
  obtain ⟨BI, hBI⟩ := hI.norm.bddAbove_range
  have hIk : ∀ k, |∫ x, (v k).val (0, x) * m0 x ∂ν| ≤ BI := fun k => by
    have := hBI ⟨k, rfl⟩
    simpa [Real.norm_eq_abs] using this
  -- the integrability facts
  have hv0i : ∀ k, Integrable (fun x => (v k).val (0, x)) ν := fun k =>
    AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b
      ((v k).continuousOn_val_Icc.comp (Continuous.prodMk_right 0).continuousOn
        (fun x hx => ⟨⟨le_rfl, hT.le⟩, hx⟩))
  have hv0m : ∀ k, Measurable (fun x => (v k).val (0, x)) := fun k =>
    (v k).measurable_val.comp measurable_prodMk_left
  have huTi : Integrable uT ν := by
    have hc : ContinuousOn uT (Icc a b) := by
      have := hp.uT_c1.continuousOn
      rwa [boxClosed_eq_Icc] at this
    exact AnalysisBase.Domains.integrable_boxMeasure_of_continuousOn a b hc
  have hm0m : AEStronglyMeasurable m0 ν :=
    hp.m0_continuous.aestronglyMeasurable (measurableSet_boxOpen a b)
  have hm0b : ∀ᵐ x ∂ν, Cd⁻¹ ≤ m0 x ∧ m0 x ≤ Cd := by
    filter_upwards [ae_boxOpen a b] with x hx using hpos.m0_bounds x hx
  have hdtI : ∀ k, Integrable (fun z => (v k).dt z) μ := fun k => by
    rw [hcm]; exact (v k).integrable_dt_prod
  have hTν : ∀ᵐ x ∂ν, x ∈ boxClosed a b := by
    filter_upwards [ae_boxOpen a b] with x hx using boxOpen_subset a b hx
  refine ⟨∫ x, |uT x| ∂ν + (∫ x, |uT x| ∂ν + ((B0 + ∫ z, |α z| ∂μ) + C * μ.real univ)) *
    (1 + Cd * Cd) + Cd * BI + 2 * ((B0 + ∫ z, |α z| ∂μ) + C * μ.real univ), fun k => ?_⟩
  set vk := v k with hvk
  set Lk : ℝ := ∫ z, max (-(vk.dt z)) 0 ∂μ with hLk
  -- (1) the negative part of the time derivative
  have hneg_pt : ∀ᵐ z ∂μ, max (-(vk.dt z)) 0 ≤ |S k z| + C := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    have h1 := hHJ k z hz
    have h2 := (hp.H_growth z.2 hz.2 (vk.grad z)).1
    have h3 : 0 ≤ C⁻¹ * vnorm (vk.grad z) ^ r :=
      mul_nonneg (inv_nonneg.2 hC.le) (Real.rpow_nonneg (vnorm_nonneg _) _)
    refine max_le ?_ (by positivity)
    have : -(vk.dt z) ≤ S k z + C := by linarith
    exact this.trans (add_le_add_left (le_abs_self _) _)
  have hnegI : Integrable (fun z => max (-(vk.dt z)) 0) μ := (hdtI k).neg.pos_part
  have hLk_le : Lk ≤ (B0 + ∫ z, |α z| ∂μ) + C * μ.real univ := by
    have h1 : Lk ≤ ∫ z, (|S k z| + C) ∂μ :=
      integral_mono_ae hnegI ((hSint k).abs.add (integrable_const C)) hneg_pt
    rw [integral_add (hSint k).abs (integrable_const C), integral_const] at h1
    simp only [smul_eq_mul] at h1
    have := hSabs k
    linarith
  have hLk0 : 0 ≤ Lk := integral_nonneg fun z => le_max_right _ _
  -- (2) the weights
  set v0 : Point (n + 1) → ℝ := fun x => vk.val (0, x) with hv0
  set A : Set (Point (n + 1)) := {x | 0 ≤ v0 x} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const (hv0m k)
  set ψ : Point (n + 1) → ℝ := A.indicator (fun _ => (1 : ℝ)) with hψ
  have hψm : Measurable ψ := measurable_const.indicator hAm
  have hψb : ∀ x, |ψ x| ≤ 1 := fun x => by
    by_cases hx : x ∈ A <;> simp [hψ, hx]
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => by
    by_cases hx : x ∈ A <;> simp [hψ, hx]
  have hψ1 : ∀ x, ψ x ≤ 1 := fun x => (abs_le.1 (hψb x)).2
  have hψv : ∀ x, ψ x * v0 x = max (v0 x) 0 := fun x => by
    by_cases hx : x ∈ A
    · have : 0 ≤ v0 x := hx
      simp [hψ, hx, max_eq_left this]
    · have : v0 x < 0 := not_le.1 hx
      simp [hψ, hx, max_eq_right this.le]
  have hone := vk.integral_weight_dt hT (ψ := fun _ => (1 : ℝ)) measurable_const (B := 1)
    (fun x => by simp)
  have hA1 := vk.integral_weight_dt hT hψm hψb
  have hvT' : ∀ x ∈ boxClosed a b, vk.val (T, x) = uT x := hvT k
  have hposI : Integrable (fun x => max (v0 x) 0) ν := (hv0i k).pos_part
  have hnegI0 : Integrable (fun x => max (-(v0 x)) 0) ν := (hv0i k).neg.pos_part
  have hbd : ∀ x, ‖ψ x‖ ≤ 1 := fun x => by simpa [Real.norm_eq_abs] using hψb x
  have hψuT : Integrable (fun x => ψ x * uT x) ν := by
    have := huTi.mul_bdd (c := 1) hψm.aestronglyMeasurable (Eventually.of_forall hbd)
    simpa [mul_comm] using this
  have hψDi : Integrable (fun z : SpaceTime (n + 1) => ψ z.2 * vk.dt z) μ := by
    have := (hdtI k).mul_bdd (c := 1) (hψm.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hbd z.2)
    simpa [mul_comm] using this
  -- (3) the positive part of `v_k(0)`
  have hP : ∫ x, max (v0 x) 0 ∂ν ≤ ∫ x, |uT x| ∂ν + Lk := by
    have e1 : ∫ z, ψ z.2 * vk.dt z ∂μ = ∫ x, ψ x * (uT x - v0 x) ∂ν := by
      rw [hA1]
      refine integral_congr_ae ?_
      filter_upwards [hTν] with x hx
      simp only [hvT' x hx, hv0]
    have e2 : ∫ x, ψ x * (uT x - v0 x) ∂ν = ∫ x, ψ x * uT x ∂ν - ∫ x, max (v0 x) 0 ∂ν := by
      have : ∀ x, ψ x * (uT x - v0 x) = ψ x * uT x - max (v0 x) 0 := fun x => by
        rw [mul_sub, hψv]
      simp only [this]
      rw [integral_sub hψuT hposI]
    have e3 : ∫ x, ψ x * uT x ∂ν ≤ ∫ x, |uT x| ∂ν := by
      refine integral_mono hψuT huTi.abs fun x => ?_
      calc ψ x * uT x ≤ ψ x * |uT x| := mul_le_mul_of_nonneg_left (le_abs_self _) (hψ0 x)
        _ ≤ |uT x| := mul_le_of_le_one_left (abs_nonneg _) (hψ1 x)
    have e4 : -(∫ z, ψ z.2 * vk.dt z ∂μ) ≤ Lk := by
      rw [← integral_neg]
      refine integral_mono hψDi.neg hnegI fun z => ?_
      have h0 := hψ0 z.2
      have h1 := hψ1 z.2
      have hm : -(vk.dt z) ≤ max (-(vk.dt z)) 0 := le_max_left _ _
      have hm0 : 0 ≤ max (-(vk.dt z)) 0 := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_left hm h0
      have h3 := mul_le_of_le_one_left hm0 h1
      change -(ψ z.2 * vk.dt z) ≤ _
      linarith
    linarith
  -- (4) the negative part of `v_k(0)`
  have hv0m0 : Integrable (fun x => v0 x * m0 x) ν :=
    (hv0i k).mul_bdd (c := Cd) hm0m (by
      filter_upwards [hm0b] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg ((inv_nonneg.2 hCd.le).trans hx.1)]
      exact hx.2)
  have hQ : ∫ x, max (-(v0 x)) 0 ∂ν ≤
      Cd * (Cd * ∫ x, max (v0 x) 0 ∂ν - ∫ x, v0 x * m0 x ∂ν) := by
    have h1 : ∫ x, max (-(v0 x)) 0 ∂ν ≤ ∫ x, Cd * (Cd * max (v0 x) 0 - v0 x * m0 x) ∂ν := by
      refine integral_mono_ae hnegI0 ((hposI.const_mul Cd).sub hv0m0 |>.const_mul Cd) ?_
      filter_upwards [hm0b] with x hx
      have hlo : 1 ≤ Cd * m0 x := by
        calc (1 : ℝ) = Cd * Cd⁻¹ := (mul_inv_cancel₀ hCd.ne').symm
          _ ≤ Cd * m0 x := mul_le_mul_of_nonneg_left hx.1 hCd.le
      have hhi := hx.2
      rcases le_total 0 (v0 x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith : -(v0 x) ≤ 0)]
        have : 0 ≤ v0 x * (Cd - m0 x) := mul_nonneg h (by linarith)
        nlinarith
      · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -(v0 x))]
        nlinarith
    rw [integral_const_mul, integral_sub (hposI.const_mul Cd) hv0m0, integral_const_mul] at h1
    exact h1
  -- (5) assembly
  have hv0abs : ∫ x, |v0 x| ∂ν = ∫ x, max (v0 x) 0 ∂ν + ∫ x, max (-(v0 x)) 0 ∂ν := by
    rw [← integral_add hposI hnegI0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change |v0 x| = max (v0 x) 0 + max (-(v0 x)) 0
    rcases le_total 0 (v0 x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith : -(v0 x) ≤ 0)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith : 0 ≤ -(v0 x))]; ring
  have hDint : ∫ z, vk.dt z ∂μ = ∫ x, uT x ∂ν - ∫ x, v0 x ∂ν := by
    have := hone
    simp only [one_mul] at this
    rw [this, ← integral_sub huTi (hv0i k)]
    refine integral_congr_ae ?_
    filter_upwards [hTν] with x hx
    simp only [hvT' x hx]
    rfl
  have hDabs : ∫ z, |vk.dt z| ∂μ = ∫ z, vk.dt z ∂μ + 2 * Lk := by
    rw [hLk, ← integral_const_mul, ← integral_add (hdtI k) (hnegI.const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change |vk.dt z| = vk.dt z + 2 * max (-(vk.dt z)) 0
    rcases le_total 0 (vk.dt z) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith : -(vk.dt z) ≤ 0)]; ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith : 0 ≤ -(vk.dt z))]; ring
  have hu1 : ∫ x, uT x ∂ν ≤ ∫ x, |uT x| ∂ν :=
    integral_mono huTi huTi.abs fun x => le_abs_self _
  have hu2 : -(∫ x, v0 x ∂ν) ≤ ∫ x, |v0 x| ∂ν := by
    rw [← integral_neg]
    exact integral_mono (hv0i k).neg (hv0i k).abs fun x => neg_le_abs _
  have hIk' := hIk k
  have hIk2 : -(BI) ≤ ∫ x, v0 x * m0 x ∂ν := by
    have := (abs_le.1 hIk').1
    exact this
  set P := ∫ x, max (v0 x) 0 ∂ν with hPdef
  set U := ∫ x, |uT x| ∂ν with hUdef
  set LB := (B0 + ∫ z, |α z| ∂μ) + C * μ.real univ with hLB
  have hP0 : 0 ≤ P := integral_nonneg fun x => le_max_right _ _
  have hPU : P ≤ U + LB := by linarith
  have hCd2 : 0 ≤ 1 + Cd * Cd := by positivity
  have h6 : P * (1 + Cd * Cd) ≤ (U + LB) * (1 + Cd * Cd) :=
    mul_le_mul_of_nonneg_right hPU hCd2
  have h7 : Cd * (Cd * P - ∫ x, v0 x * m0 x ∂ν) ≤ Cd * Cd * P + Cd * BI := by
    have := mul_le_mul_of_nonneg_left (show Cd * P - ∫ x, v0 x * m0 x ∂ν ≤ Cd * P + BI by
      linarith) hCd.le
    nlinarith
  have hfin : ∫ z, |vk.dt z| ∂μ ≤ U + (P + Cd * Cd * P + Cd * BI) + 2 * LB := by
    rw [hDabs, hDint]
    have : ∫ x, |v0 x| ∂ν ≤ P + (Cd * Cd * P + Cd * BI) := by
      rw [hv0abs]; linarith
    linarith
  calc ∫ z, |vk.dt z| ∂μ ≤ U + (P + Cd * Cd * P + Cd * BI) + 2 * LB := hfin
    _ ≤ _ := by nlinarith

end DtBound

end GomesRicciardiChallenge
end
