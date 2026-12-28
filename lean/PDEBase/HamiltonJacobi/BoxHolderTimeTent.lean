/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.BoxHolderTimePath

/-!
# The tent paths and the per-path estimate of the one-sided time estimate

PROVISIONAL AND UNREVIEWED (see `docs/proposals/GR-RELAX-2.md`). Continuation of
`BoxHolderTimePath.lean`, for `lem:holder` of Gomes–Ricciardi (`final_version.tex` 1676–1727,
after Cardaliaguet, *Long time average of first order mean field games and weak KAM theory*,
Lemma 3.3). For a parameter `σ` in a normed space `E` and `ϖ > 0`, the tent path leaving `x` at
time `s` and returning to it at time `t` is
`x_σ(τ) = x + h(τ) σ`, `h(τ) = min(τ - s, t - τ)^ϖ`.

## Main definitions and results

* `tentH`, `tentPath`, `tentVel`: the profile `h`, the path, and its velocity (the derivative at
  every `τ ∈ (s,t)`, the kink at the midpoint being a single point);
* `hasDerivAt_tentPath`, `norm_tentVel`: `x_σ'(τ) = ± ϖ h^{...}σ` and
  `‖x_σ'(τ)‖ = ϖ ‖σ‖ min(τ-s,t-τ)^{ϖ-1}`;
* `tent_path_bound`: **the per-path estimate**. If the subsolution inequality holds along the path
  (in the open time interval), `H(y,p) + p ξ ≥ -K (‖ξ‖^ρ + 1)` (the Young bound for the Lagrangian,
  `L(y, ξ) ≤ K (‖ξ‖^ρ + 1)`, `ρ = r'`) and `α` is continuous, then
  `v(s,x) ≤ v(t,x) + K ((t-s) + (ϖ‖σ‖)^ρ · 2 ((t-s)/2)^{e+1}/(e+1)) + ∫_s^t α(τ, x_σ(τ)) dτ`,
  `e = (ϖ - 1) ρ`. The kinetic term is a uniform bound in `σ` (so the average over the parameter
  set only concerns the term with `α`).

The parameter set is arbitrary: the only hypothesis is that the path stays in the set `V` where the
subsolution inequality holds.
-/

set_option autoImplicit false

open Set Filter MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

section Tent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The profile `h(τ) = min(τ - s, t - τ)^ϖ` of the tent path. -/
def tentH (ϖ s t τ : ℝ) : ℝ := (min (τ - s) (t - τ)) ^ ϖ

/-- The tent path `x_σ(τ) = x + h(τ) σ` (paper 1700). -/
def tentPath (ϖ s t : ℝ) (x σ : E) (τ : ℝ) : E := x + tentH ϖ s t τ • σ

/-- The velocity of the tent path, valid at every `τ ∈ (s,t)` (at the midpoint the path has a kink
and the value is a one-sided choice). -/
def tentVel (ϖ s t : ℝ) (σ : E) (τ : ℝ) : E :=
  if τ < (s + t) / 2 then (ϖ * (τ - s) ^ (ϖ - 1)) • σ else (-(ϖ * (t - τ) ^ (ϖ - 1))) • σ

theorem continuous_tentH {ϖ : ℝ} (hϖ : 0 < ϖ) (s t : ℝ) : Continuous (tentH ϖ s t) := by
  unfold tentH
  exact (Real.continuous_rpow_const hϖ.le).comp
    ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))

theorem continuous_tentPath {ϖ : ℝ} (hϖ : 0 < ϖ) (s t : ℝ) (x σ : E) :
    Continuous (tentPath ϖ s t x σ) :=
  continuous_const.add ((continuous_tentH hϖ s t).smul continuous_const)

theorem tentH_left {ϖ : ℝ} (hϖ : 0 < ϖ) {s t : ℝ} (hst : s ≤ t) : tentH ϖ s t s = 0 := by
  unfold tentH
  rw [sub_self, min_eq_left (sub_nonneg.2 hst), Real.zero_rpow hϖ.ne']

theorem tentH_right {ϖ : ℝ} (hϖ : 0 < ϖ) {s t : ℝ} (hst : s ≤ t) : tentH ϖ s t t = 0 := by
  unfold tentH
  rw [sub_self, min_eq_right (sub_nonneg.2 hst), Real.zero_rpow hϖ.ne']

theorem tentPath_left {ϖ : ℝ} (hϖ : 0 < ϖ) {s t : ℝ} (hst : s ≤ t) (x σ : E) :
    tentPath ϖ s t x σ s = x := by
  simp [tentPath, tentH_left hϖ hst]

theorem tentPath_right {ϖ : ℝ} (hϖ : 0 < ϖ) {s t : ℝ} (hst : s ≤ t) (x σ : E) :
    tentPath ϖ s t x σ t = x := by
  simp [tentPath, tentH_right hϖ hst]

theorem tentH_pos {ϖ s t τ : ℝ} (hτ : τ ∈ Ioo s t) : 0 < tentH ϖ s t τ :=
  Real.rpow_pos_of_pos (lt_min (sub_pos.2 hτ.1) (sub_pos.2 hτ.2)) ϖ

theorem tentH_nonneg {ϖ s t τ : ℝ} (hτ : τ ∈ Icc s t) : 0 ≤ tentH ϖ s t τ :=
  Real.rpow_nonneg (le_min (sub_nonneg.2 hτ.1) (sub_nonneg.2 hτ.2)) ϖ

/-- `h(τ) ≤ (t - s)^ϖ` on `[s,t]` (for `ϖ > 0`). -/
theorem tentH_le {ϖ : ℝ} (hϖ : 0 < ϖ) {s t τ : ℝ} (hτ : τ ∈ Icc s t) :
    tentH ϖ s t τ ≤ (t - s) ^ ϖ := by
  unfold tentH
  exact Real.rpow_le_rpow (le_min (sub_nonneg.2 hτ.1) (sub_nonneg.2 hτ.2))
    ((min_le_left _ _).trans (by linarith [hτ.2])) hϖ.le

/-- The tent path has derivative `tentVel` at every `τ ∈ (s,t)` other than the midpoint. -/
theorem hasDerivAt_tentPath {ϖ : ℝ} {s t τ : ℝ} (x σ : E) (hτ : τ ∈ Ioo s t)
    (hm : τ ≠ (s + t) / 2) : HasDerivAt (tentPath ϖ s t x σ) (tentVel ϖ s t σ τ) τ := by
  have hs : 0 < τ - s := sub_pos.2 hτ.1
  have ht : 0 < t - τ := sub_pos.2 hτ.2
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · have hh : HasDerivAt (tentH ϖ s t) (ϖ * (τ - s) ^ (ϖ - 1)) τ := by
      have h1 : HasDerivAt (fun y : ℝ => (y - s) ^ ϖ) (ϖ * (τ - s) ^ (ϖ - 1)) τ := by
        have := ((hasDerivAt_id τ).sub_const s).rpow_const (p := ϖ) (Or.inl hs.ne')
        simpa [mul_comm] using this
      refine h1.congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun y : ℝ => (t - y) - (y - s)) τ := by fun_prop
      have : ∀ᶠ y in nhds τ, 0 < (t - y) - (y - s) := hc.eventually (lt_mem_nhds (by linarith))
      filter_upwards [this] with y hy
      simp only [tentH, min_eq_left (by linarith : y - s ≤ t - y)]
    have := (hasDerivAt_const τ x).add (hh.smul_const σ)
    simp only [tentVel, if_pos hlt, zero_add] at this ⊢
    exact this
  · have hh : HasDerivAt (tentH ϖ s t) (-(ϖ * (t - τ) ^ (ϖ - 1))) τ := by
      have h1 : HasDerivAt (fun y : ℝ => (t - y) ^ ϖ) (-(ϖ * (t - τ) ^ (ϖ - 1))) τ := by
        have := ((hasDerivAt_id τ).const_sub t).rpow_const (p := ϖ) (Or.inl ht.ne')
        simp only [id] at this
        convert this using 1
        ring
      refine h1.congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun y : ℝ => (y - s) - (t - y)) τ := by fun_prop
      have : ∀ᶠ y in nhds τ, 0 < (y - s) - (t - y) := hc.eventually (lt_mem_nhds (by linarith))
      filter_upwards [this] with y hy
      simp only [tentH, min_eq_right (by linarith : t - y ≤ y - s)]
    have := (hasDerivAt_const τ x).add (hh.smul_const σ)
    simp only [tentVel, if_neg (not_lt.2 hgt.le), zero_add] at this ⊢
    exact this

/-- On `(s,t)`, `‖x_σ'(τ)‖ = ϖ ‖σ‖ min(τ-s, t-τ)^{ϖ-1}`. -/
theorem norm_tentVel {ϖ : ℝ} (hϖ : 0 < ϖ) {s t τ : ℝ} (σ : E) (hτ : τ ∈ Ioo s t) :
    ‖tentVel ϖ s t σ τ‖ = ϖ * ‖σ‖ * (min (τ - s) (t - τ)) ^ (ϖ - 1) := by
  have hs : 0 < τ - s := sub_pos.2 hτ.1
  have ht : 0 < t - τ := sub_pos.2 hτ.2
  unfold tentVel
  split_ifs with h
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      min_eq_left (by linarith)]
    ring
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity),
      min_eq_right (by linarith)]
    ring

/-- `min(τ-s, t-τ)^e` is interval integrable for `-1 < e`. -/
theorem intervalIntegrable_tent_rpow {s t e : ℝ} (hst : s ≤ t) (he : -1 < e) :
    IntervalIntegrable (fun τ => (min (τ - s) (t - τ)) ^ e) volume s t := by
  set m : ℝ := (s + t) / 2 with hm
  have hsm : s ≤ m := by rw [hm]; linarith
  have hmt : m ≤ t := by rw [hm]; linarith
  have hpow : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => u ^ e) volume a b := fun a b =>
    intervalIntegral.intervalIntegrable_rpow' he
  have hI1 : IntervalIntegrable (fun τ => (min (τ - s) (t - τ)) ^ e) volume s m := by
    have hA : IntervalIntegrable (fun τ => (τ - s) ^ e) volume s m := by
      have := (hpow 0 (m - s)).comp_sub_right s
      simpa using this
    refine hA.congr fun τ hτ => ?_
    rw [uIoc_of_le hsm] at hτ
    rw [min_eq_left (by rw [hm] at hτ; linarith [hτ.2])]
  have hI2 : IntervalIntegrable (fun τ => (min (τ - s) (t - τ)) ^ e) volume m t := by
    have hA : IntervalIntegrable (fun τ => (t - τ) ^ e) volume m t := by
      have := (hpow 0 (t - m)).comp_sub_left t
      simpa using this.symm
    refine hA.congr fun τ hτ => ?_
    rw [uIoc_of_le hmt] at hτ
    rw [min_eq_right (by rw [hm] at hτ; linarith [hτ.1])]
  exact hI1.trans hI2

/-- The one-variable core of the path inequality, glued at the kink: if `g` is continuous on
`[s,t]`, has at every `τ ∈ (s,t)`, `τ ≠ m`, a derivative at least `-φ τ`, and `φ` is integrable,
then `g s ≤ g t + ∫_s^t φ`. (This is `tent_path_ge` with the Fenchel–Young inequality required only
at the points of the path, which is what is available when the growth of `H` holds on a subset.) -/
theorem scalar_tent_ge {g φ : ℝ → ℝ} {s m t : ℝ} (hsm : s ≤ m) (hmt : m ≤ t)
    (hcont : ContinuousOn g (Icc s t))
    (hdiff : ∀ τ ∈ Ioo s t, τ ≠ m → ∃ D, HasDerivAt g D τ ∧ -φ τ ≤ D)
    (hint : IntegrableOn φ (Icc s t)) :
    g s ≤ g t + ∫ τ in s..t, φ τ := by
  have half : ∀ {c d : ℝ}, c ≤ d → ContinuousOn g (Icc c d) → IntegrableOn φ (Icc c d) →
      (∀ τ ∈ Ioo c d, ∃ D, HasDerivAt g D τ ∧ -φ τ ≤ D) →
      g c ≤ g d + ∫ τ in c..d, φ τ := by
    intro c d hcd hc hi hd
    have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (a := c) (b := d)
      (g := fun τ => -g τ) (g' := fun τ => -deriv g τ) (φ := φ) hcd hc.neg ?_ hi ?_
    · linarith
    · intro τ hτ
      obtain ⟨D, hD, -⟩ := hd τ hτ
      have := hD.neg
      rw [← hD.deriv] at this
      exact this.hasDerivWithinAt
    · intro τ hτ
      obtain ⟨D, hD, hle⟩ := hd τ hτ
      simp only [hD.deriv]
      linarith
  have h1 := half hsm (hcont.mono (Icc_subset_Icc le_rfl hmt))
    (hint.mono_set (Icc_subset_Icc le_rfl hmt))
    (fun τ hτ => hdiff τ ⟨hτ.1, hτ.2.trans_le hmt⟩ hτ.2.ne)
  have h2 := half hmt (hcont.mono (Icc_subset_Icc hsm le_rfl))
    (hint.mono_set (Icc_subset_Icc hsm le_rfl))
    (fun τ hτ => hdiff τ ⟨hsm.trans_lt hτ.1, hτ.2⟩ hτ.1.ne')
  have hI1 : IntervalIntegrable φ volume s m :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsm).mpr
      (hint.mono_set (Icc_subset_Icc le_rfl hmt))
  have hI2 : IntervalIntegrable φ volume m t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hmt).mpr
      (hint.mono_set (Icc_subset_Icc hsm le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  linarith

/-- **The per-path estimate.** Let `V` be a set, `v` continuous on `[s,t] × V` and differentiable
on `(s,t) × V` with `-v_t + H(x,∇v) ≤ α` there, with `α` continuous. Assume the Young bound
`-K (‖ξ‖^ρ + 1) ≤ H(y,p) + p ξ` and `-1 < e := (ϖ-1) ρ`. If the tent path `x_σ` from `x` stays in
`V`, then
`v(s,x) ≤ v(t,x) + K ((t-s) + (ϖ‖σ‖)^ρ · 2 ((t-s)/2)^{e+1}/(e+1)) + ∫_s^t α(τ, x_σ(τ)) dτ`. -/
theorem tent_path_bound {H : E → (E →L[ℝ] ℝ) → ℝ} {K ρ ϖ : ℝ} (hϖ : 0 < ϖ)
    (hρ : 0 < ρ) (he : -1 < (ϖ - 1) * ρ)
    {V : Set E}
    (hFY : ∀ y ∈ V, ∀ (p : E →L[ℝ] ℝ) (ξ : E), -(K * (‖ξ‖ ^ ρ + 1)) ≤ H y p + p ξ)
    {v : ℝ × E → ℝ} {α : ℝ × E → ℝ} {s t : ℝ} (hst : s < t) {x σ : E}
    (hpath : ∀ τ ∈ Icc s t, tentPath ϖ s t x σ τ ∈ V)
    (hvc : ContinuousOn v (Icc s t ×ˢ V)) (hvd : ∀ z ∈ Ioo s t ×ˢ V, DifferentiableAt ℝ v z)
    (hHJ : ∀ z ∈ Ioo s t ×ˢ V, -(fderiv ℝ v z (1, 0)) +
      H z.2 ((fderiv ℝ v z).comp (ContinuousLinearMap.inr ℝ ℝ E)) ≤ α z)
    (hα : Continuous α) :
    v (s, x) ≤ v (t, x) + K * ((t - s) + (ϖ * ‖σ‖) ^ ρ *
        (2 * (((t - s) / 2) ^ ((ϖ - 1) * ρ + 1) / ((ϖ - 1) * ρ + 1)))) +
      ∫ τ in s..t, α (τ, tentPath ϖ s t x σ τ) := by
  set m : ℝ := (s + t) / 2 with hm
  have hsm : s ≤ m := by rw [hm]; linarith
  have hmt : m ≤ t := by rw [hm]; linarith
  set e : ℝ := (ϖ - 1) * ρ with he_def
  have hmem : ∀ τ ∈ Icc s t, (τ, tentPath ϖ s t x σ τ) ∈ Icc s t ×ˢ V :=
    fun τ hτ => ⟨hτ, hpath τ hτ⟩
  have hcurve : Continuous fun τ : ℝ => (τ, tentPath ϖ s t x σ τ) :=
    continuous_id.prodMk (continuous_tentPath hϖ s t x σ)
  have hcont : ContinuousOn (fun τ => v (τ, tentPath ϖ s t x σ τ)) (Icc s t) :=
    hvc.comp hcurve.continuousOn hmem
  have hαcont : Continuous fun τ => α (τ, tentPath ϖ s t x σ τ) := hα.comp hcurve
  -- the kinetic integrand
  set kin : ℝ → ℝ := fun τ => K * (‖tentVel ϖ s t σ τ‖ ^ ρ + 1) with hkin
  have hkin_eq : ∀ τ ∈ Ioo s t, kin τ = K * ((ϖ * ‖σ‖) ^ ρ * (min (τ - s) (t - τ)) ^ e + 1) := by
    intro τ hτ
    have hmin : 0 < min (τ - s) (t - τ) := lt_min (sub_pos.2 hτ.1) (sub_pos.2 hτ.2)
    simp only [hkin]
    rw [norm_tentVel hϖ σ hτ, Real.mul_rpow (by positivity) (Real.rpow_nonneg hmin.le _),
      ← Real.rpow_mul hmin.le]
  have hI : IntervalIntegrable (fun τ => (min (τ - s) (t - τ)) ^ e) volume s t :=
    intervalIntegrable_tent_rpow hst.le he
  have hIoo : IntegrableOn (fun τ => (min (τ - s) (t - τ)) ^ e) (Ioo s t) := by
    have := (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).1 hI
    exact this
  have hkinIoo : IntegrableOn kin (Ioo s t) := by
    have h2 : IntegrableOn (fun τ => K * ((ϖ * ‖σ‖) ^ ρ * (min (τ - s) (t - τ)) ^ e + 1))
        (Ioo s t) :=
      (((hIoo.const_mul _).add (integrableOn_const (by simp))).const_mul K)
    exact h2.congr_fun (fun τ hτ => (hkin_eq τ hτ).symm) measurableSet_Ioo
  have hintIcc : IntegrableOn (fun τ => kin τ + α (τ, tentPath ϖ s t x σ τ)) (Icc s t) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact hkinIoo.add (hαcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have key := scalar_tent_ge (g := fun τ => v (τ, tentPath ϖ s t x σ τ))
    (φ := fun τ => kin τ + α (τ, tentPath ϖ s t x σ τ)) hsm hmt hcont ?_ hintIcc
  · rw [tentPath_left hϖ hst.le, tentPath_right hϖ hst.le] at key
    have hsplit : ∫ τ in s..t, (kin τ + α (τ, tentPath ϖ s t x σ τ)) =
        (∫ τ in s..t, kin τ) + ∫ τ in s..t, α (τ, tentPath ϖ s t x σ τ) := by
      refine intervalIntegral.integral_add ?_ ?_
      · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).2 hkinIoo
      · exact hαcont.intervalIntegrable _ _
    rw [hsplit] at key
    have hkinint : ∫ τ in s..t, kin τ =
        K * ((ϖ * ‖σ‖) ^ ρ * (2 * (((t - s) / 2) ^ (e + 1) / (e + 1))) + (t - s)) := by
      have h1 : ∫ τ in s..t, kin τ =
          ∫ τ in s..t, K * ((ϖ * ‖σ‖) ^ ρ * (min (τ - s) (t - τ)) ^ e + 1) := by
        rw [intervalIntegral.integral_of_le hst.le, intervalIntegral.integral_of_le hst.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo (fun τ hτ => hkin_eq τ hτ)
      rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hI.const_mul _) (by simp), intervalIntegral.integral_const_mul,
        integral_rpow_tent hst.le he]
      simp
    rw [hkinint] at key
    linarith
  · intro τ hτ hτm
    have hV : tentPath ϖ s t x σ τ ∈ V := hpath τ ⟨hτ.1.le, hτ.2.le⟩
    have hz : (τ, tentPath ϖ s t x σ τ) ∈ Ioo s t ×ˢ V := ⟨hτ, hV⟩
    have hv := (hvd _ hz).hasFDerivAt
    have hx := hasDerivAt_tentPath (ϖ := ϖ) x σ hτ hτm
    have hD := hv.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk hx)
    refine ⟨fderiv ℝ v (τ, tentPath ϖ s t x σ τ) (1, tentVel ϖ s t σ τ), hD, ?_⟩
    have h1 := hFY _ hV
      ((fderiv ℝ v (τ, tentPath ϖ s t x σ τ)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (tentVel ϖ s t σ τ)
    have h2 : fderiv ℝ v (τ, tentPath ϖ s t x σ τ) (1, tentVel ϖ s t σ τ) =
        fderiv ℝ v (τ, tentPath ϖ s t x σ τ) (1, 0) +
          fderiv ℝ v (τ, tentPath ϖ s t x σ τ) (0, tentVel ϖ s t σ τ) := by
      rw [← map_add]; simp
    have h3 : ((fderiv ℝ v (τ, tentPath ϖ s t x σ τ)).comp (ContinuousLinearMap.inr ℝ ℝ E))
        (tentVel ϖ s t σ τ) = fderiv ℝ v (τ, tentPath ϖ s t x σ τ) (0, tentVel ϖ s t σ τ) := by
      simp
    rw [h3] at h1
    have h4 := hHJ _ hz
    simp only [id] at hD ⊢
    simp only [hkin]
    linarith

end Tent

end PDEBase.HamiltonJacobi

end
