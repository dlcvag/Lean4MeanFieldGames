/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.HeatBoundedDuhamel
import PDEBase.Parabolic.HeatDuhamelForcing
import PDEBase.Parabolic.ViscousHJLocalForcing

/-!
# Duhamel's integral with a forcing that blows up like `s^{-1/2}` at `s = 0`

PLAN of the packet `TRAN-VISCOUS-HJ-REGULARITY` (this is the first of its files; the plan is
repeated in `ViscousHJRegularity.lean`, where the main results are).

The library's Duhamel theory (`HeatDuhamelForcing.lean`) needs a forcing that is continuous and
bounded on all of `ℝⁿ × ℝ`.  The regularity theory for the linearized equation needs it for a
forcing `D_x g` that is known only on `s > 0`, where `‖D_x g(·, s)‖ ≤ a + b s^{-1/2}`: the second
space derivative of the solution is of this size near `s = 0` when the datum has only one
derivative.  This file extends the first-derivative part of the library's theory to such
forcings, with the same proofs (differentiation and continuity under the integral sign of
`v(x, t) = t ∫₀¹ S(ε t u) h(·, t (1 - u)) (x) du`) and a dominating function in which the
singularity `(1 - u)^{-1/2}` joins the singularity `u^{-1/2}` of the heat kernel's gradient.

## Main declarations

* `IsSingularForcing h a b`: `h` is continuous on `ℝⁿ × (0, ∞)` and
  `‖h (y, s)‖ ≤ a + b s^{-1/2}` there.
* `hasFDerivAt_heatDuhamel_sing`: `x ↦ heatDuhamelBounded ε h x t` has the derivative
  `heatDuhamelBoundedGrad ε h x t`, for every `t > 0`.
* `norm_heatDuhamel_sing_le`, `norm_heatDuhamelBoundedGrad_sing_le`: the bounds
  `|v| ≤ a t + 2 b √t` and `‖Dv‖ ≤ 4 c₁ (a √(t/ε) + 2 b ε^{-1/2})`, `c₁ = 2^{n/2}`.
* `continuousAt_heatDuhamel_sing`, `continuousAt_heatDuhamelBoundedGrad_sing`: joint continuity
  of `v` and `Dv` on `ℝⁿ × (0, ∞)`.
* `heatDuhamelBoundedGrad_apply_sing`: `D v e = ∫ S (D_x h e)` when `h(·, s)` is `C¹`.

Nothing here is in the book: it is the standard weakly singular Duhamel estimate behind the
`C^{2+α}` theory, in the form needed for the library's sup-norm scale.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace Interval

noncomputable section

namespace PDEBase.Parabolic

section Elementary

/-- `a + b s^{-1/2}`, the size of a forcing near `s = 0`. -/
def singBound (a b s : ℝ) : ℝ := a + b * s ^ (-(1 / 2 : ℝ))

theorem singBound_mono {a b s₁ s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs₁ : 0 < s₁) (h : s₁ ≤ s) :
    singBound a b s ≤ singBound a b s₁ := by
  unfold singBound
  have : s ^ (-(1 / 2 : ℝ)) ≤ s₁ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hs₁ h (by norm_num)
  nlinarith

theorem singBound_nonneg {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    0 ≤ singBound a b s := by
  unfold singBound
  have : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs _
  positivity

/-- A.e. in `u ∈ (0, 1]`: it suffices to know a property on `(0, 1)`. -/
theorem ae_uIoc_of_Ioo {P : ℝ → Prop} (h : ∀ u ∈ Ioo (0 : ℝ) 1, P u) :
    ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ι (0 : ℝ) 1 → P u := by
  filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with u hu hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  exact h u ⟨hmem.1, lt_of_le_of_ne hmem.2 (fun h1 => hu (by simp [h1]))⟩

theorem ae_Ioc_of_Ioo {P : ℝ → Prop} (h : ∀ u ∈ Ioo (0 : ℝ) 1, P u) :
    ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioc (0 : ℝ) 1 → P u := by
  filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with u hu hmem
  exact h u ⟨hmem.1, lt_of_le_of_ne hmem.2 (fun h1 => hu (by simp [h1]))⟩

theorem aesm_uIoc_of_Ioo {W : Type*} [NormedAddCommGroup W] {f : ℝ → W}
    (hf : ContinuousOn f (Ioo 0 1)) :
    AEStronglyMeasurable f (volume.restrict (Ι (0 : ℝ) 1)) := by
  rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact hf.aestronglyMeasurable measurableSet_Ioo

theorem intervalIntegrable_of_Ioo {W : Type*} [NormedAddCommGroup W] {f : ℝ → W} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) (hf : ContinuousOn f (Ioo 0 1))
    (hfg : ∀ u ∈ Ioo (0 : ℝ) 1, ‖f u‖ ≤ g u) : IntervalIntegrable f volume 0 1 := by
  refine hg.mono_fun' (aesm_uIoc_of_Ioo hf) ?_
  exact (ae_restrict_iff' measurableSet_uIoc).mpr (ae_uIoc_of_Ioo hfg)

theorem intervalIntegrable_rpow_neg' (α : ℝ) (hα : α < 1) :
    IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)

theorem intervalIntegrable_one_sub_rpow :
    IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ))
    (by norm_num)).comp_sub_left 1
  simpa using this.symm

theorem half_le_rpow_neg_le {x r : ℝ} (hx : 1 / 2 ≤ x) (hr1 : r ≤ 1) (hr0 : 0 ≤ r) :
    x ^ (-r) ≤ 2 := by
  calc x ^ (-r) ≤ (1 / 2 : ℝ) ^ (-r) := Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)
    _ = 2 ^ r := by
        rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
    _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1
    _ = 2 := Real.rpow_one 2

/-- The product of the singularities at the two ends of `(0, 1)` is dominated by their sum. -/
theorem rpow_mul_rpow_le {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u ^ (-α) * (1 - u) ^ (-(1 / 2 : ℝ)) ≤ 2 * (u ^ (-α) + (1 - u) ^ (-(1 / 2 : ℝ))) := by
  have hX : 0 ≤ u ^ (-α) := Real.rpow_nonneg hu.1.le _
  have hY : 0 ≤ (1 - u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hu.2]) _
  rcases le_total u (1 / 2) with h | h
  · have : (1 - u) ^ (-(1 / 2 : ℝ)) ≤ 2 :=
      half_le_rpow_neg_le (by linarith) (by norm_num) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this hX]
  · have : u ^ (-α) ≤ 2 := half_le_rpow_neg_le h (by linarith) hα0
    nlinarith [mul_le_mul_of_nonneg_right this hY]

/-- The scaled dominating function: `(a + b (t (1-u))^{-1/2}) (c (ε t u)^{-α})` is at most
`K (u^{-α} + (1-u)^{-1/2})` with `K = c (ε t)^{-α} (a + 2 b t^{-1/2})`. -/
theorem bd_le_dom {a b c ε t α u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) (hε : 0 < ε) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (a + b * (t * (1 - u)) ^ (-(1 / 2 : ℝ))) * (c * (ε * (t * u)) ^ (-α)) ≤
      (c * (ε * t) ^ (-α) * (a + 2 * b * t ^ (-(1 / 2 : ℝ)))) *
        (u ^ (-α) + (1 - u) ^ (-(1 / 2 : ℝ))) := by
  have hεt : 0 < ε * t := mul_pos hε ht
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hX : 0 ≤ u ^ (-α) := Real.rpow_nonneg hu.1.le _
  have hY : 0 ≤ (1 - u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hu1.le _
  have hT : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.le _
  have hE : 0 ≤ (ε * t) ^ (-α) := Real.rpow_nonneg hεt.le _
  have e1 : (t * (1 - u)) ^ (-(1 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ)) :=
    Real.mul_rpow ht.le hu1.le
  have e2 : (ε * (t * u)) ^ (-α) = (ε * t) ^ (-α) * u ^ (-α) := by
    rw [← mul_assoc, Real.mul_rpow hεt.le hu.1.le]
  have hXY := rpow_mul_rpow_le hα0 hα hu
  rw [e1, e2]
  set X := u ^ (-α)
  set Y := (1 - u) ^ (-(1 / 2 : ℝ))
  set T' := t ^ (-(1 / 2 : ℝ))
  set E := (ε * t) ^ (-α)
  have key : a * X + b * T' * (X * Y) ≤ (a + 2 * b * T') * (X + Y) := by
    nlinarith [mul_le_mul_of_nonneg_left hXY (mul_nonneg hb hT), mul_nonneg ha hY,
      mul_nonneg (mul_nonneg hb hT) hY, mul_nonneg (mul_nonneg hb hT) hX]
  have eq1 : (a + b * (T' * Y)) * (c * (E * X)) = c * E * (a * X + b * T' * (X * Y)) := by ring
  rw [eq1]
  calc c * E * (a * X + b * T' * (X * Y)) ≤ c * E * ((a + 2 * b * T') * (X + Y)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- The dominating function of the scaled Duhamel integrals is integrable. -/
theorem intervalIntegrable_bd {a b c ε t α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) (hε : 0 < ε) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) :
    IntervalIntegrable (fun u : ℝ =>
      (a + b * (t * (1 - u)) ^ (-(1 / 2 : ℝ))) * (c * (ε * (t * u)) ^ (-α))) volume 0 1 := by
  have hεt : 0 < ε * t := mul_pos hε ht
  set K : ℝ := c * (ε * t) ^ (-α) * (a + 2 * b * t ^ (-(1 / 2 : ℝ))) with hK
  have hdom : IntervalIntegrable (fun u : ℝ =>
      K * (u ^ (-α) + (1 - u) ^ (-(1 / 2 : ℝ)))) volume 0 1 :=
    ((intervalIntegrable_rpow_neg' α (by linarith)).add intervalIntegrable_one_sub_rpow).const_mul K
  refine intervalIntegrable_of_Ioo hdom ?_ ?_
  · intro u hu
    have h1 : t * (1 - u) ≠ 0 := (mul_pos ht (by linarith [hu.2])).ne'
    have h2 : ε * (t * u) ≠ 0 := (mul_pos hε (mul_pos ht hu.1)).ne'
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul ?_ ?_
    · exact continuousAt_const.add (continuousAt_const.mul
        (ContinuousAt.rpow_const (by fun_prop) (Or.inl h1)))
    · exact continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inl h2))
  · intro u hu
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hnn : 0 ≤ (a + b * (t * (1 - u)) ^ (-(1 / 2 : ℝ))) * (c * (ε * (t * u)) ^ (-α)) := by
      have : 0 ≤ (t * (1 - u)) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
      have : 0 ≤ (ε * (t * u)) ^ (-α) := Real.rpow_nonneg (by have := hu.1; positivity) _
      positivity
    rw [Real.norm_of_nonneg hnn]
    exact bd_le_dom ha hb hc ht hε hα0 hα hu

end Elementary

section Forcing

variable {n : ℕ}

/-- The hypotheses on a forcing that may blow up like `s^{-1/2}` as `s → 0`: continuous on
`ℝⁿ × (0, ∞)`, with `‖h (y, s)‖ ≤ a + b s^{-1/2}` for `s > 0`. -/
structure IsSingularForcing (h : Eucl n × ℝ → ℝ) (a b : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  cont : ContinuousOn h (univ ×ˢ Ioi 0)
  bound : ∀ y s, 0 < s → ‖h (y, s)‖ ≤ singBound a b s

variable {h : Eucl n × ℝ → ℝ} {a b : ℝ}

theorem IsSingularForcing.slice_cont (hh : IsSingularForcing h a b) {s : ℝ} (hs : 0 < s) :
    Continuous (fun y : Eucl n => h (y, s)) :=
  hh.cont.comp_continuous (continuous_id.prodMk continuous_const) (fun y => ⟨trivial, hs⟩)

theorem IsSingularForcing.sub {h₂ : Eucl n × ℝ → ℝ} {a₂ b₂ : ℝ} (hh : IsSingularForcing h a b)
    (hh₂ : IsSingularForcing h₂ a₂ b₂) :
    IsSingularForcing (fun p => h p - h₂ p) (a + a₂) (b + b₂) where
  a_nonneg := add_nonneg hh.a_nonneg hh₂.a_nonneg
  b_nonneg := add_nonneg hh.b_nonneg hh₂.b_nonneg
  cont := hh.cont.sub hh₂.cont
  bound y s hs := by
    refine (norm_sub_le _ _).trans ?_
    have := add_le_add (hh.bound y s hs) (hh₂.bound y s hs)
    refine this.trans (le_of_eq ?_)
    unfold singBound
    ring

/-- Slice bound for the semigroup. -/
theorem IsSingularForcing.norm_heatCauchy_le (hh : IsSingularForcing h a b) (x : Eucl n)
    {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) :
    ‖heatCauchy (fun y => h (y, s)) x θ‖ ≤ singBound a b s :=
  heatCauchy_norm_le (hh.slice_cont hs) (fun y => hh.bound y s hs) x hθ

/-- Slice bound for the gradient of the semigroup. -/
theorem IsSingularForcing.norm_fderiv_heatCauchy_le (hh : IsSingularForcing h a b) (x : Eucl n)
    {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) :
    DifferentiableAt ℝ (fun z => heatCauchy (fun y => h (y, s)) z θ) x ∧
    ‖fderiv ℝ (fun z => heatCauchy (fun y => h (y, s)) z θ) x‖ ≤
      singBound a b s * (2 ^ ((n : ℝ) / 2) * θ ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨hd, hn⟩ := heatCauchy_fderiv_norm_le (hh.slice_cont hs) (fun y => hh.bound y s hs) x hθ
  refine ⟨hd, hn.trans (le_of_eq ?_)⟩
  rw [← sqrt_inv_eq_rpow hθ]
  rw [div_eq_mul_inv]
  ring

/-- Joint continuity of `(x, s, θ) ↦ S_θ h(·, s) (x)` at points with `s, θ > 0`. -/
theorem IsSingularForcing.continuousAt_heatCauchy (hh : IsSingularForcing h a b)
    {q : Eucl n × ℝ × ℝ} (hs : 0 < q.2.1) (hθ : 0 < q.2.2) :
    ContinuousAt (fun q : Eucl n × ℝ × ℝ => heatCauchy (fun y => h (y, q.2.1)) q.1 q.2.2) q := by
  set δ : ℝ := q.2.1 / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hcont : Continuous (fun p : Eucl n × ℝ => h (p.1, max p.2 δ)) :=
    hh.cont.comp_continuous (continuous_fst.prodMk (continuous_snd.max continuous_const))
      (fun p => ⟨trivial, lt_max_of_lt_right hδ⟩)
  have hbd : ∀ p : Eucl n × ℝ, ‖h (p.1, max p.2 δ)‖ ≤ singBound a b δ := fun p =>
    (hh.bound p.1 (max p.2 δ) (lt_max_of_lt_right hδ)).trans
      (singBound_mono hh.a_nonneg hh.b_nonneg hδ (le_max_right _ _))
  have hopen : IsOpen {q : Eucl n × ℝ × ℝ | 0 < q.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hat := (continuousOn_heatCauchy_joint hcont hbd).continuousAt (hopen.mem_nhds hθ)
  have hev : ∀ᶠ q' : Eucl n × ℝ × ℝ in 𝓝 q, δ < q'.2.1 :=
    continuousAt_const.eventually_lt (continuous_fst.comp continuous_snd).continuousAt (by
      rw [hδdef]; linarith)
  refine hat.congr ?_
  filter_upwards [hev] with q' hq'
  show heatCauchy (fun y => h (y, max q'.2.1 δ)) q'.1 q'.2.2 =
    heatCauchy (fun y => h (y, q'.2.1)) q'.1 q'.2.2
  rw [max_eq_left hq'.le]

/-- Joint continuity of `(x, s, θ) ↦ D S_θ h(·, s) (x)` at points with `s, θ > 0`. -/
theorem IsSingularForcing.continuousAt_fderiv_heatCauchy (hh : IsSingularForcing h a b)
    {q : Eucl n × ℝ × ℝ} (hs : 0 < q.2.1) (hθ : 0 < q.2.2) :
    ContinuousAt (fun q : Eucl n × ℝ × ℝ =>
      fderiv ℝ (fun z => heatCauchy (fun y => h (y, q.2.1)) z q.2.2) q.1) q := by
  set δ : ℝ := q.2.1 / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hcont : Continuous (fun p : Eucl n × ℝ => h (p.1, max p.2 δ)) :=
    hh.cont.comp_continuous (continuous_fst.prodMk (continuous_snd.max continuous_const))
      (fun p => ⟨trivial, lt_max_of_lt_right hδ⟩)
  have hbd : ∀ p : Eucl n × ℝ, ‖h (p.1, max p.2 δ)‖ ≤ singBound a b δ := fun p =>
    (hh.bound p.1 (max p.2 δ) (lt_max_of_lt_right hδ)).trans
      (singBound_mono hh.a_nonneg hh.b_nonneg hδ (le_max_right _ _))
  have hopen : IsOpen {q : Eucl n × ℝ × ℝ | 0 < q.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hat := (continuousOn_fderiv_heatCauchy_joint hcont hbd).continuousAt (hopen.mem_nhds hθ)
  have hev : ∀ᶠ q' : Eucl n × ℝ × ℝ in 𝓝 q, δ < q'.2.1 :=
    continuousAt_const.eventually_lt (continuous_fst.comp continuous_snd).continuousAt (by
      rw [hδdef]; linarith)
  refine hat.congr ?_
  filter_upwards [hev] with q' hq'
  show fderiv ℝ (fun z => heatCauchy (fun y => h (y, max q'.2.1 δ)) z q'.2.2) q'.1 =
    fderiv ℝ (fun z => heatCauchy (fun y => h (y, q'.2.1)) z q'.2.2) q'.1
  rw [max_eq_left hq'.le]

end Forcing

section ScaledIntegral

variable {n : ℕ}

/-- Continuity of `u ↦ Q (z, t (1 - u), ε (t u))` on `(0, 1)`. -/
theorem continuousOn_Ioo_of_joint {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : Eucl n × ℝ × ℝ → W}
    (hQc : ∀ q : Eucl n × ℝ × ℝ, 0 < q.2.1 → 0 < q.2.2 → ContinuousAt Q q)
    (z : Eucl n) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ContinuousOn (fun u : ℝ => Q (z, t * (1 - u), ε * (t * u))) (Ioo 0 1) := by
  intro u hu
  have h1 : 0 < t * (1 - u) := mul_pos ht (by linarith [hu.2])
  have h2 : 0 < ε * (t * u) := mul_pos hε (mul_pos ht hu.1)
  have := (hQc (z, t * (1 - u), ε * (t * u)) h1 h2).comp (f := fun u : ℝ =>
    (z, t * (1 - u), ε * (t * u))) (by fun_prop)
  exact this.continuousWithinAt

/-- Continuity of `p = (x, t) ↦ ∫₀¹ Q (x, t (1 - u), ε t u) du` at `t > 0`, when `Q` is continuous
for `s, θ > 0` and `‖Q (x, s, θ)‖ ≤ (a + b s^{-1/2}) (c θ^{-α})`, `0 ≤ α ≤ 1/2`. -/
theorem continuousAt_scaled_integral_sing {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : Eucl n × ℝ × ℝ → W}
    (hQc : ∀ q : Eucl n × ℝ × ℝ, 0 < q.2.1 → 0 < q.2.2 → ContinuousAt Q q)
    {a b c α ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hε : 0 < ε)
    (hQb : ∀ q : Eucl n × ℝ × ℝ, 0 < q.2.1 → 0 < q.2.2 →
      ‖Q q‖ ≤ (a + b * q.2.1 ^ (-(1 / 2 : ℝ))) * (c * q.2.2 ^ (-α)))
    {p₀ : Eucl n × ℝ} (hp₀ : 0 < p₀.2) :
    ContinuousAt (fun p : Eucl n × ℝ =>
      ∫ u in (0 : ℝ)..1, Q (p.1, p.2 * (1 - u), ε * (p.2 * u))) p₀ := by
  have hpos : ∀ᶠ p in 𝓝 p₀, p₀.2 / 2 < p.2 :=
    continuousAt_const.eventually_lt continuous_snd.continuousAt (by linarith)
  have ht₁ : 0 < p₀.2 / 2 := by positivity
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun u => (a + b * (p₀.2 / 2 * (1 - u)) ^ (-(1 / 2 : ℝ))) *
      (c * (ε * (p₀.2 / 2 * u)) ^ (-α))) ?_ ?_ ?_ ?_
  · filter_upwards [hpos] with p hp
    exact aesm_uIoc_of_Ioo (continuousOn_Ioo_of_joint hQc p.1 (by linarith) hε)
  · filter_upwards [hpos] with p hp
    refine ae_uIoc_of_Ioo (fun u hu => ?_)
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hs : 0 < p.2 * (1 - u) := mul_pos (by linarith) hu1
    have hθ : 0 < ε * (p.2 * u) := mul_pos hε (mul_pos (by linarith) hu.1)
    refine (hQb _ hs hθ).trans ?_
    have hs₁ : 0 < p₀.2 / 2 * (1 - u) := mul_pos ht₁ hu1
    have hθ₁ : 0 < ε * (p₀.2 / 2 * u) := mul_pos hε (mul_pos ht₁ hu.1)
    have hu0 : 0 ≤ u := hu.1.le
    have e1 : (p.2 * (1 - u)) ^ (-(1 / 2 : ℝ)) ≤ (p₀.2 / 2 * (1 - u)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hs₁ (by gcongr) (by norm_num)
    have e2 : (ε * (p.2 * u)) ^ (-α) ≤ (ε * (p₀.2 / 2 * u)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hθ₁ (by gcongr) (by linarith)
    have h1 : 0 ≤ a + b * (p.2 * (1 - u)) ^ (-(1 / 2 : ℝ)) := by
      have := Real.rpow_nonneg hs.le (-(1 / 2 : ℝ)); positivity
    have h2 : 0 ≤ c * (ε * (p₀.2 / 2 * u)) ^ (-α) := by
      have := Real.rpow_nonneg hθ₁.le (-α); positivity
    refine mul_le_mul ?_ ?_ (by
      have := Real.rpow_nonneg hθ.le (-α); positivity) (by
      have := Real.rpow_nonneg hs₁.le (-(1 / 2 : ℝ)); positivity)
    · nlinarith
    · exact mul_le_mul_of_nonneg_left e2 hc
  · exact intervalIntegrable_bd ha hb hc ht₁ hε hα0 hα
  · refine ae_uIoc_of_Ioo (fun u hu => ?_)
    have h1 : 0 < p₀.2 * (1 - u) := mul_pos hp₀ (by linarith [hu.2])
    have h2 : 0 < ε * (p₀.2 * u) := mul_pos hε (mul_pos hp₀ hu.1)
    exact (hQc (p₀.1, p₀.2 * (1 - u), ε * (p₀.2 * u)) h1 h2).comp (f := fun p : Eucl n × ℝ =>
      (p.1, p.2 * (1 - u), ε * (p.2 * u))) (by fun_prop)

end ScaledIntegral

section Duhamel

variable {n : ℕ} {ε : ℝ} {h : Eucl n × ℝ → ℝ} {a b : ℝ}

/-- `h`'s Duhamel integrand at a point of the open cube, as a function of `(x, s, θ)`. -/
theorem IsSingularForcing.intervalIntegrable_value (hε : 0 < ε) (hh : IsSingularForcing h a b)
    (x : Eucl n) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun u : ℝ =>
      heatCauchy (fun y => h (y, t * (1 - u))) x (ε * (t * u))) volume 0 1 := by
  have hbd := intervalIntegrable_bd (a := a) (b := b) (c := 1) (ε := ε) (t := t) (α := 0)
    hh.a_nonneg hh.b_nonneg zero_le_one ht hε le_rfl (by norm_num)
  refine intervalIntegrable_of_Ioo hbd ?_ (fun u hu => ?_)
  · exact continuousOn_Ioo_of_joint (fun q hs hθ => hh.continuousAt_heatCauchy hs hθ) x ht hε
  · have hs : 0 < t * (1 - u) := mul_pos ht (by linarith [hu.2])
    have hθ : 0 < ε * (t * u) := mul_pos hε (mul_pos ht hu.1)
    refine (hh.norm_heatCauchy_le x hs hθ).trans (le_of_eq ?_)
    simp [singBound]

theorem IsSingularForcing.intervalIntegrable_grad (hε : 0 < ε) (hh : IsSingularForcing h a b)
    (x : Eucl n) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun u : ℝ =>
      fderiv ℝ (fun z => heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u))) x)
      volume 0 1 := by
  have hbd := intervalIntegrable_bd (a := a) (b := b) (c := 2 ^ ((n : ℝ) / 2)) (ε := ε) (t := t)
    (α := 1 / 2) hh.a_nonneg hh.b_nonneg (by positivity) ht hε (by norm_num) le_rfl
  refine intervalIntegrable_of_Ioo hbd ?_ (fun u hu => ?_)
  · exact continuousOn_Ioo_of_joint (fun q hs hθ => hh.continuousAt_fderiv_heatCauchy hs hθ)
      x ht hε
  · have hs : 0 < t * (1 - u) := mul_pos ht (by linarith [hu.2])
    have hθ : 0 < ε * (t * u) := mul_pos hε (mul_pos ht hu.1)
    exact (hh.norm_fderiv_heatCauchy_le x hs hθ).2

/-- **The derivative of the Duhamel integral** of a forcing that blows up like `s^{-1/2}`. -/
theorem hasFDerivAt_heatDuhamel_sing (hε : 0 < ε) (hh : IsSingularForcing h a b) (x₀ : Eucl n)
    {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fun z => heatDuhamelBounded ε h z t) (heatDuhamelBoundedGrad ε h x₀ t) x₀ := by
  have hfun : (fun z => heatDuhamelBounded ε h z t) =
      fun z => t * ∫ u in (0 : ℝ)..1, heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u)) :=
    funext fun z => heatDuhamelBounded_eq ε h z t
  rw [hfun]
  have hdom := intervalIntegrable_bd (a := a) (b := b) (c := 2 ^ ((n : ℝ) / 2)) (ε := ε) (t := t)
    (α := 1 / 2) hh.a_nonneg hh.b_nonneg (by positivity) ht hε (by norm_num) le_rfl
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (a := 0) (b := 1) (s := univ)
    (F := fun z u => heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u)))
    (F' := fun z u => fderiv ℝ (fun w => heatCauchy (fun y => h (y, t * (1 - u))) w
      (ε * (t * u))) z)
    (x₀ := x₀) (bound := fun u => (a + b * (t * (1 - u)) ^ (-(1 / 2 : ℝ))) *
      (2 ^ ((n : ℝ) / 2) * (ε * (t * u)) ^ (-(1 / 2 : ℝ)))) Filter.univ_mem ?_ ?_ ?_ ?_ hdom
    ?_).const_mul t
  · refine Eventually.of_forall fun z => ?_
    exact aesm_uIoc_of_Ioo (continuousOn_Ioo_of_joint
      (fun q hs hθ => hh.continuousAt_heatCauchy hs hθ) z ht hε)
  · exact hh.intervalIntegrable_value hε x₀ ht
  · exact aesm_uIoc_of_Ioo (continuousOn_Ioo_of_joint
      (fun q hs hθ => hh.continuousAt_fderiv_heatCauchy hs hθ) x₀ ht hε)
  · refine ae_uIoc_of_Ioo (fun u hu z _ => ?_)
    have hs : 0 < t * (1 - u) := mul_pos ht (by linarith [hu.2])
    have hθ : 0 < ε * (t * u) := mul_pos hε (mul_pos ht hu.1)
    exact (hh.norm_fderiv_heatCauchy_le z hs hθ).2
  · refine ae_uIoc_of_Ioo (fun u hu z _ => ?_)
    have hs : 0 < t * (1 - u) := mul_pos ht (by linarith [hu.2])
    have hθ : 0 < ε * (t * u) := mul_pos hε (mul_pos ht hu.1)
    exact (hh.norm_fderiv_heatCauchy_le z hs hθ).1.hasFDerivAt

/-- `‖v(x, t)‖ ≤ a t + 2 b √t`, directly from the definition. -/
theorem norm_heatDuhamel_sing_le (hε : 0 < ε) (hh : IsSingularForcing h a b) (x : Eucl n)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖heatDuhamelBounded ε h x t‖ ≤ a * t + 2 * b * √t := by
  unfold heatDuhamelBounded
  have hint : IntervalIntegrable (fun s : ℝ => a + b * s ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegrable_const.add ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (r := -(1 / 2 : ℝ)) (by norm_num)).const_mul b)
  have hle := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := t)
    (μ := volume)
    (f := fun s : ℝ => heatCauchy (fun y => h (y, s)) x (ε * (t - s)))
    (g := fun s : ℝ => a + b * s ^ (-(1 / 2 : ℝ))) ht (by
      filter_upwards [(Set.countable_singleton t).ae_notMem volume] with s hs hs0
      have hst : s < t := lt_of_le_of_ne hs0.2 (fun h1 => hs (by simp [h1]))
      have hθ : 0 < ε * (t - s) := mul_pos hε (by linarith)
      exact hh.norm_heatCauchy_le x hs0.1 hθ) hint
  have hv : ∫ s in (0 : ℝ)..t, (a + b * s ^ (-(1 / 2 : ℝ))) = a * t + 2 * b * √t := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := -(1 / 2 : ℝ))
        (by norm_num)).const_mul b), intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num))]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
      ← Real.sqrt_eq_rpow]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rw [hv] at hle
  exact hle

/-- `‖D v(x, t)‖ ≤ 4 c₁ (a √(t/ε) + 2 b ε^{-1/2})` with `c₁ = 2^{n/2}`. -/
theorem norm_heatDuhamelBoundedGrad_sing_le (hε : 0 < ε) (hh : IsSingularForcing h a b)
    (x : Eucl n) {t : ℝ} (ht : 0 < t) :
    ‖heatDuhamelBoundedGrad ε h x t‖ ≤
      4 * 2 ^ ((n : ℝ) / 2) * (√(t / ε) * a + 2 * b * ε ^ (-(1 / 2 : ℝ))) := by
  have hεt : 0 < ε * t := mul_pos hε ht
  set c₁ : ℝ := 2 ^ ((n : ℝ) / 2) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set K : ℝ := c₁ * (ε * t) ^ (-(1 / 2 : ℝ)) * (a + 2 * b * t ^ (-(1 / 2 : ℝ))) with hK
  have hdom : IntervalIntegrable (fun u : ℝ =>
      K * (u ^ (-(1 / 2 : ℝ)) + (1 - u) ^ (-(1 / 2 : ℝ)))) volume 0 1 :=
    ((intervalIntegrable_rpow_neg' (1 / 2) (by norm_num)).add
      intervalIntegrable_one_sub_rpow).const_mul K
  have hle := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1)
    (μ := volume)
    (f := fun u : ℝ =>
      fderiv ℝ (fun z => heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u))) x)
    (g := fun u : ℝ => K * (u ^ (-(1 / 2 : ℝ)) + (1 - u) ^ (-(1 / 2 : ℝ)))) zero_le_one
    (ae_Ioc_of_Ioo (fun u hu => by
      have hs : 0 < t * (1 - u) := mul_pos ht (by linarith [hu.2])
      have hθ : 0 < ε * (t * u) := mul_pos hε (mul_pos ht hu.1)
      exact (hh.norm_fderiv_heatCauchy_le x hs hθ).2.trans
        (bd_le_dom hh.a_nonneg hh.b_nonneg hc₁0 ht hε (by norm_num) le_rfl hu))) hdom
  have hint : ∫ u in (0 : ℝ)..1, K * (u ^ (-(1 / 2 : ℝ)) + (1 - u) ^ (-(1 / 2 : ℝ))) = K * 4 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_rpow_neg' (1 / 2) (by norm_num))
        intervalIntegrable_one_sub_rpow, integral_rpow_neg_half]
    have : ∫ u in (0 : ℝ)..1, (1 - u) ^ (-(1 / 2 : ℝ)) = 2 := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) (a := 0) (b := 1) 1
      simp only [sub_self, sub_zero] at h
      rw [h, integral_rpow_neg_half]
    rw [this]; norm_num
  unfold heatDuhamelBoundedGrad
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  have h1 : t * ‖∫ u in (0 : ℝ)..1,
      fderiv ℝ (fun z => heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u))) x‖ ≤
      t * (K * 4) := by
    rw [← hint]; exact mul_le_mul_of_nonneg_left hle ht.le
  refine h1.trans (le_of_eq ?_)
  have e1 : t * (ε * t) ^ (-(1 / 2 : ℝ)) = √(t / ε) := t_mul_inv_sqrt hε ht
  have e2 : t * (ε * t) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) = ε ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow hε.le ht.le]
    have : t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
      rw [← Real.rpow_add ht, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    calc t * (ε ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) * t ^ (-(1 / 2 : ℝ))
        = ε ^ (-(1 / 2 : ℝ)) * (t * (t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)))) := by ring
      _ = ε ^ (-(1 / 2 : ℝ)) := by rw [this, mul_inv_cancel₀ ht.ne', mul_one]
  rw [hK]
  calc t * (c₁ * (ε * t) ^ (-(1 / 2 : ℝ)) * (a + 2 * b * t ^ (-(1 / 2 : ℝ))) * 4)
      = 4 * c₁ * ((t * (ε * t) ^ (-(1 / 2 : ℝ))) * a +
        2 * b * (t * (ε * t) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)))) := by ring
    _ = _ := by rw [e2, e1]

/-- Continuity of the Duhamel integral on `ℝⁿ × (0, ∞)`. -/
theorem continuousAt_heatDuhamel_sing (hε : 0 < ε) (hh : IsSingularForcing h a b)
    {p₀ : Eucl n × ℝ} (hp₀ : 0 < p₀.2) :
    ContinuousAt (fun p : Eucl n × ℝ => heatDuhamelBounded ε h p.1 p.2) p₀ := by
  have hI := continuousAt_scaled_integral_sing
    (Q := fun q : Eucl n × ℝ × ℝ => heatCauchy (fun y => h (y, q.2.1)) q.1 q.2.2)
    (fun q hs hθ => hh.continuousAt_heatCauchy hs hθ) (a := a) (b := b) (c := 1) (α := 0)
    (ε := ε) hh.a_nonneg hh.b_nonneg zero_le_one le_rfl (by norm_num) hε
    (fun q hs hθ => (hh.norm_heatCauchy_le q.1 hs hθ).trans (le_of_eq (by simp [singBound])))
    hp₀
  have := continuous_snd.continuousAt.mul hI
  exact this.congr (Eventually.of_forall fun p => (heatDuhamelBounded_eq ε h p.1 p.2).symm)

/-- Continuity of the gradient of the Duhamel integral on `ℝⁿ × (0, ∞)`. -/
theorem continuousAt_heatDuhamelBoundedGrad_sing (hε : 0 < ε) (hh : IsSingularForcing h a b)
    {p₀ : Eucl n × ℝ} (hp₀ : 0 < p₀.2) :
    ContinuousAt (fun p : Eucl n × ℝ => heatDuhamelBoundedGrad ε h p.1 p.2) p₀ := by
  have hI := continuousAt_scaled_integral_sing
    (Q := fun q : Eucl n × ℝ × ℝ =>
      fderiv ℝ (fun z => heatCauchy (fun y => h (y, q.2.1)) z q.2.2) q.1)
    (fun q hs hθ => hh.continuousAt_fderiv_heatCauchy hs hθ) (a := a) (b := b)
    (c := 2 ^ ((n : ℝ) / 2)) (α := 1 / 2) (ε := ε) hh.a_nonneg hh.b_nonneg (by positivity)
    (by norm_num) le_rfl hε
    (fun q hs hθ => (hh.norm_fderiv_heatCauchy_le q.1 hs hθ).2) hp₀
  exact continuous_snd.continuousAt.smul hI

/-- The directional derivative of a forcing is again a singular forcing. -/
theorem isSingularForcing_dirDeriv {a' b' : ℝ} (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hdc : ContinuousOn (fun p : Eucl n × ℝ => fderiv ℝ (fun y => h (y, p.2)) p.1)
      (univ ×ˢ Ioi 0))
    (hD : ∀ y s, 0 < s → ‖fderiv ℝ (fun y => h (y, s)) y‖ ≤ singBound a' b' s) (e : Eucl n) :
    IsSingularForcing (PDEBase.Parabolic.dirDeriv h e) (a' * ‖e‖) (b' * ‖e‖) where
  a_nonneg := by positivity
  b_nonneg := by positivity
  cont := hdc.clm_apply continuousOn_const
  bound y s hs := by
    calc ‖fderiv ℝ (fun y => h (y, s)) y e‖ ≤ ‖fderiv ℝ (fun y => h (y, s)) y‖ * ‖e‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ singBound a' b' s * ‖e‖ := mul_le_mul_of_nonneg_right (hD y s hs) (norm_nonneg _)
      _ = singBound (a' * ‖e‖) (b' * ‖e‖) s := by unfold singBound; ring

/-- `D S(τ) g = S(τ) D g`, integrated in time, for a singular forcing whose slices are `C¹`:
the gradient of the Duhamel integral applied to `e` is the Duhamel integral of `D_x h · e`. -/
theorem heatDuhamelBoundedGrad_apply_sing (hε : 0 < ε) (hh : IsSingularForcing h a b)
    {a' b' : ℝ} (hd : ∀ s, 0 < s → ContDiff ℝ 1 (fun y => h (y, s)))
    (hD : ∀ y s, 0 < s → ‖fderiv ℝ (fun y => h (y, s)) y‖ ≤ singBound a' b' s)
    (x : Eucl n) {t : ℝ} (ht : 0 < t) (e : Eucl n) :
    heatDuhamelBoundedGrad ε h x t e = heatDuhamelBounded ε (dirDeriv h e) x t := by
  unfold heatDuhamelBoundedGrad
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.intervalIntegral_apply
    (hh.intervalIntegrable_grad hε x ht), heatDuhamelBounded_eq, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_uIoc_of_Ioo (fun u hu => ?_))
  have hs : 0 < t * (1 - u) := mul_pos ht (by linarith [hu.2])
  have hθ : 0 < ε * (t * u) := mul_pos hε (mul_pos ht hu.1)
  exact (fderiv_heatCauchy_eq (hd _ hs) (fun y => hh.bound y _ hs) (fun y => hD y _ hs) x hθ).2.1 e

/-! ### Linearity -/

theorem heatCauchy_sub_slice {f g : Eucl n → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Mf Mg : ℝ} (hMf : ∀ y, ‖f y‖ ≤ Mf) (hMg : ∀ y, ‖g y‖ ≤ Mg) (x : Eucl n) {s : ℝ}
    (hs : 0 < s) :
    heatCauchy (fun y => f y - g y) x s = heatCauchy f x s - heatCauchy g x s := by
  unfold heatCauchy
  simp only [mul_sub]
  refine integral_sub ?_ ?_
  · exact (integrable_heatKernel_sub hs x).bdd_mul hf.aestronglyMeasurable
      (Eventually.of_forall hMf) |>.congr (Eventually.of_forall fun y => mul_comm _ _)
  · exact (integrable_heatKernel_sub hs x).bdd_mul hg.aestronglyMeasurable
      (Eventually.of_forall hMg) |>.congr (Eventually.of_forall fun y => mul_comm _ _)

/-- The Duhamel integral is additive on singular forcings. -/
theorem heatDuhamel_sub_sing {h₁ h₂ : Eucl n × ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ} (hε : 0 < ε)
    (hh₁ : IsSingularForcing h₁ a₁ b₁) (hh₂ : IsSingularForcing h₂ a₂ b₂) (x : Eucl n)
    {t : ℝ} (ht : 0 < t) :
    heatDuhamelBounded ε (fun p => h₁ p - h₂ p) x t =
      heatDuhamelBounded ε h₁ x t - heatDuhamelBounded ε h₂ x t := by
  rw [heatDuhamelBounded_eq, heatDuhamelBounded_eq, heatDuhamelBounded_eq, ← mul_sub,
    ← intervalIntegral.integral_sub (hh₁.intervalIntegrable_value hε x ht)
      (hh₂.intervalIntegrable_value hε x ht)]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_uIoc_of_Ioo (fun u hu => ?_))
  have hs : 0 < t * (1 - u) := mul_pos ht (by linarith [hu.2])
  have hθ : 0 < ε * (t * u) := mul_pos hε (mul_pos ht hu.1)
  exact heatCauchy_sub_slice (hh₁.slice_cont hs) (hh₂.slice_cont hs)
    (fun y => hh₁.bound y _ hs) (fun y => hh₂.bound y _ hs) x hθ

/-- The gradient of the Duhamel integral is additive on singular forcings. -/
theorem heatDuhamelGrad_sub_sing {h₁ h₂ : Eucl n × ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ} (hε : 0 < ε)
    (hh₁ : IsSingularForcing h₁ a₁ b₁) (hh₂ : IsSingularForcing h₂ a₂ b₂) (x : Eucl n)
    {t : ℝ} (ht : 0 < t) :
    heatDuhamelBoundedGrad ε (fun p => h₁ p - h₂ p) x t =
      heatDuhamelBoundedGrad ε h₁ x t - heatDuhamelBoundedGrad ε h₂ x t := by
  unfold heatDuhamelBoundedGrad
  rw [← smul_sub, ← intervalIntegral.integral_sub (hh₁.intervalIntegrable_grad hε x ht)
    (hh₂.intervalIntegrable_grad hε x ht)]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_uIoc_of_Ioo (fun u hu => ?_))
  have hs : 0 < t * (1 - u) := mul_pos ht (by linarith [hu.2])
  have hθ : 0 < ε * (t * u) := mul_pos hε (mul_pos ht hu.1)
  have hfun : (fun z => heatCauchy (fun y => h₁ (y, t * (1 - u)) - h₂ (y, t * (1 - u))) z
      (ε * (t * u))) = fun z => heatCauchy (fun y => h₁ (y, t * (1 - u))) z (ε * (t * u)) -
        heatCauchy (fun y => h₂ (y, t * (1 - u))) z (ε * (t * u)) :=
    funext fun z => heatCauchy_sub_slice (hh₁.slice_cont hs) (hh₂.slice_cont hs)
      (fun y => hh₁.bound y _ hs) (fun y => hh₂.bound y _ hs) z hθ
  show fderiv ℝ (fun z => heatCauchy (fun y => h₁ (y, t * (1 - u)) - h₂ (y, t * (1 - u))) z
      (ε * (t * u))) x = _
  rw [hfun]
  exact fderiv_fun_sub (hh₁.norm_fderiv_heatCauchy_le x hs hθ).1
    (hh₂.norm_fderiv_heatCauchy_le x hs hθ).1

/-! ### Second derivatives -/

/-- A singular forcing with `C¹` slices whose `x`-derivative is again singular. -/
structure IsSingularC1Forcing (h : Eucl n × ℝ → ℝ) (a b a' b' : ℝ) : Prop where
  sing : IsSingularForcing h a b
  a'_nonneg : 0 ≤ a'
  b'_nonneg : 0 ≤ b'
  smooth : ∀ s, 0 < s → ContDiff ℝ 1 (fun y => h (y, s))
  dcont : ContinuousOn (fun p : Eucl n × ℝ => fderiv ℝ (fun y => h (y, p.2)) p.1)
    (univ ×ˢ Ioi 0)
  dbound : ∀ y s, 0 < s → ‖fderiv ℝ (fun y => h (y, s)) y‖ ≤ singBound a' b' s

theorem IsSingularC1Forcing.dir {a' b' : ℝ} (hh : IsSingularC1Forcing h a b a' b') (e : Eucl n) :
    IsSingularForcing (dirDeriv h e) (a' * ‖e‖) (b' * ‖e‖) :=
  isSingularForcing_dirDeriv hh.a'_nonneg hh.b'_nonneg hh.dcont hh.dbound e

/-- `D v e = ∫ S (D_x h e)`. -/
theorem fderiv_heatDuhamel_apply_sing {a' b' : ℝ} (hε : 0 < ε)
    (hh : IsSingularC1Forcing h a b a' b') (x : Eucl n) {t : ℝ} (ht : 0 < t) (e : Eucl n) :
    fderiv ℝ (fun z => heatDuhamelBounded ε h z t) x e =
      heatDuhamelBounded ε (dirDeriv h e) x t := by
  rw [(hasFDerivAt_heatDuhamel_sing hε hh.sing x ht).fderiv]
  exact heatDuhamelBoundedGrad_apply_sing hε hh.sing hh.smooth hh.dbound x ht e

/-- The Duhamel integral of a singular forcing with a singular derivative is `C²` in `x`. -/
theorem contDiff_two_heatDuhamel_sing {a' b' : ℝ} (hε : 0 < ε)
    (hh : IsSingularC1Forcing h a b a' b') {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (fun x => heatDuhamelBounded ε h x t) := by
  have hdiff : Differentiable ℝ (fun x => heatDuhamelBounded ε h x t) := fun x =>
    (hasFDerivAt_heatDuhamel_sing hε hh.sing x ht).differentiableAt
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [h2, contDiff_succ_iff_fderiv]
  refine ⟨hdiff, by simp, ?_⟩
  rw [contDiff_clm_apply_iff]
  intro e
  have hfun : (fun z => fderiv ℝ (fun w => heatDuhamelBounded ε h w t) z e) =
      fun z => heatDuhamelBounded ε (dirDeriv h e) z t :=
    funext fun z => fderiv_heatDuhamel_apply_sing hε hh z ht e
  rw [hfun, contDiff_one_iff_fderiv]
  refine ⟨fun z => (hasFDerivAt_heatDuhamel_sing hε (hh.dir e) z ht).differentiableAt, ?_⟩
  have hfun2 : fderiv ℝ (fun z => heatDuhamelBounded ε (dirDeriv h e) z t) =
      fun z => heatDuhamelBoundedGrad ε (dirDeriv h e) z t :=
    funext fun z => (hasFDerivAt_heatDuhamel_sing hε (hh.dir e) z ht).fderiv
  rw [hfun2, continuous_iff_continuousAt]
  intro z
  exact (continuousAt_heatDuhamelBoundedGrad_sing hε (hh.dir e) (p₀ := (z, t)) ht).comp
    (f := fun z : Eucl n => (z, t)) (by fun_prop)

/-- The second derivatives of the Duhamel integral are the gradients of the Duhamel integrals of
`D_x h · e`. -/
theorem fderiv_fderiv_heatDuhamel_sing_apply {a' b' : ℝ} (hε : 0 < ε)
    (hh : IsSingularC1Forcing h a b a' b') (x : Eucl n) {t : ℝ} (ht : 0 < t) (e e' : Eucl n) :
    fderiv ℝ (fderiv ℝ (fun z => heatDuhamelBounded ε h z t)) x e' e =
      heatDuhamelBoundedGrad ε (dirDeriv h e) x t e' := by
  have hc2 := contDiff_two_heatDuhamel_sing hε hh ht
  have hG : ContDiff ℝ 1 (fderiv ℝ (fun z => heatDuhamelBounded ε h z t)) :=
    hc2.fderiv_right (by norm_num)
  rw [fderiv_apply_aux (hG.differentiable (by norm_num) x) e e']
  have hfun : (fun z => fderiv ℝ (fun w => heatDuhamelBounded ε h w t) z e) =
      fun z => heatDuhamelBounded ε (dirDeriv h e) z t :=
    funext fun z => fderiv_heatDuhamel_apply_sing hε hh z ht e
  rw [hfun, (hasFDerivAt_heatDuhamel_sing hε (hh.dir e) x ht).fderiv]

/-- `‖D v(·, t)‖ ≤ 4 c₁ (a √(t/ε) + 2 b ε^{-1/2})`. -/
theorem norm_fderiv_heatDuhamel_sing_le {a' b' : ℝ} (hε : 0 < ε)
    (hh : IsSingularC1Forcing h a b a' b') (x : Eucl n) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (fun z => heatDuhamelBounded ε h z t) x‖ ≤
      4 * 2 ^ ((n : ℝ) / 2) * (√(t / ε) * a + 2 * b * ε ^ (-(1 / 2 : ℝ))) := by
  rw [(hasFDerivAt_heatDuhamel_sing hε hh.sing x ht).fderiv]
  exact norm_heatDuhamelBoundedGrad_sing_le hε hh.sing x ht

/-- `‖D² v(·, t)‖ ≤ 4 c₁ (a' √(t/ε) + 2 b' ε^{-1/2})`. -/
theorem norm_fderiv_fderiv_heatDuhamel_sing_le {a' b' : ℝ} (hε : 0 < ε)
    (hh : IsSingularC1Forcing h a b a' b') (x : Eucl n) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (fderiv ℝ (fun z => heatDuhamelBounded ε h z t)) x‖ ≤
      4 * 2 ^ ((n : ℝ) / 2) * (√(t / ε) * a' + 2 * b' * ε ^ (-(1 / 2 : ℝ))) := by
  have ha' := hh.a'_nonneg
  have hb' := hh.b'_nonneg
  set K : ℝ := 4 * 2 ^ ((n : ℝ) / 2) * (√(t / ε) * a' + 2 * b' * ε ^ (-(1 / 2 : ℝ))) with hK
  have hK0 : 0 ≤ K := by
    have := Real.rpow_nonneg hε.le (-(1 / 2 : ℝ))
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun e' => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [fderiv_fderiv_heatDuhamel_sing_apply hε hh x ht e e']
  have h1 := norm_heatDuhamelBoundedGrad_sing_le hε (hh.dir e) x ht
  calc ‖heatDuhamelBoundedGrad ε (dirDeriv h e) x t e'‖
      ≤ ‖heatDuhamelBoundedGrad ε (dirDeriv h e) x t‖ * ‖e'‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (4 * 2 ^ ((n : ℝ) / 2) * (√(t / ε) * (a' * ‖e‖) + 2 * (b' * ‖e‖) *
          ε ^ (-(1 / 2 : ℝ)))) * ‖e'‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = K * ‖e'‖ * ‖e‖ := by rw [hK]; ring

/-! ### Bounds with an integrable slice bound -/

/-- `‖v(x, t)‖ ≤ ∫₀ᵗ m(s) ds` when `‖h(·, s)‖ ≤ m(s)` for `0 < s ≤ t`, `m` continuous. -/
theorem norm_heatDuhamel_le_integral (hε : 0 < ε) (hh : IsSingularForcing h a b) {m : ℝ → ℝ}
    (hm : Continuous m) {t : ℝ} (ht : 0 < t)
    (hmh : ∀ y s, 0 < s → s ≤ t → ‖h (y, s)‖ ≤ m s) (x : Eucl n) :
    ‖heatDuhamelBounded ε h x t‖ ≤ ∫ s in (0 : ℝ)..t, m s := by
  unfold heatDuhamelBounded
  refine intervalIntegral.norm_integral_le_of_norm_le ht.le ?_
    (hm.intervalIntegrable 0 t)
  filter_upwards [(Set.countable_singleton t).ae_notMem volume] with s hs hmem
  have hst : s < t := lt_of_le_of_ne hmem.2 (fun h1 => hs (by simp [h1]))
  have hθ : 0 < ε * (t - s) := mul_pos hε (by linarith)
  exact heatCauchy_norm_le (hh.slice_cont hmem.1) (fun y => hmh y s hmem.1 hmem.2) x hθ

/-- `‖D v(x, t)‖ ≤ c₁ ∫₀ᵗ (ε (t - s))^{-1/2} m(s) ds` when `‖h(·, s)‖ ≤ m(s)` for `0 < s ≤ t`,
`m` continuous, `c₁ = 2^{n/2}`. -/
theorem norm_heatDuhamelBoundedGrad_le_integral (hε : 0 < ε) (hh : IsSingularForcing h a b)
    {m : ℝ → ℝ} (hm : Continuous m) {t : ℝ} (ht : 0 < t)
    (hmh : ∀ y s, 0 < s → s ≤ t → ‖h (y, s)‖ ≤ m s) (x : Eucl n) :
    ‖heatDuhamelBoundedGrad ε h x t‖ ≤
      2 ^ ((n : ℝ) / 2) * ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * m s := by
  have hεt : 0 < ε * t := mul_pos hε ht
  set c₁ : ℝ := 2 ^ ((n : ℝ) / 2) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  obtain ⟨Mm, hMm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hm.continuousOn
  -- the integrand in the variable `u`
  set g : ℝ → ℝ := fun u => c₁ * (ε * (t * u)) ^ (-(1 / 2 : ℝ)) * m (t * (1 - u)) with hg
  have hgint : IntervalIntegrable g volume 0 1 := by
    have hMm0 : 0 ≤ Mm := (norm_nonneg _).trans (hMm 0 ⟨le_rfl, ht.le⟩)
    have hdom : IntervalIntegrable (fun u : ℝ => c₁ * Mm * (ε * t) ^ (-(1 / 2 : ℝ)) *
        u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      (intervalIntegrable_rpow_neg' (1 / 2) (by norm_num)).const_mul _
    refine intervalIntegrable_of_Ioo hdom ?_ (fun u hu => ?_)
    · intro u hu
      have h2 : ε * (t * u) ≠ 0 := (mul_pos hε (mul_pos ht hu.1)).ne'
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.mul (continuousAt_const.mul
        (ContinuousAt.rpow_const (by fun_prop) (Or.inl h2))) ?_
      exact hm.continuousAt.comp (by fun_prop : ContinuousAt (fun u : ℝ => t * (1 - u)) u)
    · have hu1 : 0 < 1 - u := by linarith [hu.2]
      have hmt : ‖m (t * (1 - u))‖ ≤ Mm :=
        hMm _ ⟨(mul_pos ht hu1).le, by nlinarith [hu.1]⟩
      have e2 : (ε * (t * u)) ^ (-(1 / 2 : ℝ)) = (ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) := by
        rw [← mul_assoc, Real.mul_rpow hεt.le hu.1.le]
      have hu0 : 0 ≤ u := hu.1.le
      have hp : 0 ≤ (ε * (t * u)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_nonneg (mul_pos hε (mul_pos ht hu.1)).le _
      rw [hg]
      show ‖c₁ * (ε * (t * u)) ^ (-(1 / 2 : ℝ)) * m (t * (1 - u))‖ ≤ _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hc₁0, Real.norm_of_nonneg hp, e2]
      have := mul_le_mul_of_nonneg_left hmt (by positivity :
        0 ≤ c₁ * ((ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))))
      calc c₁ * ((ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))) * ‖m (t * (1 - u))‖
          ≤ c₁ * ((ε * t) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))) * Mm := this
        _ = _ := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1)
    (μ := volume)
    (f := fun u : ℝ =>
      fderiv ℝ (fun z => heatCauchy (fun y => h (y, t * (1 - u))) z (ε * (t * u))) x)
    (g := g) zero_le_one
    (ae_Ioc_of_Ioo (fun u hu => by
      have hu1 : 0 < 1 - u := by linarith [hu.2]
      have hs : 0 < t * (1 - u) := mul_pos ht hu1
      have hst : t * (1 - u) ≤ t := by nlinarith [hu.1]
      have hθ : 0 < ε * (t * u) := mul_pos hε (mul_pos ht hu.1)
      obtain ⟨-, hn⟩ := heatCauchy_fderiv_norm_le (hh.slice_cont hs)
        (fun y => hmh y _ hs hst) x hθ
      refine hn.trans (le_of_eq ?_)
      show 2 ^ ((n : ℝ) / 2) / √(ε * (t * u)) * m (t * (1 - u)) =
        c₁ * (ε * (t * u)) ^ (-(1 / 2 : ℝ)) * m (t * (1 - u))
      rw [← sqrt_inv_eq_rpow hθ, hc₁, div_eq_mul_inv])) hgint
  -- the change of variables
  have hsub : t * ∫ u in (0 : ℝ)..1, g u =
      c₁ * ∫ s in (0 : ℝ)..t, (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * m s := by
    have h1 : ∫ u in (0 : ℝ)..1, g u = t⁻¹ * ∫ r in (0 : ℝ)..t,
        c₁ * (ε * r) ^ (-(1 / 2 : ℝ)) * m (t - r) := by
      have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
        (fun r : ℝ => c₁ * (ε * r) ^ (-(1 / 2 : ℝ)) * m (t - r)) ht.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at this
      rw [← this]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      simp only [hg]
      rw [mul_sub, mul_one]
    have h2 : ∫ r in (0 : ℝ)..t, c₁ * (ε * r) ^ (-(1 / 2 : ℝ)) * m (t - r) =
        ∫ s in (0 : ℝ)..t, c₁ * (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * m s := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (fun s : ℝ => c₁ * (ε * (t - s)) ^ (-(1 / 2 : ℝ)) * m s) t
      simp only [sub_self, sub_zero, sub_sub_cancel] at this
      exact this
    rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
  unfold heatDuhamelBoundedGrad
  rw [norm_smul, Real.norm_of_nonneg ht.le, ← hsub]
  exact mul_le_mul_of_nonneg_left hle ht.le

end Duhamel

end PDEBase.Parabolic

end
