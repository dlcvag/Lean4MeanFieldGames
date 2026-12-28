/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.FokkerPlanck.ContinuityEquationIntervalForm

/-!
# The One-Dimensional Continuity Equation: Comparison of Distribution Functions and Lipschitz
# Quantile Curves

Take the standing hypotheses of `PDEBase.FokkerPlanck.interval_form` (`IsDensityCurve`: a bounded
Borel velocity `v`, `|v| ≤ V`, jointly measurable probability densities `m (·, t)` supported in
`[-R, R]`, narrowly continuous on `[0, T]`) together with the interval form (`HasIntervalForm`).
Let `cdf m x t = ∫_{-∞}^x m (y, t) dy` and `quantile m T θ t` the quantile of `m (·, t)` at
`θ ∈ (0, 1)` with the time clamped to `[0, T]`. Then:

* `cdf_shift_up`, `cdf_shift_down`: the comparison principle
  `F (x, s) ≤ F (x + V (t - s), t)` and `F (x - V (t - s), t) ≤ F (x, s)` for `s ≤ t`;
  proved by testing the interval form with smooth steps moving with speed `V`;
* `quantile_lipschitz`: `|X (θ, t) - X (θ, s)| ≤ V |t - s|` for every `θ ∈ (0, 1)` and all real
  `s, t`;
* `quantile_le_iff`, `cdf_quantile`: the Galois relation `X (θ, t) ≤ y ↔ θ ≤ F (y, t)` and
  `F (X (θ, t), t) = θ`.

The quantile and distribution function are defined here locally (library code outside the
interface layer may not import TauCeti); they are to be replaced by the interface restatement of
the quantile function when it lands.

Sources: Villani, *Topics in Optimal Transportation*, Chapter 2 (the quantile representation of a
probability on the line, number to be confirmed); Santambrogio, *Optimal Transport for Applied
Mathematicians*, Chapter 2 (the one-dimensional case).
-/

open MeasureTheory Set Filter Topology
open PDEBase.FokkerPlanck.IntervalForm

noncomputable section

namespace PDEBase.FokkerPlanck

variable {T R V : ℝ} {v m : ℝ → ℝ → ℝ}

/-- The distribution function `F(x,t) = ∫_{-∞}^x m(y,t) dy`. -/
def cdf (m : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := ∫ y in Iic x, m y t

/-- Clamp of a time to `[0,T]`. -/
def clampTime (T t : ℝ) : ℝ := max 0 (min t T)

lemma clampTime_mem (hT : 0 ≤ T) (t : ℝ) : clampTime T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma clampTime_of_mem {t : ℝ} (ht : t ∈ Icc 0 T) : clampTime T t = t := by
  unfold clampTime; rw [min_eq_left ht.2, max_eq_right ht.1]

lemma continuous_clampTime (T : ℝ) : Continuous (clampTime T) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma abs_clampTime_sub_clampTime (T s t : ℝ) : |clampTime T t - clampTime T s| ≤ |t - s| := by
  have a1 := le_abs_self (t - s)
  have a2 := neg_abs_le (t - s)
  unfold clampTime
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

section CDF

variable (h : IsDensityCurve T R V v m)
include h

lemma cdf_nonneg {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : 0 ≤ cdf m x t :=
  setIntegral_nonneg measurableSet_Iic fun y _ => h.m_nonneg y t

lemma cdf_mono {t : ℝ} (ht : t ∈ Icc 0 T) : Monotone fun x => cdf m x t := fun x y hxy =>
  setIntegral_mono_set (h.m_integrable ht).integrableOn
    (Eventually.of_forall fun y => h.m_nonneg y t) (Iic_subset_Iic.2 hxy).eventuallyLE

lemma cdf_of_ge {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : R ≤ x) : cdf m x t = 1 := by
  unfold cdf
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h.m_mass t ht]
  intro y hy
  refine h.m_supp y t ?_
  have : x < y := by simpa using hy
  exact lt_of_lt_of_le (by linarith) (le_abs_self y)

lemma cdf_of_lt {t : ℝ} {x : ℝ} (hx : x < -R) : cdf m x t = 0 := by
  unfold cdf
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => h.m_supp y t ?_
  have : y ≤ x := hy
  exact lt_of_lt_of_le (by linarith) (neg_le_abs y)

lemma cdf_sub {t : ℝ} (ht : t ∈ Icc 0 T) (a b : ℝ) :
    cdf m b t - cdf m a t = ∫ y in a..b, m y t :=
  intervalIntegral.integral_Iic_sub_Iic (h.m_integrable ht).integrableOn
    (h.m_integrable ht).integrableOn

lemma continuous_cdf {t : ℝ} (ht : t ∈ Icc 0 T) : Continuous fun x => cdf m x t := by
  have h1 : Continuous fun x => ∫ y in (0 : ℝ)..x, m y t :=
    intervalIntegral.continuous_primitive (fun a b => (h.m_integrable ht).intervalIntegrable) 0
  have h2 : (fun x => cdf m x t) = fun x => cdf m 0 t + ∫ y in (0 : ℝ)..x, m y t := by
    funext x; have := cdf_sub h ht 0 x; linarith
  rw [h2]; exact continuous_const.add h1

lemma cdf_le_one {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : cdf m x t ≤ 1 := by
  by_cases hx : R ≤ x
  · exact (cdf_of_ge h ht hx).le
  · rw [← cdf_of_ge h ht (le_refl R)]
    exact cdf_mono h ht (by linarith [not_le.1 hx] : x ≤ R)

lemma measurable_cdf (hT : 0 ≤ T) : Measurable fun p : ℝ × ℝ => cdf m p.1 (clampTime T p.2) := by
  have hmeas : Measurable fun q : (ℝ × ℝ) × ℝ =>
      if q.2 ≤ q.1.1 then m q.2 (clampTime T q.1.2) else 0 :=
    Measurable.ite (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
      (h.m_meas.comp (measurable_snd.prodMk
        ((continuous_clampTime T).measurable.comp (measurable_snd.comp measurable_fst))))
      measurable_const
  have this := (StronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ))
    (f := fun (p : ℝ × ℝ) (y : ℝ) =>
    if y ≤ p.1 then m y (clampTime T p.2) else 0) hmeas.stronglyMeasurable).measurable
  have e : (fun p : ℝ × ℝ => cdf m p.1 (clampTime T p.2)) =
      fun p => ∫ y, (if y ≤ p.1 then m y (clampTime T p.2) else 0) := by
    funext p
    unfold cdf
    rw [← integral_indicator measurableSet_Iic]
    rfl
  exact (congrArg Measurable e).mpr this

end CDF

/-! ### Quantiles -/

/-- The quantile of `μ_t` at `θ ∈ (0,1)` (and `0` for other `θ`), with `t` clamped to `[0,T]`. -/
def quantile (m : ℝ → ℝ → ℝ) (T θ t : ℝ) : ℝ :=
  if θ ∈ Ioo (0 : ℝ) 1 then sInf {x | θ ≤ cdf m x (clampTime T t)} else 0

section Quantile

variable (h : IsDensityCurve T R V v m)
include h

lemma quantile_set_nonempty {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    {x | θ ≤ cdf m x (clampTime T t)}.Nonempty :=
  ⟨R, by
    show θ ≤ cdf m R (clampTime T t)
    rw [cdf_of_ge h (clampTime_mem h.T_pos.le t) le_rfl]; exact hθ.2.le⟩

lemma quantile_set_bdd {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    BddBelow {x | θ ≤ cdf m x (clampTime T t)} :=
  ⟨-R, fun x hx => by
    by_contra hlt
    have := cdf_of_lt (m := m) (T := T) (t := clampTime T t) h (not_le.1 hlt)
    have hx' : θ ≤ cdf m x (clampTime T t) := hx
    linarith [hθ.1]⟩

lemma quantile_le_iff {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (t y : ℝ) :
    quantile m T θ t ≤ y ↔ θ ≤ cdf m y (clampTime T t) := by
  have ht := clampTime_mem h.T_pos.le t
  have hclosed : IsClosed {x | θ ≤ cdf m x (clampTime T t)} :=
    isClosed_le continuous_const (continuous_cdf h ht)
  have hmem := hclosed.csInf_mem (quantile_set_nonempty h hθ t) (quantile_set_bdd h hθ t)
  unfold quantile
  rw [if_pos hθ]
  constructor
  · intro hy
    exact (le_trans hmem (cdf_mono h ht hy))
  · intro hy
    exact csInf_le (quantile_set_bdd h hθ t) hy

lemma cdf_quantile {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    cdf m (quantile m T θ t) (clampTime T t) = θ := by
  have ht := clampTime_mem h.T_pos.le t
  have hge : θ ≤ cdf m (quantile m T θ t) (clampTime T t) := (quantile_le_iff h hθ t _).1 le_rfl
  refine le_antisymm ?_ hge
  by_contra hlt
  have hlt' : θ < cdf m (quantile m T θ t) (clampTime T t) := not_le.1 hlt
  have hev : ∀ᶠ y in 𝓝 (quantile m T θ t), θ < cdf m y (clampTime T t) :=
    (continuous_cdf h ht).continuousAt.eventually (lt_mem_nhds hlt')
  obtain ⟨y, hy1, hy2⟩ := (eventually_nhdsWithin_of_eventually_nhds (s := Iio (quantile m T θ t))
    hev).and self_mem_nhdsWithin |>.exists
  have := (quantile_le_iff h hθ t y).2 hy1.le
  exact absurd hy2 (not_lt.2 this)

lemma abs_quantile_le {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (t : ℝ) : |quantile m T θ t| ≤ R := by
  have h1 : quantile m T θ t ≤ R := by
    rw [quantile_le_iff h hθ, cdf_of_ge h (clampTime_mem h.T_pos.le t) le_rfl]; exact hθ.2.le
  have h2 : -R ≤ quantile m T θ t := by
    unfold quantile
    rw [if_pos hθ]
    exact le_csInf (quantile_set_nonempty h hθ t) fun x hx => by
      by_contra hlt
      have := cdf_of_lt (m := m) (T := T) (t := clampTime T t) h (not_le.1 hlt)
      have hx' : θ ≤ cdf m x (clampTime T t) := hx
      linarith [hθ.1]
  exact abs_le.2 ⟨h2, h1⟩

lemma measurable_quantile : Measurable fun p : ℝ × ℝ => quantile m T p.1 p.2 := by
  refine measurable_of_Iic fun y => ?_
  have hset : {p : ℝ × ℝ | quantile m T p.1 p.2 ≤ y} =
      ({p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1} ∩ {p | p.1 ≤ cdf m y (clampTime T p.2)}) ∪
        ({p : ℝ × ℝ | p.1 ∉ Ioo (0 : ℝ) 1} ∩ {_p | 0 ≤ y}) := by
    ext p
    by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1
    · constructor
      · intro hq; left; exact ⟨hp, (quantile_le_iff h hp p.2 y).1 hq⟩
      · rintro (⟨_, h2⟩ | ⟨h3, _⟩)
        · exact (quantile_le_iff h hp p.2 y).2 h2
        · exact absurd hp h3
    · have h0 : quantile m T p.1 p.2 = 0 := by unfold quantile; rw [if_neg hp]
      constructor
      · intro hq; right
        have hq' : quantile m T p.1 p.2 ≤ y := hq
        rw [h0] at hq'
        exact ⟨hp, hq'⟩
      · rintro (⟨h1, _⟩ | ⟨_, h4⟩)
        · exact absurd h1 hp
        · show quantile m T p.1 p.2 ≤ y
          rw [h0]; exact h4
  have hmeascdf := measurable_cdf h h.T_pos.le
  have hm1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1} :=
    measurable_fst measurableSet_Ioo
  have hm2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ cdf m y (clampTime T p.2)} :=
    measurableSet_le measurable_fst (by
      have := hmeascdf.comp
        (measurable_const.prodMk measurable_snd : Measurable fun p : ℝ × ℝ => (y, p.2))
      exact this)
  show MeasurableSet {p : ℝ × ℝ | quantile m T p.1 p.2 ≤ y}
  rw [hset]
  exact (hm1.inter hm2).union (hm1.compl.inter (MeasurableSet.const _))

end Quantile

/-! ### Comparison principle -/

/-- The smooth monotone steps `st (α y + β r + γ)`. -/
def stLin (α β γ : ℝ) (y r : ℝ) : ℝ := st (α * y + β * r + γ)

lemma stLin_contDiff (α β γ : ℝ) : ContDiff ℝ 1 (Function.uncurry (stLin α β γ)) := by
  have : Function.uncurry (stLin α β γ) = fun p : ℝ × ℝ => st (α * p.1 + β * p.2 + γ) := rfl
  rw [this]
  exact st_contDiff1.comp
    (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add contDiff_const)

lemma dx_stLin (α β γ y r : ℝ) : dx (stLin α β γ) y r = α * sd (α * y + β * r + γ) := by
  have h2 : HasDerivAt (fun y : ℝ => α * y + β * r + γ) α y := by
    simpa using (((hasDerivAt_id y).const_mul α).add_const (β * r)).add_const γ
  have h1 := (st_hasDerivAt (α * y + β * r + γ)).comp y h2
  have h3 : dx (stLin α β γ) y r = sd (α * y + β * r + γ) * α := h1.deriv
  rw [h3]; ring

lemma dt_stLin (α β γ y r : ℝ) : dt (stLin α β γ) y r = β * sd (α * y + β * r + γ) := by
  have h2 : HasDerivAt (fun r : ℝ => α * y + β * r + γ) β r := by
    simpa using (((hasDerivAt_id r).const_mul β).const_add (α * y)).add_const γ
  have h1 := (st_hasDerivAt (α * y + β * r + γ)).comp r h2
  have h3 : dt (stLin α β γ) y r = sd (α * y + β * r + γ) * β := h1.deriv
  rw [h3]; ring

/-- The interval form of the continuity equation for a pair `(v, m)`, for every `C¹` test
function `ψ` and `0 ≤ s ≤ t ≤ T`. -/
def HasIntervalForm (T : ℝ) (v m : ℝ → ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    (∫ x, ψ x t * m x t) - ∫ x, ψ x s * m x s =
      ∫ r in s..t, ∫ x, (deriv (fun u => ψ x u) r + v x r * deriv (fun y => ψ y r) x) * m x r

section Comparison

variable (h : IsDensityCurve T R V v m)
include h

lemma integral_ge_cdf {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ∈ Icc 0 T) (c : ℝ)
    (h1 : ∀ y, y ≤ c → 1 ≤ f y) (h0 : ∀ y, 0 ≤ f y) : cdf m c t ≤ ∫ y, f y * m y t := by
  obtain ⟨C, hC⟩ := exists_bound_cont hf R
  have hint := h.integrable_mul hf.measurable hC ht
  unfold cdf
  rw [← integral_indicator measurableSet_Iic]
  refine integral_mono ((h.m_integrable ht).indicator measurableSet_Iic) hint fun y => ?_
  by_cases hy : y ≤ c
  · simp only [Set.indicator_of_mem (show y ∈ Iic c from hy)]
    exact le_mul_of_one_le_left (h.m_nonneg y t) (h1 y hy)
  · simp only [Set.indicator_of_notMem (show y ∉ Iic c from hy)]
    exact mul_nonneg (h0 y) (h.m_nonneg y t)

lemma integral_le_cdf {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ∈ Icc 0 T) (c : ℝ)
    (h1 : ∀ y, f y ≤ 1) (h2 : ∀ y, c < y → f y ≤ 0) : ∫ y, f y * m y t ≤ cdf m c t := by
  obtain ⟨C, hC⟩ := exists_bound_cont hf R
  have hint := h.integrable_mul hf.measurable hC ht
  unfold cdf
  rw [← integral_indicator measurableSet_Iic]
  refine integral_mono hint ((h.m_integrable ht).indicator measurableSet_Iic) fun y => ?_
  by_cases hy : y ≤ c
  · simp only [Set.indicator_of_mem (show y ∈ Iic c from hy)]
    exact mul_le_of_le_one_left (h.m_nonneg y t) (h1 y)
  · simp only [Set.indicator_of_notMem (show y ∉ Iic c from hy)]
    exact mul_nonpos_of_nonpos_of_nonneg (h2 y (not_le.1 hy)) (h.m_nonneg y t)

lemma stLin_nonneg (α β γ y r : ℝ) : 0 ≤ stLin α β γ y r := st_nonneg _

lemma stLin_le_one (α β γ y r : ℝ) : stLin α β γ y r ≤ 1 := st_le_one _

variable (hI : HasIntervalForm T v m)
include hI

/-- Comparison, one inequality, with a positive steepness `κ`. -/
lemma cdf_shift_up_aux {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : ℝ) {κ : ℝ}
    (hκ : 0 < κ) : cdf m x s ≤ cdf m (x + V * (t - s) + 1 / κ) t := by
  set ψ := stLin (-κ) (κ * V) (1 + κ * x - κ * V * s) with hψdef
  have hψ := stLin_contDiff (-κ) (κ * V) (1 + κ * x - κ * V * s)
  have hs' : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hmono := hI ψ hψ s t hs hst ht
  have hnn : 0 ≤ ∫ r in s..t, ∫ x, (dt ψ x r + v x r * dx ψ x r) * m x r := by
    refine intervalIntegral.integral_nonneg hst fun r _ => integral_nonneg fun y => ?_
    rw [hψdef, dt_stLin, dx_stLin]
    have hvV := (abs_le.1 (h.v_bound y r)).2
    have := mul_nonneg (mul_nonneg hκ.le (sub_nonneg.2 hvV)) (sd_nonneg
      (-κ * y + κ * V * r + (1 + κ * x - κ * V * s)))
    exact mul_nonneg (by nlinarith) (h.m_nonneg y r)
  have e1 : ∀ y, ψ y s = st (1 - κ * (y - x)) := fun y => by
    simp only [hψdef, stLin]; congr 1; ring
  have e2 : ∀ y, ψ y t = st (1 - κ * (y - x - V * (t - s))) := fun y => by
    simp only [hψdef, stLin]; congr 1; ring
  have hlow : cdf m x s ≤ ∫ y, ψ y s * m y s := by
    refine integral_ge_cdf h (f := fun y => ψ y s) ?_ hs' x (fun y hy => ?_) (fun y => st_nonneg _)
    · exact hψ.continuous.comp (continuous_id.prodMk continuous_const)
    · rw [e1]; exact (st_one (by nlinarith [mul_nonneg hκ.le (sub_nonneg.2 hy)])).ge
  have hup : ∫ y, ψ y t * m y t ≤ cdf m (x + V * (t - s) + 1 / κ) t := by
    refine integral_le_cdf h (f := fun y => ψ y t) ?_ ht' _ (fun y => st_le_one _) (fun y hy => ?_)
    · exact hψ.continuous.comp (continuous_id.prodMk continuous_const)
    · rw [e2]
      refine (st_zero ?_).le
      have : 1 / κ < y - x - V * (t - s) := by linarith
      have h3 : 1 < κ * (y - x - V * (t - s)) := by
        rwa [div_lt_iff₀ hκ, mul_comm] at this
      linarith
  linarith

/-- Comparison: `F(x,s) ≤ F(x + V(t-s), t)` for `s ≤ t`. -/
lemma cdf_shift_up {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : ℝ) :
    cdf m x s ≤ cdf m (x + V * (t - s)) t := by
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hlim : Tendsto (fun K : ℕ => cdf m (x + V * (t - s) + 1 / ((K : ℝ) + 1)) t) atTop
      (𝓝 (cdf m (x + V * (t - s)) t)) := by
    have h1 : Tendsto (fun K : ℕ => x + V * (t - s) + 1 / ((K : ℝ) + 1)) atTop
        (𝓝 (x + V * (t - s) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact ((continuous_cdf h ht').continuousAt.tendsto).comp h1
  exact ge_of_tendsto hlim (Eventually.of_forall fun K : ℕ =>
    cdf_shift_up_aux h hI hs hst ht x (κ := (K : ℝ) + 1) (by positivity))

lemma cdf_shift_down_aux {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : ℝ) {κ : ℝ}
    (hκ : 0 < κ) : cdf m (x - V * (t - s)) t ≤ cdf m (x + 1 / κ) s := by
  set ψ := stLin (-κ) (-(κ * V)) (1 + κ * x + κ * V * s) with hψdef
  have hψ := stLin_contDiff (-κ) (-(κ * V)) (1 + κ * x + κ * V * s)
  have hs' : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hmono := hI ψ hψ s t hs hst ht
  have hnp : 0 ≤ -∫ r in s..t, ∫ x, (dt ψ x r + v x r * dx ψ x r) * m x r := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hst fun r _ => ?_
    rw [← integral_neg]
    refine integral_nonneg fun y => ?_
    show 0 ≤ -((dt ψ y r + v y r * dx ψ y r) * m y r)
    rw [hψdef, dt_stLin, dx_stLin]
    have hvV := (abs_le.1 (h.v_bound y r)).1
    have := mul_nonneg (mul_nonneg hκ.le (by linarith : 0 ≤ V + v y r)) (sd_nonneg
      (-κ * y + -(κ * V) * r + (1 + κ * x + κ * V * s)))
    have := mul_nonneg (by nlinarith : 0 ≤ -(-(κ * V) * sd (-κ * y + -(κ * V) * r +
      (1 + κ * x + κ * V * s)) + v y r * (-κ * sd (-κ * y + -(κ * V) * r +
      (1 + κ * x + κ * V * s))))) (h.m_nonneg y r)
    linarith
  have e1 : ∀ y, ψ y s = st (1 - κ * (y - x)) := fun y => by
    simp only [hψdef, stLin]; congr 1; ring
  have e2 : ∀ y, ψ y t = st (1 - κ * (y - x + V * (t - s))) := fun y => by
    simp only [hψdef, stLin]; congr 1; ring
  have hlow : cdf m (x - V * (t - s)) t ≤ ∫ y, ψ y t * m y t := by
    refine integral_ge_cdf h (f := fun y => ψ y t) ?_ ht' _ (fun y hy => ?_) (fun y => st_nonneg _)
    · exact hψ.continuous.comp (continuous_id.prodMk continuous_const)
    · rw [e2]
      have hnn : 0 ≤ κ * (x - V * (t - s) - y) :=
        mul_nonneg hκ.le (by linarith)
      exact (st_one (by nlinarith [hnn])).ge
  have hup : ∫ y, ψ y s * m y s ≤ cdf m (x + 1 / κ) s := by
    refine integral_le_cdf h (f := fun y => ψ y s) ?_ hs' _ (fun y => st_le_one _) (fun y hy => ?_)
    · exact hψ.continuous.comp (continuous_id.prodMk continuous_const)
    · rw [e1]
      refine (st_zero ?_).le
      have : 1 / κ < y - x := by linarith
      have h3 : 1 < κ * (y - x) := by rwa [div_lt_iff₀ hκ, mul_comm] at this
      linarith
  linarith

/-- Comparison: `F(x - V(t-s), t) ≤ F(x,s)` for `s ≤ t`. -/
lemma cdf_shift_down {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : ℝ) :
    cdf m (x - V * (t - s)) t ≤ cdf m x s := by
  have hs' : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have hlim : Tendsto (fun K : ℕ => cdf m (x + 1 / ((K : ℝ) + 1)) s) atTop
      (𝓝 (cdf m x s)) := by
    have h1 : Tendsto (fun K : ℕ => x + 1 / ((K : ℝ) + 1)) atTop (𝓝 (x + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact ((continuous_cdf h hs').continuousAt.tendsto).comp h1
  exact ge_of_tendsto hlim (Eventually.of_forall fun K : ℕ =>
    cdf_shift_down_aux h hI hs hst ht x (κ := (K : ℝ) + 1) (by positivity))

/-- **The quantile curves are `V`-Lipschitz in time**, for every `θ ∈ (0,1)`. -/
lemma quantile_lipschitz_aux {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) : |quantile m T θ t - quantile m T θ s| ≤ V * (t - s) := by
  have hs' : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hcs := cdf_quantile h hθ s
  have hct := cdf_quantile h hθ t
  rw [clampTime_of_mem hs'] at hcs
  rw [clampTime_of_mem ht'] at hct
  have up : quantile m T θ t ≤ quantile m T θ s + V * (t - s) := by
    rw [quantile_le_iff h hθ, clampTime_of_mem ht']
    calc θ = cdf m (quantile m T θ s) s := hcs.symm
      _ ≤ _ := cdf_shift_up h hI hs hst ht _
  have down : quantile m T θ s ≤ quantile m T θ t + V * (t - s) := by
    rw [quantile_le_iff h hθ, clampTime_of_mem hs']
    have := cdf_shift_down h hI hs hst ht (quantile m T θ t + V * (t - s))
    rw [add_sub_cancel_right, hct] at this
    exact this
  rw [abs_le]; constructor <;> linarith

/-- The quantile curve of every `θ ∈ (0,1)` is `V`-Lipschitz on all of `ℝ` (times are clamped). -/
theorem quantile_lipschitz {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (s t : ℝ) :
    |quantile m T θ t - quantile m T θ s| ≤ V * |t - s| := by
  have hT := h.T_pos.le
  have hV := h.V_nonneg
  have hq : ∀ a, quantile m T θ a = quantile m T θ (clampTime T a) := fun a => by
    unfold quantile; rw [if_pos hθ, if_pos hθ, clampTime_of_mem (clampTime_mem hT a)]
  rw [hq t, hq s]
  have hs' := clampTime_mem hT s
  have ht' := clampTime_mem hT t
  have hb : V * |clampTime T t - clampTime T s| ≤ V * |t - s| :=
    mul_le_mul_of_nonneg_left (abs_clampTime_sub_clampTime T s t) hV
  rcases le_total (clampTime T s) (clampTime T t) with hle | hle
  · have := quantile_lipschitz_aux h hI hθ hs'.1 hle ht'.2
    rw [abs_of_nonneg (sub_nonneg.2 hle)] at hb
    exact this.trans hb
  · have := quantile_lipschitz_aux h hI hθ ht'.1 hle hs'.2
    rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hb
    rw [abs_sub_comm]
    exact this.trans hb

end Comparison

end PDEBase.FokkerPlanck
