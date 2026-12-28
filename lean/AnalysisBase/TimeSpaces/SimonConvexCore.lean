/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.TimeSpaces.SimonConvexKR
import AnalysisBase.TimeSpaces.SimonConvexTime

/-!
# The `L¹` compactness core of Simon's theorem over a domain

An abstract extension operator `X : ExtData μ Ω` (a linear operator on functions on `E`, bounded in
`L¹` and in the `W^{1,1}` translation estimate, vanishing outside a ball and equal to the identity
on `Ω`) turns a sequence `u k` of `C¹` functions on `ℝ × E`, bounded in
`L¹(0,T; W^{1,1}(Ω))` and with `∂ₜ u k` bounded in `L¹((0,T) × Ω)`, into the sequence
`ρ(t) · X (u k (t, ·))` of `L¹(ℝ × E)` functions, where `ρ = timeWeight T` is the tent function
of `(0,T)`. The weight `ρ` makes the time-translation estimate hold with no condition at the
endpoints of `(0,T)`. The sequence is bounded, supported in a fixed ball and equicontinuous under
translations, so the Kolmogorov–Riesz theorem on `ℝ × E` (`exists_subseq_tendsto_eLpNorm_prod`)
gives a convergent subsequence.

* `ExtData`: the abstract extension operator.
* `timeWeight`: the tent function `ρ(t) = max 0 (min t (T - t))`.
* `simon_L1_abstract`: the `ρ`-weighted `L¹((0,T) × Ω)` compactness.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace AnalysisBase.TimeSpaces

noncomputable section

set_option linter.unusedSectionVars false

/-- **The tent function** `ρ(t) = max 0 (min t (T - t))` of the interval `(0,T)`: positive exactly
on `(0,T)`, `1`-Lipschitz and bounded by `T / 2`. -/
def timeWeight (T t : ℝ) : ℝ := max 0 (min t (T - t))

theorem timeWeight_nonneg (T t : ℝ) : 0 ≤ timeWeight T t := le_max_left _ _

theorem continuous_timeWeight (T : ℝ) : Continuous (timeWeight T) :=
  continuous_const.max (continuous_id.min (continuous_const.sub continuous_id))

theorem measurable_timeWeight (T : ℝ) : Measurable (timeWeight T) :=
  (continuous_timeWeight T).measurable

theorem timeWeight_pos_iff {T t : ℝ} : 0 < timeWeight T t ↔ t ∈ Ioo 0 T := by
  simp only [timeWeight, lt_max_iff, lt_irrefl, false_or, lt_min_iff, mem_Ioo, sub_pos]

theorem timeWeight_eq_zero_of_notMem {T t : ℝ} (ht : t ∉ Ioo 0 T) : timeWeight T t = 0 :=
  le_antisymm (not_lt.1 fun h => ht (timeWeight_pos_iff.1 h)) (timeWeight_nonneg T t)

theorem timeWeight_le (T t : ℝ) (hT : 0 < T) : timeWeight T t ≤ T := by
  refine max_le hT.le ?_
  rcases le_total t (T / 2) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem abs_timeWeight_sub_le (T s t : ℝ) : |timeWeight T s - timeWeight T t| ≤ |s - t| := by
  unfold timeWeight
  have h1 : |min s (T - s) - min t (T - t)| ≤ |s - t| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)
    have : T - s - (T - t) = -(s - t) := by ring
    rw [this, abs_neg]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ h1)
  simp

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **An abstract extension operator from `Ω` to `E`.** `ext` is additive, bounded from
`L¹(Ω)` to `L¹(μ)` by `K` (for continuous inputs), vanishes outside the ball of radius `R`,
is the identity on `Ω`, depends measurably on the parameter of a continuous family, and satisfies
the `W^{1,1}` translation estimate `‖ext w (· + v) - ext w‖₁ ≤ ‖v‖ Kx (‖w‖₁ + ‖∇w‖₁)` for `C¹`
inputs. -/
structure ExtData (μ : Measure E) (Ω : Set E) where
  /-- the extension operator -/
  ext : (E → ℝ) → E → ℝ
  /-- the radius of a ball containing the supports -/
  R : ℝ
  /-- the `L¹` bound -/
  K : ℝ≥0∞
  /-- the `W^{1,1}` bound -/
  Kx : ℝ≥0∞
  K_ne_top : K ≠ ⊤
  Kx_ne_top : Kx ≠ ⊤
  sub : ∀ w₁ w₂ : E → ℝ, ext (fun x => w₁ x - w₂ x) = fun x => ext w₁ x - ext w₂ x
  l1 : ∀ w : E → ℝ, Continuous w → ∫⁻ x, ‖ext w x‖ₑ ∂μ ≤ K * ∫⁻ x in Ω, ‖w x‖ₑ ∂μ
  supp : ∀ (w : E → ℝ) (x : E), R < ‖x‖ → ext w x = 0
  eq_on : ∀ (w : E → ℝ) (x : E), x ∈ Ω → ext w x = w x
  meas : ∀ u : ℝ × E → ℝ, Continuous u → Measurable fun z : ℝ × E => ext (fun y => u (z.1, y)) z.2
  translate : ∀ w : E → ℝ, ContDiff ℝ 1 w → ∀ v : E,
    ∫⁻ x, ‖ext w (x + v) - ext w x‖ₑ ∂μ ≤
      ‖v‖ₑ * (Kx * (∫⁻ x in Ω, ‖w x‖ₑ ∂μ + ∫⁻ x in Ω, ‖fderiv ℝ w x‖ₑ ∂μ))

variable {μ : Measure E} {Ω : Set E}

/-- **Algebra of the weighted difference** (first form). -/
theorem lintegral_enorm_sub_mul_le [SFinite μ] {E₁ E₂ : E → ℝ} (h₂ : Measurable E₂) (a b : ℝ) :
    ∫⁻ x, ‖b * E₂ x - a * E₁ x‖ₑ ∂μ ≤ ENNReal.ofReal |b - a| * ∫⁻ x, ‖E₂ x‖ₑ ∂μ +
      ENNReal.ofReal |a| * ∫⁻ x, ‖E₂ x - E₁ x‖ₑ ∂μ := by
  have hpt : ∀ x, ‖b * E₂ x - a * E₁ x‖ₑ ≤ ENNReal.ofReal |b - a| * ‖E₂ x‖ₑ +
      ENNReal.ofReal |a| * ‖E₂ x - E₁ x‖ₑ := by
    intro x
    have : b * E₂ x - a * E₁ x = (b - a) * E₂ x + a * (E₂ x - E₁ x) := by ring
    rw [this]
    refine (enorm_add_le _ _).trans (le_of_eq ?_)
    rw [enorm_mul, enorm_mul]
    simp only [Real.enorm_eq_ofReal_abs]
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left (h₂.enorm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Algebra of the weighted difference** (second form). -/
theorem lintegral_enorm_sub_mul_le' [SFinite μ] {E₁ E₂ : E → ℝ} (h₁ : Measurable E₁) (a b : ℝ) :
    ∫⁻ x, ‖b * E₂ x - a * E₁ x‖ₑ ∂μ ≤ ENNReal.ofReal |b - a| * ∫⁻ x, ‖E₁ x‖ₑ ∂μ +
      ENNReal.ofReal |b| * ∫⁻ x, ‖E₂ x - E₁ x‖ₑ ∂μ := by
  have hpt : ∀ x, ‖b * E₂ x - a * E₁ x‖ₑ ≤ ENNReal.ofReal |b - a| * ‖E₁ x‖ₑ +
      ENNReal.ofReal |b| * ‖E₂ x - E₁ x‖ₑ := by
    intro x
    have : b * E₂ x - a * E₁ x = (b - a) * E₁ x + b * (E₂ x - E₁ x) := by ring
    rw [this]
    refine (enorm_add_le _ _).trans (le_of_eq ?_)
    rw [enorm_mul, enorm_mul]
    simp only [Real.enorm_eq_ofReal_abs]
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left (h₁.enorm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The slice `x ↦ u (t, x)` of a continuous function, and its extension, are measurable. -/
theorem measurable_slice_ext (X : ExtData μ Ω) {u : ℝ × E → ℝ} (hu : Continuous u) (t : ℝ) :
    Measurable fun x => X.ext (fun y => u (t, y)) x :=
  (X.meas u hu).comp measurable_prodMk_left

/-- **The pointwise-in-time estimate of the weighted extension.** -/
theorem lintegral_G_sub_le [SFinite μ] (X : ExtData μ Ω) {T : ℝ} (hT : 0 < T) {u : ℝ × E → ℝ}
    (hu : Continuous u) (t h : ℝ) :
    ∫⁻ x, ‖timeWeight T (t + h) * X.ext (fun y => u (t + h, y)) x -
        timeWeight T t * X.ext (fun y => u (t, y)) x‖ₑ ∂μ ≤
      ENNReal.ofReal |h| *
        ((Ioo 0 T).indicator (fun s => ∫⁻ x, ‖X.ext (fun y => u (s, y)) x‖ₑ ∂μ) t +
          (Ioo 0 T).indicator (fun s => ∫⁻ x, ‖X.ext (fun y => u (s, y)) x‖ₑ ∂μ) (t + h)) +
      {t : ℝ | t ∈ Ioo 0 T ∧ t + h ∈ Ioo 0 T}.indicator (fun t => ENNReal.ofReal T *
        (X.K * ∫⁻ x in Ω, ‖u (t + h, x) - u (t, x)‖ₑ ∂μ)) t := by
  set a := timeWeight T t with ha
  set b := timeWeight T (t + h) with hb
  have hab : |b - a| ≤ |h| := by
    refine (abs_timeWeight_sub_le T (t + h) t).trans ?_
    simp
  have hE₁ : Measurable fun x => X.ext (fun y => u (t, y)) x := measurable_slice_ext X hu t
  have hE₂ : Measurable fun x => X.ext (fun y => u (t + h, y)) x := measurable_slice_ext X hu _
  set N₁ := ∫⁻ x, ‖X.ext (fun y => u (t, y)) x‖ₑ ∂μ with hN₁
  set N₂ := ∫⁻ x, ‖X.ext (fun y => u (t + h, y)) x‖ₑ ∂μ with hN₂
  have hD : ∫⁻ x, ‖X.ext (fun y => u (t + h, y)) x - X.ext (fun y => u (t, y)) x‖ₑ ∂μ ≤
      X.K * ∫⁻ x in Ω, ‖u (t + h, x) - u (t, x)‖ₑ ∂μ := by
    have hc : Continuous fun y : E => u (t + h, y) - u (t, y) :=
      (hu.comp (continuous_const.prodMk continuous_id)).sub
        (hu.comp (continuous_const.prodMk continuous_id))
    have := X.l1 _ hc
    rwa [show X.ext (fun y => u (t + h, y) - u (t, y)) =
      fun x => X.ext (fun y => u (t + h, y)) x - X.ext (fun y => u (t, y)) x from
      X.sub (fun y => u (t + h, y)) (fun y => u (t, y))] at this
  have haT : ENNReal.ofReal |a| ≤ ENNReal.ofReal T := by
    rw [abs_of_nonneg (timeWeight_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (timeWeight_le T t hT)
  have hh : ENNReal.ofReal |b - a| ≤ ENNReal.ofReal |h| := ENNReal.ofReal_le_ofReal hab
  by_cases hta : t ∈ Ioo 0 T <;> by_cases htb : t + h ∈ Ioo 0 T
  · have hmem : t ∈ {t : ℝ | t ∈ Ioo 0 T ∧ t + h ∈ Ioo 0 T} := ⟨hta, htb⟩
    rw [indicator_of_mem hta, indicator_of_mem htb, indicator_of_mem hmem]
    refine (lintegral_enorm_sub_mul_le hE₂ a b).trans ?_
    refine add_le_add ?_ (mul_le_mul' haT hD)
    calc ENNReal.ofReal |b - a| * N₂ ≤ ENNReal.ofReal |h| * N₂ := mul_le_mul' hh le_rfl
      _ ≤ ENNReal.ofReal |h| * (N₁ + N₂) := mul_le_mul' le_rfl le_add_self
  · have hb0 : b = 0 := timeWeight_eq_zero_of_notMem htb
    have hmem : t ∉ {t : ℝ | t ∈ Ioo 0 T ∧ t + h ∈ Ioo 0 T} := fun hh' => htb hh'.2
    rw [indicator_of_mem hta, indicator_of_notMem htb, indicator_of_notMem hmem, add_zero,
      add_zero]
    refine (lintegral_enorm_sub_mul_le' hE₁ a b).trans ?_
    rw [hb0]
    simp only [abs_zero, ENNReal.ofReal_zero, zero_mul, add_zero, zero_sub, abs_neg]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by simpa [hb0] using hab)) le_rfl
  · have ha0 : a = 0 := timeWeight_eq_zero_of_notMem hta
    have hmem : t ∉ {t : ℝ | t ∈ Ioo 0 T ∧ t + h ∈ Ioo 0 T} := fun hh' => hta hh'.1
    rw [indicator_of_notMem hta, indicator_of_mem htb, indicator_of_notMem hmem, add_zero,
      zero_add]
    refine (lintegral_enorm_sub_mul_le hE₂ a b).trans ?_
    rw [ha0]
    simp only [abs_zero, ENNReal.ofReal_zero, zero_mul, add_zero, sub_zero]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by simpa [ha0] using hab)) le_rfl
  · have ha0 : a = 0 := timeWeight_eq_zero_of_notMem hta
    have hb0 : b = 0 := timeWeight_eq_zero_of_notMem htb
    refine (lintegral_enorm_sub_mul_le hE₂ a b).trans ?_
    rw [ha0, hb0]
    simp

/-- Measurability of the `L¹` norm of the slices of a measurable function. -/
theorem measurable_lintegral_slice {ν : Measure E} [SFinite ν] {F : ℝ × E → ℝ} (hF : Measurable F) :
    Measurable fun t : ℝ => ∫⁻ x, ‖F (t, x)‖ₑ ∂ν :=
  Measurable.lintegral_prod_right' (f := fun p : ℝ × E => ‖F p‖ₑ) hF.enorm

variable [μ.IsAddHaarMeasure]

/-- **Time translations of the weighted extension.** -/
theorem lintegral_G_time_le (X : ExtData μ Ω) {T : ℝ} (hT : 0 < T) {u : ℝ × E → ℝ}
    (hu : ContDiff ℝ 1 u) {A B : ℝ≥0∞}
    (hA : ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖u (t, x)‖ₑ ∂μ ≤ A)
    (hB : ∫⁻ z in Ioo 0 T ×ˢ Ω, ‖fderiv ℝ u z ((1 : ℝ), (0 : E))‖ₑ
      ∂((volume : Measure ℝ).prod μ) ≤ B) (h : ℝ) :
    ∫⁻ t, ∫⁻ x, ‖timeWeight T (t + h) * X.ext (fun y => u (t + h, y)) x -
        timeWeight T t * X.ext (fun y => u (t, y)) x‖ₑ ∂μ ≤
      ENNReal.ofReal |h| * (X.K * A + X.K * A) +
        ENNReal.ofReal T * (X.K * (ENNReal.ofReal |h| * B)) := by
  have huc : Continuous u := hu.continuous
  set Nn : ℝ → ℝ≥0∞ := fun s => ∫⁻ x, ‖X.ext (fun y => u (s, y)) x‖ₑ ∂μ with hNn
  have hNm : Measurable Nn :=
    measurable_lintegral_slice (F := fun z : ℝ × E => X.ext (fun y => u (z.1, y)) z.2)
      (X.meas u huc)
  set I₁ : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) T).indicator Nn with hI₁
  have hI₁m : Measurable I₁ := hNm.indicator measurableSet_Ioo
  set S : Set ℝ := {t : ℝ | t ∈ Ioo 0 T ∧ t + h ∈ Ioo 0 T} with hS
  have hSm : MeasurableSet S :=
    measurableSet_Ioo.inter ((measurableSet_Ioo).preimage (measurable_id.add_const h))
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal T *
    (X.K * ∫⁻ x in Ω, ‖u (t + h, x) - u (t, x)‖ₑ ∂μ) with hf
  have hdm : Measurable fun t : ℝ => ∫⁻ x in Ω, ‖u (t + h, x) - u (t, x)‖ₑ ∂μ :=
    measurable_lintegral_slice (ν := μ.restrict Ω)
      (F := fun z : ℝ × E => u (z.1 + h, z.2) - u z)
      ((huc.comp (by fun_prop : Continuous fun z : ℝ × E => (z.1 + h, z.2))).sub huc).measurable
  have hfm : Measurable f := (hdm.const_mul _).const_mul _
  calc ∫⁻ t, ∫⁻ x, ‖timeWeight T (t + h) * X.ext (fun y => u (t + h, y)) x -
        timeWeight T t * X.ext (fun y => u (t, y)) x‖ₑ ∂μ
      ≤ ∫⁻ t, (ENNReal.ofReal |h| * (I₁ t + I₁ (t + h)) + S.indicator f t) :=
        lintegral_mono fun t => lintegral_G_sub_le X hT huc t h
    _ = ENNReal.ofReal |h| * ((∫⁻ t, I₁ t) + ∫⁻ t, I₁ (t + h)) + ∫⁻ t, S.indicator f t := by
        have hm1 : Measurable fun t => ENNReal.ofReal |h| * (I₁ t + I₁ (t + h)) :=
          (hI₁m.add (hI₁m.comp (measurable_id.add_const h))).const_mul _
        rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hI₁m]
    _ = ENNReal.ofReal |h| * ((∫⁻ t, I₁ t) + ∫⁻ t, I₁ t) + ∫⁻ t, S.indicator f t := by
        rw [lintegral_add_right_eq_self I₁ h]
    _ ≤ ENNReal.ofReal |h| * (X.K * A + X.K * A) +
        ENNReal.ofReal T * (X.K * (ENNReal.ofReal |h| * B)) := by
        refine add_le_add ?_ ?_
        · have h1 : ∫⁻ t, I₁ t ≤ X.K * A := by
            rw [hI₁, lintegral_indicator measurableSet_Ioo]
            calc ∫⁻ t in Ioo 0 T, Nn t
                ≤ ∫⁻ t in Ioo 0 T, X.K * ∫⁻ x in Ω, ‖u (t, x)‖ₑ ∂μ := by
                  refine lintegral_mono fun t => ?_
                  exact X.l1 _ (huc.comp (continuous_const.prodMk continuous_id))
              _ = X.K * ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖u (t, x)‖ₑ ∂μ :=
                  lintegral_const_mul' _ _ X.K_ne_top
              _ ≤ X.K * A := mul_le_mul' le_rfl hA
          exact mul_le_mul' le_rfl (add_le_add h1 h1)
        · rw [lintegral_indicator hSm, hf, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ X.K_ne_top]
          refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
          exact (lintegral_time_translate_le hu T h Ω).trans (mul_le_mul' le_rfl hB)

/-- **Space translations of the weighted extension.** -/
theorem lintegral_G_space_le (X : ExtData μ Ω) {T : ℝ} (hT : 0 < T) {u : ℝ × E → ℝ}
    (hu : ContDiff ℝ 1 u) {A A' : ℝ≥0∞}
    (hA : ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖u (t, x)‖ₑ ∂μ ≤ A)
    (hA' : ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖fderiv ℝ (fun y => u (t, y)) x‖ₑ ∂μ ≤ A') (w : E) :
    ∫⁻ t, ∫⁻ x, ‖timeWeight T t * X.ext (fun y => u (t, y)) (x + w) -
        timeWeight T t * X.ext (fun y => u (t, y)) x‖ₑ ∂μ ≤
      ENNReal.ofReal T * (‖w‖ₑ * (X.Kx * (A + A'))) := by
  have huc : Continuous u := hu.continuous
  have hslice : ∀ t : ℝ, ContDiff ℝ 1 fun y : E => u (t, y) := fun t =>
    hu.comp (contDiff_const.prodMk contDiff_id)
  set a : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Ω, ‖u (t, x)‖ₑ ∂μ with ha
  set b : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Ω, ‖fderiv ℝ (fun y => u (t, y)) x‖ₑ ∂μ with hb
  have ham : Measurable a :=
    measurable_lintegral_slice (ν := μ.restrict Ω) (F := u) huc.measurable
  have hpt : ∀ t : ℝ, ∫⁻ x, ‖timeWeight T t * X.ext (fun y => u (t, y)) (x + w) -
      timeWeight T t * X.ext (fun y => u (t, y)) x‖ₑ ∂μ ≤
      ENNReal.ofReal (timeWeight T t) * (‖w‖ₑ * (X.Kx * (a t + b t))) := by
    intro t
    have e1 : ∀ x, timeWeight T t * X.ext (fun y => u (t, y)) (x + w) -
        timeWeight T t * X.ext (fun y => u (t, y)) x =
        timeWeight T t * (X.ext (fun y => u (t, y)) (x + w) - X.ext (fun y => u (t, y)) x) :=
      fun x => by ring
    simp_rw [e1, enorm_mul]
    rw [lintegral_const_mul' _ _ (by simp), Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (timeWeight_nonneg _ _)]
    exact mul_le_mul' le_rfl (X.translate _ (hslice t) w)
  set c : ℝ≥0∞ := ENNReal.ofReal T * (‖w‖ₑ * X.Kx) with hc
  have hcne : c ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top enorm_ne_top X.Kx_ne_top)
  calc ∫⁻ t, ∫⁻ x, ‖timeWeight T t * X.ext (fun y => u (t, y)) (x + w) -
        timeWeight T t * X.ext (fun y => u (t, y)) x‖ₑ ∂μ
      ≤ ∫⁻ t, (Ioo (0 : ℝ) T).indicator (fun t => c * (a t + b t)) t := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t ∈ Ioo 0 T
        · rw [indicator_of_mem ht]
          refine (hpt t).trans ?_
          have : ENNReal.ofReal (timeWeight T t) ≤ ENNReal.ofReal T :=
            ENNReal.ofReal_le_ofReal (timeWeight_le T t hT)
          calc ENNReal.ofReal (timeWeight T t) * (‖w‖ₑ * (X.Kx * (a t + b t)))
              ≤ ENNReal.ofReal T * (‖w‖ₑ * (X.Kx * (a t + b t))) := mul_le_mul' this le_rfl
            _ = c * (a t + b t) := by rw [hc]; ring
        · rw [indicator_of_notMem ht, timeWeight_eq_zero_of_notMem ht]
          simp
    _ = c * ∫⁻ t in Ioo 0 T, (a t + b t) := by
        rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ hcne]
    _ ≤ c * (A + A') := by
        refine mul_le_mul' le_rfl ?_
        rw [lintegral_add_left ham]
        exact add_le_add hA hA'
    _ = ENNReal.ofReal T * (‖w‖ₑ * (X.Kx * (A + A'))) := by rw [hc]; ring

/-- A small `δ` making `s * C < ε` for all `0 ≤ s < δ`. -/
theorem exists_delta_mul_lt {C : ℝ≥0∞} (hC : C ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s < δ → ENNReal.ofReal s * C < ENNReal.ofReal ε := by
  refine ⟨ε / (C.toReal + 1), by positivity, fun s hs hsδ => ?_⟩
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hs]
  refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
  have h1 : s * (C.toReal + 1) < ε := by
    rwa [lt_div_iff₀ (by positivity)] at hsδ
  nlinarith [ENNReal.toReal_nonneg (a := C)]

/-- **The `ρ`-weighted `L¹` compactness over a domain, for an abstract extension operator.**
Let `u k` be `C¹` functions on `ℝ × E` with `∫₀ᵀ ‖u k (t)‖_{L¹(Ω)} dt ≤ A`,
`∫₀ᵀ ‖∇ₓ u k (t)‖_{L¹(Ω)} dt ≤ A'` and `‖∂ₜ u k‖_{L¹((0,T) × Ω)} ≤ B`. Then a subsequence of `u k`
converges, in `L¹((0,T) × Ω)` with the weight `timeWeight T`, to a measurable `F`. -/
theorem simon_L1_abstract (X : ExtData μ Ω) (hΩ : MeasurableSet Ω) {T : ℝ} (hT : 0 < T)
    {u : ℕ → ℝ × E → ℝ} (hu : ∀ k, ContDiff ℝ 1 (u k)) {A A' B : ℝ≥0∞} (hA_top : A ≠ ⊤)
    (hA'_top : A' ≠ ⊤) (hB_top : B ≠ ⊤)
    (hA : ∀ k, ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖u k (t, x)‖ₑ ∂μ ≤ A)
    (hA' : ∀ k, ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖fderiv ℝ (fun y => u k (t, y)) x‖ₑ ∂μ ≤ A')
    (hB : ∀ k, ∫⁻ z in Ioo 0 T ×ˢ Ω, ‖fderiv ℝ (u k) z ((1 : ℝ), (0 : E))‖ₑ
      ∂((volume : Measure ℝ).prod μ) ≤ B) :
    ∃ (F : ℝ × E → ℝ) (φ : ℕ → ℕ), Measurable F ∧ StrictMono φ ∧
      Tendsto (fun k => ∫⁻ z in Ioo 0 T ×ˢ Ω, ENNReal.ofReal (timeWeight T z.1) *
        ‖u (φ k) z - F z‖ₑ ∂((volume : Measure ℝ).prod μ)) atTop (𝓝 0) := by
  classical
  set lam : Measure (ℝ × E) := (volume : Measure ℝ).prod μ with hlam
  set G : ℕ → ℝ × E → ℝ := fun k z => timeWeight T z.1 * X.ext (fun y => u k (z.1, y)) z.2
    with hG
  have huc : ∀ k, Continuous (u k) := fun k => (hu k).continuous
  have hGm : ∀ k, Measurable (G k) := fun k =>
    ((measurable_timeWeight T).comp measurable_fst).mul (X.meas _ (huc k))
  -- the `L¹` bound
  set M : ℝ≥0∞ := ENNReal.ofReal T * (X.K * A) with hM
  have hMne : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top X.K_ne_top hA_top)
  have hL1 : ∀ k, ∫⁻ z, ‖G k z‖ₑ ∂lam ≤ M := by
    intro k
    rw [hlam, lintegral_prod _ (hGm k).enorm.aemeasurable]
    have hpt : ∀ t : ℝ, ∫⁻ x, ‖G k (t, x)‖ₑ ∂μ ≤ (Ioo (0 : ℝ) T).indicator
        (fun t => ENNReal.ofReal T * (X.K * ∫⁻ x in Ω, ‖u k (t, x)‖ₑ ∂μ)) t := by
      intro t
      by_cases ht : t ∈ Ioo 0 T
      · rw [indicator_of_mem ht]
        have e1 : ∀ x, ‖G k (t, x)‖ₑ = ENNReal.ofReal (timeWeight T t) *
            ‖X.ext (fun y => u k (t, y)) x‖ₑ := fun x => by
          simp only [hG, enorm_mul, Real.enorm_eq_ofReal_abs,
            abs_of_nonneg (timeWeight_nonneg _ _)]
        simp_rw [e1]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (timeWeight_le T t hT)) ?_
        exact X.l1 _ ((huc k).comp (continuous_const.prodMk continuous_id))
      · rw [indicator_of_notMem ht]
        have : timeWeight T t = 0 := timeWeight_eq_zero_of_notMem ht
        simp [hG, this]
    calc ∫⁻ t, ∫⁻ x, ‖G k (t, x)‖ₑ ∂μ ≤ ∫⁻ t, (Ioo (0 : ℝ) T).indicator
          (fun t => ENNReal.ofReal T * (X.K * ∫⁻ x in Ω, ‖u k (t, x)‖ₑ ∂μ)) t :=
          lintegral_mono hpt
      _ = ENNReal.ofReal T * (X.K * ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖u k (t, x)‖ₑ ∂μ) := by
          rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ X.K_ne_top]
      _ ≤ M := mul_le_mul' le_rfl (mul_le_mul' le_rfl (hA k))
  have hmem : ∀ k, MemLp (G k) 1 lam := fun k => by
    rw [memLp_one_iff_integrable]
    refine ⟨(hGm k).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact lt_of_le_of_lt (hL1 k) hMne.lt_top
  have hb : ∀ k, eLpNorm (G k) 1 lam ≤ M := fun k => by
    rw [eLpNorm_one_eq_lintegral_enorm (hGm k).aestronglyMeasurable]
    exact hL1 k
  have hsupp : ∀ k (z : ℝ × E), max T X.R < |z.1| ∨ max T X.R < ‖z.2‖ → G k z = 0 := by
    intro k z hz
    rcases hz with hz | hz
    · have : z.1 ∉ Ioo 0 T := by
        intro hmem'
        have h1 : |z.1| = z.1 := abs_of_pos hmem'.1
        have := (le_max_left T X.R).trans_lt hz
        rw [h1] at this
        exact absurd hmem'.2 (not_lt.2 this.le)
      simp [hG, timeWeight_eq_zero_of_notMem this]
    · have := X.supp (fun y => u k (z.1, y)) z.2 ((le_max_right T X.R).trans_lt hz)
      simp [hG, this]
  set C₁ : ℝ≥0∞ := (X.K * A + X.K * A) + ENNReal.ofReal T * (X.K * B) with hC₁
  set C₂ : ℝ≥0∞ := ENNReal.ofReal T * (X.Kx * (A + A')) with hC₂
  have hC₁ne : C₁ ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩
    · exact ENNReal.mul_ne_top X.K_ne_top hA_top
    · exact ENNReal.mul_ne_top X.K_ne_top hA_top
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top X.K_ne_top hB_top)
  have hC₂ne : C₂ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top X.Kx_ne_top (ENNReal.add_ne_top.2 ⟨hA_top, hA'_top⟩))
  have hshift : ∀ (k : ℕ) (h : ℝ) (w : E), Measurable fun z : ℝ × E =>
      G k (z.1 + h, z.2 + w) - G k z := fun k h w =>
    ((hGm k).comp (by fun_prop : Measurable fun z : ℝ × E => (z.1 + h, z.2 + w))).sub (hGm k)
  have hmod : ∀ (k : ℕ) (h : ℝ) (w : E), ∫⁻ z, ‖G k (z.1 + h, z.2 + w) - G k z‖ₑ ∂lam ≤
      ENNReal.ofReal |h| * C₁ + ENNReal.ofReal ‖w‖ * C₂ := by
    intro k h w
    rw [hlam, lintegral_prod _ (hshift k h w).enorm.aemeasurable]
    have hpt : ∀ t : ℝ, ∫⁻ x, ‖G k (t + h, x + w) - G k (t, x)‖ₑ ∂μ ≤
        (∫⁻ x, ‖G k (t + h, x) - G k (t, x)‖ₑ ∂μ) +
          ∫⁻ x, ‖G k (t, x + w) - G k (t, x)‖ₑ ∂μ := by
      intro t
      calc ∫⁻ x, ‖G k (t + h, x + w) - G k (t, x)‖ₑ ∂μ
          ≤ ∫⁻ x, (‖G k (t + h, x + w) - G k (t, x + w)‖ₑ +
              ‖G k (t, x + w) - G k (t, x)‖ₑ) ∂μ := by
            refine lintegral_mono fun x => ?_
            have := enorm_add_le (G k (t + h, x + w) - G k (t, x + w))
              (G k (t, x + w) - G k (t, x))
            rwa [sub_add_sub_cancel] at this
        _ = (∫⁻ x, ‖G k (t + h, x + w) - G k (t, x + w)‖ₑ ∂μ) +
              ∫⁻ x, ‖G k (t, x + w) - G k (t, x)‖ₑ ∂μ := by
            refine lintegral_add_left ?_ _
            exact (((hGm k).comp (by fun_prop : Measurable fun x : E => (t + h, x + w))).sub
              ((hGm k).comp (by fun_prop : Measurable fun x : E => (t, x + w)))).enorm
        _ = _ := by
            rw [lintegral_add_right_eq_self (fun x => ‖G k (t + h, x) - G k (t, x)‖ₑ) w]
    have hPm : Measurable fun t : ℝ => ∫⁻ x, ‖G k (t + h, x) - G k (t, x)‖ₑ ∂μ :=
      measurable_lintegral_slice (F := fun z : ℝ × E => G k (z.1 + h, z.2) - G k z)
        (((hGm k).comp (by fun_prop : Measurable fun z : ℝ × E => (z.1 + h, z.2))).sub (hGm k))
    calc ∫⁻ t, ∫⁻ x, ‖G k (t + h, x + w) - G k (t, x)‖ₑ ∂μ
        ≤ ∫⁻ t, ((∫⁻ x, ‖G k (t + h, x) - G k (t, x)‖ₑ ∂μ) +
          ∫⁻ x, ‖G k (t, x + w) - G k (t, x)‖ₑ ∂μ) := lintegral_mono hpt
      _ = (∫⁻ t, ∫⁻ x, ‖G k (t + h, x) - G k (t, x)‖ₑ ∂μ) +
          ∫⁻ t, ∫⁻ x, ‖G k (t, x + w) - G k (t, x)‖ₑ ∂μ := lintegral_add_left hPm _
      _ ≤ ENNReal.ofReal |h| * C₁ + ENNReal.ofReal ‖w‖ * C₂ := by
          refine add_le_add ?_ ?_
          · refine (lintegral_G_time_le X hT (hu k) (hA k) (hB k) h).trans (le_of_eq ?_)
            rw [hC₁]; ring
          · refine (lintegral_G_space_le X hT (hu k) (hA k) (hA' k) w).trans (le_of_eq ?_)
            rw [hC₂, ← ofReal_norm]; ring
  have htr : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (h : ℝ) (w : E), |h| < δ → ‖w‖ < δ → ∀ k,
      eLpNorm (fun z : ℝ × E => G k (z.1 + h, z.2 + w) - G k z) 1 lam < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := exists_delta_mul_lt (ENNReal.add_ne_top.2 ⟨hC₁ne, hC₂ne⟩) hε
    refine ⟨δ, hδ, fun h w hh hw k => ?_⟩
    rw [eLpNorm_one_eq_lintegral_enorm (hshift k h w).aestronglyMeasurable]
    refine lt_of_le_of_lt (hmod k h w) ?_
    set s := max |h| ‖w‖ with hs
    have hs0 : 0 ≤ s := (abs_nonneg h).trans (le_max_left _ _)
    have hsδ : s < δ := max_lt hh hw
    calc ENNReal.ofReal |h| * C₁ + ENNReal.ofReal ‖w‖ * C₂
        ≤ ENNReal.ofReal s * C₁ + ENNReal.ofReal s * C₂ :=
          add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
            (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)
      _ = ENNReal.ofReal s * (C₁ + C₂) := (mul_add _ _ _).symm
      _ < ENNReal.ofReal ε := hδ' s hs0 hsδ
  obtain ⟨φ, g, hφ, hg, hlim⟩ := exists_subseq_tendsto_eLpNorm_prod μ le_rfl ENNReal.one_ne_top
    (R := max T X.R) (f := G) hmem hsupp hMne hb htr
  -- the limit
  have hgm : Measurable (hg.aestronglyMeasurable.mk g) :=
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgae : g =ᵐ[lam] hg.aestronglyMeasurable.mk g := hg.aestronglyMeasurable.ae_eq_mk
  set gm := hg.aestronglyMeasurable.mk g with hgmdef
  refine ⟨fun z => gm z / timeWeight T z.1, φ, ?_, hφ, ?_⟩
  · exact hgm.div ((measurable_timeWeight T).comp measurable_fst)
  · have hQ : MeasurableSet (Ioo (0 : ℝ) T ×ˢ Ω) := measurableSet_Ioo.prod hΩ
    have hbound : ∀ k, ∫⁻ z in Ioo 0 T ×ˢ Ω, ENNReal.ofReal (timeWeight T z.1) *
        ‖u (φ k) z - gm z / timeWeight T z.1‖ₑ ∂lam ≤ eLpNorm (G (φ k) - g) 1 lam := by
      intro k
      have hc : ∫⁻ z in Ioo 0 T ×ˢ Ω, ENNReal.ofReal (timeWeight T z.1) *
          ‖u (φ k) z - gm z / timeWeight T z.1‖ₑ ∂lam =
          ∫⁻ z in Ioo 0 T ×ˢ Ω, ‖G (φ k) z - gm z‖ₑ ∂lam := by
        refine setLIntegral_congr_fun hQ fun z hz => ?_
        have hpos : 0 < timeWeight T z.1 := timeWeight_pos_iff.2 hz.1
        have hext : X.ext (fun y => u (φ k) (z.1, y)) z.2 = u (φ k) z := by
          rw [X.eq_on _ _ hz.2]
        have e1 : G (φ k) z - gm z = timeWeight T z.1 * (u (φ k) z - gm z / timeWeight T z.1) := by
          simp only [hG, hext]
          field_simp
        rw [e1, enorm_mul, Real.enorm_eq_ofReal_abs (timeWeight T z.1), abs_of_pos hpos]
      rw [hc]
      refine (setLIntegral_le_lintegral _ _).trans ?_
      have : eLpNorm (G (φ k) - g) 1 lam = eLpNorm (G (φ k) - gm) 1 lam :=
        eLpNorm_congr_ae (by filter_upwards [hgae] with z hz; simp [hz])
      rw [this, eLpNorm_one_eq_lintegral_enorm ((hGm _).sub hgm).aestronglyMeasurable]
      rfl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) hbound

end Abstract

end

end AnalysisBase.TimeSpaces
