/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.EssentialVariation

/-!
# The variation of an interval is at most the essential variation

Evans–Gariepy, Theorem 5.21 (p. 245), the inequality `‖Df‖(a, b) ≤ ess V_a^b f`
(step 1 of the book's proof). Instead of mollifying, the proof averages the sums over the grids
`s + j h` over the offset `s ∈ [0, h)` (a box kernel).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- A grid sum is bounded by the variation on any set containing the grid points. -/
theorem grid_sum_le (f : ℝ → ℝ) (P : Set ℝ) {x₀ h : ℝ} (hh : 0 < h) {m n : ℕ}
    (hP : ∀ i ∈ Finset.Icc m n, x₀ + (i : ℝ) * h ∈ P) :
    ENNReal.ofReal (∑ i ∈ Finset.Ico m n, |f (x₀ + ((i : ℝ) + 1) * h) - f (x₀ + (i : ℝ) * h)|)
      ≤ eVariationOn f P := by
  have hmono : MonotoneOn (fun i : ℕ => x₀ + (i : ℝ) * h) (Icc m n) := fun i _ j _ hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    simp only
    nlinarith
  have := eVariationOn.sum_le_of_monotoneOn_Icc (f := f) hmono
    (fun i hi => hP i (Finset.mem_Icc.2 hi))
  refine le_trans (le_of_eq ?_) this
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edist_dist, Real.dist_eq]
  push_cast
  rfl

/-- Approximate continuity at a point of an open interval only depends on the function near the
point: it passes from `g` to any `f` which agrees with `g` on the interval. -/
theorem approxContinuousAtReal_of_eqOn {f g : ℝ → ℝ} {a b t : ℝ}
    (hgf : ∀ y ∈ Ioo a b, g y = f y) (ht : t ∈ Ioo a b) (h : ApproxContinuousAtReal g t) :
    ApproxContinuousAtReal f t := by
  intro ε hε
  refine (h ε hε).congr' ?_
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo t ht
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hB : closedBall t r ⊆ Ioo a b := fun y hy =>
    hsub (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hr.2))
  have hset : closedBall t r ∩ {y | ε ≤ |g y - g t|} =
      closedBall t r ∩ {y | ε ≤ |f y - f t|} := by
    ext y
    simp only [mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hy => ?_
    rw [hgf y (hB hy), hgf t ht]
  rw [hset]

/-- **The difference-quotient limit.** For `g` integrable and `φ` of class `C¹` with compact
support, `∫ g (x) (φ (x - h) - φ x) / h dx → -∫ g φ'` as `h → 0⁺`. -/
theorem tendsto_integral_shift_quotient {g : ℝ → ℝ} (hg : Integrable g volume) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun h : ℝ => ∫ x, g x * ((φ (x - h) - φ x) / h)) (𝓝[>] 0)
      (𝓝 (-∫ x, g x * deriv φ x)) := by
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by norm_num)
  rw [← integral_neg]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (L : ℝ) * |g x|) ?_ ?_
    ?_ ?_
  · refine Eventually.of_forall fun h => ?_
    have hcont : Continuous fun x => (φ (x - h) - φ x) / h := by
      have := hφ.continuous
      fun_prop
    exact hg.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    refine Eventually.of_forall fun x => ?_
    have hh : (0 : ℝ) < h := hh
    have h1 : |φ (x - h) - φ x| ≤ L * h := by
      have := hL.dist_le_mul (x - h) x
      rw [Real.dist_eq, Real.dist_eq] at this
      simpa [abs_sub_comm, abs_of_pos hh] using this
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hh, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_iff₀ hh]; exact h1
  · exact (hg.abs.const_mul _)
  · refine Eventually.of_forall fun x => ?_
    have hd : HasDerivAt φ (deriv φ x) x := (hφ.differentiable (by norm_num) x).hasDerivAt
    have h1 := hd.tendsto_slope_zero_left
    have h2 : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 (-0)) := continuous_neg.tendsto 0
        rw [neg_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hh' : (0 : ℝ) < h := hh
        exact neg_neg_of_pos hh'
    have h3 := ((h1.comp h2).neg).const_mul (g x)
    have h4 : Tendsto (fun h : ℝ => g x * ((φ (x - h) - φ x) / h)) (𝓝[>] 0)
        (𝓝 (g x * -deriv φ x)) := by
      refine h3.congr fun h => ?_
      simp only [Function.comp, smul_eq_mul, inv_neg]
      rw [← sub_eq_add_neg]
      ring
    rwa [mul_neg] at h4

/-- **Averaging over the offset of a grid.** For `G` integrable and supported in `[c, d]`,
`∫₀^h ∑_{i < N} G (c - h + s + i h) ds = ∫ G`, once the grid reaches past `d`. -/
theorem integral_grid_sum_eq {G : ℝ → ℝ} (hG : Integrable G volume) {c d h : ℝ} (hh : 0 < h)
    {N : ℕ} (hsupp : ∀ x, G x ≠ 0 → c ≤ x ∧ x ≤ d) (hN : d ≤ c - h + N * h) :
    ∫ s in (0 : ℝ)..h, ∑ i ∈ Finset.range N, G (c - h + s + i * h) = ∫ x, G x := by
  have e : ∀ i : ℕ, (fun s => G (c - h + s + i * h)) = fun s => G (s + (c - h + i * h)) := by
    intro i; funext s; ring_nf
  have hint : ∀ i : ℕ, IntervalIntegrable (fun s => G (c - h + s + i * h)) volume 0 h := by
    intro i
    rw [e i]
    exact (hG.comp_add_right _).intervalIntegrable
  have h1 : ∀ i ∈ Finset.range N, ∫ s in (0 : ℝ)..h, G (c - h + s + i * h) =
      ∫ x in (c - h + i * h)..(c - h + ((i + 1 : ℕ) : ℝ) * h), G x := by
    intro i _
    have := intervalIntegral.integral_comp_add_right (fun x => G x) (a := 0) (b := h)
      (c - h + i * h)
    rw [e i, this]
    congr 1 <;> push_cast <;> ring
  rw [intervalIntegral.integral_finsetSum (fun i _ => hint i), Finset.sum_congr rfl h1]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => c - h + k * h)
    (fun k _ => hG.intervalIntegrable)]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine intervalIntegral.integral_eq_integral_of_support_subset ?_
  intro x hx
  have := hsupp x hx
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- **A grid sum of one offset is bounded by the essential variation.** Let `φ` with `|φ| ≤ 1`
vanish outside `[c, d] ⊆ (a, b)`, `0 < h < b - d`, and suppose every grid point
`x₀ + i h`, `x₀ = c - h + s`, `0 < s < h`, is a point of approximate continuity of `g`, which
agrees with `f` on `(a, b)`. Then `∑ φ (t i) (g (t (i+1)) - g (t i)) ≤ ess V_a^b f`. -/
theorem grid_term_sum_le {f g φ : ℝ → ℝ} {a b c d h s : ℝ} (hgf : ∀ t ∈ Ioo a b, g t = f t)
    (hφ : ∀ x, |φ x| ≤ 1) (hφ0 : ∀ x, φ x ≠ 0 → c ≤ x ∧ x ≤ d) (hac : a < c) (hcd : c ≤ d)
    (hh : 0 < h) (hhb : h < b - d) {N : ℕ} (hN : d - c + h ≤ N * h)
    (hs : s ∈ Ioo 0 h) (hA : ∀ i : ℕ, ApproxContinuousAtReal g (c - h + s + i * h))
    (hess : essVariation f a b ≠ ⊤) :
    ∑ i ∈ Finset.range N, φ (c - h + s + i * h) *
        (g (c - h + s + (i + 1) * h) - g (c - h + s + i * h)) ≤ (essVariation f a b).toReal := by
  set x₀ := c - h + s with hx₀
  set a' : ℝ := (d - x₀) / h with ha'
  have hx₀c : x₀ < c := by rw [hx₀]; linarith [hs.2]
  have ha'0 : 0 ≤ a' := by
    rw [ha']; exact div_nonneg (by linarith) hh.le
  set n : ℕ := ⌊a'⌋₊ + 1 with hn
  have hnN : n ≤ N := by
    have : a' < N := by
      rw [ha', div_lt_iff₀ hh]; nlinarith [hs.1, hs.2]
    have := (Nat.floor_lt ha'0).2 this
    omega
  have hsub : Finset.Ico 1 n ⊆ Finset.range N := fun i hi => by
    rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
  have hzero : ∀ i ∈ Finset.range N, i ∉ Finset.Ico 1 n →
      φ (x₀ + i * h) * (g (x₀ + (i + 1) * h) - g (x₀ + i * h)) = 0 := by
    intro i _ hi
    have : φ (x₀ + i * h) = 0 := by
      by_contra hne
      have hb := hφ0 _ hne
      rw [Finset.mem_Ico, not_and_or] at hi
      rcases hi with hi | hi
      · have : i = 0 := by omega
        subst this
        simp at hb
        linarith [hb.1]
      · have hi' : ⌊a'⌋₊ < i := by omega
        have := (Nat.floor_lt ha'0).1 hi'
        rw [ha', div_lt_iff₀ hh] at this
        linarith [hb.2]
    rw [this, zero_mul]
  have hrw : ∑ i ∈ Finset.range N, φ (x₀ + i * h) * (g (x₀ + (i + 1) * h) - g (x₀ + i * h)) =
      ∑ i ∈ Finset.Ico 1 n, φ (x₀ + i * h) * (g (x₀ + (i + 1) * h) - g (x₀ + i * h)) :=
    (Finset.sum_subset hsub hzero).symm
  rw [hrw]
  -- the points of the block lie in the interval and are points of approximate continuity of `f`
  have hpt : ∀ i ∈ Finset.Icc 1 n, c ≤ x₀ + i * h ∧ x₀ + i * h ≤ d + h := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    have hin : (i : ℝ) ≤ ⌊a'⌋₊ + 1 := by exact_mod_cast hi.2
    have hfl : (⌊a'⌋₊ : ℝ) ≤ a' := Nat.floor_le ha'0
    have hah : a' * h = d - x₀ := by rw [ha']; field_simp
    constructor
    · nlinarith [hs.1]
    · nlinarith
  have hP : ∀ i ∈ Finset.Icc 1 n, x₀ + (i : ℝ) * h ∈
      Ioo a b ∩ {t | ApproxContinuousAtReal f t} := by
    intro i hi
    obtain ⟨h1, h2⟩ := hpt i hi
    have hI : x₀ + i * h ∈ Ioo a b := ⟨by linarith, by linarith⟩
    exact ⟨hI, approxContinuousAtReal_of_eqOn hgf hI (hA i)⟩
  have hgrid : ENNReal.ofReal (∑ i ∈ Finset.Ico 1 n, |f (x₀ + ((i : ℝ) + 1) * h) -
      f (x₀ + (i : ℝ) * h)|) ≤ essVariation f a b := grid_sum_le f _ hh hP
  rw [ENNReal.ofReal_le_iff_le_toReal hess] at hgrid
  refine le_trans ?_ hgrid
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_Ico.1 hi
  have hI1 : x₀ + (i : ℝ) * h ∈ Ioo a b := (hP i (Finset.mem_Icc.2 ⟨hi'.1, hi'.2.le⟩)).1
  have hI2 : x₀ + ((i : ℝ) + 1) * h ∈ Ioo a b := by
    have := (hP (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1
    simpa using this
  rw [hgf _ hI1, hgf _ hI2]
  calc _ ≤ |φ (x₀ + i * h)| * |f (x₀ + (i + 1) * h) - f (x₀ + i * h)| := by
        rw [← abs_mul]; exact le_abs_self _
    _ ≤ 1 * |f (x₀ + (i + 1) * h) - f (x₀ + i * h)| :=
        mul_le_mul_of_nonneg_right (hφ _) (abs_nonneg _)
    _ = _ := one_mul _

/-- Shifting the variable moves the difference onto the test function. -/
theorem integral_mul_shift_sub {g φ : ℝ → ℝ} (hg : Integrable g volume) (hφ : Continuous φ)
    (hb : ∀ x, |φ x| ≤ 1) (h : ℝ) :
    Integrable (fun x => φ x * (g (x + h) - g x)) volume ∧
      ∫ x, φ x * (g (x + h) - g x) = ∫ x, g x * (φ (x - h) - φ x) := by
  have hbd : ∀ x, ‖φ x‖ ≤ 1 := fun x => by simpa using hb x
  have i1 : Integrable (fun x => φ x * g (x + h)) volume :=
    (hg.comp_add_right h).bdd_mul hφ.aestronglyMeasurable (c := 1) (Eventually.of_forall hbd)
  have i2 : Integrable (fun x => φ x * g x) volume :=
    hg.bdd_mul hφ.aestronglyMeasurable (c := 1) (Eventually.of_forall hbd)
  have i3 : Integrable (fun x => φ (x - h) * g x) volume :=
    hg.bdd_mul (hφ.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun x => hbd _)
  refine ⟨?_, ?_⟩
  · have := i1.sub i2
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, mul_sub]
  
  have e1 : ∫ x, φ x * g (x + h) = ∫ x, φ (x - h) * g x := by
    have := integral_add_right_eq_self (μ := volume) (fun x => φ (x - h) * g x) h
    simpa using this
  calc ∫ x, φ x * (g (x + h) - g x) = ∫ x, (φ x * g (x + h) - φ x * g x) := by
        congr 1; funext x; ring
    _ = (∫ x, φ x * g (x + h)) - ∫ x, φ x * g x := integral_sub i1 i2
    _ = (∫ x, φ (x - h) * g x) - ∫ x, φ x * g x := by rw [e1]
    _ = ∫ x, (φ (x - h) * g x - φ x * g x) := (integral_sub i3 i2).symm
    _ = ∫ x, g x * (φ (x - h) - φ x) := by congr 1; funext x; ring

/-- Each translate in a grid sum is interval integrable. -/
theorem intervalIntegrable_grid_term {G : ℝ → ℝ} (hG : Integrable G volume) {c h : ℝ} (i : ℕ) :
    IntervalIntegrable (fun s => G (c - h + s + i * h)) volume 0 h := by
  have e : (fun s => G (c - h + s + i * h)) = fun s => G (s + (c - h + i * h)) := by
    funext s; ring_nf
  rw [e]
  exact (hG.comp_add_right _).intervalIntegrable

/-- **Half of Theorem 5.21 (Evans–Gariepy, p. 245): `-∫ f φ' ≤ ess V_a^b f` for a test function
`φ` with `|φ| ≤ 1`.** -/
theorem neg_integral_le_essVariation {f : ℝ → ℝ} {a b : ℝ} (hf : IntegrableOn f (Ioo a b) volume)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo a b)
    (hb : ∀ x, |φ x| ≤ 1) :
    ENNReal.ofReal (-∫ x in Ioo a b, f x * deriv φ x) ≤ essVariation f a b := by
  classical
  by_cases hess : essVariation f a b = ⊤
  · rw [hess]; exact le_top
  set g : ℝ → ℝ := (Ioo a b).indicator f with hgdef
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).2 hf
  have hgf : ∀ t ∈ Ioo a b, g t = f t := fun t ht => indicator_of_mem ht f
  have hIg : ∫ x in Ioo a b, f x * deriv φ x = ∫ x, g x * deriv φ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b)
      (f := fun x => g x * deriv φ x) (fun x hx => by simp [hgdef, indicator_of_notMem hx])]
    exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => by simp [hgf x hx])
  rw [hIg]
  set M := (essVariation f a b).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  suffices h : -∫ x, g x * deriv φ x ≤ M by
    calc _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal h
      _ = _ := ENNReal.ofReal_toReal hess
  by_cases hK : (tsupport φ).Nonempty
  swap
  · have h0 : φ = 0 := tsupport_eq_empty_iff.1 (Set.not_nonempty_iff_eq_empty.1 hK)
    simp [h0, hM0]
  have hKc : IsCompact (tsupport φ) := hc
  set c := sInf (tsupport φ) with hcdef
  set d := sSup (tsupport φ) with hddef
  have hcK : c ∈ tsupport φ := hKc.sInf_mem hK
  have hdK : d ∈ tsupport φ := hKc.sSup_mem hK
  have hKcd : ∀ x, φ x ≠ 0 → c ≤ x ∧ x ≤ d := fun x hx =>
    ⟨csInf_le hKc.bddBelow (subset_tsupport φ hx), le_csSup hKc.bddAbove (subset_tsupport φ hx)⟩
  have hac : a < c := (hs hcK).1
  have hdb : d < b := (hs hdK).2
  have hcd : c ≤ d := csInf_le hKc.bddBelow hdK
  have hlim := tendsto_integral_shift_quotient hg hφ hc
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hdb)] with h hh
  obtain ⟨hGint, hGeq⟩ := integral_mul_shift_sub hg hφ.continuous hb h
  have e1 : ∫ x, g x * ((φ (x - h) - φ x) / h) = (∫ x, φ x * (g (x + h) - g x)) / h := by
    rw [hGeq, ← integral_div]; congr 1; funext x; ring
  rw [e1, div_le_iff₀ hh.1]
  set N : ℕ := ⌈(d - c + h) / h⌉₊ with hNdef
  have hN : d - c + h ≤ N * h := by
    have := Nat.le_ceil ((d - c + h) / h)
    rw [div_le_iff₀ hh.1] at this
    exact this
  set G : ℝ → ℝ := fun x => φ x * (g (x + h) - g x) with hGdef
  have hsupp : ∀ x, G x ≠ 0 → c ≤ x ∧ x ≤ d := fun x hx => hKcd x (left_ne_zero_of_mul hx)
  rw [← integral_grid_sum_eq (G := G) hGint hh.1 hsupp (by linarith : d ≤ c - h + N * h)]
  have hFint : IntervalIntegrable (fun s => ∑ i ∈ Finset.range N, G (c - h + s + i * h))
      volume 0 h := by
    have := IntervalIntegrable.sum (Finset.range N)
      (f := fun (i : ℕ) (s : ℝ) => G (c - h + s + i * h)) (μ := volume) (a := 0) (b := h)
      (fun i _ => intervalIntegrable_grid_term hGint i)
    convert this using 1
    funext s
    simp [Finset.sum_apply]
  have hA : ∀ᵐ s : ℝ, ∀ i : ℕ, ApproxContinuousAtReal g (c - h + s + i * h) := by
    rw [ae_all_iff]
    intro i
    have h0 := ae_approxContinuousAtReal hg.locallyIntegrable
    have := (measurePreserving_add_right volume (c - h + i * h)).quasiMeasurePreserving.ae h0
    filter_upwards [this] with s hs
    have e : c - h + s + i * h = s + (c - h + i * h) := by ring
    rw [e]; exact hs
  have hne : ∀ᵐ s : ℝ, s ≠ 0 ∧ s ≠ h := by
    have h1 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
    have h2 : ∀ᵐ s : ℝ, s ≠ h := by simp [ae_iff]
    filter_upwards [h1, h2] with s a b using ⟨a, b⟩
  have hae : (fun s => ∑ i ∈ Finset.range N, G (c - h + s + i * h)) ≤ᵐ[volume.restrict (Icc 0 h)]
      fun _ => M := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hA, hne] with s hAs hne' hsI
    have hsI' : s ∈ Ioo 0 h :=
      ⟨lt_of_le_of_ne hsI.1 (Ne.symm hne'.1), lt_of_le_of_ne hsI.2 hne'.2⟩
    have := grid_term_sum_le (f := f) (g := g) (φ := φ) hgf hb hKcd hac hcd hh.1 hh.2 hN
      hsI' hAs hess
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hGdef]
    congr 3
    ring
  calc ∫ s in (0 : ℝ)..h, ∑ i ∈ Finset.range N, G (c - h + s + i * h)
      ≤ ∫ s in (0 : ℝ)..h, M :=
        intervalIntegral.integral_mono_ae_restrict hh.1.le hFint intervalIntegrable_const hae
    _ = M * h := by simp [mul_comm]

/-- **Theorem 5.21, the inequality `‖Df‖(a, b) ≤ ess V_a^b f`** (Evans–Gariepy, p. 245, step 1
of the proof). -/
theorem testVariation_le_essVariation {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) : testVariation f a b ≤ essVariation f a b := by
  refine iSup_le fun ⟨φ, hφ, hc, hs, hb⟩ => ?_
  have h := neg_integral_le_essVariation hf (φ := fun x => -φ x) hφ.neg hc.neg
    (by simpa [tsupport_neg] using hs) (fun x => by simpa using hb x)
  have e : ∫ x in Ioo a b, f x * deriv (fun x => -φ x) x = -∫ x in Ioo a b, f x * deriv φ x := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [deriv.fun_neg]
  rw [e, neg_neg] at h
  exact h

end

end AnalysisBase.BoundedVariation
