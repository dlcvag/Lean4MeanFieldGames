/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Saturation of a finite-measure dual representer

Bounded truncations of the Hölder saturator show that a measurable representer of a
continuous functional on `Lp` belongs to the conjugate space, with the operator-norm bound.
The argument only uses finiteness of the measure, and applies to every `1 < p < ∞`.

Source: `StationaryMFG/Periodic/LpDuality.lean` (Diogo Gomes, Apache 2.0). This file is modified
from it (refactored onto Mathlib). Source commit: `StationaryMFG` commit `e191c98` (2026-05-10). See
`NOTICE.md`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-- The Hölder saturator truncated where the representer exceeds a natural-number bound. -/
private def saturator {α : Type*} (q : ℝ) (g : α → ℝ) (n : ℕ) (x : α) : ℝ :=
  if g x = 0 ∨ (n : ℝ) < |g x| then 0 else g x * |g x| ^ (q - 2)

private lemma measurable_saturator {α : Type*} [MeasurableSpace α] {g : α → ℝ}
    (hg : Measurable g) (q : ℝ) (n : ℕ) : Measurable (saturator q g n) := by
  apply Measurable.ite
  · exact (measurableSet_eq_fun hg measurable_const).union
      (measurableSet_lt measurable_const hg.abs)
  · exact measurable_const
  · exact hg.mul (hg.abs.pow_const _)

private lemma aestronglyMeasurable_saturator {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg : AEStronglyMeasurable g μ) (q : ℝ) (n : ℕ) :
    AEStronglyMeasurable (saturator q g n) μ := by
  have hm := measurable_saturator hg.stronglyMeasurable_mk.measurable q n
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hg.ae_eq_mk] with x hx
  simp only [saturator, hx]

private lemma abs_saturator_le {α : Type*} (q : ℝ) (hq : 1 ≤ q)
    (g : α → ℝ) (n : ℕ) (x : α) :
    |saturator q g n x| ≤ (n : ℝ) ^ (q - 1) := by
  unfold saturator
  split_ifs with hx
  · simpa only [abs_zero] using Real.rpow_nonneg (Nat.cast_nonneg n) (q - 1)
  · push Not at hx
    obtain ⟨hg0, hle⟩ := hx
    have h_abs_pos : 0 < |g x| := abs_pos.mpr hg0
    rw [abs_mul]
    have h_pow_abs : |(|g x| ^ (q - 2))| = |g x| ^ (q - 2) :=
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    rw [h_pow_abs]
    have h_eq : |g x| * |g x| ^ (q - 2) = |g x| ^ (q - 1) := by
      rw [show (q - 1 : ℝ) = 1 + (q - 2) by ring,
          Real.rpow_add h_abs_pos, Real.rpow_one]
    rw [h_eq]
    exact Real.rpow_le_rpow (abs_nonneg _) hle (by linarith)

/-- A bounded measurable function belongs to every `Lp` on a finite measure space. -/
private lemma memLp_saturator {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ} (hg : AEStronglyMeasurable g μ)
    (q : ℝ) (hq : 1 ≤ q) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (saturator q g n) p μ := by
  refine MemLp.of_bound (aestronglyMeasurable_saturator hg q n)
    ((n : ℝ) ^ (q - 1)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_saturator_le q hq g n x

/-- Multiplication by the representer gives its truncated conjugate power. -/
private lemma saturator_mul_self {α : Type*}
    {q : ℝ} (g : α → ℝ) (n : ℕ) (x : α) :
    saturator q g n x * g x =
      (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ q) := by
  unfold saturator
  split_ifs with hx
  · rw [zero_mul]
  · push Not at hx
    obtain ⟨hg0, _⟩ := hx
    have h_abs_pos : 0 < |g x| := abs_pos.mpr hg0
    have h_sq : g x * g x = |g x| ^ (2 : ℝ) := by
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [sq_abs, sq]
    calc g x * |g x| ^ (q - 2) * g x
        = g x * g x * |g x| ^ (q - 2) := by ring
      _ = |g x| ^ (2 : ℝ) * |g x| ^ (q - 2) := by rw [h_sq]
      _ = |g x| ^ ((2 : ℝ) + (q - 2)) := by rw [← Real.rpow_add h_abs_pos]
      _ = |g x| ^ q := by ring_nf

private lemma abs_saturator_rpow {α : Type*}
    {p q : ℝ} (hp : 1 < p) (hpq : p * (q - 1) = q)
    (g : α → ℝ) (n : ℕ) (x : α) :
    |saturator q g n x| ^ p =
      (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ q) := by
  unfold saturator
  have hp_pos : 0 < p := by linarith
  split_ifs with hx
  · rw [abs_zero]
    exact Real.zero_rpow hp_pos.ne'
  · push Not at hx
    obtain ⟨hg0, _⟩ := hx
    have h_abs_pos : 0 < |g x| := abs_pos.mpr hg0
    rw [abs_mul]
    have h_pow_abs : |(|g x| ^ (q - 2))| = |g x| ^ (q - 2) :=
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    rw [h_pow_abs]
    have h_eq : |g x| * |g x| ^ (q - 2) = |g x| ^ (q - 1) := by
      rw [show (q - 1 : ℝ) = 1 + (q - 2) by ring,
          Real.rpow_add h_abs_pos, Real.rpow_one]
    rw [h_eq, ← Real.rpow_mul h_abs_pos.le]
    congr 1
    linarith

/-- A measurable representer on bounded `Lp` functions belongs to the conjugate `Lp` space,
with norm at most the norm of the represented functional. -/
theorem representer_memLp_and_norm_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp : 1 < p) (hp_top : p ≠ ∞) (φ : Lp ℝ p μ →L[ℝ] ℝ)
    (g : α → ℝ) (hg : AEStronglyMeasurable g μ)
    (hrepr : ∀ (h : Lp ℝ p μ) (M : ℝ), (∀ᵐ x ∂μ, ‖h x‖ ≤ M) →
      φ h = ∫ x, h x * g x ∂μ) :
    MemLp g q μ ∧ eLpNorm g q μ ≤ ENNReal.ofReal ‖φ‖ := by
  have hp_ne_zero : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  have hq_ne_top : q ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have hq_ne_zero : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  let pr := p.toReal
  let qr := q.toReal
  have hpq_real : pr.HolderConjugate qr :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_ne_top
  have hp_pos : 0 < pr := hpq_real.pos
  have hq_pos : 0 < qr := hpq_real.symm.pos
  have hpr_gt_one : 1 < pr := hpq_real.lt
  have hqr_ge_one : 1 ≤ qr := hpq_real.symm.lt.le
  have h_inv_sum : 1 / pr + 1 / qr = 1 := by
    simpa only [one_div] using hpq_real.inv_add_inv_eq_one
  have hconj : pr * (qr - 1) = qr := by
    simpa only [mul_comm] using hpq_real.symm.sub_one_mul_conj
  -- For each `n`, the truncated saturator is in `Lᵖ`. Lift the truncations to `Lp`.
  have h_mem_p : ∀ n : ℕ, MemLp (saturator qr g n) p μ :=
    fun n => memLp_saturator hg qr hqr_ge_one n p
  set hn_p : ℕ → Lp ℝ p μ := fun n => (h_mem_p n).toLp _ with hn_p_def
  -- Truncated lintegral.
  set I : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ x, ENNReal.ofReal
      (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ∂μ with hI_def
  -- AEMeasurability of the integrand of `I n`.
  have h_aemeas_enn : ∀ n : ℕ, AEMeasurable
      (fun x => ENNReal.ofReal
        (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr)) μ := by
    intro n
    have h_eq : (fun x => ENNReal.ofReal
        (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr)) =
        (fun x => ENNReal.ofReal (saturator qr g n x * g x)) := by
      funext x
      rw [saturator_mul_self]
    rw [h_eq]
    have hm := (aestronglyMeasurable_saturator hg qr n).mul hg
    exact hm.aemeasurable.ennreal_ofReal
  -- Finiteness of `I n`.
  have h_I_ne_top : ∀ n : ℕ, I n ≠ ∞ := by
    intro n
    refine ne_of_lt ?_
    have h_le : ∀ x, ENNReal.ofReal
        (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ≤
        ENNReal.ofReal ((n : ℝ) ^ qr) := by
      intro x
      apply ENNReal.ofReal_le_ofReal
      split_ifs with h
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · push Not at h
        exact Real.rpow_le_rpow (abs_nonneg _) h.2 hq_pos.le
    change (∫⁻ x, ENNReal.ofReal
              (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ∂μ) < ∞
    calc ∫⁻ x, ENNReal.ofReal
            (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal ((n : ℝ) ^ qr) ∂μ := lintegral_mono h_le
      _ = ENNReal.ofReal ((n : ℝ) ^ qr) * μ Set.univ := by rw [lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  -- `(I n).toReal` as a Bochner integral.
  have h_Inn : ∀ n : ℕ, (I n).toReal = ∫ x,
      (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ∂μ := by
    intro n
    have := integral_toReal (f := fun x => ENNReal.ofReal
        (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr))
      (h_aemeas_enn n)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    change (I n).toReal = _
    rw [show I n = (∫⁻ x, ENNReal.ofReal
            (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) ∂μ) from rfl]
    rw [← this]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal]
    split_ifs with h
    · linarith
    · exact Real.rpow_nonneg (abs_nonneg _) _
  -- Representer equation evaluated at `hn_p n`.
  have h_repr : ∀ n : ℕ, φ (hn_p n) = (I n).toReal := by
    intro n
    have h_ae : ⇑(hn_p n) =ᵐ[μ] saturator qr g n :=
      MemLp.coeFn_toLp (h_mem_p n)
    have h_bnd : ∀ᵐ x ∂μ, ‖(hn_p n) x‖ ≤ (n : ℝ) ^ (qr - 1) := by
      filter_upwards [h_ae] with x hx
      rw [hx, Real.norm_eq_abs]
      exact abs_saturator_le qr hqr_ge_one g n x
    rw [hrepr (hn_p n) ((n : ℝ) ^ (qr - 1)) h_bnd]
    rw [h_Inn n]
    apply integral_congr_ae
    filter_upwards [h_ae] with x hx
    rw [hx]
    exact saturator_mul_self g n x
  -- `Lᵖ` norm of `hn_p n` equals `(I n)^(1/pr)`.
  have h_eLpNorm_p : ∀ n : ℕ,
      eLpNorm (⇑(hn_p n)) p μ = (I n) ^ (1 / pr) := by
    intro n
    have h_ae : ⇑(hn_p n) =ᵐ[μ] saturator qr g n :=
      MemLp.coeFn_toLp (h_mem_p n)
    rw [eLpNorm_congr_ae h_ae]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hp_top
      (aestronglyMeasurable_saturator hg qr n)]
    change (∫⁻ x, ‖saturator qr g n x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) = _
    change (∫⁻ x, ‖saturator qr g n x‖ₑ ^ pr ∂μ) ^ (1 / pr) = _
    congr 1
    apply lintegral_congr_ae
    filter_upwards with x
    have h_key : |saturator qr g n x| ^ pr
        = (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) :=
      abs_saturator_rpow hpr_gt_one hconj g n x
    rw [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [h_key]
  -- Key inequality: `(I n).toReal ≤ ‖φ‖ · (I n).toReal^(1/pr)`.
  have h_key_ineq : ∀ n : ℕ,
      (I n).toReal ≤ ‖φ‖ * (I n).toReal ^ (1 / pr) := by
    intro n
    have h1 : |φ (hn_p n)| ≤ ‖φ‖ * ‖hn_p n‖ := by
      have := φ.le_opNorm (hn_p n)
      simpa [Real.norm_eq_abs] using this
    rw [h_repr n] at h1
    have h_In_nn : 0 ≤ (I n).toReal := ENNReal.toReal_nonneg
    rw [abs_of_nonneg h_In_nn] at h1
    have h_norm_eq : ‖hn_p n‖ = (I n).toReal ^ (1 / pr) := by
      rw [Lp.norm_def, h_eLpNorm_p n, ENNReal.toReal_rpow]
    rw [h_norm_eq] at h1
    exact h1
  -- `(I n)^(1/qr) ≤ ‖φ‖`.
  have h_bound_n : ∀ n : ℕ, (I n).toReal ^ (1 / qr) ≤ ‖φ‖ := by
    intro n
    have h_In_nn : 0 ≤ (I n).toReal := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le h_In_nn with hI0 | hI_pos
    · rw [← hI0]
      rw [Real.zero_rpow (by simp [one_div, hq_pos.ne'] : (1 / qr) ≠ 0)]
      exact norm_nonneg _
    · have h := h_key_ineq n
      have h_pos : 0 < (I n).toReal ^ (1 / pr) := Real.rpow_pos_of_pos hI_pos _
      have h_split : (I n).toReal
          = (I n).toReal ^ (1 / pr) * (I n).toReal ^ (1 / qr) := by
        rw [← Real.rpow_add hI_pos, h_inv_sum, Real.rpow_one]
      have h' : (I n).toReal ^ (1 / pr) * (I n).toReal ^ (1 / qr) ≤
          ‖φ‖ * (I n).toReal ^ (1 / pr) := by
        rw [← h_split]; exact h
      rw [mul_comm ‖φ‖ _] at h'
      exact le_of_mul_le_mul_left h' h_pos
  -- `J := ∫⁻ |g|^qr` and monotone convergence `I n ↑ J`.
  set J : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (|g x| ^ qr) ∂μ with hJ_def
  have h_tendsto_I : Filter.Tendsto I Filter.atTop (nhds J) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n; exact h_aemeas_enn n
    · filter_upwards with x
      intro n m hnm
      apply ENNReal.ofReal_le_ofReal
      split_ifs with h1 h2 h2
      · exact le_refl _
      · exact Real.rpow_nonneg (abs_nonneg _) _
      · exfalso
        push Not at h1
        rcases h2 with hg0 | hbig
        · exact h1.1 hg0
        · have h_cast : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
          linarith [h1.2]
      · exact le_refl _
    · filter_upwards with x
      rcases eq_or_ne (g x) 0 with hg0 | hg0
      · have h_g0 : |g x| ^ qr = 0 := by
          rw [hg0, abs_zero]; exact Real.zero_rpow hq_pos.ne'
        have h_eq_const : ∀ n : ℕ, ENNReal.ofReal
            (if g x = 0 ∨ (n : ℝ) < |g x| then 0 else |g x| ^ qr) = 0 := by
          intro n; simp [hg0]
        simp_rw [h_eq_const]
        rw [h_g0]; simp
      · obtain ⟨N, hN⟩ := exists_nat_ge (|g x|)
        apply Filter.Tendsto.congr' (f₁ := fun _ => ENNReal.ofReal (|g x| ^ qr))
        · refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
          have h_le : |g x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
          have h_not : ¬ (g x = 0 ∨ (n : ℝ) < |g x|) := by
            push Not; exact ⟨hg0, h_le⟩
          simp [h_not]
        · exact tendsto_const_nhds
  -- `J ≤ (ENNReal.ofReal ‖φ‖) ^ qr`.
  have h_phi_nn : 0 ≤ ‖φ‖ := norm_nonneg _
  have h_J_le : J ≤ (ENNReal.ofReal ‖φ‖) ^ qr := by
    have h_I_le_phi : ∀ n : ℕ, I n ≤ (ENNReal.ofReal ‖φ‖) ^ qr := by
      intro n
      have h_In_ne_top : I n ≠ ∞ := h_I_ne_top n
      have h_bn := h_bound_n n
      have h_In_nn : 0 ≤ (I n).toReal := ENNReal.toReal_nonneg
      have h_bn' : (I n).toReal ≤ ‖φ‖ ^ qr := by
        have h2 : ((I n).toReal ^ (1 / qr)) ^ qr ≤ ‖φ‖ ^ qr :=
          Real.rpow_le_rpow (Real.rpow_nonneg h_In_nn _) h_bn hq_pos.le
        rw [← Real.rpow_mul h_In_nn, one_div, inv_mul_cancel₀ hq_pos.ne',
            Real.rpow_one] at h2
        exact h2
      have h_eq_ofReal : ENNReal.ofReal ((I n).toReal) = I n := by
        rw [ENNReal.ofReal_toReal h_In_ne_top]
      have h_ofReal_le :
          ENNReal.ofReal ((I n).toReal) ≤ ENNReal.ofReal (‖φ‖ ^ qr) :=
        ENNReal.ofReal_le_ofReal h_bn'
      rw [h_eq_ofReal] at h_ofReal_le
      have h_rpow : ENNReal.ofReal (‖φ‖ ^ qr) = (ENNReal.ofReal ‖φ‖) ^ qr := by
        rw [ENNReal.ofReal_rpow_of_nonneg h_phi_nn hq_pos.le]
      rw [h_rpow] at h_ofReal_le
      exact h_ofReal_le
    exact le_of_tendsto' h_tendsto_I h_I_le_phi
  -- Convert to `eLpNorm g q μ ≤ ENNReal.ofReal ‖φ‖`.
  have h_eLp_eq : eLpNorm g q μ = J ^ (1 / qr) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top hg]
    change (∫⁻ x, ‖g x‖ₑ ^ qr ∂μ) ^ (1 / qr) = J ^ (1 / qr)
    congr 1
    apply lintegral_congr_ae
    filter_upwards with x
    rw [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
  have h_norm_final : eLpNorm g q μ ≤ ENNReal.ofReal ‖φ‖ := by
    rw [h_eLp_eq]
    have h1 : J ^ (1 / qr) ≤ ((ENNReal.ofReal ‖φ‖) ^ qr) ^ (1 / qr) := by
      apply ENNReal.rpow_le_rpow h_J_le; positivity
    rw [← ENNReal.rpow_mul, mul_one_div, div_self hq_pos.ne',
        ENNReal.rpow_one] at h1
    exact h1
  refine ⟨?_, h_norm_final⟩
  change eLpNorm g q μ < ∞
  calc eLpNorm g q μ ≤ ENNReal.ofReal ‖φ‖ := h_norm_final
    _ < ∞ := ENNReal.ofReal_lt_top

end AnalysisBase.Lp
