/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The `Lᵖ` norm as a supremum of pairings

For a measure `μ`, conjugate exponents `p`, `q` (`p⁻¹ + q⁻¹ = 1`) and a real function `f` in
`Lᵖ(μ)`, the norm `‖f‖ₚ` is the supremum of `∫ f g` over `g` with `‖g‖_q ≤ 1`.

The statements follow `LpOn.iSup_integral_mul_le_norm`, `LpOn.norm_le_iSup_integral_mul` and
`LpOn.norm_eq_iSup_integral_mul` of `LpSpaces/LpSpaces/WeakConvergence.lean` (Diogo Gomes, Apache
2.0, commit `4bdceb6`, 2026-04-26, lines 265–426), generalized to an arbitrary measure. The proofs
are new, from Mathlib and without the duality theorem: for `1 ≤ p < ∞` the supremum is attained by
`sign f * |f| ^ (p - 1) / ‖f‖ₚ ^ (p - 1)`. No code was copied.

## Main results

* `AnalysisBase.Lp.integral_mul_le_eLpNorm_toReal`: `∫ f g ≤ ‖f‖ₚ` for `‖g‖_q ≤ 1`, any measure.
* `AnalysisBase.Lp.exists_integral_mul_eq_eLpNorm_toReal`: for `p ≠ ∞` the supremum is attained.
* `AnalysisBase.Lp.exists_integral_mul_gt_eLpNorm_toReal_sub`: for `p = ∞` and `μ` σ-finite, `‖f‖_∞`
  is approached.
* `AnalysisBase.Lp.isLUB_integral_mul_eLpNorm_toReal`: the set of pairings has least upper bound
  `‖f‖ₚ` (`IsLUB`).
* `AnalysisBase.Lp.eLpNorm_toReal_eq_iSup_integral_mul`: the same as an `iSup` over a subtype.

The supremum is of `∫ f g` and not of `|∫ f g|`: the unit ball is symmetric, so the two agree.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Hölder side** (source: `LpSpaces/WeakConvergence.lean`, `LpOn.iSup_integral_mul_le_norm`,
rewritten): for every measure, conjugate exponents `p`, `q`, `f ∈ Lᵖ`, `g ∈ L^q` with
`‖g‖_q ≤ 1`, one has `∫ f g ≤ ‖f‖ₚ`. The exponents are arbitrary in `[1, ∞]`. -/
theorem integral_mul_le_eLpNorm_toReal {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {f g : α → ℝ} (hf : MemLp f p μ) (hg : MemLp g q μ) (hg1 : eLpNorm g q μ ≤ 1) :
    ∫ x, f x * g x ∂μ ≤ (eLpNorm f p μ).toReal := by
  have hfg : AEStronglyMeasurable (fun x => f x * g x) μ :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have h1 : eLpNorm (fun x => f x * g x) 1 μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
    have := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hf.aestronglyMeasurable
      hg.aestronglyMeasurable
    exact this
  have hne : eLpNorm f p μ * eLpNorm g q μ ≠ ∞ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  have h2 : ∫ x, ‖f x * g x‖ ∂μ = (eLpNorm (fun x => f x * g x) 1 μ).toReal := by
    rw [integral_norm_eq_lintegral_enorm hfg, eLpNorm_one_eq_lintegral_enorm hfg]
  calc ∫ x, f x * g x ∂μ ≤ ‖∫ x, f x * g x ∂μ‖ := le_abs_self _
    _ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x => f x * g x) 1 μ).toReal := h2
    _ ≤ (eLpNorm f p μ * eLpNorm g q μ).toReal := ENNReal.toReal_mono hne h1
    _ = (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := ENNReal.toReal_mul
    _ ≤ (eLpNorm f p μ).toReal * 1 := by
        gcongr
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hg1
    _ = (eLpNorm f p μ).toReal := mul_one _

/-- The pointwise identity `|t| ^ (r - 2) * t * t = |t| ^ r` for `r > 0`. -/
private lemma abs_rpow_sub_two_mul_mul_self {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |t| ^ (r - 2) * t * t = |t| ^ r := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hr.ne']
  · have h : t * t = |t| ^ (2 : ℝ) := by rw [Real.rpow_two, sq_abs]; ring
    rw [mul_assoc, h, ← Real.rpow_add (abs_pos.2 ht), sub_add_cancel]

/-- The pointwise identity `‖|t| ^ (r - 2) * t‖ = |t| ^ (r - 1)` for `r > 1`. -/
private lemma norm_abs_rpow_sub_two_mul {r : ℝ} (hr : 1 < r) (t : ℝ) :
    ‖|t| ^ (r - 2) * t‖ = ‖|t| ^ (r - 1)‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (sub_pos.2 hr).ne']
  · have hpos : 0 < |t| := abs_pos.2 ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
      abs_of_nonneg (Real.rpow_nonneg hpos.le _), show r - 1 = r - 2 + 1 by ring,
      Real.rpow_add_one hpos.ne']

/-- The sign-type function `|t| ^ (r - 2) * t` is bounded by `1` when `r = 1`. -/
private lemma norm_abs_rpow_neg_one_mul_le (t : ℝ) : ‖|t| ^ ((1 : ℝ) - 2) * t‖ ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [Real.norm_eq_abs, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, abs_mul, abs_inv,
      abs_abs, inv_mul_cancel₀ (abs_ne_zero.2 ht)]

/-- **Attainment** (`1 ≤ p < ∞`; source: `LpSpaces/WeakConvergence.lean`,
`LpOn.norm_le_iSup_integral_mul`, replaced by a direct construction): for conjugate exponents with
`p ≠ ∞` and `f ∈ Lᵖ`, there is `g ∈ L^q` with `‖g‖_q ≤ 1` and `∫ f g = ‖f‖ₚ`. The function is
`g = |f| ^ (p - 2) f / ‖f‖ₚ ^ (p - 1)`, which is `sign f` when `p = 1`. -/
theorem exists_integral_mul_eq_eLpNorm_toReal {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (hp : p ≠ ∞) {f : α → ℝ} (hf : MemLp f p μ) :
    ∃ g : α → ℝ, MemLp g q μ ∧ eLpNorm g q μ ≤ 1 ∧
      ∫ x, f x * g x ∂μ = (eLpNorm f p μ).toReal := by
  set N : ℝ := (eLpNorm f p μ).toReal with hNdef
  have hNe : eLpNorm f p μ = ENNReal.ofReal N := (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
  by_cases hN : N = 0
  · refine ⟨0, MemLp.zero, by simp, ?_⟩
    simp [hN]
  have hNpos : 0 < N := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hN)
  have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  have hp1 : (1 : ℝ≥0∞) ≤ p := ENNReal.HolderConjugate.one_le p q
  set r : ℝ := p.toReal with hr
  have hr1 : 1 ≤ r := by
    simpa using ENNReal.toReal_mono hp hp1
  have hr0 : 0 < r := by linarith
  -- the integral of the `r`-th power of `f`
  have hI : ∫ x, ‖f x‖ ^ r ∂μ = N ^ r := by
    have h := hf.eLpNorm_eq_integral_rpow_norm hp0 hp
    have hI0 : 0 ≤ ∫ x, ‖f x‖ ^ r ∂μ := integral_nonneg fun x => by positivity
    rw [hNe, ← hr, ENNReal.ofReal_eq_ofReal_iff hNpos.le (Real.rpow_nonneg hI0 _)] at h
    rw [h, ← Real.rpow_mul hI0, inv_mul_cancel₀ hr0.ne', Real.rpow_one]
  set h : α → ℝ := fun x => |f x| ^ (r - 2) * f x with hh
  set c : ℝ := (N ^ (r - 1))⁻¹ with hc
  have hcpos : 0 < c := by positivity
  have hfm : AEMeasurable f μ := hf.aestronglyMeasurable.aemeasurable
  have hgm : AEStronglyMeasurable (c • h) μ := by
    have : AEMeasurable (c • h) μ := by
      simp only [hh, Pi.smul_def]
      fun_prop
    exact this.aestronglyMeasurable
  have hint : ∫ x, f x * (c • h) x ∂μ = N := by
    have : ∀ x, f x * (c • h) x = c * ‖f x‖ ^ r := by
      intro x
      simp only [hh, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [← abs_rpow_sub_two_mul_mul_self hr0 (f x)]
      ring
    simp_rw [this]
    rw [integral_const_mul, hI, hc, Real.rpow_sub_one hNpos.ne']
    field_simp
  have hnorm : eLpNorm (c • h) q μ ≤ 1 := by
    by_cases hp1' : p = 1
    · -- `p = 1`, `q = ∞`
      have hq : q = ∞ := by
        subst hp1'
        exact ENNReal.HolderConjugate.unique 1 q ∞
      have hr' : r = 1 := by simp [hr, hp1']
      have hbound : ∀ᵐ x ∂μ, ‖(c • h) x‖ ≤ 1 := by
        refine Filter.Eventually.of_forall fun x => ?_
        have hc1 : c = 1 := by simp [hc, hr']
        simp only [hh, Pi.smul_apply, smul_eq_mul, hc1, one_mul, hr']
        exact norm_abs_rpow_neg_one_mul_le (f x)
      rw [hq, eLpNorm_exponent_top hgm]
      simpa using eLpNormEssSup_le_of_ae_bound hbound
    · have hp_gt : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp1')
      have hr_gt : 1 < r := by
        have := (ENNReal.toReal_lt_toReal (by simp) hp).2 hp_gt
        simpa [hr] using this
      have hq_top : q ≠ ∞ := by
        have : ENNReal.HolderConjugate q p := inferInstance
        exact ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp_gt).ne
      have hconj : r.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hp hq_top
      have hqeq : q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq_top).symm
      have hqmul : q * ENNReal.ofReal (r - 1) = p := by
        conv_lhs => rw [hqeq]
        rw [← ENNReal.ofReal_mul hconj.symm.nonneg, mul_comm, hconj.sub_one_mul_conj, hr,
          ENNReal.ofReal_toReal hp]
      have hhm : AEStronglyMeasurable h μ := by
        have : AEMeasurable h μ := by simp only [hh]; fun_prop
        exact this.aestronglyMeasurable
      have h1 : eLpNorm h q μ = eLpNorm (fun x => ‖f x‖ ^ (r - 1)) q μ := by
        refine eLpNorm_congr_norm_ae hhm ?_ (Filter.Eventually.of_forall fun x => ?_)
        · have : AEMeasurable (fun x => ‖f x‖ ^ (r - 1)) μ := by fun_prop
          exact this.aestronglyMeasurable
        · simp only [hh, Real.norm_eq_abs]
          have := norm_abs_rpow_sub_two_mul hr_gt (f x)
          simpa [Real.norm_eq_abs] using this
      rw [eLpNorm_const_smul, h1,
        eLpNorm_norm_rpow f hf.aestronglyMeasurable (sub_pos.2 hr_gt), hqmul, hNe,
        ENNReal.ofReal_rpow_of_nonneg hNpos.le (sub_pos.2 hr_gt).le,
        Real.enorm_eq_ofReal hcpos.le, ← ENNReal.ofReal_mul hcpos.le]
      have : c * N ^ (r - 1) = 1 := inv_mul_cancel₀ (by positivity)
      rw [this]
      simp
  exact ⟨c • h, memLp_iff.2 (lt_of_le_of_lt hnorm ENNReal.one_lt_top), hnorm, hint⟩

/-- The `p = ∞` case for a measurable function (the general case is
`exists_integral_mul_gt_eLpNorm_toReal_sub`). Where `|f| > ‖f‖_∞ - ε / 2` on a set `B` of finite
positive measure, `g = sign f * 1_B / μ B` has `‖g‖₁ ≤ 1` and `∫ f g ≥ ‖f‖_∞ - ε / 2`. -/
private theorem exists_integral_mul_gt_aux [SigmaFinite μ] {f : α → ℝ} (hfm : Measurable f)
    (hf : MemLp f ∞ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : α → ℝ, MemLp g 1 μ ∧ eLpNorm g 1 μ ≤ 1 ∧
      (eLpNorm f ∞ μ).toReal - ε < ∫ x, f x * g x ∂μ := by
  set N : ℝ := (eLpNorm f ∞ μ).toReal with hN
  set s : ℝ := N - ε / 2 with hs
  by_cases hs0 : s ≤ 0
  · refine ⟨0, MemLp.zero, by simp, ?_⟩
    simp only [Pi.zero_apply, mul_zero, integral_zero]
    linarith
  push Not at hs0
  have hbd : ∀ᵐ x ∂μ, ‖f x‖ ≤ N := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_ne_top] at hx
    exact hx
  set A : Set α := {x | s < |f x|} with hAdef
  have hA : MeasurableSet A := measurableSet_lt measurable_const hfm.abs
  have hA0 : μ A ≠ 0 := by
    intro h0
    have hae : ∀ᵐ x ∂μ, ‖f x‖ ≤ s := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
      simpa [hAdef, Real.norm_eq_abs] using hx
    have h1 := eLpNormEssSup_le_of_ae_bound hae
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal hs0.le] at h2
    linarith
  obtain ⟨n, hn⟩ : ∃ n, μ (A ∩ MeasureTheory.spanningSets μ n) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hA0
    have : A = ⋃ n, A ∩ MeasureTheory.spanningSets μ n := by
      rw [← Set.inter_iUnion, MeasureTheory.iUnion_spanningSets, Set.inter_univ]
    rw [this]
    exact measure_iUnion_null hall
  set B : Set α := A ∩ MeasureTheory.spanningSets μ n with hBdef
  have hB : MeasurableSet B := hA.inter (MeasureTheory.measurableSet_spanningSets μ n)
  have hBfin : μ B ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right)
      (MeasureTheory.measure_spanningSets_lt_top μ n)).ne
  set m : ℝ := (μ B).toReal with hm
  have hmpos : 0 < m := ENNReal.toReal_pos hn hBfin
  have hμB : μ B = ENNReal.ofReal m := (ENNReal.ofReal_toReal hBfin).symm
  set u : α → ℝ := fun x => f x / |f x| with hu
  have hum : Measurable u := hfm.div hfm.abs
  have hub : ∀ x, ‖u x‖ ≤ 1 := by
    intro x
    rcases eq_or_ne (f x) 0 with h0 | h0
    · simp [hu, h0]
    · simp [hu, div_self (abs_ne_zero.2 h0)]
  set g : α → ℝ := B.indicator (fun x => m⁻¹ * u x) with hg
  have hgm : Measurable g := (measurable_const.mul hum).indicator hB
  have hgb : ∀ x, ‖g x‖ₑ ≤ B.indicator (fun _ => ENNReal.ofReal m⁻¹) x := by
    intro x
    by_cases hx : x ∈ B
    · simp only [hg, Set.indicator_of_mem hx]
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hmpos)]
      exact mul_le_of_le_one_right (inv_pos.2 hmpos).le (hub x)
    · simp [hg, hx]
  have hg1 : eLpNorm g 1 μ ≤ 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm hgm.aestronglyMeasurable]
    calc ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ∫⁻ x, B.indicator (fun _ => ENNReal.ofReal m⁻¹) x ∂μ :=
          lintegral_mono hgb
      _ = ENNReal.ofReal m⁻¹ * μ B := lintegral_indicator_const hB _
      _ = 1 := by
          rw [hμB, ← ENNReal.ofReal_mul (inv_pos.2 hmpos).le, inv_mul_cancel₀ hmpos.ne']
          simp
  refine ⟨g, memLp_iff.2 (lt_of_le_of_lt hg1 ENNReal.one_lt_top), hg1, ?_⟩
  have hpt : ∀ x, f x * g x = B.indicator (fun x => m⁻¹ * |f x|) x := by
    intro x
    by_cases hx : x ∈ B
    · simp only [hg, Set.indicator_of_mem hx, hu]
      rcases eq_or_ne (f x) 0 with h0 | h0
      · simp [h0]
      · have h1 : |f x| ≠ 0 := abs_ne_zero.2 h0
        calc f x * (m⁻¹ * (f x / |f x|)) = m⁻¹ * (f x * f x / |f x|) := by ring
          _ = m⁻¹ * (|f x| * |f x| / |f x|) := by rw [abs_mul_abs_self]
          _ = m⁻¹ * |f x| := by rw [mul_div_cancel_right₀ _ h1]
    · simp [hg, hx]
  simp_rw [hpt]
  rw [integral_indicator hB, integral_const_mul]
  have hint : IntegrableOn (fun x => |f x|) B μ := by
    refine Measure.integrableOn_of_bounded (M := N) hBfin hfm.abs.aestronglyMeasurable ?_
    exact ae_restrict_of_ae (hbd.mono fun x hx => by simpa using hx)
  have hlow : s * μ.real B ≤ ∫ x in B, |f x| ∂μ :=
    setIntegral_ge_of_const_le_real hB hBfin (fun x hx => (hx.1 : s < |f x|).le) hint
  have hreal : μ.real B = m := rfl
  rw [hreal] at hlow
  have : m⁻¹ * (s * m) = s := by field_simp
  have h3 : m⁻¹ * (s * m) ≤ m⁻¹ * ∫ x in B, |f x| ∂μ :=
    mul_le_mul_of_nonneg_left hlow (inv_pos.2 hmpos).le
  linarith

/-- **Approximation for `p = ∞`** (source: `LpSpaces/WeakConvergence.lean`; no `p = ∞` case there):
for a σ-finite measure, `p = ∞` (so `q = 1`) and `f ∈ L^∞`, for every `ε > 0` there is `g ∈ L¹`
with `‖g‖₁ ≤ 1` and `‖f‖_∞ - ε < ∫ f g`. The supremum need not be attained. -/
theorem exists_integral_mul_gt_eLpNorm_toReal_sub {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    [SigmaFinite μ] (hp : p = ∞) {f : α → ℝ} (hf : MemLp f p μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : α → ℝ, MemLp g q μ ∧ eLpNorm g q μ ≤ 1 ∧
      (eLpNorm f p μ).toReal - ε < ∫ x, f x * g x ∂μ := by
  subst hp
  have hq : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
  subst hq
  set f' := hf.aestronglyMeasurable.mk f with hf'
  have hf'm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'L : MemLp f' ∞ μ := hf.ae_eq hae
  obtain ⟨g, hg, hg1, hlt⟩ := exists_integral_mul_gt_aux hf'm.measurable hf'L hε
  refine ⟨g, hg, hg1, ?_⟩
  have h1 : eLpNorm f ∞ μ = eLpNorm f' ∞ μ := eLpNorm_congr_ae hae
  have h2 : ∫ x, f x * g x ∂μ = ∫ x, f' x * g x ∂μ :=
    integral_congr_ae (hae.mono fun x hx => by simp [hx])
  rw [h1, h2]
  exact hlt

/-- **The norm as a supremum of pairings, as a least upper bound** (source:
`LpSpaces/WeakConvergence.lean`, `LpOn.norm_eq_iSup_integral_mul`, restated for any measure and
`1 ≤ p ≤ ∞`): for conjugate exponents `p`, `q`, `f ∈ Lᵖ`, and `μ` σ-finite when `p = ∞`, the real
number `‖f‖ₚ` is the least upper bound of `{∫ f g | g ∈ L^q, ‖g‖_q ≤ 1}`. The hypothesis on `μ`
is needed only for `p = ∞`: without σ-finiteness `L¹` can be too small to detect `‖f‖_∞` (for
the measure on `ℝ` taking values `0` and `∞`, `L¹` is `0` while `L^∞` is not). -/
theorem isLUB_integral_mul_eLpNorm_toReal {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (hσ : p = ∞ → SigmaFinite μ) {f : α → ℝ} (hf : MemLp f p μ) :
    IsLUB {t : ℝ | ∃ g : α → ℝ, MemLp g q μ ∧ eLpNorm g q μ ≤ 1 ∧ ∫ x, f x * g x ∂μ = t}
      (eLpNorm f p μ).toReal := by
  refine ⟨?_, ?_⟩
  · rintro t ⟨g, hg, hg1, rfl⟩
    exact integral_mul_le_eLpNorm_toReal hf hg hg1
  · intro b hb
    by_cases hp : p = ∞
    · have := hσ hp
      by_contra hlt
      push Not at hlt
      obtain ⟨g, hg, hg1, hgt⟩ := exists_integral_mul_gt_eLpNorm_toReal_sub (q := q) hp hf
        (ε := (eLpNorm f p μ).toReal - b) (by linarith)
      have := hb ⟨g, hg, hg1, rfl⟩
      linarith
    · obtain ⟨g, hg, hg1, hgeq⟩ := exists_integral_mul_eq_eLpNorm_toReal (q := q) hp hf
      rw [← hgeq]
      exact hb ⟨g, hg, hg1, rfl⟩

/-- **The norm as an `iSup`** (same source and hypotheses as `isLUB_integral_mul_eLpNorm_toReal`):
`‖f‖ₚ = ⨆ g : {g // g ∈ L^q ∧ ‖g‖_q ≤ 1}, ∫ f g`. -/
theorem eLpNorm_toReal_eq_iSup_integral_mul {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (hσ : p = ∞ → SigmaFinite μ) {f : α → ℝ} (hf : MemLp f p μ) :
    (eLpNorm f p μ).toReal =
      ⨆ g : {g : α → ℝ // MemLp g q μ ∧ eLpNorm g q μ ≤ 1}, ∫ x, f x * g.1 x ∂μ := by
  have h := isLUB_integral_mul_eLpNorm_toReal (q := q) hσ hf
  have hS : Set.range (fun g : {g : α → ℝ // MemLp g q μ ∧ eLpNorm g q μ ≤ 1} =>
      ∫ x, f x * g.1 x ∂μ) =
      {t : ℝ | ∃ g : α → ℝ, MemLp g q μ ∧ eLpNorm g q μ ≤ 1 ∧ ∫ x, f x * g x ∂μ = t} := by
    ext t
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.1, g.2.1, g.2.2, rfl⟩
    · rintro ⟨g, h1, h2, rfl⟩
      exact ⟨⟨g, h1, h2⟩, rfl⟩
  rw [← hS] at h
  rw [← sSup_range]
  exact (h.csSup_eq ⟨_, ⟨⟨0, MemLp.zero, by simp⟩, rfl⟩⟩).symm

end AnalysisBase.Lp
