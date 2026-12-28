/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Elementary regularity and interpolation inequalities for densities

This module proves elementary logarithmic, concavity, Jensen, and Hölder/Young interpolation
inequalities from D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for
Mean-Field Game Systems* (2016):

* `exists_integral_abs_log_rpow_le` (Lemma 9.2, p. 84): $L^p$ bound on $|\ln m|$ from mass $1$ and
  the sublevel lower integral, in `ℝ≥0∞` for every density and `p ≥ 1`.
* `concaveOn_Ici_log_rpow` and `exists_pos_concaveOn_log_rpow` (Lemma 9.3, p. 84): concavity of
  $z \mapsto (\ln z)^p$ for $z > e^{p - 1}$.
* `exists_setIntegral_log_inv_rpow_le` and
  `exists_setIntegral_log_inv_rpow_le_of_log_integral_inv_le` (Lemma 9.4, pp. 84–85): Jensen bound
  on $\int_{\{m \le 1\}} (\ln(1 / m))^p$ in terms of $\ln \int (1 / m)$ on a probability space.
* `integral_rpow_mul_le_rpow_mul_rpow_of_kappa` and `integral_rpow_mul_le_of_sobolev_bound`
  (Lemma 4.14, p. 42): Hölder interpolation for $\|m^{\theta \beta}\|_{L^q}$ and its combination
  with a $2^*$ Sobolev bound.
* `integral_rpow_mul_le_rpow_mul_rpow_iterated` (Lemma 4.18, p. 44): iterated power Hölder
  interpolation for $\int m^{\theta \beta}$.
* `integral_mul_rpow_le_rpow_mul_rpow` and `integral_mul_rpow_le_add_integral` (Lemma 4.24, p. 47):
  weighted Hölder and Young bounds for $\int (\theta m)^q$, with `p ≥ 1` and `r ≥ 1`.
  The endpoints `p = 1` and `r = 1` are our extensions of the source.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-! ### Logarithmic sublinear growth and Lemma 9.2 -/

private lemma log_rpow_le_rpow_mul {z p : ℝ} (hz : 1 ≤ z) (hp : 0 < p) :
    (Real.log z) ^ p ≤ p ^ p * z := by
  have hz0 : 0 ≤ z := by linarith
  have hlog_nonneg : 0 ≤ Real.log z := Real.log_nonneg hz
  have h1 : Real.log z ≤ p * z ^ (1 / p) := by
    have h := Real.log_le_rpow_div hz0 (one_div_pos.mpr hp)
    have hdiv : z ^ (1 / p) / (1 / p) = p * z ^ (1 / p) := by
      field_simp [hp.ne']
    linarith
  calc
    (Real.log z) ^ p ≤ (p * z ^ (1 / p)) ^ p :=
      Real.rpow_le_rpow hlog_nonneg h1 hp.le
    _ = p ^ p * (z ^ (1 / p)) ^ p :=
      Real.mul_rpow hp.le (Real.rpow_nonneg hz0 _)
    _ = p ^ p * z := by
      rw [← Real.rpow_mul hz0, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- **Lemma 9.2** of Gomes, Pimentel, and Voskanyan (2016), printed p. 84, with our
endpoint `p = 1`: the lower integral of `|ln m|^p` is controlled by the sublevel lower
integral for every integrable, almost-everywhere positive density of mass `1`.
No logarithmic integrability is assumed; the bound takes values in `ℝ≥0∞`. -/
theorem exists_integral_abs_log_rpow_le {α : Type*} [MeasurableSpace α] {p : ℝ}
    (hp : 1 ≤ p) :
    ∃ C > 0, ∀ (μ : Measure α) (m : α → ℝ),
      Integrable m μ → (∀ᵐ x ∂μ, 0 < m x) → ∫ x, m x ∂μ = 1 →
      ∫⁻ x, ENNReal.ofReal (|Real.log (m x)| ^ p) ∂μ ≤
        ENNReal.ofReal C + ENNReal.ofReal C *
          ∫⁻ x in {x | m x ≤ 1}, ENNReal.ofReal ((Real.log (1 / m x)) ^ p) ∂μ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hC0 : 0 ≤ p ^ p := (Real.rpow_pos_of_pos hp0 p).le
  refine ⟨p ^ p, Real.rpow_pos_of_pos hp0 p, fun μ m hm_int hm_pos hm_mass => ?_⟩
  let s : Set α := {x | m x ≤ 1}
  have hs : NullMeasurableSet s μ :=
    hm_int.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
  have hae_s : (fun x => ENNReal.ofReal (|Real.log (m x)| ^ p)) =ᵐ[μ.restrict s]
      fun x => ENNReal.ofReal ((Real.log (1 / m x)) ^ p) := by
    filter_upwards [ae_restrict_of_ae hm_pos, ae_restrict_mem₀ hs] with x hx_pos hx_le
    have hlog_le : Real.log (m x) ≤ 0 := Real.log_nonpos hx_pos.le hx_le
    rw [one_div, Real.log_inv, abs_of_nonpos hlog_le]
  have hmass : ∫⁻ x, ENNReal.ofReal (m x) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hm_int (hm_pos.mono fun _ hx => hx.le),
      hm_mass, ENNReal.ofReal_one]
  have hle_sc : ∫⁻ x in sᶜ, ENNReal.ofReal (|Real.log (m x)| ^ p) ∂μ ≤
      ENNReal.ofReal (p ^ p) := by
    calc
      ∫⁻ x in sᶜ, ENNReal.ofReal (|Real.log (m x)| ^ p) ∂μ
        ≤ ∫⁻ x in sᶜ, ENNReal.ofReal (p ^ p) * ENNReal.ofReal (m x) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem₀ hs.compl] with x hx_gt
          have hx1 : 1 ≤ m x := le_of_lt (not_le.mp hx_gt)
          rw [← ENNReal.ofReal_mul hC0, abs_of_nonneg (Real.log_nonneg hx1)]
          exact ENNReal.ofReal_le_ofReal (log_rpow_le_rpow_mul hx1 hp0)
      _ = ENNReal.ofReal (p ^ p) * ∫⁻ x in sᶜ, ENNReal.ofReal (m x) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (p ^ p) * ∫⁻ x, ENNReal.ofReal (m x) ∂μ :=
        mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal (p ^ p) := by rw [hmass, mul_one]
  have hC1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p ^ p) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hp hp0.le)
  calc
    ∫⁻ x, ENNReal.ofReal (|Real.log (m x)| ^ p) ∂μ
      = (∫⁻ x in s, ENNReal.ofReal ((Real.log (1 / m x)) ^ p) ∂μ) +
          ∫⁻ x in sᶜ, ENNReal.ofReal (|Real.log (m x)| ^ p) ∂μ := by
        rw [← lintegral_add_compl₀ _ hs, lintegral_congr_ae hae_s]
    _ ≤ (∫⁻ x in s, ENNReal.ofReal ((Real.log (1 / m x)) ^ p) ∂μ) +
        ENNReal.ofReal (p ^ p) := add_le_add le_rfl hle_sc
    _ = ENNReal.ofReal (p ^ p) +
        1 * ∫⁻ x in s, ENNReal.ofReal ((Real.log (1 / m x)) ^ p) ∂μ := by
      rw [one_mul, add_comm]
    _ ≤ ENNReal.ofReal (p ^ p) + ENNReal.ofReal (p ^ p) *
        ∫⁻ x in s, ENNReal.ofReal ((Real.log (1 / m x)) ^ p) ∂μ := by
      gcongr

/-! ### Concavity of `z ↦ (ln z)^p` (Lemma 9.3) -/

/-- Closed-ray version of **Lemma 9.3** of Gomes, Pimentel, and Voskanyan (2016), printed p. 84:
for `p ≥ 1`, `z ↦ (ln z)^p` is concave on `[exp (p - 1), ∞)`. -/
theorem concaveOn_Ici_log_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConcaveOn ℝ (Set.Ici (Real.exp (p - 1))) (fun z => (Real.log z) ^ p) := by
  have hp0 : 0 < p := by linarith
  let B := Real.exp (p - 1)
  have hB1 : 1 ≤ B := Real.one_le_exp (by linarith)
  have hcont : ContinuousOn (fun z => (Real.log z) ^ p) (Set.Ici B) := by
    refine (Real.continuousOn_log.mono ?_).rpow_const fun _ _ => Or.inr hp0.le
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one (hB1.trans hz)
    exact hz_pos.ne'
  let f' : ℝ → ℝ := fun z => p * (Real.log z) ^ (p - 1) * z⁻¹
  let f'' : ℝ → ℝ := fun z =>
    p * ((p - 1) * (Real.log z) ^ (p - 2) * z⁻¹) * z⁻¹ +
      p * (Real.log z) ^ (p - 1) * (-(z ^ 2)⁻¹)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'')
    (convex_Ici B) hcont ?_ ?_ ?_
  · intro z hz
    rw [interior_Ici] at hz
    have hz_pos : 0 < z := lt_trans (lt_of_lt_of_le zero_lt_one hB1) hz
    have hlog_gt : p - 1 < Real.log z := by
      simpa [B, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hz
    have hlog_pos : 0 < Real.log z := lt_of_le_of_lt (by linarith) hlog_gt
    have hd1 : HasDerivAt (fun w => (Real.log w) ^ p) (f' z) z := by
      convert (Real.hasDerivAt_log hz_pos.ne').rpow_const (p := p)
        (Or.inl hlog_pos.ne') using 1
      dsimp [f']
      ring
    exact hd1.hasDerivWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hz_pos : 0 < z := lt_trans (lt_of_lt_of_le zero_lt_one hB1) hz
    have hlog_gt : p - 1 < Real.log z := by
      simpa [B, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hz
    have hlog_pos : 0 < Real.log z := lt_of_le_of_lt (by linarith) hlog_gt
    have hd_rpow : HasDerivAt (fun w => (Real.log w) ^ (p - 1))
        ((p - 1) * (Real.log z) ^ (p - 2) * z⁻¹) z := by
      convert (Real.hasDerivAt_log hz_pos.ne').rpow_const (p := p - 1)
        (Or.inl hlog_pos.ne') using 1
      ring_nf
    have hd_mul : HasDerivAt (fun w => p * (Real.log w) ^ (p - 1))
        (p * ((p - 1) * (Real.log z) ^ (p - 2) * z⁻¹)) z := hd_rpow.const_mul p
    have hd_inv : HasDerivAt (fun w : ℝ => w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz_pos.ne'
    exact (hd_mul.mul hd_inv).hasDerivWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hz_pos : 0 < z := lt_trans (lt_of_lt_of_le zero_lt_one hB1) hz
    have hlog_gt : p - 1 < Real.log z := by
      simpa [B, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hz
    have hlog_pos : 0 < Real.log z := lt_of_le_of_lt (by linarith) hlog_gt
    have hsplit : (Real.log z) ^ (p - 1) = (Real.log z) ^ (p - 2) * Real.log z := by
      have h : p - 1 = (p - 2) + 1 := by ring
      rw [h, Real.rpow_add hlog_pos, Real.rpow_one]
    have hz2 : (z ^ 2)⁻¹ = z⁻¹ * z⁻¹ := by
      rw [sq, mul_inv_rev]
    have hfactor : f'' z =
        p * (Real.log z) ^ (p - 2) * (z⁻¹ * z⁻¹) * (p - 1 - Real.log z) := by
      dsimp [f'']
      rw [hsplit, hz2]
      ring
    rw [hfactor]
    have hnonneg : 0 ≤ p * (Real.log z) ^ (p - 2) * (z⁻¹ * z⁻¹) := by
      positivity
    exact mul_nonpos_of_nonneg_of_nonpos hnonneg (by linarith)

/-- **Lemma 9.3** of Gomes, Pimentel, and Voskanyan (2016), printed p. 84: for `p > 1`, there
exists `A ∈ (0, 1)` such that `z ↦ (ln z)^p` is concave on `{z | z > 1 / A}`. -/
theorem exists_pos_concaveOn_log_rpow {p : ℝ} (hp : 1 < p) :
    ∃ A : ℝ, 0 < A ∧ A < 1 ∧
      ConcaveOn ℝ {z : ℝ | z > 1 / A} (fun z => (Real.log z) ^ p) := by
  refine ⟨Real.exp (1 - p), Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  have h1A : 1 / Real.exp (1 - p) = Real.exp (p - 1) := by
    rw [one_div, ← Real.exp_neg, neg_sub]
  have hset : {z : ℝ | z > 1 / Real.exp (1 - p)} = Set.Ioi (Real.exp (p - 1)) := by
    ext z; simp [h1A]
  rw [hset]
  exact (concaveOn_Ici_log_rpow hp.le).subset Set.Ioi_subset_Ici_self (convex_Ioi _)

/-! ### Sublevel logarithmic integral bound via Jensen (Lemma 9.4) -/

private lemma one_le_integral_inv_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m : α → ℝ}
    (hm_int : Integrable m μ) (hm_pos : ∀ᵐ x ∂μ, 0 < m x)
    (hm_mass : ∫ x, m x ∂μ = 1) (hinv_int : Integrable (fun x => 1 / m x) μ) :
    1 ≤ ∫ x, (1 / m x) ∂μ := by
  have hae : ∀ᵐ x ∂μ, (2 : ℝ) ≤ m x + 1 / m x := by
    filter_upwards [hm_pos] with x hx
    have hsq : 0 ≤ (m x - 1) ^ 2 / m x := div_nonneg (sq_nonneg _) hx.le
    have hid : (m x - 1) ^ 2 / m x = m x + 1 / m x - 2 := by
      field_simp [hx.ne']
      ring
    linarith
  have hint2 : Integrable (fun _ : α => (2 : ℝ)) μ := integrable_const 2
  have hsum_int : Integrable (fun x => m x + 1 / m x) μ := hm_int.add hinv_int
  have hle : (∫ _ : α, (2 : ℝ) ∂μ) ≤ ∫ x, (m x + 1 / m x) ∂μ :=
    integral_mono_ae hint2 hsum_int hae
  rw [integral_const, probReal_univ, one_smul, integral_add hm_int hinv_int, hm_mass] at hle
  linarith

private lemma add_rpow_le_two_rpow_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  calc
    (a + b) ^ p ≤ (2 * max a b) ^ p := by
      refine Real.rpow_le_rpow (add_nonneg ha hb) ?_ hp
      linarith [le_max_left a b, le_max_right a b]
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
      gcongr
      rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [Real.rpow_nonneg hb p]
      · rw [h]; linarith [Real.rpow_nonneg ha p]

/-- **Lemma 9.4** (probability-space Jensen core) of Gomes, Pimentel, and Voskanyan (2016),
printed pp. 84–85: on a probability space, for a positive density `m` of mass `1` with `1 / m`
integrable and `p > 1`, `∫_{m ≤ 1} (ln(1/m))^p` is integrable and bounded by
`C + C * (ln ∫ (1/m))^p` with `C` depending only on `p`. -/
theorem exists_setIntegral_log_inv_rpow_le {α : Type*} [MeasurableSpace α] {p : ℝ}
    (hp : 1 < p) :
    ∃ C > 0, ∀ (μ : Measure α) [IsProbabilityMeasure μ] (m : α → ℝ),
      Integrable m μ → (∀ᵐ x ∂μ, 0 < m x) → ∫ x, m x ∂μ = 1 →
      Integrable (fun x => 1 / m x) μ →
      IntegrableOn (fun x => (Real.log (1 / m x)) ^ p) {x | m x ≤ 1} μ ∧
        ∫ x in {x | m x ≤ 1}, (Real.log (1 / m x)) ^ p ∂μ ≤
          C + C * (Real.log (∫ x, (1 / m x) ∂μ)) ^ p := by
  have hp0 : 0 < p := by linarith
  let B : ℝ := Real.exp (p - 1)
  have hB1 : 1 < B := Real.one_lt_exp_iff.mpr (by linarith)
  have hB_pos : 0 < B := by linarith
  let C : ℝ := 2 ^ p * max ((Real.log (1 + B)) ^ p) 1
  have hC_pos : 0 < C := by
    dsimp [C]
    exact mul_pos (Real.rpow_pos_of_pos zero_lt_two p)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨C, hC_pos, fun μ _ m hm_int hm_pos hm_mass hinv_int => ?_⟩
  let z : α → ℝ := fun x => max (1 / m x) B
  let g : ℝ → ℝ := fun t => (Real.log t) ^ p
  have hz_int : Integrable z μ := hinv_int.sup (integrable_const B)
  have hz_mem : ∀ x, z x ∈ Set.Ici B := fun x => show B ≤ max (1 / m x) B from le_max_right _ _
  have hgz_int : Integrable (g ∘ z) μ := by
    refine (hz_int.const_mul (p ^ p)).mono' ?_ ?_
    · exact ((hz_int.aemeasurable.log).pow_const p).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      have hzx1 : 1 ≤ z x := le_trans hB1.le (hz_mem x)
      have hgz_nonneg : 0 ≤ g (z x) := Real.rpow_nonneg (Real.log_nonneg hzx1) p
      rw [Function.comp_apply, Real.norm_of_nonneg hgz_nonneg]
      exact log_rpow_le_rpow_mul hzx1 hp0
  let s : Set α := {x | m x ≤ 1}
  have hs : NullMeasurableSet s μ :=
    hm_int.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic
  have hae_sub : ∀ᵐ x ∂μ.restrict s,
      0 ≤ (Real.log (1 / m x)) ^ p ∧ (Real.log (1 / m x)) ^ p ≤ g (z x) := by
    filter_upwards [ae_restrict_of_ae hm_pos, ae_restrict_mem₀ hs] with x hx_pos hx_le
    have h1 : 1 ≤ 1 / m x := (one_le_div hx_pos).mpr hx_le
    have hlog_nonneg : 0 ≤ Real.log (1 / m x) := Real.log_nonneg h1
    refine ⟨Real.rpow_nonneg hlog_nonneg p, ?_⟩
    exact Real.rpow_le_rpow hlog_nonneg
      (Real.log_le_log (by positivity) (le_max_left _ _)) hp0.le
  have hint_sub : IntegrableOn (fun x => (Real.log (1 / m x)) ^ p) s μ := by
    refine hgz_int.integrableOn.mono' ?_ ?_
    · exact (((hinv_int.aemeasurable.log).pow_const p).aestronglyMeasurable).restrict
    · filter_upwards [hae_sub] with x hx
      rw [Real.norm_of_nonneg hx.1]
      exact hx.2
  refine ⟨hint_sub, ?_⟩
  have hgz_nonneg_all : 0 ≤ᵐ[μ] (g ∘ z) := Eventually.of_forall fun x =>
    Real.rpow_nonneg (Real.log_nonneg (le_trans hB1.le (hz_mem x))) p
  have hstep1 : ∫ x in s, (Real.log (1 / m x)) ^ p ∂μ ≤ ∫ x, (g ∘ z) x ∂μ := by
    calc
      ∫ x in s, (Real.log (1 / m x)) ^ p ∂μ
        ≤ ∫ x in s, (g ∘ z) x ∂μ :=
          integral_mono_ae hint_sub hgz_int.integrableOn (hae_sub.mono fun _ hx => hx.2)
      _ ≤ ∫ x, (g ∘ z) x ∂μ := setIntegral_le_integral hgz_int hgz_nonneg_all
  have hcont_g : ContinuousOn g (Set.Ici B) := by
    refine (Real.continuousOn_log.mono ?_).rpow_const fun _ _ => Or.inr hp0.le
    intro t ht
    exact (lt_of_lt_of_le hB_pos ht).ne'
  have hjensen : ∫ x, g (z x) ∂μ ≤ g (∫ x, z x ∂μ) :=
    (concaveOn_Ici_log_rpow hp.le).le_map_integral hcont_g isClosed_Ici
      (Eventually.of_forall hz_mem) hz_int hgz_int
  have hI1 : 1 ≤ ∫ x, (1 / m x) ∂μ :=
    one_le_integral_inv_of_prob μ hm_int hm_pos hm_mass hinv_int
  have hz_le_sum : ∫ x, z x ∂μ ≤ (∫ x, (1 / m x) ∂μ) + B := by
    have hae_z : ∀ᵐ x ∂μ, z x ≤ 1 / m x + B := by
      filter_upwards [hm_pos] with x hx
      have hinv_pos : 0 < 1 / m x := one_div_pos.mpr hx
      exact max_le (by linarith) (by linarith)
    calc
      ∫ x, z x ∂μ ≤ ∫ x, (1 / m x + B) ∂μ :=
        integral_mono_ae hz_int (hinv_int.add (integrable_const B)) hae_z
      _ = (∫ x, (1 / m x) ∂μ) + B := by
        rw [integral_add hinv_int (integrable_const B), integral_const, probReal_univ, one_smul]
  have hz_int_ge : B ≤ ∫ x, z x ∂μ := by
    calc
      B = ∫ _ : α, B ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, z x ∂μ :=
        integral_mono_ae (integrable_const B) hz_int (Eventually.of_forall hz_mem)
  let I := ∫ x, (1 / m x) ∂μ
  have hlog_bound : Real.log (∫ x, z x ∂μ) ≤ Real.log (1 + B) + Real.log I := by
    have hsum_le : I + B ≤ (1 + B) * I := by nlinarith
    have hz_pos : 0 < ∫ x, z x ∂μ := lt_of_lt_of_le hB_pos hz_int_ge
    have hprod_pos : 0 < (1 + B) * I := by positivity
    calc
      Real.log (∫ x, z x ∂μ) ≤ Real.log ((1 + B) * I) :=
        Real.log_le_log hz_pos (hz_le_sum.trans hsum_le)
      _ = Real.log (1 + B) + Real.log I :=
        Real.log_mul (by positivity) (by linarith)
  have hlog_z_nonneg : 0 ≤ Real.log (∫ x, z x ∂μ) :=
    Real.log_nonneg (le_trans hB1.le hz_int_ge)
  have hlog_1B_nonneg : 0 ≤ Real.log (1 + B) := Real.log_nonneg (by linarith)
  have hlog_I_nonneg : 0 ≤ Real.log I := Real.log_nonneg hI1
  have hrpow_bound : g (∫ x, z x ∂μ) ≤ C + C * (Real.log I) ^ p := by
    calc
      g (∫ x, z x ∂μ)
        ≤ (Real.log (1 + B) + Real.log I) ^ p :=
          Real.rpow_le_rpow hlog_z_nonneg hlog_bound hp0.le
      _ ≤ 2 ^ p * ((Real.log (1 + B)) ^ p + (Real.log I) ^ p) :=
          add_rpow_le_two_rpow_mul_add hlog_1B_nonneg hlog_I_nonneg hp0.le
      _ = 2 ^ p * (Real.log (1 + B)) ^ p + 2 ^ p * 1 * (Real.log I) ^ p := by ring
      _ ≤ C + C * (Real.log I) ^ p := by
          dsimp [C]
          have h1 : (Real.log (1 + B)) ^ p ≤ max ((Real.log (1 + B)) ^ p) 1 :=
            le_max_left _ _
          have h2 : (1 : ℝ) ≤ max ((Real.log (1 + B)) ^ p) 1 := le_max_right _ _
          gcongr
  exact hstep1.trans (hjensen.trans hrpow_bound)

/-- **Lemma 9.4** (polynomial gradient consequence) of Gomes, Pimentel, and Voskanyan (2016),
printed pp. 84–85: combining `exists_setIntegral_log_inv_rpow_le` with an upper bound
`ln ∫ (1/m) ≤ K + K * D^(2(γ - 1))` (provided by Lemma 9.1 for solutions of the logarithmic MFG
system) yields `∫_{m ≤ 1} (ln(1/m))^p ≤ C + C * D^(2p(γ - 1))`. -/
theorem exists_setIntegral_log_inv_rpow_le_of_log_integral_inv_le {α : Type*}
    [MeasurableSpace α] {p K : ℝ} (hp : 1 < p) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ (μ : Measure α) [IsProbabilityMeasure μ] (m : α → ℝ) (D γ : ℝ),
      0 ≤ D → 1 < γ → Integrable m μ → (∀ᵐ x ∂μ, 0 < m x) → ∫ x, m x ∂μ = 1 →
      Integrable (fun x => 1 / m x) μ →
      Real.log (∫ x, (1 / m x) ∂μ) ≤ K + K * D ^ (2 * (γ - 1)) →
      IntegrableOn (fun x => (Real.log (1 / m x)) ^ p) {x | m x ≤ 1} μ ∧
        ∫ x in {x | m x ≤ 1}, (Real.log (1 / m x)) ^ p ∂μ ≤
          C + C * D ^ (2 * p * (γ - 1)) := by
  obtain ⟨C₀, hC₀_pos, hcore⟩ := exists_setIntegral_log_inv_rpow_le (α := α) hp
  have hp0 : 0 < p := by linarith
  let C : ℝ := C₀ + C₀ * 2 ^ p * (K ^ p + 1)
  have hC_pos : 0 < C := by
    have : 0 ≤ C₀ * 2 ^ p * (K ^ p + 1) := by positivity
    linarith
  refine ⟨C, hC_pos, fun μ _ m D γ hD hγ hm_int hm_pos hm_mass hinv_int hlog_le => ?_⟩
  obtain ⟨hint_sub, hbound⟩ := hcore μ m hm_int hm_pos hm_mass hinv_int
  refine ⟨hint_sub, ?_⟩
  have hI1 : 1 ≤ ∫ x, (1 / m x) ∂μ :=
    one_le_integral_inv_of_prob μ hm_int hm_pos hm_mass hinv_int
  have hlog_nonneg : 0 ≤ Real.log (∫ x, (1 / m x) ∂μ) := Real.log_nonneg hI1
  have hDpow_nonneg : 0 ≤ D ^ (2 * (γ - 1)) := Real.rpow_nonneg hD _
  have hrpow_log : (Real.log (∫ x, (1 / m x) ∂μ)) ^ p ≤
      2 ^ p * (K ^ p + K ^ p * D ^ (2 * p * (γ - 1))) := by
    calc
      (Real.log (∫ x, (1 / m x) ∂μ)) ^ p
        ≤ (K + K * D ^ (2 * (γ - 1))) ^ p :=
          Real.rpow_le_rpow hlog_nonneg hlog_le hp0.le
      _ ≤ 2 ^ p * (K ^ p + (K * D ^ (2 * (γ - 1))) ^ p) :=
          add_rpow_le_two_rpow_mul_add hK (mul_nonneg hK hDpow_nonneg) hp0.le
      _ = 2 ^ p * (K ^ p + K ^ p * (D ^ (2 * (γ - 1))) ^ p) := by
          rw [Real.mul_rpow hK hDpow_nonneg]
      _ = 2 ^ p * (K ^ p + K ^ p * D ^ (2 * p * (γ - 1))) := by
          rw [← Real.rpow_mul hD]
          ring_nf
  have hD2p_nonneg : 0 ≤ D ^ (2 * p * (γ - 1)) := Real.rpow_nonneg hD _
  have hK_le : K ^ p ≤ K ^ p + 1 := by linarith
  calc
    ∫ x in {x | m x ≤ 1}, (Real.log (1 / m x)) ^ p ∂μ
      ≤ C₀ + C₀ * (Real.log (∫ x, (1 / m x) ∂μ)) ^ p := hbound
    _ ≤ C₀ + C₀ * (2 ^ p * (K ^ p + K ^ p * D ^ (2 * p * (γ - 1)))) := by gcongr
    _ = C₀ + C₀ * 2 ^ p * K ^ p +
          (C₀ * 2 ^ p * K ^ p) * D ^ (2 * p * (γ - 1)) := by ring
    _ ≤ C + C * D ^ (2 * p * (γ - 1)) := by
        have h1 : C₀ + C₀ * 2 ^ p * K ^ p ≤ C := by
          dsimp [C]; nlinarith [Real.rpow_pos_of_pos zero_lt_two p]
        have h2 : C₀ * 2 ^ p * K ^ p ≤ C := by
          dsimp [C]; nlinarith [Real.rpow_pos_of_pos zero_lt_two p, Real.rpow_nonneg hK p]
        nlinarith

/-! ### Hölder and Young power interpolation lemmas (Lemmas 4.14, 4.18, 4.24) -/

private lemma memLp_rpow_of_integrable_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℝ} {a : ℝ} (hu : Integrable u μ)
    (hu_nonneg : 0 ≤ᵐ[μ] u) (ha : 0 < a) :
    MemLp (fun x => u x ^ a) (ENNReal.ofReal (1 / a)) μ := by
  have hu1 : MemLp u (ENNReal.ofReal 1) μ := by
    rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have hnorm : MemLp (fun x => ‖u x‖ ^ a) (ENNReal.ofReal (1 / a)) μ := by
    simpa only [ENNReal.toReal_ofReal ha.le, ← ENNReal.ofReal_div_of_pos ha]
      using hu1.norm_rpow_div (ENNReal.ofReal a)
  refine hnorm.ae_eq ?_
  filter_upwards [hu_nonneg] with x hx
  rw [Real.norm_of_nonneg hx]

private lemma integral_mul_rpow_weighted_holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u v : α → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu_nonneg : 0 ≤ᵐ[μ] u) (hv_nonneg : 0 ≤ᵐ[μ] v)
    (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun x => u x ^ a * v x ^ (1 - a)) μ ∧
      ∫ x, u x ^ a * v x ^ (1 - a) ∂μ ≤
        (∫ x, u x ∂μ) ^ a * (∫ x, v x ∂μ) ^ (1 - a) := by
  have hb0 : 0 < 1 - a := by linarith
  have hp1 : 1 < 1 / a := (one_lt_div ha0).mpr ha1
  have hconj : (1 / a).HolderConjugate (1 / (1 - a)) := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    field_simp
    ring
  have hfu : MemLp (fun x => u x ^ a) (ENNReal.ofReal (1 / a)) μ :=
    memLp_rpow_of_integrable_nonneg hu hu_nonneg ha0
  have hfv : MemLp (fun x => v x ^ (1 - a)) (ENNReal.ofReal (1 / (1 - a))) μ :=
    memLp_rpow_of_integrable_nonneg hv hv_nonneg hb0
  let : ENNReal.HolderTriple (ENNReal.ofReal (1 / a))
      (ENNReal.ofReal (1 / (1 - a))) 1 := hconj.ennrealOfReal
  have hint : Integrable (fun x => u x ^ a * v x ^ (1 - a)) μ := hfu.integrable_mul hfv
  refine ⟨hint, ?_⟩
  have hfu_nn : 0 ≤ᵐ[μ] fun x => u x ^ a :=
    hu_nonneg.mono fun x hx => Real.rpow_nonneg hx a
  have hfv_nn : 0 ≤ᵐ[μ] fun x => v x ^ (1 - a) :=
    hv_nonneg.mono fun x hx => Real.rpow_nonneg hx (1 - a)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj hfu_nn hfv_nn hfu hfv
  have hequ : ∫ x, (u x ^ a) ^ (1 / a) ∂μ = ∫ x, u x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hu_nonneg] with x hx
    rw [← Real.rpow_mul hx, mul_one_div_cancel ha0.ne', Real.rpow_one]
  have heqv : ∫ x, (v x ^ (1 - a)) ^ (1 / (1 - a)) ∂μ = ∫ x, v x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hv_nonneg] with x hx
    rw [← Real.rpow_mul hx, mul_one_div_cancel hb0.ne', Real.rpow_one]
  rw [hequ, heqv, one_div_one_div, one_div_one_div] at hholder
  exact hholder

private lemma integral_rpow_iterated_holder_aux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d θ β q : ℝ} (hd : 2 < d) (hθ : 1 < θ) (hβ : 0 < β)
    (hq1 : 1 ≤ q) (hqd : q < d / (d - 2)) {m : α → ℝ} (hm_nonneg : 0 ≤ᵐ[μ] m)
    (hm_β : Integrable (fun x => m x ^ β) μ)
    (hm_sob : Integrable (fun x => m x ^ ((2 * d / (d - 2)) * (θ * β) / 2)) μ) :
    let s := 2 * d / (d - 2)
    let κ := (d + 2 * q - d * q) / (q * ((θ - 1) * d + 2))
    Integrable (fun x => m x ^ (q * (θ * β))) μ ∧
      (∫ x, m x ^ (q * (θ * β)) ∂μ) ^ (1 / q) ≤
        (∫ x, m x ^ β ∂μ) ^ (θ * κ) *
          (∫ x, m x ^ (s * (θ * β) / 2) ∂μ) ^ (2 * (1 - κ) / s) := by
  intro s κ
  have hd2 : 0 < d - 2 := by linarith
  have hd0 : 0 < d := by linarith
  have hθ0 : 0 < θ := by linarith
  have hq0 : 0 < q := by linarith
  have hden : 0 < (θ - 1) * d + 2 := by nlinarith
  have hqden : 0 < q * ((θ - 1) * d + 2) := mul_pos hq0 hden
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hnum_pos : 0 < d + 2 * q - d * q := by
    have hlt : q * (d - 2) < d := (lt_div_iff₀ hd2).mp hqd
    linarith
  have hκ_pos : 0 < κ := div_pos hnum_pos hqden
  have h1mκ_eq : 1 - κ = d * (q * θ - 1) / (q * ((θ - 1) * d + 2)) := by
    dsimp [κ]
    field_simp [hqden.ne']
    ring
  have h1mκ_pos : 0 < 1 - κ := by
    rw [h1mκ_eq]
    have hqθ1 : 0 < q * θ - 1 := by nlinarith
    exact div_pos (mul_pos hd0 hqθ1) hqden
  let a : ℝ := q * θ * κ
  have ha0 : 0 < a := by dsimp [a]; positivity
  have h1ma_eq : 1 - a = 2 * q * (1 - κ) / s := by
    dsimp [a, κ, s]
    field_simp [hqden.ne', hd0.ne', hd2.ne']
    ring
  have ha1 : a < 1 := by
    have hb_pos : 0 < 2 * q * (1 - κ) / s := by positivity
    linarith [h1ma_eq]
  have hu_nn : 0 ≤ᵐ[μ] fun x => m x ^ β :=
    hm_nonneg.mono fun x hx => Real.rpow_nonneg hx β
  have hv_nn : 0 ≤ᵐ[μ] fun x => m x ^ (s * (θ * β) / 2) :=
    hm_nonneg.mono fun x hx => Real.rpow_nonneg hx _
  obtain ⟨hint_prod, hle_prod⟩ :=
    integral_mul_rpow_weighted_holder ha0 ha1 hu_nn hv_nn hm_β hm_sob
  have hexp : β * a + (s * (θ * β) / 2) * (1 - a) = q * (θ * β) := by
    rw [h1ma_eq]
    dsimp [a]
    field_simp [hs_pos.ne']
    ring
  have hae_eq : (fun x => (m x ^ β) ^ a * (m x ^ (s * (θ * β) / 2)) ^ (1 - a)) =ᵐ[μ]
      fun x => m x ^ (q * (θ * β)) := by
    filter_upwards [hm_nonneg] with x hx
    rw [← Real.rpow_mul hx, ← Real.rpow_mul hx, ← Real.rpow_add' hx]
    · rw [hexp]
    · positivity
  have hint_q : Integrable (fun x => m x ^ (q * (θ * β))) μ := hint_prod.congr hae_eq
  refine ⟨hint_q, ?_⟩
  have hint_eq : ∫ x, m x ^ (q * (θ * β)) ∂μ =
      ∫ x, (m x ^ β) ^ a * (m x ^ (s * (θ * β) / 2)) ^ (1 - a) ∂μ :=
    integral_congr_ae hae_eq.symm
  have hIq_nn : 0 ≤ ∫ x, m x ^ (q * (θ * β)) ∂μ :=
    integral_nonneg_of_ae (hm_nonneg.mono fun x hx => Real.rpow_nonneg hx _)
  have hIβ_nn : 0 ≤ ∫ x, m x ^ β ∂μ := integral_nonneg_of_ae hu_nn
  have hIs_nn : 0 ≤ ∫ x, m x ^ (s * (θ * β) / 2) ∂μ := integral_nonneg_of_ae hv_nn
  calc
    (∫ x, m x ^ (q * (θ * β)) ∂μ) ^ (1 / q)
      ≤ ((∫ x, m x ^ β ∂μ) ^ a *
          (∫ x, m x ^ (s * (θ * β) / 2) ∂μ) ^ (1 - a)) ^ (1 / q) := by
        refine Real.rpow_le_rpow hIq_nn ?_ (by positivity)
        rwa [hint_eq]
    _ = ((∫ x, m x ^ β ∂μ) ^ a) ^ (1 / q) *
          ((∫ x, m x ^ (s * (θ * β) / 2) ∂μ) ^ (1 - a)) ^ (1 / q) :=
        Real.mul_rpow (Real.rpow_nonneg hIβ_nn _) (Real.rpow_nonneg hIs_nn _)
    _ = (∫ x, m x ^ β ∂μ) ^ (θ * κ) *
          (∫ x, m x ^ (s * (θ * β) / 2) ∂μ) ^ (2 * (1 - κ) / s) := by
        rw [← Real.rpow_mul hIβ_nn, ← Real.rpow_mul hIs_nn]
        congr 2
        · dsimp [a]; field_simp [hq0.ne']
        · rw [h1ma_eq]; field_simp [hq0.ne', hs_pos.ne']

/-- **Lemma 4.14** (Hölder interpolation step, eq. (4.24)) of Gomes, Pimentel, and Voskanyan
(2016), printed p. 42: interpolates `(∫ m^(q θ β))^(1/q)` between `∫ m^β` and
`∫ m^(2* θ β / 2)` for `1 < q < d / (d - 2)`. -/
theorem integral_rpow_mul_le_rpow_mul_rpow_of_kappa {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d θ β q : ℝ} (hd : 2 < d) (hθ : 1 < θ) (hβ : 0 < β)
    (hq1 : 1 < q) (hqd : q < d / (d - 2)) {m : α → ℝ} (hm_nonneg : 0 ≤ᵐ[μ] m)
    (hm_β : Integrable (fun x => m x ^ β) μ)
    (hm_sob : Integrable (fun x => m x ^ ((2 * d / (d - 2)) * (θ * β) / 2)) μ) :
    let s := 2 * d / (d - 2)
    let κ := (d + 2 * q - d * q) / (q * ((θ - 1) * d + 2))
    Integrable (fun x => m x ^ (q * (θ * β))) μ ∧
      (∫ x, m x ^ (q * (θ * β)) ∂μ) ^ (1 / q) ≤
        (∫ x, m x ^ β ∂μ) ^ (θ * κ) *
          (∫ x, m x ^ (s * (θ * β) / 2) ∂μ) ^ (2 * (1 - κ) / s) :=
  integral_rpow_iterated_holder_aux hd hθ hβ hq1.le hqd hm_nonneg hm_β hm_sob

/-- **Lemma 4.14** (combined with a `2*` Sobolev bound, eq. (4.25)) of Gomes, Pimentel, and
Voskanyan (2016), printed p. 42: substituting `(∫ m^(2* θ β / 2))^(2 / 2*) ≤ C_S * (1 + G)` into
`integral_rpow_mul_le_rpow_mul_rpow_of_kappa` gives
`(∫ m^(q θ β))^(1/q) ≤ C_S^(1 - κ) * (∫ m^β)^(θ κ) * (1 + G^(1 - κ))`. -/
theorem integral_rpow_mul_le_of_sobolev_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d θ β q C_S G : ℝ} (hd : 2 < d) (hθ : 1 < θ) (hβ : 0 < β)
    (hq1 : 1 < q) (hqd : q < d / (d - 2)) (hCS : 0 < C_S) (hG : 0 ≤ G)
    {m : α → ℝ} (hm_nonneg : 0 ≤ᵐ[μ] m)
    (hm_β : Integrable (fun x => m x ^ β) μ)
    (hm_sob : Integrable (fun x => m x ^ ((2 * d / (d - 2)) * (θ * β) / 2)) μ)
    (hsob : (∫ x, m x ^ ((2 * d / (d - 2)) * (θ * β) / 2) ∂μ) ^
        (2 / (2 * d / (d - 2))) ≤ C_S * (1 + G)) :
    let κ := (d + 2 * q - d * q) / (q * ((θ - 1) * d + 2))
    Integrable (fun x => m x ^ (q * (θ * β))) μ ∧
      (∫ x, m x ^ (q * (θ * β)) ∂μ) ^ (1 / q) ≤
        C_S ^ (1 - κ) * (∫ x, m x ^ β ∂μ) ^ (θ * κ) * (1 + G ^ (1 - κ)) := by
  intro κ
  let s := 2 * d / (d - 2)
  obtain ⟨hint_q, hinterp⟩ :=
    integral_rpow_mul_le_rpow_mul_rpow_of_kappa hd hθ hβ hq1 hqd hm_nonneg hm_β hm_sob
  refine ⟨hint_q, ?_⟩
  have hd2 : 0 < d - 2 := by linarith
  have hd0 : 0 < d := by linarith
  have hq0 : 0 < q := by linarith
  have hden : 0 < (θ - 1) * d + 2 := by nlinarith
  have hqden : 0 < q * ((θ - 1) * d + 2) := mul_pos hq0 hden
  have hnum_pos : 0 < d + 2 * q - d * q := by
    have hlt : q * (d - 2) < d := (lt_div_iff₀ hd2).mp hqd
    linarith
  have hκ_pos : 0 < κ := div_pos hnum_pos hqden
  have h1mκ_eq : 1 - κ = d * (q * θ - 1) / (q * ((θ - 1) * d + 2)) := by
    dsimp [κ]
    field_simp [hqden.ne']
    ring
  have h1mκ_nonneg : 0 ≤ 1 - κ := by
    rw [h1mκ_eq]
    have hqθ1 : 0 < q * θ - 1 := by nlinarith
    exact (div_pos (mul_pos hd0 hqθ1) hqden).le
  have h1mκ_le1 : 1 - κ ≤ 1 := by linarith
  have hIs_nn : 0 ≤ ∫ x, m x ^ (s * (θ * β) / 2) ∂μ :=
    integral_nonneg_of_ae (hm_nonneg.mono fun x hx => Real.rpow_nonneg hx _)
  have hIβ_nn : 0 ≤ ∫ x, m x ^ β ∂μ :=
    integral_nonneg_of_ae (hm_nonneg.mono fun x hx => Real.rpow_nonneg hx _)
  have hsob_pow : (∫ x, m x ^ (s * (θ * β) / 2) ∂μ) ^ (2 * (1 - κ) / s) ≤
      C_S ^ (1 - κ) * (1 + G ^ (1 - κ)) := by
    have hexp : 2 * (1 - κ) / s = (2 / s) * (1 - κ) := by ring
    rw [hexp, Real.rpow_mul hIs_nn]
    calc
      ((∫ x, m x ^ (s * (θ * β) / 2) ∂μ) ^ (2 / s)) ^ (1 - κ)
        ≤ (C_S * (1 + G)) ^ (1 - κ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hIs_nn _) hsob h1mκ_nonneg
      _ = C_S ^ (1 - κ) * (1 + G) ^ (1 - κ) :=
          Real.mul_rpow hCS.le (by linarith)
      _ ≤ C_S ^ (1 - κ) * (1 + G ^ (1 - κ)) := by
          gcongr
          simpa using Real.rpow_add_le_add_rpow zero_le_one hG h1mκ_nonneg h1mκ_le1
  calc
    (∫ x, m x ^ (q * (θ * β)) ∂μ) ^ (1 / q)
      ≤ (∫ x, m x ^ β ∂μ) ^ (θ * κ) *
          (∫ x, m x ^ (s * (θ * β) / 2) ∂μ) ^ (2 * (1 - κ) / s) := hinterp
    _ ≤ (∫ x, m x ^ β ∂μ) ^ (θ * κ) * (C_S ^ (1 - κ) * (1 + G ^ (1 - κ))) := by
        gcongr
    _ = C_S ^ (1 - κ) * (∫ x, m x ^ β ∂μ) ^ (θ * κ) * (1 + G ^ (1 - κ)) := by ring

/-- **Lemma 4.18** of Gomes, Pimentel, and Voskanyan (2016), printed p. 44: iterated power Hölder
interpolation bounding `∫ m^(θ β)` in terms of `∫ m^β` and `∫ m^(2* θ β / 2)`. -/
theorem integral_rpow_mul_le_rpow_mul_rpow_iterated {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {d θ β : ℝ} (hd : 2 < d) (hθ : 1 < θ) (hβ : 0 < β)
    {m : α → ℝ} (hm_nonneg : 0 ≤ᵐ[μ] m)
    (hm_β : Integrable (fun x => m x ^ β) μ)
    (hm_sob : Integrable (fun x => m x ^ ((2 * d / (d - 2)) * (θ * β) / 2)) μ) :
    let s := 2 * d / (d - 2)
    let κ := 2 / (d * (θ - 1) + 2)
    Integrable (fun x => m x ^ (θ * β)) μ ∧
      ∫ x, m x ^ (θ * β) ∂μ ≤
        (∫ x, m x ^ β ∂μ) ^ (θ * κ) *
          (∫ x, m x ^ (s * (θ * β) / 2) ∂μ) ^ (2 * (1 - κ) / s) := by
  intro s κ
  have hd2 : 0 < d - 2 := by linarith
  have h1d : (1 : ℝ) < d / (d - 2) := (one_lt_div hd2).mpr (by linarith)
  obtain ⟨hint, hle⟩ :=
    integral_rpow_iterated_holder_aux hd hθ hβ le_rfl h1d hm_nonneg hm_β hm_sob
  have hκ_eq : 2 / ((θ - 1) * d + 2) = κ := by
    dsimp [κ]; ring
  simpa [one_mul, div_one, Real.rpow_one, hκ_eq] using And.intro hint hle

/-- The weighted Hölder argument for `p > 1` works also at `r = 1`. -/
private lemma integral_mul_rpow_holder_of_one_lt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p r : ℝ} (hp : 1 < p) (hr : 1 ≤ r)
    {m θ : α → ℝ} (hm_pos : ∀ᵐ x ∂μ, 0 < m x) (hθ_nonneg : 0 ≤ᵐ[μ] θ)
    (hθm : Integrable (fun x => θ x ^ p * m x) μ)
    (hmr : Integrable (fun x => m x ^ r) μ) :
    let q := p * r / (r + p - 1)
    Integrable (fun x => (θ x * m x) ^ q) μ ∧
      ∫ x, (θ x * m x) ^ q ∂μ ≤
        (∫ x, θ x ^ p * m x ∂μ) ^ (q / p) * (∫ x, m x ^ r ∂μ) ^ (1 - q / p) := by
  intro q
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hden : 0 < r + p - 1 := by linarith
  let a : ℝ := q / p
  have ha_eq : a = r / (r + p - 1) := by
    dsimp [a, q]
    field_simp [hp0.ne', hden.ne']
  have ha0 : 0 < a := by rw [ha_eq]; positivity
  have ha1 : a < 1 := by
    rw [ha_eq]
    exact (div_lt_one hden).mpr (by linarith)
  have hu_nn : 0 ≤ᵐ[μ] fun x => θ x ^ p * m x := by
    filter_upwards [hm_pos, hθ_nonneg] with x hmx hθx
    exact mul_nonneg (Real.rpow_nonneg hθx p) hmx.le
  have hv_nn : 0 ≤ᵐ[μ] fun x => m x ^ r :=
    hm_pos.mono fun x hmx => Real.rpow_nonneg hmx.le r
  obtain ⟨hint_prod, hle_prod⟩ :=
    integral_mul_rpow_weighted_holder ha0 ha1 hu_nn hv_nn hθm hmr
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hae_eq : (fun x => (θ x ^ p * m x) ^ a * (m x ^ r) ^ (1 - a)) =ᵐ[μ]
      fun x => (θ x * m x) ^ q := by
    filter_upwards [hm_pos, hθ_nonneg] with x hmx hθx
    have hpa : p * a = q := by dsimp [a]; exact mul_div_cancel₀ q hp0.ne'
    have hma : a + r * (1 - a) = q := by
      rw [ha_eq]; dsimp [q]; field_simp [hden.ne']; ring
    rw [Real.mul_rpow (Real.rpow_nonneg hθx p) hmx.le, ← Real.rpow_mul hθx, hpa,
      ← Real.rpow_mul hmx.le, mul_assoc, ← Real.rpow_add hmx, hma,
      ← Real.mul_rpow hθx hmx.le]
  refine ⟨hint_prod.congr hae_eq, ?_⟩
  rwa [integral_congr_ae hae_eq.symm]

/-- At `p = 1`, the derived exponent is one and the weighted bound is an identity. -/
private lemma integral_mul_rpow_endpoint_p_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {r : ℝ} (hr : 1 ≤ r) {m θ : α → ℝ}
    (hm_pos : ∀ᵐ x ∂μ, 0 < m x)
    (hθm : Integrable (fun x => θ x ^ (1 : ℝ) * m x) μ) :
    let q := 1 * r / (r + 1 - 1)
    Integrable (fun x => (θ x * m x) ^ q) μ ∧
      (∫ x, (θ x * m x) ^ q ∂μ ≤
        (∫ x, θ x ^ (1 : ℝ) * m x ∂μ) ^ (q / 1) *
          (∫ x, m x ^ r ∂μ) ^ (1 - q / 1)) ∧
      (∫ x, (θ x * m x) ^ q ∂μ ≤
        ∫ x, θ x ^ (1 : ℝ) * m x ∂μ + ∫ x, m x ^ r ∂μ) := by
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
  have hv : 0 ≤ ∫ x, m x ^ r ∂μ :=
    integral_nonneg_of_ae (hm_pos.mono fun x hx => Real.rpow_nonneg hx.le r)
  simpa [hr0, Real.rpow_one] using And.intro hθm hv

/-- At `r = 1`, Hölder gives the multiplicative bound; `θ ≤ θ^p + 1` gives the
additive bound and integrability by domination. -/
private lemma integral_mul_rpow_endpoint_r_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 1 < p) {m θ : α → ℝ}
    (hm_pos : ∀ᵐ x ∂μ, 0 < m x) (hθ_nonneg : 0 ≤ᵐ[μ] θ)
    (hθm : Integrable (fun x => θ x ^ p * m x) μ)
    (hm : Integrable (fun x => m x ^ (1 : ℝ)) μ) :
    Integrable (fun x => θ x * m x) μ ∧
      (∫ x, θ x * m x ∂μ ≤
        (∫ x, θ x ^ p * m x ∂μ) ^ (1 / p) *
          (∫ x, m x ∂μ) ^ (1 - 1 / p)) ∧
      (∫ x, θ x * m x ∂μ ≤ ∫ x, θ x ^ p * m x ∂μ + ∫ x, m x ∂μ) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
  have hholder := integral_mul_rpow_holder_of_one_lt hp (le_refl 1)
    hm_pos hθ_nonneg hθm hm
  simp only [mul_one, add_sub_cancel_left, div_self hp0, Real.rpow_one] at hholder
  have hm_int : Integrable m μ := by simpa using hm
  have hbound : ∀ᵐ x ∂μ, θ x * m x ≤ θ x ^ p * m x + m x := by
    filter_upwards [hm_pos, hθ_nonneg] with x hmx hθx
    have hθle : θ x ≤ θ x ^ p + 1 := by
      by_cases hx1 : θ x ≤ 1
      · linarith [Real.rpow_nonneg hθx p]
      · have hpow : θ x ≤ θ x ^ p := by
          simpa using Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hp.le
        linarith
    nlinarith [mul_le_mul_of_nonneg_right hθle hmx.le]
  have hint : Integrable (fun x => θ x * m x) μ :=
    (hθm.add hm_int).mono' hholder.1.aestronglyMeasurable (by
      filter_upwards [hbound, hm_pos, hθ_nonneg] with x hx hmx hθx
      change ‖θ x * m x‖ ≤ θ x ^ p * m x + m x
      rwa [Real.norm_of_nonneg (mul_nonneg hθx hmx.le)])
  refine ⟨hint, hholder.2, ?_⟩
  calc
    ∫ x, θ x * m x ∂μ ≤ ∫ x, θ x ^ p * m x + m x ∂μ :=
      integral_mono_ae hint (hθm.add hm_int) hbound
    _ = _ := integral_add hθm hm_int

/-- The weighted Hölder strengthening of **Lemma 4.24** of Gomes, Pimentel, and
Voskanyan (2016), including our endpoints `p = 1` and `r = 1` (where `q = 1`). -/
theorem integral_mul_rpow_le_rpow_mul_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p r : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    {m θ : α → ℝ} (hm_pos : ∀ᵐ x ∂μ, 0 < m x) (hθ_nonneg : 0 ≤ᵐ[μ] θ)
    (hθm : Integrable (fun x => θ x ^ p * m x) μ)
    (hmr : Integrable (fun x => m x ^ r) μ) :
    let q := p * r / (r + p - 1)
    Integrable (fun x => (θ x * m x) ^ q) μ ∧
      ∫ x, (θ x * m x) ^ q ∂μ ≤
        (∫ x, θ x ^ p * m x ∂μ) ^ (q / p) * (∫ x, m x ^ r ∂μ) ^ (1 - q / p) := by
  by_cases hp1 : p = 1
  · subst p
    obtain ⟨hint, hle, _⟩ := integral_mul_rpow_endpoint_p_one hr hm_pos hθm
    exact ⟨hint, hle⟩
  have hp_lt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  by_cases hr1 : r = 1
  · subst r
    have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp_lt)
    obtain ⟨hint, hle, _⟩ :=
      integral_mul_rpow_endpoint_r_one hp_lt hm_pos hθ_nonneg hθm hmr
    simpa [hp0] using And.intro hint hle
  exact integral_mul_rpow_holder_of_one_lt hp_lt hr hm_pos hθ_nonneg hθm hmr

/-- **Lemma 4.24** of Gomes, Pimentel, and Voskanyan (2016), with our endpoints:
for `p ≥ 1`, `r ≥ 1`, and `q = p * r / (r + p - 1)`,
`∫ (θ m)^q ≤ ∫ θ^p m + ∫ m^r` (constant `C = 1`). -/
theorem integral_mul_rpow_le_add_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p r : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    {m θ : α → ℝ} (hm_pos : ∀ᵐ x ∂μ, 0 < m x) (hθ_nonneg : 0 ≤ᵐ[μ] θ)
    (hθm : Integrable (fun x => θ x ^ p * m x) μ)
    (hmr : Integrable (fun x => m x ^ r) μ) :
    let q := p * r / (r + p - 1)
    Integrable (fun x => (θ x * m x) ^ q) μ ∧
      ∫ x, (θ x * m x) ^ q ∂μ ≤
        ∫ x, θ x ^ p * m x ∂μ + ∫ x, m x ^ r ∂μ := by
  by_cases hp1 : p = 1
  · subst p
    obtain ⟨hint, _, hle⟩ := integral_mul_rpow_endpoint_p_one hr hm_pos hθm
    exact ⟨hint, hle⟩
  have hp_lt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  by_cases hr1 : r = 1
  · subst r
    have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp_lt)
    obtain ⟨hint, _, hle⟩ :=
      integral_mul_rpow_endpoint_r_one hp_lt hm_pos hθ_nonneg hθm hmr
    simpa [hp0] using And.intro hint hle
  intro q
  obtain ⟨hint, hholder⟩ :=
    integral_mul_rpow_le_rpow_mul_rpow hp hr hm_pos hθ_nonneg hθm hmr
  refine ⟨hint, ?_⟩
  have hp0 : 0 < p := by linarith
  have hden : 0 < r + p - 1 := by linarith
  have ha_eq : q / p = r / (r + p - 1) := by
    dsimp [q]; field_simp [hp0.ne', hden.ne']
  have ha0 : 0 ≤ q / p := by rw [ha_eq]; positivity
  have hb0 : 0 ≤ 1 - q / p := by
    rw [ha_eq]
    exact sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
  have hIu_nn : 0 ≤ ∫ x, θ x ^ p * m x ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hm_pos, hθ_nonneg] with x hmx hθx
    exact mul_nonneg (Real.rpow_nonneg hθx p) hmx.le
  have hIv_nn : 0 ≤ ∫ x, m x ^ r ∂μ :=
    integral_nonneg_of_ae (hm_pos.mono fun x hmx => Real.rpow_nonneg hmx.le r)
  have hyoung := Real.geom_mean_le_arith_mean2_weighted ha0 hb0 hIu_nn hIv_nn (by ring)
  have ha1 : q / p ≤ 1 := by linarith
  have hb1 : 1 - q / p ≤ 1 := by linarith
  calc
    ∫ x, (θ x * m x) ^ q ∂μ
      ≤ (∫ x, θ x ^ p * m x ∂μ) ^ (q / p) * (∫ x, m x ^ r ∂μ) ^ (1 - q / p) := hholder
    _ ≤ q / p * ∫ x, θ x ^ p * m x ∂μ + (1 - q / p) * ∫ x, m x ^ r ∂μ := hyoung
    _ ≤ 1 * ∫ x, θ x ^ p * m x ∂μ + 1 * ∫ x, m x ^ r ∂μ := by gcongr
    _ = ∫ x, θ x ^ p * m x ∂μ + ∫ x, m x ^ r ∂μ := by ring

end AnalysisBase.Lp
