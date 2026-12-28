/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryLemmaLimit

/-!
# The recovery lemma (packet P7, `lem:regularization2`, rectangular case)

Record: `docs/proposals/GR-RECOVERY-2.md`. Every definition is new and
internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28).

Helper lemmas for the convergence statements: `tendsto_eLpNorm_of_bound` (a uniformly bounded
sequence with vanishing bounds tends to zero in `L^p` of a finite measure), `strip_measure_tendsto`
(the measure of the strips `t > T - ε_n` of the cylinder tends to zero).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ}

theorem tendsto_eLpNorm_of_bound {p : ENNReal} {μ : Measure (SpaceTime N)} [IsFiniteMeasure μ]
    {F : ℕ → SpaceTime N → ℝ} {C : ℕ → ℝ} (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hC : Tendsto C atTop (𝓝 0)) (hb : ∀ n, ∀ᵐ z ∂μ, ‖F n z‖ ≤ C n) :
    Tendsto (fun n => eLpNorm (F n) p μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => μ Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal (C n)) atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_ofReal hC
    rw [ENNReal.ofReal_zero] at h0
    have hne : μ Set.univ ^ p.toReal⁻¹ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (measure_ne_top μ _)
    have h2 := ENNReal.Tendsto.const_mul h0 (Or.inr hne)
    simpa using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => bot_le)
    (fun n => eLpNorm_le_of_ae_bound (hF n) (hb n))

/-- The strips `{t > T - ε_n}` of the cylinder have measure tending to zero. -/
theorem strip_measure_tendsto {ε : ℕ → ℝ} (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => cylMeasure a b T {z : SpaceTime N | T - ε n < z.1}) atTop (𝓝 0) := by
  have hbox : volume (boxOpen a b) < ⊤ :=
    (measure_mono (AnalysisBase.Domains.boxOpen_subset_Icc a b)).trans_lt
      isCompact_Icc.measure_lt_top
  have hle : ∀ n, cylMeasure a b T {z : SpaceTime N | T - ε n < z.1} ≤
      ENNReal.ofReal (ε n) * volume (boxOpen a b) := by
    intro n
    rw [Measure.restrict_apply (measurableSet_lt measurable_const measurable_fst)]
    calc volume ({z : SpaceTime N | T - ε n < z.1} ∩ cylinder a b T)
        ≤ volume (Ioo (T - ε n) T ×ˢ boxOpen a b) := by
          refine measure_mono ?_
          intro z hz
          exact ⟨⟨hz.1, hz.2.1.2⟩, hz.2.2⟩
      _ = ENNReal.ofReal (ε n) * volume (boxOpen a b) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
          congr 2; ring
  have h0 : Tendsto (fun n => ENNReal.ofReal (ε n) * volume (boxOpen a b)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal hε0
    rw [ENNReal.ofReal_zero] at this
    have h2 := ENNReal.Tendsto.mul_const this (Or.inr hbox.ne)
    simpa using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => bot_le) hle


theorem eLpNorm_add4_le {p : ENNReal} (hp : 1 ≤ p) {μ : Measure (SpaceTime N)}
    (f1 f2 f3 f4 : SpaceTime N → ℝ) :
    eLpNorm (fun z => f1 z + f2 z + f3 z + f4 z) p μ ≤
      eLpNorm f1 p μ + eLpNorm f2 p μ + eLpNorm f3 p μ + eLpNorm f4 p μ := by
  have h1 := eLpNorm_add_le (f := fun z => f1 z + f2 z + f3 z) (g := f4) (μ := μ) hp
  have h2 := eLpNorm_add_le (f := fun z => f1 z + f2 z) (g := f3) (μ := μ) hp
  have h3 := eLpNorm_add_le (f := f1) (g := f2) (μ := μ) hp
  calc eLpNorm (fun z => f1 z + f2 z + f3 z + f4 z) p μ
      ≤ eLpNorm (fun z => f1 z + f2 z + f3 z) p μ + eLpNorm f4 p μ := h1
    _ ≤ (eLpNorm (fun z => f1 z + f2 z) p μ + eLpNorm f3 p μ) + eLpNorm f4 p μ :=
        add_le_add (by exact h2) le_rfl
    _ ≤ ((eLpNorm f1 p μ + eLpNorm f2 p μ) + eLpNorm f3 p μ) + eLpNorm f4 p μ :=
        add_le_add (add_le_add (by exact h3) le_rfl) le_rfl

theorem deriv_cutoff_zero {ζ : ℝ → ℝ} {ε : ℝ} (h01 : ∀ t, 0 ≤ ζ t)
    (h0 : ∀ t, t ≤ T - ε → ζ t = 0) {t : ℝ} (ht : t ≤ T - ε) : deriv ζ t = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by rw [h0 t ht]; exact h01 y)

section Main

variable {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N}
  {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ}
  {q r C : ℝ}

theorem ofReal_pow_tendsto_zero {ε : ℕ → ℝ} (hε0 : Tendsto ε atTop (𝓝 0)) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => ε n ^ e) atTop (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const (0 : ℝ) e (Or.inr he.le)).tendsto.comp hε0
  rwa [Real.zero_rpow he.ne'] at h

/-- **The recovery lemma, rectangular case** (`lem:regularization2`, paper 2354-2410, steps 2-3):
for every admissible pair of the relaxed problem there are smooth pairs, `v_n ∈ C¹(Q̄_T)` with
`v_n(T,·) = u_T` (so `v_n ∈ 𝓘`, hence `C1Cyl.relaxedAdmissible` applies) and smooth sources `S_n`
with `-(v_n)_t + H(x,∇v_n) ≤ S_n` in the open cylinder, such that `v_n → v` in `L¹`,
`S_n → α` in `L^{q'}`, `∇v_n → ∇v` in `L^r` (on the open cylinder). The sources are the repaired
smooth sources `patchSource` (`GR-SMOOTH-SOURCE`). -/
theorem recovery_lemma (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) {d : RelaxedData N}
    (hd : d.IsAdmissible a b T H uT q r) :
    ∃ (v : ℕ → C1Cyl a b T) (S : ℕ → SpaceTime N → ℝ),
      (∀ n, v n ∈ termSet a b T uT) ∧ (∀ n, ContDiff ℝ ∞ (S n)) ∧
      (∀ n, ∀ z ∈ cylinder a b T, -((v n).dt z) + H z.2 ((v n).grad z) ≤ S n z) ∧
      Tendsto (fun n => eLpNorm (fun z => (v n).val z - d.v z) 1 (cylMeasure a b T)) atTop
        (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun z => S n z - d.α z) (ENNReal.ofReal (conjExp q))
        (cylMeasure a b T)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => (v n).grad z i - d.g z i) (ENNReal.ofReal r)
        (cylMeasure a b T)) atTop (𝓝 0) := by
  obtain ⟨⟨θ, ς, CH, hθ, hς, hς1, hθς, hH⟩, -⟩ := hHold
  have hab := hp.box_nondeg
  have hr1 := hp.r_gt
  have hH' : ∀ x ∈ boxOpen a b, ∀ y ∈ boxOpen a b, ∀ ξ : Point N,
      |H x ξ - H y ξ| ≤ |CH| * (1 + vnorm ξ) ^ θ * vnorm (x - y) ^ ς := fun x hx y hy ξ =>
    (hH x hx y hy ξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self CH)
        (Real.rpow_nonneg (by linarith [vnorm_nonneg ξ]) _)) (Real.rpow_nonneg (vnorm_nonneg _) _))
  have hθr : θ ≤ r := by
    have h1 : θ ≤ θ * ((N : ℝ) + 1) := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    nlinarith
  obtain ⟨lam, hlam0, hlam⟩ := exists_lambda hp
  obtain ⟨B, hB0⟩ := uT_hamiltonian_bound hp
  have hB : ∀ y ∈ boxOpen a b, H y (gradField uT y) ≤ B := fun y hy =>
    (le_abs_self _).trans (hB0 y hy)
  obtain ⟨L, hL⟩ := hp.uT_c1.exists_lipschitzOnWith (by norm_num)
    (convex_pi fun i _ => convex_Icc _ _) (isCompact_univ_pi fun i => isCompact_Icc)
  rw [boxClosed_eq_Icc] at hL
  obtain ⟨ε, hε, hε1, hεab, hε0⟩ := exists_scales hp
  obtain ⟨C0, hC0, hfam⟩ := exists_cutoff_family
  choose ζ hζ using fun n => hfam T (ε n) (hε n)
  choose v hvT hvval hvineq hvgrad using fun n => recovery_smooth_pair hp hHe (abs_nonneg CH) hθ
    hθr hς hH' hd hlam0.le hlam (hε n) (hεab n) (hζ n).1 (hζ n).2.1 (hζ n).2.2.1
    (hζ n).2.2.2.1 (fun t => ((hζ n).2.2.2.2 t).1) hL hB
  set u : ℕ → SpaceTime N → ℝ := fun n => mollU a b T (ε n) lam (hε n) uT d with hu
  set A : ℕ → SpaceTime N → ℝ := fun n => mollA a b T (ε n) (hε n) d with hA
  set om : ℕ → ℝ := fun n => omegaBound a b T (ε n) lam uT d |CH| θ ς r with hom
  set Dn : ℕ → ℝ := fun n => (3 * |lam| + L) * ε n with hDn
  have hsm : ∀ n, ContDiff ℝ ∞ (u n) := fun n => mollU_contDiff hp hHe hd hlam (hε n)
  have hAsm : ∀ n, ContDiff ℝ ∞ (A n) := fun n => mollA_contDiff hp hHe hd hlam (hε n)
  have hD0 : Tendsto Dn atTop (𝓝 0) := by
    simpa using hε0.const_mul ((3 * |lam| + L : ℝ))
  -- `ω(ε_n) → 0`
  have hom0 : Tendsto om atTop (𝓝 0) := by
    set e : ℝ := ς - θ * ((N : ℝ) + 1) / r with he
    have hrpos : 0 < r := by linarith
    have hepos : 0 < e := by
      have : θ * ((N : ℝ) + 1) / r < ς := by rw [div_lt_iff₀ hrpos]; linarith
      linarith
    set K : ℝ := |CH| * Real.sqrt N ^ ς *
      AnalysisBase.Lp.bumpConst (volume : Measure (SpaceTime N)) ^ (θ / r) *
      (∫ w, (1 + vnorm (extG a b T uT d w)) ^ r
        ∂(cylMeasure (expLo a b) (expHi a b) (T + 4))) ^ (θ / r) with hK
    have h1 := (ofReal_pow_tendsto_zero hε0 hepos).const_mul K
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n => (omegaBound_le hp hHe hd hlam (abs_nonneg CH) hθ (ς := ς) (hε n)
        (scale_le_one (hε1 n))).1) (fun n => ?_)
    refine ((omegaBound_le hp hHe hd hlam (abs_nonneg CH) hθ (ς := ς) (hε n)
      (scale_le_one (hε1 n))).2).trans (le_of_eq ?_)
    simp only [hK]; ring
  have hζc : ∀ n, Continuous fun z : SpaceTime N => ζ n z.1 := fun n =>
    (hζ n).1.continuous.comp continuous_fst
  have hζ'c : ∀ n, Continuous fun z : SpaceTime N => deriv (ζ n) z.1 := fun n =>
    (contDiff_infty_iff_deriv.1 (hζ n).1).2.continuous.comp continuous_fst
  refine ⟨v, fun n => patchSource (ζ n) (A n) (om n) B (Dn n), hvT,
    fun n => contDiff_patchSource (hζ n).1 (hAsm n) _ _ _, hvineq, ?_, ?_, ?_⟩
  · -- convergence of `v_n` in `L¹`
    have hv1 := tendsto_mollU hp hHe hd hlam hε hε1 hεab hε0
    have hF : ∀ n, AEStronglyMeasurable (fun z => (v n).val z - u n z) (cylMeasure a b T) :=
      fun n => (((v n).continuousOn_val.mono (cylinder_subset_closedCylinder a b T)).sub
        (hsm n).continuous.continuousOn).aestronglyMeasurable (measurableSet_cylinder a b T)
    have hb : ∀ n, ∀ᵐ z ∂(cylMeasure a b T), ‖(v n).val z - u n z‖ ≤ Dn n := by
      intro n
      filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
      have hzK := cylinder_subset_closedCylinder a b T hz
      have h1 := patch_diff_le hp hHe hd hlam (hε n) (hεab n) (hζ n).2.1 (hζ n).2.2.1 hL hz
      rw [hvval n z hzK]
      have e : patchFun (ζ n) T lam uT (u n) z - u n z =
          ζ n z.1 * (uT z.2 + lam * (T - z.1) - u n z) := by simp only [patchFun]; ring
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hζ n).2.1 z.1).1, abs_sub_comm]
      exact h1
    have h2 := tendsto_eLpNorm_of_bound (p := 1) hF hD0 hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hv1.add h2) (fun n => bot_le) (fun n => ?_)
    have := eLpNorm_add_le (f := fun z => u n z - d.v z) (g := fun z => (v n).val z - u n z)
      (p := 1) (μ := cylMeasure a b T) le_rfl
    refine le_trans (le_of_eq ?_) this
    congr 1
    funext z
    simp only [Pi.add_apply]; ring
  · -- convergence of `S_n` in `L^{q'}`
    have hq1 : 1 ≤ ENNReal.ofReal (conjExp q) :=
      ENNReal.one_le_ofReal.mpr (one_lt_conjExp hp.q_gt).le
    have hq0 : ENNReal.ofReal (conjExp q) ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hα1 := tendsto_mollA hp hHe hd hlam hε hε1 hεab hε0
    have hαm := hd.alpha_mem
    have hBα : MemLp (fun z => B - d.α z) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) :=
      (memLp_const B).sub hαm
    have hs2 := tendsto_eLpNorm_strip hq0 ENNReal.ofReal_ne_top hBα
      (A := fun n => {z : SpaceTime N | T - ε n < z.1})
      (fun n => measurableSet_lt measurable_const measurable_fst) (strip_measure_tendsto hε0)
    have hK0 : MemLp (fun _ : SpaceTime N => C0 * (3 * |lam| + L)) (ENNReal.ofReal (conjExp q))
        (cylMeasure a b T) := memLp_const _
    have hs4 := tendsto_eLpNorm_strip hq0 ENNReal.ofReal_ne_top hK0
      (A := fun n => {z : SpaceTime N | T - ε n < z.1})
      (fun n => measurableSet_lt measurable_const measurable_fst) (strip_measure_tendsto hε0)
    have hs3 : Tendsto (fun n => eLpNorm (fun z : SpaceTime N => (1 - ζ n z.1) * om n)
        (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_of_bound (C := om) (fun n => ?_) hom0 (fun n => ?_)
      · exact ((continuous_const.sub (hζc n)).mul continuous_const).aestronglyMeasurable
      · refine Eventually.of_forall fun z => ?_
        have h0 := (omegaBound_le hp hHe hd hlam (abs_nonneg CH) hθ (ς := ς) (hε n)
          (scale_le_one (hε1 n))).1
        have h01 := (hζ n).2.1 z.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [h01.2] : 0 ≤ 1 - ζ n z.1),
          abs_of_nonneg h0]
        exact mul_le_of_le_one_left h0 (by linarith [h01.1])
    have hdec : ∀ n z, patchSource (ζ n) (A n) (om n) B (Dn n) z - d.α z =
        (1 - ζ n z.1) * (A n z - d.α z) + ζ n z.1 * (B - d.α z) + (1 - ζ n z.1) * om n +
          deriv (ζ n) z.1 * Dn n := by
      intro n z; simp only [patchSource]; ring
    have hm1 : ∀ n, eLpNorm (fun z => (1 - ζ n z.1) * (A n z - d.α z))
        (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) ≤
        eLpNorm (fun z => A n z - d.α z) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) := by
      intro n
      refine eLpNorm_mono_ae (((continuous_const.sub (hζc n)).aestronglyMeasurable).mul
        (((hAsm n).continuous.aestronglyMeasurable).sub hαm.aestronglyMeasurable)) ?_
      refine Eventually.of_forall fun z => ?_
      have h01 := (hζ n).2.1 z.1
      rw [norm_mul, Real.norm_eq_abs (1 - _), abs_of_nonneg (by linarith [h01.2] : 0 ≤ 1 - ζ n z.1)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h01.1])
    have hm2 : ∀ n, eLpNorm (fun z => ζ n z.1 * (B - d.α z)) (ENNReal.ofReal (conjExp q))
        (cylMeasure a b T) ≤ eLpNorm ({z : SpaceTime N | T - ε n < z.1}.indicator
          (fun z => B - d.α z)) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) := by
      intro n
      refine eLpNorm_mono_ae ((hζc n).aestronglyMeasurable.mul
        ((aestronglyMeasurable_const).sub hαm.aestronglyMeasurable)) ?_
      refine Eventually.of_forall fun z => ?_
      have h01 := (hζ n).2.1 z.1
      by_cases hzs : T - ε n < z.1
      · simp only [Set.indicator, Set.mem_ofPred_eq, hzs, ite_true]
        rw [norm_mul, Real.norm_eq_abs (ζ n z.1), abs_of_nonneg h01.1]
        exact mul_le_of_le_one_left (norm_nonneg _) h01.2
      · have : ζ n z.1 = 0 := (hζ n).2.2.1 _ (not_lt.1 hzs)
        simp [this]
    have hm4 : ∀ n, eLpNorm (fun z => deriv (ζ n) z.1 * Dn n) (ENNReal.ofReal (conjExp q))
        (cylMeasure a b T) ≤ eLpNorm ({z : SpaceTime N | T - ε n < z.1}.indicator
          (fun _ => C0 * (3 * |lam| + L))) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) := by
      intro n
      refine eLpNorm_mono_ae (((hζ'c n).mul continuous_const).aestronglyMeasurable) ?_
      refine Eventually.of_forall fun z => ?_
      by_cases hzs : T - ε n < z.1
      · simp only [Set.indicator, Set.mem_ofPred_eq, hzs, ite_true]
        have hd1 := (hζ n).2.2.2.2 z.1
        have hεn := hε n
        have hmul : deriv (ζ n) z.1 * Dn n ≤ C0 * (3 * |lam| + L) := by
          calc deriv (ζ n) z.1 * Dn n ≤ (C0 / ε n) * ((3 * |lam| + L) * ε n) :=
                mul_le_mul hd1.2 le_rfl (by positivity) (by positivity)
            _ = C0 * (3 * |lam| + L) := by field_simp
        have hnn : 0 ≤ deriv (ζ n) z.1 * Dn n := mul_nonneg hd1.1 (by positivity)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
          abs_of_nonneg (le_trans hnn hmul)]
        exact hmul
      · have : deriv (ζ n) z.1 = 0 :=
          deriv_cutoff_zero (fun t => ((hζ n).2.1 t).1) (hζ n).2.2.1 (not_lt.1 hzs)
        simp [this]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ((hα1.add hs2).add hs3).add hs4) (fun n => bot_le) (fun n => ?_)
    have h4 := eLpNorm_add4_le hq1 (μ := cylMeasure a b T)
      (fun z => (1 - ζ n z.1) * (A n z - d.α z)) (fun z => ζ n z.1 * (B - d.α z))
      (fun z => (1 - ζ n z.1) * om n) (fun z => deriv (ζ n) z.1 * Dn n)
    have e : (fun z => patchSource (ζ n) (A n) (om n) B (Dn n) z - d.α z) =
        fun z => (1 - ζ n z.1) * (A n z - d.α z) + ζ n z.1 * (B - d.α z) +
          (1 - ζ n z.1) * om n + deriv (ζ n) z.1 * Dn n := funext (hdec n)
    refine le_trans (le_of_eq (by rw [e])) (h4.trans ?_)
    gcongr
    · exact hm1 n
    · exact hm2 n
    · exact hm4 n
  · intro i
    have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have hr1' : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr1.le
    have hg1 := tendsto_mollG hp hHe hd hlam hε hε1 hεab hε0 i
    have hgi := hd.grad_mem i
    obtain ⟨M, hM⟩ := uT_gradient_bound hp
    have hqm : AEStronglyMeasurable (fun z : SpaceTime N => gradField uT z.2 i)
        (cylMeasure a b T) :=
      ((uT_gradient_continuousOn hp i).comp continuous_snd.continuousOn
        (fun z (hz : z ∈ cylinder a b T) => hz.2)).aestronglyMeasurable
        (measurableSet_cylinder a b T)
    have hqmem : MemLp (fun z : SpaceTime N => gradField uT z.2 i - d.g z i) (ENNReal.ofReal r)
        (cylMeasure a b T) := by
      refine (MemLp.of_bound hqm M ?_).sub hgi
      filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
      simpa [Real.norm_eq_abs] using hM z.2 hz.2 i
    have hs2 := tendsto_eLpNorm_strip hr0 ENNReal.ofReal_ne_top hqmem
      (A := fun n => {z : SpaceTime N | T - ε n < z.1})
      (fun n => measurableSet_lt measurable_const measurable_fst) (strip_measure_tendsto hε0)
    have hdu : ∀ n, Continuous fun z : SpaceTime N => fderiv ℝ (u n) z (0, Pi.single i 1) :=
      fun n => ((hsm n).continuous_fderiv (by simp)).clm_apply continuous_const
    have hm1 : ∀ n, eLpNorm (fun z => (1 - ζ n z.1) *
        (fderiv ℝ (u n) z (0, Pi.single i 1) - d.g z i)) (ENNReal.ofReal r) (cylMeasure a b T) ≤
        eLpNorm (fun z => fderiv ℝ (u n) z (0, Pi.single i 1) - d.g z i) (ENNReal.ofReal r)
          (cylMeasure a b T) := by
      intro n
      refine eLpNorm_mono_ae (((continuous_const.sub (hζc n)).aestronglyMeasurable).mul
        (((hdu n).aestronglyMeasurable).sub hgi.aestronglyMeasurable)) ?_
      refine Eventually.of_forall fun z => ?_
      have h01 := (hζ n).2.1 z.1
      rw [norm_mul, Real.norm_eq_abs (1 - _), abs_of_nonneg (by linarith [h01.2] : 0 ≤ 1 - ζ n z.1)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h01.1])
    have hm2 : ∀ n, eLpNorm (fun z => ζ n z.1 * (gradField uT z.2 i - d.g z i))
        (ENNReal.ofReal r) (cylMeasure a b T) ≤ eLpNorm ({z : SpaceTime N | T - ε n < z.1}.indicator
          (fun z => gradField uT z.2 i - d.g z i)) (ENNReal.ofReal r) (cylMeasure a b T) := by
      intro n
      refine eLpNorm_mono_ae ((hζc n).aestronglyMeasurable.mul
        (hqm.sub hgi.aestronglyMeasurable)) ?_
      refine Eventually.of_forall fun z => ?_
      have h01 := (hζ n).2.1 z.1
      by_cases hzs : T - ε n < z.1
      · simp only [Set.indicator, Set.mem_ofPred_eq, hzs, ite_true]
        rw [norm_mul, Real.norm_eq_abs (ζ n z.1), abs_of_nonneg h01.1]
        exact mul_le_of_le_one_left (norm_nonneg _) h01.2
      · have : ζ n z.1 = 0 := (hζ n).2.2.1 _ (not_lt.1 hzs)
        simp [this]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hg1.add hs2) (fun n => bot_le) (fun n => ?_)
    have h2 := eLpNorm_add_le (μ := cylMeasure a b T)
      (f := fun z => (1 - ζ n z.1) * (fderiv ℝ (u n) z (0, Pi.single i 1) - d.g z i))
      (g := fun z => ζ n z.1 * (gradField uT z.2 i - d.g z i)) hr1'
    have e : (fun z => (v n).grad z i - d.g z i) =ᵐ[cylMeasure a b T]
        fun z => (1 - ζ n z.1) * (fderiv ℝ (u n) z (0, Pi.single i 1) - d.g z i) +
          ζ n z.1 * (gradField uT z.2 i - d.g z i) := by
      filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
      rw [hvgrad n z hz i]; ring
    refine (eLpNorm_congr_ae e).le.trans (h2.trans ?_)
    gcongr
    · exact hm1 n
    · exact hm2 n

end Main

end GomesRicciardiChallenge

end
