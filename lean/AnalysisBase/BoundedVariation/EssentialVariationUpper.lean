/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.EssentialVariationMollify
import AnalysisBase.BoundedVariation.EssentialVariationLower

/-!
# Evans–Gariepy Theorem 5.21: the mollified function has variation at most `‖Df‖(a, b)`

Steps 2 of the proof (p. 246): for the mollification `F = g ⋆ k` of `g = f 1_{(a,b)}`, the integral
`∫_p^q |F'|` over an interval at distance more than `ε` from the ends is at most `‖Df‖(a, b)`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

theorem abs_le_mul_div_sqrt_add (h : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |h| ≤ h * (h / Real.sqrt (h ^ 2 + δ)) + Real.sqrt δ := by
  set s := Real.sqrt (h ^ 2 + δ) with hs
  have hspos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = h ^ 2 + δ := Real.sq_sqrt (by positivity)
  have hsd : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hsd0 : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg _
  have h1 : |h| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.sqrt δ)])
  have h2 : s ≤ |h| + Real.sqrt δ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_abs h, abs_nonneg h]
  have h3 : |h| * (s - |h|) ≤ s * Real.sqrt δ :=
    mul_le_mul h1 (by linarith) (by linarith [h1]) hspos.le
  have h4 : h * (h / s) = h ^ 2 / s := by ring
  rw [h4]
  have h5 : |h| - Real.sqrt δ ≤ h ^ 2 / s := by
    rw [le_div_iff₀ hspos]
    nlinarith [sq_abs h]
  linarith

/-- **Step 2 of Evans–Gariepy Theorem 5.21 (p. 246):** `∫_p^q |(g ⋆ k)'| ≤ ‖Df‖(a, b)` for
`g = f 1_{(a,b)}` and `a + ε < p ≤ q < b - ε`. -/
theorem integral_abs_deriv_mol_le {f : ℝ → ℝ} {a b ε : ℝ} {k : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) (hk : IsKernel ε k)
    (hV : testVariation f a b ≠ ⊤) {p q : ℝ} (hap : a + ε < p) (hpq : p ≤ q)
    (hqb : q < b - ε) :
    ∫ x in Icc p q, |deriv (mulConv ((Ioo a b).indicator f) k) x| ≤
        (testVariation f a b).toReal := by
  set g : ℝ → ℝ := (Ioo a b).indicator f with hgdef
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).2 hf
  set F := mulConv g k with hFdef
  have hF2 : ContDiff ℝ 2 F := contDiff_mol hg hk.smooth hk.compact
  have hh : ContDiff ℝ 1 (deriv F) := by
    have := (contDiff_succ_iff_deriv (n := 1) (f := F)).1
      (by rw [← show (2 : WithTop ℕ∞) = 1 + 1 by norm_num]; exact hF2)
    exact this.2.2
  set c := (a + ε + p) / 2 with hc
  set d := (q + (b - ε)) / 2 with hd
  have hcp : c < p := by rw [hc]; linarith
  have hdq : q < d := by rw [hd]; linarith
  have hcd : c < d := by linarith
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (s := Ioo c d) isOpen_Ioo (t := Icc p q) isClosed_Icc
    (Icc_subset_Ioo hcp hdq)
  have hχts : tsupport χ = Icc c d := by
    rw [tsupport, hχs, closure_Ioo hcd.ne]
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => (hχr ⟨x, rfl⟩).1
  have hχ1' : ∀ x, χ x ≤ 1 := fun x => (hχr ⟨x, rfl⟩).2
  have hχc : HasCompactSupport χ := by
    rw [HasCompactSupport, hχts]; exact isCompact_Icc
  have key : ∀ δ : ℝ, 0 < δ →
      ∫ x in Icc p q, |deriv F x| ≤ (testVariation f a b).toReal + Real.sqrt δ * (q - p) := by
    intro δ hδ
    set φ : ℝ → ℝ := fun x => χ x * (deriv F x / Real.sqrt (deriv F x ^ 2 + δ)) with hφdef
    have hden : ∀ x, 0 < deriv F x ^ 2 + δ := fun x => by positivity
    have hφ : ContDiff ℝ 1 φ := by
      refine hχ.mul (hh.div ?_ ?_)
      · exact (hh.pow 2).add contDiff_const |>.sqrt (fun x => (hden x).ne')
      · intro x; exact (Real.sqrt_pos.2 (hden x)).ne'
    have hφc : HasCompactSupport φ := hχc.mul_right
    have hφb : ∀ x, |φ x| ≤ 1 := by
      intro x
      have h1 : |deriv F x / Real.sqrt (deriv F x ^ 2 + δ)| ≤ 1 := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (hden x)), div_le_one (Real.sqrt_pos.2 (hden x))]
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      simp only [hφdef, abs_mul]
      calc |χ x| * _ ≤ 1 * 1 := by
            exact mul_le_mul (by rw [abs_of_nonneg (hχ0 x)]; exact hχ1' x) h1 (abs_nonneg _)
              zero_le_one
        _ = 1 := one_mul 1
    have hφs : tsupport φ ⊆ Icc c d := by
      refine (tsupport_mul_subset_left).trans ?_
      rw [hχts]
    have hdual := ofReal_integral_deriv_mol_le hf hk hφ hφc hφs hφb
      (by rw [hc]; linarith) (by rw [hd]; linarith)
    have hdual' : ∫ x, deriv F x * φ x ≤ (testVariation f a b).toReal := by
      have := (ENNReal.ofReal_le_iff_le_toReal hV).1 hdual
      exact this
    have hnonneg : ∀ x, 0 ≤ deriv F x * φ x := by
      intro x
      simp only [hφdef]
      have : deriv F x * (χ x * (deriv F x / Real.sqrt (deriv F x ^ 2 + δ))) =
          χ x * (deriv F x ^ 2 / Real.sqrt (deriv F x ^ 2 + δ)) := by ring
      rw [this]
      exact mul_nonneg (hχ0 x) (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    have hcont : Continuous (fun x => deriv F x * φ x) :=
      (hh.continuous).mul hφ.continuous
    have hint : Integrable (fun x => deriv F x * φ x) volume :=
      hcont.integrable_of_hasCompactSupport hφc.mul_left
    have hIcc : ∫ x in Icc p q, deriv F x * φ x ≤ ∫ x, deriv F x * φ x :=
      setIntegral_le_integral hint (Eventually.of_forall hnonneg)
    have hon : ∀ x ∈ Icc p q, |deriv F x| ≤ deriv F x * φ x + Real.sqrt δ := by
      intro x hx
      have : χ x = 1 := (hχ1 x).1 hx
      simp only [hφdef, this, one_mul]
      exact abs_le_mul_div_sqrt_add _ hδ
    have hI1 : IntegrableOn (fun x => |deriv F x|) (Icc p q) volume :=
      (hh.continuous.abs.continuousOn).integrableOn_Icc
    have hI2 : IntegrableOn (fun x => deriv F x * φ x + Real.sqrt δ) (Icc p q) volume :=
      (hcont.add continuous_const).continuousOn.integrableOn_Icc
    calc ∫ x in Icc p q, |deriv F x|
        ≤ ∫ x in Icc p q, (deriv F x * φ x + Real.sqrt δ) :=
          setIntegral_mono_on hI1 hI2 measurableSet_Icc hon
      _ = (∫ x in Icc p q, deriv F x * φ x) + Real.sqrt δ * (q - p) := by
          rw [integral_add hint.integrableOn (integrableOn_const (by simp)), setIntegral_const]
          simp [Real.volume_real_Icc_of_le hpq, mul_comm]
      _ ≤ _ := by linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hq : 0 < q - p + 1 := by linarith
  set δ := (η / (q - p + 1)) ^ 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hsq : Real.sqrt δ = η / (q - p + 1) := Real.sqrt_sq (by positivity)
  have := key δ hδ
  rw [hsq] at this
  have h2 : η / (q - p + 1) * (q - p) ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]; nlinarith
  linarith

/-- **The mollified function has variation at most `‖Df‖(a, b)`** on `(a + ε, b - ε)`
(Evans–Gariepy, Theorem 5.21, step 2): for monotone `u` with `u 0 > a + ε` and `u n < b - ε`,
`∑_{i < n} |F (u (i+1)) - F (u i)| ≤ ‖Df‖(a, b)`, where `F = g ⋆ k`. -/
theorem sum_abs_mol_le {f : ℝ → ℝ} {a b ε : ℝ} {k : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) (hk : IsKernel ε k)
    (hV : testVariation f a b ≠ ⊤) {u : ℕ → ℝ} (hu : Monotone u) (n : ℕ)
    (hap : a + ε < u 0) (hqb : u n < b - ε) :
    ∑ i ∈ Finset.range n, |mulConv ((Ioo a b).indicator f) k (u (i + 1)) -
        mulConv ((Ioo a b).indicator f) k (u i)| ≤ (testVariation f a b).toReal := by
  set g : ℝ → ℝ := (Ioo a b).indicator f with hgdef
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).2 hf
  set F := mulConv g k with hFdef
  have hF1 : ContDiff ℝ 1 F := (contDiff_mol hg hk.smooth hk.compact).of_le (by norm_num)
  have hFd : ∀ x, HasDerivAt F (deriv F x) x := fun x =>
    ((hF1.differentiable one_ne_zero) x).hasDerivAt
  have hh : Continuous (deriv F) := hF1.continuous_deriv le_rfl
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun t => |deriv F t|) volume x y := fun x y =>
    (hh.abs).intervalIntegrable x y
  have hstep : ∀ i ∈ Finset.range n, |F (u (i + 1)) - F (u i)| ≤
      ∫ t in (u i)..(u (i + 1)), |deriv F t| := by
    intro i _
    have h1 : ∫ t in (u i)..(u (i + 1)), deriv F t = F (u (i + 1)) - F (u i) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFd x)
        (hh.intervalIntegrable _ _)
    rw [← h1]
    exact intervalIntegral.abs_integral_le_integral_abs (hu (Nat.le_succ i))
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := u) (fun i _ => hint _ _)]
  have h0n : u 0 ≤ u n := hu (Nat.zero_le n)
  rw [intervalIntegral.integral_of_le h0n, ← integral_Icc_eq_integral_Ioc]
  exact integral_abs_deriv_mol_le hf hk hV hap h0n hqb

/-- **Lebesgue points of `g` in `(a, b)` differ by at most `‖Df‖(a, b)`** (the key estimate of
Evans–Gariepy, Theorem 5.21, step 3, `f ∈ L^∞`). -/
theorem abs_sub_le_of_lebesgue {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) (hV : testVariation f a b ≠ ⊤) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hLx : Tendsto (fun r : ℝ => ⨍ z in closedBall x r, ‖(Ioo a b).indicator f z -
      (Ioo a b).indicator f x‖) (𝓝[>] 0) (𝓝 0))
    (hLy : Tendsto (fun r : ℝ => ⨍ z in closedBall y r, ‖(Ioo a b).indicator f z -
      (Ioo a b).indicator f y‖) (𝓝[>] 0) (𝓝 0)) :
    |(Ioo a b).indicator f x - (Ioo a b).indicator f y| ≤ (testVariation f a b).toReal := by
  set g : ℝ → ℝ := (Ioo a b).indicator f with hgdef
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).2 hf
  have hlim : Tendsto (fun ε => |mulConv g (kern ε) x - mulConv g (kern ε) y|) (𝓝[>] 0)
      (𝓝 |g x - g y|) :=
    ((tendsto_mol_of_lebesgue hg hLx).sub (tendsto_mol_of_lebesgue hg hLy)).abs
  set m := min x y with hm
  set M := max x y with hM
  have hmM : m ≤ M := min_le_max
  have hδ : 0 < min (m - a) (b - M) := lt_min (by simp [hm]; exact ⟨hx.1, hy.1⟩)
    (by simp [hM]; exact ⟨hx.2, hy.2⟩)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hδ, self_mem_nhdsWithin] with ε hε hε0
  have hε0' : (0 : ℝ) < ε := hε0
  obtain ⟨hk, _⟩ := kern_spec hε0'
  let u : ℕ → ℝ := fun i => if i = 0 then m else M
  have hu : Monotone u := by
    intro i j hij
    simp only [u]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hmM
    · omega
    · exact le_rfl
  have hs := sum_abs_mol_le hf hk hV hu 1
    (by simp only [u]; simp; linarith [hε.2, min_le_left (m - a) (b - M)])
    (by simp only [u]; simp; linarith [hε.2, min_le_right (m - a) (b - M)])
  simp only [Finset.sum_range_one, u] at hs
  have hxy : |mulConv g (kern ε) x - mulConv g (kern ε) y| =
      |mulConv g (kern ε) M - mulConv g (kern ε) m| := by
    rcases le_total x y with h | h
    · simp only [hm, hM, min_eq_left h, max_eq_right h]; exact abs_sub_comm _ _
    · simp only [hm, hM, min_eq_right h, max_eq_left h]
  rw [hxy]; exact hs

/-- Almost every point is a Lebesgue point (Evans–Gariepy, Theorem 1.33, in one variable). -/
theorem ae_lebesgue {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ x, Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖g y - g x‖) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average_norm_sub hg]
    with t ht
  exact ht.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) t)

/-- **`f ∈ L^∞(a, b)`** (Evans–Gariepy, Theorem 5.21, step 3): if `‖Df‖(a, b) < ∞` then
`f 1_{(a,b)}` is essentially bounded. -/
theorem exists_ae_bound {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntegrableOn f (Ioo a b) volume) (hV : testVariation f a b ≠ ⊤) :
    ∃ K : ℝ, ∀ᵐ x, |(Ioo a b).indicator f x| ≤ K := by
  set g : ℝ → ℝ := (Ioo a b).indicator f with hgdef
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).2 hf
  have hae := ae_lebesgue hg.locallyIntegrable
  obtain ⟨y, hy, hLy⟩ : ∃ y ∈ Ioo a b, Tendsto (fun r : ℝ => ⨍ z in closedBall y r,
      ‖g z - g y‖) (𝓝[>] 0) (𝓝 0) := by
    by_contra hne
    push_neg at hne
    have h0 : volume {x | ¬ Tendsto (fun r : ℝ => ⨍ z in closedBall x r, ‖g z - g x‖)
        (𝓝[>] 0) (𝓝 0)} = 0 := ae_iff.1 hae
    have : volume (Ioo a b) = 0 := measure_mono_null (fun x hx => hne x hx) h0
    rw [Real.volume_Ioo] at this
    simp at this
    linarith
  refine ⟨(testVariation f a b).toReal + |g y|, ?_⟩
  filter_upwards [hae] with x hLx
  by_cases hx : x ∈ Ioo a b
  · have := abs_sub_le_of_lebesgue hf hV hx hy hLx hLy
    calc |g x| = |(g x - g y) + g y| := by ring_nf
      _ ≤ |g x - g y| + |g y| := abs_add_le _ _
      _ ≤ _ := by linarith
  · have : g x = 0 := indicator_of_notMem hx f
    rw [this, abs_zero]
    exact add_nonneg ENNReal.toReal_nonneg (abs_nonneg _)

/-- The mollification of an essentially bounded function is close to `g x` up to the measure of
the set where `g` is far from `g x`. -/
theorem abs_mol_sub_le_of_bound {g k : ℝ → ℝ} {ε : ℝ} (hg : Integrable g volume)
    (hk : IsKernel ε k) (hε : 0 < ε) (hkb : ∀ y, k y ≤ 1 / ε) {K δ : ℝ} (hK0 : 0 ≤ K)
    (hδ : 0 ≤ δ) (x : ℝ) (hK : ∀ᵐ s, |g s - g x| ≤ K) :
    |mulConv g k x - g x| ≤
      δ + (K / ε) * volume.real (closedBall x ε ∩ {s | δ ≤ |g s - g x|}) := by
  set E := closedBall x ε ∩ {s | δ ≤ |g s - g x|} with hE
  set E' := toMeasurable volume E with hE'
  have hE'm : MeasurableSet E' := measurableSet_toMeasurable _ _
  have hEfin : volume E ≠ ⊤ := (measure_mono inter_subset_left).trans_lt
    measure_closedBall_lt_top |>.ne
  have hkcont : Continuous k := hk.smooth.continuous
  have hkx : Integrable (fun t => k (x - t)) volume := hk.integrable.comp_sub_left x
  have hE'fin : volume E' ≠ ⊤ := by rw [hE', measure_toMeasurable]; exact hEfin
  set R : ℝ → ℝ := fun s => δ * k (x - s) + (K / ε) * E'.indicator (fun _ => (1 : ℝ)) s with hR
  have hRint : Integrable R volume := by
    refine (hkx.const_mul δ).add ?_
    refine Integrable.const_mul ?_ _
    exact (integrable_indicator_iff hE'm).2 (integrableOn_const hE'fin)
  have hkbd : ∀ y, ‖k y‖ ≤ 1 / ε := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hk.nonneg y)]; exact hkb y
  have hint : IntegrableOn (fun t => |g t - g x|) (closedBall x ε) volume := by
    have := (hg.integrableOn (s := closedBall x ε)).sub
      (integrableOn_const (μ := volume) (s := closedBall x ε) (C := g x)
        (measure_closedBall_lt_top.ne))
    exact this.abs
  have hint2 : IntegrableOn (fun t => |g t - g x| * k (x - t)) (closedBall x ε) volume :=
    hint.mul_bdd (c := 1 / ε)
        (hkcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun t => hkbd _)
  have hmono : ∫ t in closedBall x ε, |g t - g x| * k (x - t) ≤ ∫ t in closedBall x ε, R t := by
    refine setIntegral_mono_ae_restrict hint2 hRint.integrableOn ?_
    filter_upwards [ae_restrict_of_ae hK, ae_restrict_mem measurableSet_closedBall]
      with s hs hsB
    simp only [hR]
    by_cases hsE : s ∈ E
    · have h1 : s ∈ E' := subset_toMeasurable _ _ hsE
      rw [indicator_of_mem h1]
      have : |g s - g x| * k (x - s) ≤ K * (1 / ε) :=
        mul_le_mul hs (hkb _) (hk.nonneg _) hK0
      have h2 : 0 ≤ δ * k (x - s) := mul_nonneg hδ (hk.nonneg _)
      calc _ ≤ K * (1 / ε) := this
        _ ≤ δ * k (x - s) + K / ε * 1 := by rw [mul_one, mul_one_div]; linarith
    · have h1 : |g s - g x| < δ := by
        by_contra hcon
        exact hsE ⟨hsB, not_lt.1 hcon⟩
      have h2 : 0 ≤ K / ε * E'.indicator (fun _ => (1 : ℝ)) s :=
        mul_nonneg (div_nonneg hK0 hε.le) (indicator_nonneg (fun _ _ => zero_le_one) _)
      have := mul_le_mul_of_nonneg_right h1.le (hk.nonneg (x - s))
      linarith
  have hk1 : ∫ t in closedBall x ε, δ * k (x - t) ≤ δ := by
    calc ∫ t in closedBall x ε, δ * k (x - t) ≤ ∫ t, δ * k (x - t) :=
          setIntegral_le_integral (hkx.const_mul δ)
            (Eventually.of_forall fun t => mul_nonneg hδ (hk.nonneg _))
      _ = δ := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun y => k y) volume x,
            hk.integral_eq_one, mul_one]
  have hk2 : ∫ t in closedBall x ε, K / ε * E'.indicator (fun _ => (1 : ℝ)) t ≤
      K / ε * volume.real E := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hK0 hε.le)
    rw [integral_indicator hE'm]
    simp only [integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, Measure.restrict_apply_univ, Measure.restrict_apply hE'm]
    have : volume (E' ∩ closedBall x ε) ≤ volume E :=
      (measure_mono inter_subset_left).trans (by rw [hE', measure_toMeasurable])
    exact ENNReal.toReal_mono hEfin this
  calc |mulConv g k x - g x| ≤ ∫ t in closedBall x ε, |g t - g x| * k (x - t) :=
        abs_mol_sub_le_setIntegral hg hk hε hkb x
    _ ≤ ∫ t in closedBall x ε, R t := hmono
    _ = (∫ t in closedBall x ε, δ * k (x - t)) +
        ∫ t in closedBall x ε, K / ε * E'.indicator (fun _ => (1 : ℝ)) t :=
        integral_add (hkx.const_mul δ).integrableOn
          ((Integrable.const_mul ((integrable_indicator_iff hE'm).2
            (integrableOn_const hE'fin)) _).integrableOn)
    _ ≤ _ := add_le_add hk1 hk2

/-- **The mollifications of an essentially bounded function converge to `g t` at every point of
approximate continuity** (Evans–Gariepy, Theorem 5.21, step 3). -/
theorem tendsto_mol_of_approxContinuous {g : ℝ → ℝ} (hg : Integrable g volume) {K : ℝ}
    (hK : ∀ᵐ s, |g s| ≤ K) {t : ℝ} (ht : ApproxContinuousAtReal g t) :
    Tendsto (fun ε => mulConv g (kern ε) t) (𝓝[>] 0) (𝓝 (g t)) := by
  set K' : ℝ := |K| + |g t| with hK'def
  have hK'0 : 0 ≤ K' := by positivity
  have hK' : ∀ᵐ s, |g s - g t| ≤ K' := by
    filter_upwards [hK] with s hs
    calc |g s - g t| ≤ |g s| + |g t| := abs_sub _ _
      _ ≤ K' := by rw [hK'def]; linarith [le_abs_self K]
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ := η / 4 with hδdef
  have hδ : 0 < δ := by positivity
  set ρ := η / (8 * K' + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have h1 := (ht δ hδ).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hρ))
  filter_upwards [h1, self_mem_nhdsWithin] with ε hε hε0
  have hε0' : (0 : ℝ) < ε := hε0
  obtain ⟨hk, hkb⟩ := kern_spec hε0'
  have hmain := abs_mol_sub_le_of_bound hg hk hε0' hkb hK'0 hδ.le t hK'
  set E := closedBall t ε ∩ {y | δ ≤ |g y - g t|} with hE
  have hBvol : volume (closedBall t ε) = ENNReal.ofReal (2 * ε) := by
    rw [Real.volume_closedBall]
  have hBne : volume (closedBall t ε) ≠ 0 := (measure_closedBall_pos volume t hε0').ne'
  have hBne' : volume (closedBall t ε) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hlt : volume E < ENNReal.ofReal ρ * volume (closedBall t ε) := by
    exact (ENNReal.div_lt_iff (Or.inl hBne) (Or.inl hBne')).1 hε
  have hEfin : volume E ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt
    measure_closedBall_lt_top).ne
  have hreal : volume.real E < ρ * (2 * ε) := by
    have h2 := ENNReal.toReal_strict_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBne') hlt
    rw [ENNReal.toReal_mul, hBvol, ENNReal.toReal_ofReal hρ.le,
      ENNReal.toReal_ofReal (by positivity)] at h2
    exact h2
  rw [Real.dist_eq]
  have hfin : (K' / ε) * volume.real E ≤ (K' / ε) * (ρ * (2 * ε)) :=
    mul_le_mul_of_nonneg_left hreal.le (div_nonneg hK'0 hε0'.le)
  have h3 : (K' / ε) * (ρ * (2 * ε)) = 2 * K' * ρ := by field_simp
  have h4 : 2 * K' * ρ ≤ η / 4 := by
    rw [hρdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc |mulConv g (kern ε) t - g t| ≤ δ + (K' / ε) * volume.real E := hmain
    _ ≤ δ + (η / 4) := by linarith
    _ < η := by rw [hδdef]; linarith

/-- **Theorem 5.21, the inequality `ess V_a^b f ≤ ‖Df‖(a, b)`** (Evans–Gariepy, p. 246, steps
2–4, for finite `a < b`). -/
theorem essVariation_le_testVariation {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntegrableOn f (Ioo a b) volume) : essVariation f a b ≤ testVariation f a b := by
  by_cases hV : testVariation f a b = ⊤
  · rw [hV]; exact le_top
  set g : ℝ → ℝ := (Ioo a b).indicator f with hgdef
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).2 hf
  obtain ⟨K, hK⟩ := exists_ae_bound hab hf hV
  unfold essVariation eVariationOn
  refine iSup_le fun ⟨n, u, hu, hmem⟩ => ?_
  have hsum : ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)|) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [edist_dist, Real.dist_eq]
  simp only
  rw [hsum]
  have hgu : ∀ i, g (u i) = f (u i) := fun i => indicator_of_mem (hmem i).1 f
  have hlim : Tendsto (fun ε => ∑ i ∈ Finset.range n,
      |mulConv g (kern ε) (u (i + 1)) - mulConv g (kern ε) (u i)|) (𝓝[>] 0)
      (𝓝 (∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)|)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 := tendsto_mol_of_approxContinuous hg hK
      (approxContinuousAtReal_of_eqOn (f := g) (g := f) (fun y hy => (indicator_of_mem hy f).symm)
        (hmem i).1 (hmem i).2)
    have h2 := tendsto_mol_of_approxContinuous hg hK
      (approxContinuousAtReal_of_eqOn (f := g) (g := f) (fun y hy => (indicator_of_mem hy f).symm)
        (hmem (i + 1)).1 (hmem (i + 1)).2)
    rw [hgu] at h1 h2
    exact (h2.sub h1).abs
  have hle : ∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)| ≤ (testVariation f a b).toReal := by
    refine le_of_tendsto hlim ?_
    have hd0 : 0 < min (u 0 - a) (b - u n) :=
      lt_min (by linarith [(hmem 0).1.1]) (by linarith [(hmem n).1.2])
    filter_upwards [Ioo_mem_nhdsGT hd0, self_mem_nhdsWithin] with ε hε hε0
    have hε0' : (0 : ℝ) < ε := hε0
    exact sum_abs_mol_le hf (kern_spec hε0').1 hV hu n
      (by linarith [hε.2, min_le_left (u 0 - a) (b - u n)])
      (by linarith [hε.2, min_le_right (u 0 - a) (b - u n)])
  calc ENNReal.ofReal _ ≤ ENNReal.ofReal (testVariation f a b).toReal :=
        ENNReal.ofReal_le_ofReal hle
    _ = testVariation f a b := ENNReal.ofReal_toReal hV

end

end AnalysisBase.BoundedVariation
