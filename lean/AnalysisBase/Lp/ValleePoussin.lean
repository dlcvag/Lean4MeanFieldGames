/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The de la Vallée-Poussin Criterion

On a finite measure space, a family of integrable functions is uniformly integrable and bounded in
`L¹` if and only if some superlinear function of their absolute values has uniformly bounded
integrals (Brezis, Problem 23, part D).

## Main results

* `AnalysisBase.Lp.uniformIntegrable_of_lintegral_superlinear_le`: the de la Vallée-Poussin
  criterion for uniform integrability on a finite measure space.
* `AnalysisBase.Lp.exists_superlinear_of_uniformIntegrable`: the converse of the de la
  Vallée-Poussin criterion, producing a nonnegative, convex, strictly increasing, superlinear
  function `G` on `[0, ∞)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

/-- **The de la Vallée-Poussin criterion.** On a finite measure space, if `G ≥ 0` is continuous on
`[0, ∞)` with `G t / t → ∞`, and the integrals of `G (|f i|)` are bounded, then the family is
uniformly integrable and bounded in `L¹`. -/
theorem uniformIntegrable_of_lintegral_superlinear_le {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {ι : Type*} {f : ι → α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) {G : ℝ → ℝ} (_hG0 : ∀ t, 0 ≤ t → 0 ≤ G t)
    (_hGc : ContinuousOn G (Set.Ici 0)) (hG : Tendsto (fun t => G t / t) atTop atTop) {C : ℝ}
    (hC : ∀ i, ∫⁻ x, ENNReal.ofReal (G |f i x|) ∂μ ≤ ENNReal.ofReal C) :
    UniformIntegrable f 1 μ := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun i => (hf i).aestronglyMeasurable) ?_
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact ⟨0, fun _ => le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  let K : ℝ := C' / ε.toReal + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hG K)
  let M : ℝ≥0 := (max M₀ 1).toNNReal
  have hM_ge_M₀ : M₀ ≤ (M : ℝ) :=
    (le_max_left M₀ 1).trans (Real.le_coe_toNNReal _)
  have hM_ge_one : 1 ≤ (M : ℝ) :=
    (le_max_right M₀ 1).trans (Real.le_coe_toNNReal _)
  refine ⟨M, fun i => ?_⟩
  have h_ptwise : ∀ x : α,
      ‖{ x | M ≤ ‖f i x‖₊ }.indicator (f i) x‖ₑ ≤
        ENNReal.ofReal K⁻¹ * ENNReal.ofReal (G |f i x|) := by
    intro x
    by_cases hx : x ∈ { x : α | M ≤ ‖f i x‖₊ }
    · rw [Set.indicator_of_mem hx, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx_le : (M : ℝ) ≤ |f i x| := by
        simpa using NNReal.coe_le_coe.mpr hx
      have ht_pos : 0 < |f i x| := lt_of_lt_of_le zero_lt_one (hM_ge_one.trans hx_le)
      have h_div : K ≤ G |f i x| / |f i x| := hM₀ |f i x| (hM_ge_M₀.trans hx_le)
      have h_mul : K * |f i x| ≤ G |f i x| := (le_div_iff₀ ht_pos).mp h_div
      exact (le_inv_mul_iff₀ hK_pos).mpr h_mul
    · rw [Set.indicator_of_notMem hx, enorm_zero]
      exact zero_le
  calc eLpNorm ({ x | M ≤ ‖f i x‖₊ }.indicator (f i)) 1 μ
      = ∫⁻ x, ‖{ x | M ≤ ‖f i x‖₊ }.indicator (f i) x‖ₑ ∂μ := by
        refine eLpNorm_one_eq_lintegral_enorm ?_
        refine (hf i).aestronglyMeasurable.indicator₀ ?_
        exact nullMeasurableSet_le aemeasurable_const
          (hf i).aestronglyMeasurable.nnnorm.aemeasurable
    _ ≤ ∫⁻ x, ENNReal.ofReal K⁻¹ * ENNReal.ofReal (G |f i x|) ∂μ := lintegral_mono h_ptwise
    _ = ENNReal.ofReal K⁻¹ * ∫⁻ x, ENNReal.ofReal (G |f i x|) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal K⁻¹ * ENNReal.ofReal C := by gcongr; exact hC i
    _ ≤ ENNReal.ofReal K⁻¹ * ENNReal.ofReal C' := by
        gcongr
        exact le_max_left C 0
    _ = ENNReal.ofReal (K⁻¹ * C') := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal ε.toReal := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_mul_le_iff₀ hK_pos]
        have h_le : C' / ε.toReal ≤ K := le_add_of_nonneg_right zero_le_one
        exact (div_le_iff₀ hε_pos).mp h_le
    _ = ε := ENNReal.ofReal_toReal hε_top

private lemma hinge_eq_zero {a : ℕ → ℝ} (ha : ∀ n : ℕ, (n : ℝ) + 1 ≤ a n) {t : ℝ} {n : ℕ}
    (ht : t ≤ n) : max (t - a n) 0 = 0 := by
  refine max_eq_right ?_
  linarith [ha n]

private lemma summable_hinge {a : ℕ → ℝ} (ha : ∀ n : ℕ, (n : ℝ) + 1 ≤ a n) (t : ℝ) :
    Summable (fun n => max (t - a n) 0) := by
  refine summable_of_ne_finset_zero (s := Finset.range (Nat.ceil t)) fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  exact hinge_eq_zero ha ((Nat.le_ceil t).trans (by exact_mod_cast hn))

private lemma tsum_hinge_eq_sum {a : ℕ → ℝ} (ha : ∀ n : ℕ, (n : ℝ) + 1 ≤ a n) {t : ℝ} {N : ℕ}
    (ht : t ≤ N) :
    (∑' n, max (t - a n) 0) = ∑ n ∈ Finset.range N, max (t - a n) 0 := by
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  exact hinge_eq_zero ha (ht.trans (by exact_mod_cast hn))

/-- **The converse of the de la Vallée-Poussin criterion.** On a finite measure space, a uniformly
integrable family bounded in `L¹` admits a nonnegative, convex, strictly increasing `G` on
`[0, ∞)` with `G t / t → ∞` such that the integrals of `G (|f i|)` are bounded. -/
theorem exists_superlinear_of_uniformIntegrable {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {ι : Type*} {f : ι → α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hui : UniformIntegrable f 1 μ) :
    ∃ G : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ G t) ∧ ConvexOn ℝ (Set.Ici 0) G ∧
      StrictMonoOn G (Set.Ici 0) ∧ Tendsto (fun t => G t / t) atTop atTop ∧
      ∃ C : ℝ, ∀ i, ∫⁻ x, ENNReal.ofReal (G |f i x|) ∂μ ≤ ENNReal.ofReal C := by
  have h_spec : ∀ n : ℕ, ∃ c : ℝ≥0, ∀ i : ι,
      eLpNorm ({ x | c ≤ ‖f i x‖₊ }.indicator (f i)) 1 μ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
    intro n
    exact hui.spec one_ne_zero ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr (by positivity))
  choose c hc using h_spec
  let a : ℕ → ℝ := fun n => max (c n : ℝ) ((n : ℝ) + 1)
  have ha_ge_c : ∀ n : ℕ, (c n : ℝ) ≤ a n := fun n => le_max_left _ _
  have ha_ge_succ : ∀ n : ℕ, (n : ℝ) + 1 ≤ a n := fun n => le_max_right _ _
  let G : ℝ → ℝ := fun t => t + ∑' n : ℕ, max (t - a n) 0
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Nonnegativity on `[0, ∞)`
    intro t ht
    exact add_nonneg ht (tsum_nonneg fun _ => le_max_right _ _)
  · -- 2. Convexity on `[0, ∞)`
    refine ⟨convex_Ici 0, fun x _ y _ u v hu hv huv => ?_⟩
    let N : ℕ := Nat.ceil (max x y)
    have hxN : x ≤ N := (le_max_left x y).trans (Nat.le_ceil _)
    have hyN : y ≤ N := (le_max_right x y).trans (Nat.le_ceil _)
    have hxyN : u * x + v * y ≤ N := by
      calc u * x + v * y ≤ u * N + v * N := by gcongr
        _ = (u + v) * N := (add_mul u v N).symm
        _ = N := by rw [huv, one_mul]
    simp only [G, smul_eq_mul, tsum_hinge_eq_sum ha_ge_succ hxN,
      tsum_hinge_eq_sum ha_ge_succ hyN, tsum_hinge_eq_sum ha_ge_succ hxyN]
    rw [mul_add, mul_add, add_add_add_comm, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun n _ => ?_)
    refine max_le ?_ (by positivity)
    have h_lin : u * x + v * y - a n = u * (x - a n) + v * (y - a n) := by
      calc u * x + v * y - a n = u * x + v * y - (u + v) * a n := by rw [huv, one_mul]
        _ = u * (x - a n) + v * (y - a n) := by ring
    rw [h_lin]
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  · -- 3. Strict monotonicity on `[0, ∞)`
    intro x _ y _ hxy
    let N : ℕ := Nat.ceil y
    have hyN : y ≤ N := Nat.le_ceil y
    have hxN : x ≤ N := hxy.le.trans hyN
    simp only [G, tsum_hinge_eq_sum ha_ge_succ hxN, tsum_hinge_eq_sum ha_ge_succ hyN]
    refine add_lt_add_of_lt_of_le hxy (Finset.sum_le_sum fun n _ => ?_)
    exact max_le_max (sub_le_sub_right hxy.le _) le_rfl
  · -- 4. Superlinearity `G t / t → ∞`
    rw [tendsto_atTop_atTop]
    intro K
    let M : ℕ := Nat.ceil (max K 0) + 1
    let A : ℝ := ∑ n ∈ Finset.range M, a n
    refine ⟨max 1 A, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := (le_max_left 1 A).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have htA : A ≤ t := (le_max_right 1 A).trans ht
    have h_sum_le : (M : ℝ) * t - A ≤ ∑' n, max (t - a n) 0 := by
      calc (M : ℝ) * t - A
          = ∑ n ∈ Finset.range M, (t - a n) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.range M, max (t - a n) 0 :=
            Finset.sum_le_sum fun n _ => le_max_left _ _
        _ ≤ ∑' n, max (t - a n) 0 :=
            (summable_hinge ha_ge_succ t).sum_le_tsum
              (Finset.range M) (fun _ _ => le_max_right _ _)
    have hG_ge : (M : ℝ) * t - A ≤ G t := by
      dsimp [G]
      linarith
    rw [le_div_iff₀ ht_pos]
    have hK_le : K ≤ (M : ℝ) - 1 := by
      have h1 : K ≤ Nat.ceil (max K 0) := (le_max_left K 0).trans (Nat.le_ceil _)
      push_cast [M]
      linarith
    calc K * t ≤ ((M : ℝ) - 1) * t := mul_le_mul_of_nonneg_right hK_le ht_pos.le
      _ = (M : ℝ) * t - t := by ring
      _ ≤ (M : ℝ) * t - A := by linarith
      _ ≤ G t := hG_ge
  · -- 5. Uniform bound on `∫⁻ x, ENNReal.ofReal (G |f i x|) ∂μ`
    obtain ⟨C₀, hC₀⟩ := hui.2
    refine ⟨(C₀ : ℝ) + 2, fun i => ?_⟩
    have h_decomp : ∀ x : α,
        ENNReal.ofReal (G |f i x|) =
          ENNReal.ofReal |f i x| + ∑' n : ℕ, ENNReal.ofReal (max (|f i x| - a n) 0) := by
      intro x
      dsimp [G]
      rw [ENNReal.ofReal_add (abs_nonneg _) (tsum_nonneg fun _ => le_max_right _ _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) (summable_hinge ha_ge_succ _)]
    simp_rw [h_decomp]
    have h_meas_abs : AEMeasurable (fun x => ENNReal.ofReal |f i x|) μ :=
      (ENNReal.measurable_ofReal.comp measurable_abs).comp_aemeasurable (hf i).aemeasurable
    have h_meas_hinge : ∀ n : ℕ,
        AEMeasurable (fun x => ENNReal.ofReal (max (|f i x| - a n) 0)) μ := by
      intro n
      have hm : Measurable (fun y : ℝ => ENNReal.ofReal (max (|y| - a n) 0)) := by fun_prop
      exact hm.comp_aemeasurable (hf i).aemeasurable
    rw [lintegral_add_left' h_meas_abs, lintegral_tsum h_meas_hinge]
    have h_first : ∫⁻ x, ENNReal.ofReal |f i x| ∂μ ≤ ENNReal.ofReal (C₀ : ℝ) := by
      calc ∫⁻ x, ENNReal.ofReal |f i x| ∂μ
          = ∫⁻ x, ‖f i x‖ₑ ∂μ := by simp_rw [Real.enorm_eq_ofReal_abs]
        _ ≤ eLpNorm (f i) 1 μ := lintegral_enorm_le_eLpNorm_one
        _ ≤ (C₀ : ℝ≥0∞) := hC₀ i
        _ = ENNReal.ofReal (C₀ : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    have h_term : ∀ n : ℕ,
        ∫⁻ x, ENNReal.ofReal (max (|f i x| - a n) 0) ∂μ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
      intro n
      have h_pt : ∀ x : α,
          ENNReal.ofReal (max (|f i x| - a n) 0) ≤
            ‖{ x | c n ≤ ‖f i x‖₊ }.indicator (f i) x‖ₑ := by
        intro x
        by_cases hx : a n ≤ |f i x|
        · have hx_c : x ∈ { x : α | c n ≤ ‖f i x‖₊ } := by
            rw [Set.mem_ofPred_eq, ← NNReal.coe_le_coe]
            simpa using (ha_ge_c n).trans hx
          rw [Set.indicator_of_mem hx_c, Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal (max_le ?_ (abs_nonneg _))
          have ha_pos : 0 ≤ a n := by linarith [ha_ge_succ n]
          linarith
        · rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
          exact zero_le
      calc ∫⁻ x, ENNReal.ofReal (max (|f i x| - a n) 0) ∂μ
          ≤ ∫⁻ x, ‖{ x | c n ≤ ‖f i x‖₊ }.indicator (f i) x‖ₑ ∂μ := lintegral_mono h_pt
        _ ≤ eLpNorm ({ x | c n ≤ ‖f i x‖₊ }.indicator (f i)) 1 μ := lintegral_enorm_le_eLpNorm_one
        _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := hc n i
    have h_tsum :
        (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (max (|f i x| - a n) 0) ∂μ) ≤ ENNReal.ofReal 2 := by
      calc (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (max (|f i x| - a n) 0) ∂μ)
          ≤ ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := ENNReal.tsum_le_tsum h_term
        _ = ENNReal.ofReal (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) := by
            refine (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ?_).symm
            exact summable_geometric_of_lt_one (by positivity) (by norm_num)
        _ = ENNReal.ofReal 2 := by rw [tsum_geometric_inv_two]
    calc (∫⁻ x, ENNReal.ofReal |f i x| ∂μ) +
          ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (max (|f i x| - a n) 0) ∂μ
        ≤ ENNReal.ofReal (C₀ : ℝ) + ENNReal.ofReal 2 := add_le_add h_first h_tsum
      _ = ENNReal.ofReal ((C₀ : ℝ) + 2) :=
          (ENNReal.ofReal_add (NNReal.coe_nonneg C₀) (by positivity)).symm

end AnalysisBase.Lp
