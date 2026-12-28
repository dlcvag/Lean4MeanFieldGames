/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.ItoIsometry

/-!
# Approximation of a drift in `L¹(dt)` by elementary processes

Øksendal, *Stochastic Differential Equations*, proof of Theorem 4.1.2 (the Itô formula), reduces
to elementary coefficients by approximation. The drift `u` of an Itô process is jointly
measurable and adapted, with `∫_S^T |u| dt < ∞` almost surely, so it is approximated by elementary
processes `φ_n` with `∫_S^T |φ_n - u| dt → 0` in probability. The approximation in `L²(dt)`
(`exists_elementary_tendsto_lintegral_sq_sub`) serves the diffusion coefficient; this file derives
the one in `L¹(dt)`, which serves the drift.

The truncations `f_N = max (-N) (min N f)` are bounded, so `∫_S^T f_N² dt < ∞` for every `ω`, and
the `L²` approximation gives elementary processes `ψ_{N,n}` with `∫_S^T (ψ_{N,n} - f_N)² dt → 0` in
probability as `n → ∞`. Since `dt` on `[S, T]` is a finite measure, the bound `|x| ≤ δ + x² / δ`,
for every `δ > 0`, turns this into `∫_S^T |ψ_{N,n} - f_N| dt → 0` in probability. For each `ω`
with `∫_S^T |f| dt < ∞`, dominated convergence gives `∫_S^T |f_N - f| dt → 0`, so this holds
almost surely, hence in probability. A diagonal choice `φ_N = ψ_{N,n_N}` then approximates `f`, by
the triangle inequality `|φ_N - f| ≤ |φ_N - f_N| + |f_N - f|`.

## Main results

* `AnalysisBase.Stochastic.exists_elementary_tendsto_lintegral_abs_sub`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Helpers

/-- Truncating a real number at the level `n ≥ 0` moves it by at most its absolute value. -/
private lemma abs_clamp_sub_le {n x : ℝ} (hn : 0 ≤ n) : |max (-n) (min n x) - x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 : min n x ≤ x := min_le_right _ _
    have h2 : 0 ≤ min n x := le_min hn hx
    rw [max_eq_right (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg hx]
    linarith
  · rw [min_eq_right (by linarith), abs_of_nonpos hx]
    have h3 : x ≤ max (-n) x := le_max_right _ _
    have h4 : max (-n) x ≤ 0 := max_le (by linarith) hx
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Truncating a real number at a level `n ≥ |x|` leaves it unchanged. -/
private lemma clamp_eq_self {n x : ℝ} (h : |x| ≤ n) : max (-n) (min n x) = x := by
  rw [min_eq_right ((le_abs_self x).trans h), max_eq_right (by linarith [neg_abs_le x])]

/-- `ENNReal.ofReal (1 / (n + 1)) → 0`. -/
private lemma tendsto_ofReal_one_div_add_one_nat :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rwa [ENNReal.ofReal_zero] at h

/-- If the sets `{δ_n ≤ X_n}` have measures at most `c_n → 0`, and eventually `δ_n ≤ ε`, then
the measures of the sets `{ε ≤ X_n}` tend to `0`. -/
private lemma tendsto_measure_le_of_forall_measure_le {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Preorder α] {X : ℕ → Ω → α} {δ : ℕ → α} {c : ℕ → ℝ≥0∞}
    (hc : Tendsto c atTop (𝓝 0)) (h : ∀ n, P {ω | δ n ≤ X n ω} ≤ c n) {ε : α}
    (hε : ∀ᶠ n in atTop, δ n ≤ ε) :
    Tendsto (fun n ↦ P {ω | ε ≤ X n ω}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hε] with n hn
  refine (measure_mono ?_).trans (h n)
  intro ω hω
  exact hn.trans hω

/-- The elementary bound `|x| ≤ δ + δ⁻¹ x²` for `δ > 0`. -/
private lemma abs_le_add_inv_mul_sq {δ x : ℝ} (hδ : 0 < δ) : |x| ≤ δ + δ⁻¹ * x ^ 2 := by
  have hδ' : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ.ne'
  have h1 : δ⁻¹ * (δ - |x|) ^ 2 = δ - 2 * |x| + δ⁻¹ * x ^ 2 := by
    rw [← sq_abs x]
    linear_combination (δ - 2 * |x|) * hδ'
  have h2 : 0 ≤ δ⁻¹ * (δ - |x|) ^ 2 := by positivity
  linarith [abs_nonneg x]

/-- For every `δ > 0`, `∫ |h| ≤ δ μ(univ) + δ⁻¹ ∫ h²`, as lower integrals. -/
private lemma lintegral_enorm_le_add_inv_mul {α : Type*} {m : MeasurableSpace α} (μ : Measure α)
    {δ : ℝ} (hδ : 0 < δ) (h : α → ℝ) :
    ∫⁻ x, ‖h x‖ₑ ∂μ ≤ ENNReal.ofReal δ * μ Set.univ +
      ENNReal.ofReal δ⁻¹ * ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ := by
  calc ∫⁻ x, ‖h x‖ₑ ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal δ + ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (h x ^ 2)) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hδ.le),
          ← ENNReal.ofReal_add hδ.le (by positivity), Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (abs_le_add_inv_mul_sq hδ)
    _ = ENNReal.ofReal δ * μ Set.univ +
        ENNReal.ofReal δ⁻¹ * ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- On a finite measure, `∫ |h| ≥ ε > 0` forces `∫ h² ≥ η` for some `η > 0` that depends only on
`ε` and the measure. -/
private lemma exists_pos_forall_le_lintegral_sq {α : Type*} {m : MeasurableSpace α}
    (μ : Measure α) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : α → ℝ, ENNReal.ofReal ε ≤ ∫⁻ x, ‖h x‖ₑ ∂μ →
      ENNReal.ofReal η ≤ ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ := by
  set L := μ.real Set.univ with hL
  have hL1 : 0 < L + 1 := by linarith [(measureReal_nonneg : 0 ≤ L)]
  have hε2 : 0 < ε / 2 := by positivity
  set δ := ε / 2 / (L + 1)
  have hδ0 : 0 < δ := div_pos hε2 hL1
  refine ⟨δ * (ε / 2), by positivity, fun h hh ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h2 : ENNReal.ofReal δ * μ Set.univ ≤ ENNReal.ofReal (ε / 2) := by
    rw [← ofReal_measureReal (measure_ne_top μ Set.univ), ← ENNReal.ofReal_mul hδ0.le, ← hL]
    refine ENNReal.ofReal_le_ofReal ?_
    calc δ * L ≤ δ * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      _ = ε / 2 := div_mul_cancel₀ _ hL1.ne'
  have h3 : ENNReal.ofReal δ⁻¹ * ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ < ENNReal.ofReal (ε / 2) := by
    calc ENNReal.ofReal δ⁻¹ * ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ
        < ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (δ * (ε / 2)) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (inv_pos.2 hδ0)).ne'
            ENNReal.ofReal_ne_top hlt
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hδ0.le), ← mul_assoc,
            inv_mul_cancel₀ hδ0.ne', one_mul]
  have h4 : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
  have h5 : ENNReal.ofReal δ * μ Set.univ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ)
  exact lt_irrefl _ (hh.trans_lt ((lintegral_enorm_le_add_inv_mul μ hδ0 h).trans_lt
    ((ENNReal.add_lt_add_of_le_of_lt h5 h2 h3).trans_eq h4)))

/-- For an `ω` with `∫_S^T |f| dt < ∞`, the truncations of `f` at the levels `n` converge to `f`
in `L¹(dt)` on `[S, T]`. -/
private lemma tendsto_lintegral_enorm_clamp_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) {ω : Ω}
    (hω : ∫⁻ t, ‖f t ω‖ₑ ∂(timeVolume S T) < ∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ t, ‖max (-(n : ℝ)) (min (n : ℝ) (f t ω)) - f t ω‖ₑ
      ∂(timeVolume S T)) atTop (𝓝 0) := by
  have hfω : Measurable fun t ↦ f t ω := hfm.of_uncurry_right
  have h := tendsto_lintegral_of_dominated_convergence (μ := timeVolume S T)
    (F := fun (n : ℕ) t ↦ ‖max (-(n : ℝ)) (min (n : ℝ) (f t ω)) - f t ω‖ₑ)
    (f := fun _ ↦ 0) (fun t ↦ ‖f t ω‖ₑ)
    (fun n ↦ ((measurable_const.max (measurable_const.min hfω)).sub hfω).enorm)
    (fun n ↦ ae_of_all _ fun t ↦ by
      simp only [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (abs_clamp_sub_le (Nat.cast_nonneg n)))
    hω.ne
    (ae_of_all _ fun t ↦ by
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈|f t ω|⌉₊) fun n hn ↦ ?_
      have hle : |f t ω| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
      simp only [clamp_eq_self hle, sub_self, enorm_zero])
  rwa [lintegral_zero] at h

end Helpers

/-- **Elementary approximation of a drift in `L¹`** (Øksendal, proof of Theorem 4.1.2): a jointly
measurable adapted process `f` with `∫_S^T |f| dt < ∞` almost surely has elementary processes
`φ_n` with `∫_S^T |φ_n - f| dt → 0` in probability. -/
theorem exists_elementary_tendsto_lintegral_abs_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {S T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : ∀ᵐ ω ∂P, ∫⁻ t, ‖f t ω‖ₑ ∂(timeVolume S T) < ∞) :
    ∃ φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ), ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ‖((φ n).sum fun g c ↦ c * g.process t ω) - f t ω‖ₑ ∂(timeVolume S T)}) atTop (𝓝 0) := by
  -- the truncations of `f`
  set fN : ℕ → ℝ≥0 → Ω → ℝ := fun N t ω ↦ max (-(N : ℝ)) (min (N : ℝ) (f t ω))
  have hfNm : ∀ N, Measurable (Function.uncurry (fN N)) := fun N ↦
    measurable_const.max (measurable_const.min hfm)
  have hfNa : ∀ N, Adapted ℱ (fN N) := fun N t ↦
    measurable_const.max (measurable_const.min (hfa t))
  have hfNK : ∀ N t ω, |fN N t ω| ≤ N := fun N t ω ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
      (min_le_left _ _)⟩
  have hfN2 : ∀ N, ∀ᵐ ω ∂P, ∫⁻ t, ENNReal.ofReal (fN N t ω ^ 2) ∂(timeVolume S T) < ∞ :=
    fun N ↦ ae_of_all _ fun ω ↦ by
      calc ∫⁻ t, ENNReal.ofReal (fN N t ω ^ 2) ∂(timeVolume S T)
          ≤ ∫⁻ _, ENNReal.ofReal ((N : ℝ) ^ 2) ∂(timeVolume S T) := by
            refine lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hfNK N t ω) 2
        _ < ∞ := by
            rw [lintegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  -- elementary processes `ψ N n` approximate the truncation `fN N` in `L²(dt)`, in probability
  choose ψ hψ using fun N ↦
    exists_elementary_tendsto_lintegral_sq_sub (hfNm N) (hfNa N) (hfN2 N)
  -- hence in `L¹(dt)`
  have hψ1 : ∀ N, ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
      ‖((ψ N n).sum fun g c ↦ c * g.process t ω) - fN N t ω‖ₑ ∂(timeVolume S T)})
      atTop (𝓝 0) := by
    intro N ε hε
    obtain ⟨η, hη, hkey⟩ := exists_pos_forall_le_lintegral_sq (timeVolume S T) hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hψ N η hη)
      (fun _ ↦ zero_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    exact hkey (fun t ↦ ((ψ N n).sum fun g c ↦ c * g.process t ω) - fN N t ω) hω
  -- an index `m N` makes the error at most `1 / (N + 1)`
  have hm : ∀ N : ℕ, ∃ m, P {ω | ENNReal.ofReal (1 / ((N : ℝ) + 1)) ≤ ∫⁻ t,
      ‖((ψ N m).sum fun g c ↦ c * g.process t ω) - fN N t ω‖ₑ ∂(timeVolume S T)} ≤
        ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
    intro N
    have hδ : (0 : ℝ) < 1 / ((N : ℝ) + 1) := Nat.one_div_pos_of_nat
    exact ((hψ1 N _ hδ).eventually_le_const (ENNReal.ofReal_pos.2 hδ)).exists
  choose m hm using hm
  refine ⟨fun N ↦ ψ N (m N), fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := by positivity
  -- the error of `ψ N (m N)` against the truncation `fN N` tends to `0` in probability
  have hX : Tendsto (fun N ↦ P {ω | ENNReal.ofReal (ε / 2) ≤ ∫⁻ t,
      ‖((ψ N (m N)).sum fun g c ↦ c * g.process t ω) - fN N t ω‖ₑ ∂(timeVolume S T)})
      atTop (𝓝 0) :=
    tendsto_measure_le_of_forall_measure_le tendsto_ofReal_one_div_add_one_nat hm
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hε2).mono
        fun N hN ↦ ENNReal.ofReal_le_ofReal hN)
  -- the truncation error tends to `0` almost surely, hence in probability
  have hYm : ∀ N, Measurable fun ω ↦ ∫⁻ t, ‖fN N t ω - f t ω‖ₑ ∂(timeVolume S T) := fun N ↦
    Measurable.lintegral_prod_left' (f := fun z ↦ ‖fN N z.1 z.2 - f z.1 z.2‖ₑ)
      ((hfNm N).sub hfm).enorm
  have hY : Tendsto (fun N ↦ P {ω | ENNReal.ofReal (ε / 2) ≤
      ∫⁻ t, ‖fN N t ω - f t ω‖ₑ ∂(timeVolume S T)}) atTop (𝓝 0) := by
    have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P)
      (L := atTop) (A := ∅)
      (As := fun N ↦ {ω | ENNReal.ofReal (ε / 2) ≤
        ∫⁻ t, ‖fN N t ω - f t ω‖ₑ ∂(timeVolume S T)})
      MeasurableSet.empty (fun N ↦ measurableSet_le measurable_const (hYm N))
      (by
        filter_upwards [hf] with ω hω
        have hT := tendsto_lintegral_enorm_clamp_sub hfm hω
        filter_upwards [(tendsto_order.1 hT).2 _ (ENNReal.ofReal_pos.2 hε2)] with N hN
        simp only [Set.mem_empty_iff_false, iff_false, not_le]
        exact hN)
    rwa [measure_empty] at h
  -- the event splits, by the triangle inequality
  have hlim := hX.add hY
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun N ↦ (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  have hmeas : Measurable fun t ↦ ‖fN N t ω - f t ω‖ₑ :=
    (((hfNm N).sub hfm).enorm).comp measurable_prodMk_right
  have htri : ∫⁻ t, ‖((ψ N (m N)).sum fun g c ↦ c * g.process t ω) - f t ω‖ₑ
      ∂(timeVolume S T) ≤
      ∫⁻ t, ‖((ψ N (m N)).sum fun g c ↦ c * g.process t ω) - fN N t ω‖ₑ ∂(timeVolume S T) +
        ∫⁻ t, ‖fN N t ω - f t ω‖ₑ ∂(timeVolume S T) := by
    rw [← lintegral_add_right _ hmeas]
    refine lintegral_mono fun t ↦ ?_
    rw [← sub_add_sub_cancel _ (fN N t ω) (f t ω)]
    exact enorm_add_le _ _
  have h4 : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
  exact lt_irrefl _
    (hω.trans_lt (htri.trans_lt ((ENNReal.add_lt_add hcon.1 hcon.2).trans_eq h4)))

end AnalysisBase.Stochastic
