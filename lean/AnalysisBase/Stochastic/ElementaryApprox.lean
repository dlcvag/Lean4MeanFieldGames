/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoDensity

/-!
# Approximation in probability by elementary processes

Øksendal, *Stochastic Differential Equations*, Section 3.3, after Definition 3.3.2: a process `f`
of the class `W(S, T)`, jointly measurable, adapted, with `∫_S^T f² dt < ∞` almost surely, is a
limit of elementary processes `φ_n` in the sense that `∫_S^T (φ_n - f)² dt → 0` in probability.

The truncations `max (-N) (min N f)` are bounded, so their classes lie in `V(S, T)`, where the
elementary processes are dense in `L²(dt ⊗ P)` for a finite `P` (`elementaryClosure_eq_itoClass`);
and for each `ω` with `∫_S^T f² dt < ∞` the truncations converge to `f` in `L²(dt)` by dominated
convergence. Markov's inequality turns the first convergence into convergence in probability, and
the second holds almost surely.

## Main results

* `AnalysisBase.Stochastic.exists_elementary_tendsto_lintegral_sq_sub`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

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

/-- The square of the extended norm of a real number. -/
private lemma enorm_sq_eq_ofReal (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- The square of the `L²` seminorm of an a.e. strongly measurable real function is the lower
integral of its square. -/
lemma eLpNorm_two_sq_eq_lintegral {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {u : α → ℝ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂μ := by
  have h1 : eLpNorm u 2 μ = (∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have h2 : eLpNorm u 2 μ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ := by
    rw [h1, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h2]
  simp only [enorm_sq_eq_ofReal]

/-- For an `ω` with `∫_S^T f² dt < ∞`, the truncations of `f` at the levels `n` converge to `f` in
`L²(dt)` on `[S, T]`. -/
private lemma tendsto_lintegral_clamp_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {S T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) {ω : Ω}
    (hω : ∫⁻ t, ENNReal.ofReal (f t ω ^ 2) ∂(timeVolume S T) < ∞) :
    Tendsto (fun n : ℕ ↦ ∫⁻ t, ENNReal.ofReal ((max (-(n : ℝ)) (min (n : ℝ) (f t ω)) - f t ω) ^ 2)
      ∂(timeVolume S T)) atTop (𝓝 0) := by
  have hfω : Measurable fun t ↦ f t ω := hfm.of_uncurry_right
  have h := tendsto_lintegral_of_dominated_convergence (μ := timeVolume S T)
    (F := fun (n : ℕ) t ↦ ENNReal.ofReal ((max (-(n : ℝ)) (min (n : ℝ) (f t ω)) - f t ω) ^ 2))
    (f := fun _ ↦ 0) (fun t ↦ ENNReal.ofReal (f t ω ^ 2))
    (fun n ↦
      (((measurable_const.max (measurable_const.min hfω)).sub hfω).pow_const 2).ennreal_ofReal)
    (fun n ↦ ae_of_all _ fun t ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs, ← sq_abs (f t ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_sub_le (Nat.cast_nonneg n)) 2)
    hω.ne
    (ae_of_all _ fun t ↦ by
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈|f t ω|⌉₊) fun n hn ↦ ?_
      have hle : |f t ω| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
      simp only [clamp_eq_self hle, sub_self]
      norm_num)
  rwa [lintegral_zero] at h

/-- **Approximation in probability by elementary processes** (Øksendal, Section 3.3, after
Definition 3.3.2): for a finite measure `P` and a process `f` that is jointly measurable, adapted
to `ℱ`, and has `∫_S^T f² dt < ∞` almost surely, there are elementary processes `φ_n` on `[S, T]`
with `∫_S^T (φ_n - f)² dt → 0` in probability. -/
theorem exists_elementary_tendsto_lintegral_sq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {S T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : ∀ᵐ ω ∂P, ∫⁻ t, ENNReal.ofReal (f t ω ^ 2) ∂(timeVolume S T) < ∞) :
    ∃ φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ), ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0) := by
  -- the truncations of `f`
  set fn : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ max (-(n : ℝ)) (min (n : ℝ) (f t ω)) with hfn_def
  have hfnm : ∀ n, Measurable (Function.uncurry (fn n)) := fun n ↦
    measurable_const.max (measurable_const.min hfm)
  have hfna : ∀ n, Adapted ℱ (fn n) := fun n t ↦
    measurable_const.max (measurable_const.min (hfa t))
  have hfnK : ∀ n t ω, |fn n t ω| ≤ n := fun n t ω ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (min_le_left _ _)⟩
  have hfnL : ∀ n, MemLp (Function.uncurry (fn n)) 2 ((timeVolume S T).prod P) := fun n ↦
    MemLp.of_bound (hfnm n).aestronglyMeasurable n
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hfnK n z.1 z.2)
  have hmem : ∀ n, (hfnL n).toLp _ ∈ elementaryClosure ℱ P S T := fun n ↦ by
    rw [elementaryClosure_eq_itoClass]
    exact ⟨fn n, hfnm n, hfna n, (hfnL n).coeFn_toLp⟩
  -- elementary processes close to the truncations in `L²(dt ⊗ P)`
  have happrox : ∀ n : ℕ, ∃ ψ : ElementaryGen ℱ S T →₀ ℝ,
      dist ((hfnL n).toLp _) (elementaryEmbedding ℱ P S T ψ) < 1 / ((n : ℝ) + 1) := by
    intro n
    have h := hmem n
    rw [elementaryClosure, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
      Metric.mem_closure_iff] at h
    obtain ⟨y, hy, hd⟩ := h _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    obtain ⟨ψ, rfl⟩ := LinearMap.mem_range.1 hy
    exact ⟨ψ, hd⟩
  choose φ hφ using happrox
  refine ⟨φ, fun ε hε ↦ ?_⟩
  -- the processes of the approximants
  set pφ : ℕ → ℝ≥0 × Ω → ℝ := fun n z ↦ (φ n).sum fun g c ↦ c * g.process z.1 z.2 with hpφ
  have hpφm : ∀ n, Measurable (pφ n) := fun n ↦ by
    simp only [hpφ, Finsupp.sum]
    exact Finset.measurable_sum _ fun g _ ↦ g.measurable_process.const_mul _
  set X : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ∫⁻ t, ENNReal.ofReal ((pφ n (t, ω) - fn n t ω) ^ 2) ∂(timeVolume S T) with hX
  set Y : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ∫⁻ t, ENNReal.ofReal ((fn n t ω - f t ω) ^ 2) ∂(timeVolume S T) with hY
  have hXm : ∀ n, Measurable (X n) := fun n ↦
    Measurable.lintegral_prod_left' (f := fun z ↦ ENNReal.ofReal ((pφ n z - fn n z.1 z.2) ^ 2))
      (((hpφm n).sub (hfnm n)).pow_const 2).ennreal_ofReal
  have hYm : ∀ n, Measurable (Y n) := fun n ↦
    Measurable.lintegral_prod_left' (f := fun z ↦ ENNReal.ofReal ((fn n z.1 z.2 - f z.1 z.2) ^ 2))
      (((hfnm n).sub hfm).pow_const 2).ennreal_ofReal
  -- `E[X n] ≤ (1 / (n + 1))²`
  have hEX : ∀ n, ∫⁻ ω, X n ω ∂P ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    have hedist : eLpNorm (⇑((hfnL n).toLp _) - ⇑(elementaryEmbedding ℱ P S T (φ n))) 2
        ((timeVolume S T).prod P) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [← Lp.edist_def]
      exact edist_lt_ofReal.2 (hφ n)
    have hae : ⇑((hfnL n).toLp _) - ⇑(elementaryEmbedding ℱ P S T (φ n))
        =ᵐ[(timeVolume S T).prod P] fun z ↦ fn n z.1 z.2 - pφ n z :=
      (hfnL n).coeFn_toLp.sub (elementaryEmbedding_ae_eq (φ n))
    rw [eLpNorm_congr_ae hae] at hedist
    have hsq := eLpNorm_two_sq_eq_lintegral (μ := (timeVolume S T).prod P)
      (u := fun z ↦ fn n z.1 z.2 - pφ n z) ((hfnm n).sub (hpφm n)).aestronglyMeasurable
    have hprod : ∫⁻ ω, X n ω ∂P = ∫⁻ z, ENNReal.ofReal ((fn n z.1 z.2 - pφ n z) ^ 2)
        ∂((timeVolume S T).prod P) := by
      rw [lintegral_prod_symm (fun z ↦ ENNReal.ofReal ((fn n z.1 z.2 - pφ n z) ^ 2))
        ((((hfnm n).sub (hpφm n)).pow_const 2).ennreal_ofReal |>.aemeasurable)]
      refine lintegral_congr fun ω ↦ lintegral_congr fun t ↦ ?_
      congr 1
      ring
    rw [hprod, ← hsq]
    exact pow_le_pow_left₀ zero_le hedist.le 2
  -- Markov's inequality for `X n`
  have hε4 : (0 : ℝ) < ε / 4 := by positivity
  set c : ℝ≥0∞ := ENNReal.ofReal (ε / 4) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 hε4).ne'
  have hcT : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hPX : ∀ n, P {ω | c ≤ X n ω} ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ 2 / c := fun n ↦
    (meas_ge_le_lintegral_div (hXm n).aemeasurable hc0 hcT).trans
      (ENNReal.div_le_div_right (hEX n) c)
  have hlimX : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ 2 / c) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [ENNReal.ofReal_zero] at this
    have h2 := ((ENNReal.continuous_pow 2).tendsto 0).comp h1
    rw [zero_pow two_ne_zero] at h2
    have h3 := ENNReal.Tendsto.div_const h2 (Or.inr hc0)
    rwa [ENNReal.zero_div] at h3
  -- the truncations converge almost surely, hence in probability
  have hlimY : Tendsto (fun n ↦ P {ω | c ≤ Y n ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P)
      (L := atTop) (A := ∅) (As := fun n ↦ {ω | c ≤ Y n ω}) MeasurableSet.empty
      (fun n ↦ measurableSet_le measurable_const (hYm n))
      (by
        filter_upwards [hf] with ω hω
        have hT := tendsto_lintegral_clamp_sub hfm hω
        filter_upwards [(tendsto_order.1 hT).2 c (ENNReal.ofReal_pos.2 hε4)] with n hn
        simp only [Set.mem_empty_iff_false, iff_false, not_le]
        exact hn)
    rwa [measure_empty] at h
  -- the pointwise bound `∫ (φ_n - f)² ≤ 2 X_n + 2 Y_n`
  have hpt : ∀ n ω, ∫⁻ t, ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
      ∂(timeVolume S T) ≤ 2 * X n ω + 2 * Y n ω := by
    intro n ω
    have hm1 : Measurable fun t ↦ ENNReal.ofReal ((pφ n (t, ω) - fn n t ω) ^ 2) :=
      ((((hpφm n).sub (hfnm n)).pow_const 2).ennreal_ofReal).comp
        (measurable_id.prodMk measurable_const)
    have hm2 : Measurable fun t ↦ ENNReal.ofReal ((fn n t ω - f t ω) ^ 2) :=
      ((((hfnm n).sub hfm).pow_const 2).ennreal_ofReal).comp
        (measurable_id.prodMk measurable_const)
    calc ∫⁻ t, ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)
        ≤ ∫⁻ t, (2 * ENNReal.ofReal ((pφ n (t, ω) - fn n t ω) ^ 2) +
            2 * ENNReal.ofReal ((fn n t ω - f t ω) ^ 2)) ∂(timeVolume S T) := by
          refine lintegral_mono fun t ↦ ?_
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : ((φ n).sum fun g c ↦ c * g.process t ω) = pφ n (t, ω) := rfl
          rw [this]
          nlinarith [sq_nonneg (pφ n (t, ω) - fn n t ω - (fn n t ω - f t ω))]
      _ = 2 * X n ω + 2 * Y n ω := by
          rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul _ hm1,
            lintegral_const_mul _ hm2]
  -- the event splits
  have hsub : ∀ n, {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
      ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
        ∂(timeVolume S T)} ⊆ {ω | c ≤ X n ω} ∪ {ω | c ≤ Y n ω} := by
    intro n ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    have h4 : 2 * c + 2 * c = ENNReal.ofReal ε := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [hc, h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      congr 1
      ring
    have hX2 : 2 * X n ω < 2 * c := by
      rw [mul_comm 2 (X n ω), mul_comm 2 c]
      exact ENNReal.mul_lt_mul_left two_ne_zero ENNReal.ofNat_ne_top hcon.1
    have hY2 : 2 * Y n ω < 2 * c := by
      rw [mul_comm 2 (Y n ω), mul_comm 2 c]
      exact ENNReal.mul_lt_mul_left two_ne_zero ENNReal.ofNat_ne_top hcon.2
    have hlt : 2 * X n ω + 2 * Y n ω < 2 * c + 2 * c := ENNReal.add_lt_add hX2 hY2
    have := (hpt n ω).trans_lt (hlt.trans_eq h4)
    exact absurd hω (not_le.2 this)
  have hbound : ∀ n, P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
      ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
        ∂(timeVolume S T)} ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ 2 / c +
          P {ω | c ≤ Y n ω} := fun n ↦
    (measure_mono (hsub n)).trans ((measure_union_le _ _).trans (add_le_add (hPX n) le_rfl))
  have hsum := hlimX.add hlimY
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    hbound

end AnalysisBase.Stochastic
