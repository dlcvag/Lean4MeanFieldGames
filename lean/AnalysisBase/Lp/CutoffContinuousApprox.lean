/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Continuous approximation with a prescribed trace on a null closed set

On a pseudometric space `X` with a finite Borel measure `ρ`, a bounded nonnegative Borel function
`f` is the `ρ`-almost everywhere limit of a uniformly bounded sequence of nonnegative continuous
functions which all equal a given bounded nonnegative continuous `G` on a nonempty closed set `K`
with `ρ K = 0` (`exists_continuous_tendsto_ae_eqOn_of_measure_zero`).

The approximants are `(1 - cₖ) · clip(gₖ) + cₖ · G`, where `gₖ` are bounded continuous functions
converging to `f` almost everywhere (from density in `L¹`), `clip` truncates to `[0, M]`, and
`cₖ x = max 0 (1 - (k + 1) · infDist x K)` is a continuous cutoff, `1` on `K`, between `0` and
`1`, and eventually `0` at each point off a closed `K` (`continuous_infDist_cutoff`,
`infDist_cutoff_nonneg`, `infDist_cutoff_le_one`, `infDist_cutoff_of_mem`,
`eventually_infDist_cutoff_eq_zero`).

The Lean proofs were adapted from an earlier formalization in this project.
-/

noncomputable section

namespace AnalysisBase.Lp

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

/-- The cutoff `x ↦ max 0 (1 - (k + 1) · infDist x K)` is continuous. -/
theorem continuous_infDist_cutoff {X : Type*} [PseudoMetricSpace X] (K : Set X) (k : ℕ) :
    Continuous fun x => max 0 (1 - ((k : ℝ) + 1) * infDist x K) :=
  continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_infDist_pt K)))

/-- The cutoff `max 0 (1 - (k + 1) · infDist x K)` is nonnegative. -/
theorem infDist_cutoff_nonneg {X : Type*} [PseudoMetricSpace X] (K : Set X) (k : ℕ) (x : X) :
    0 ≤ max 0 (1 - ((k : ℝ) + 1) * infDist x K) :=
  le_max_left _ _

/-- The cutoff `max 0 (1 - (k + 1) · infDist x K)` is at most `1`. -/
theorem infDist_cutoff_le_one {X : Type*} [PseudoMetricSpace X] (K : Set X) (k : ℕ) (x : X) :
    max 0 (1 - ((k : ℝ) + 1) * infDist x K) ≤ 1 := by
  refine max_le zero_le_one ?_
  have : 0 ≤ ((k : ℝ) + 1) * infDist x K :=
    mul_nonneg (by positivity) infDist_nonneg
  linarith

/-- The cutoff `max 0 (1 - (k + 1) · infDist x K)` equals `1` on `K`. -/
theorem infDist_cutoff_of_mem {X : Type*} [PseudoMetricSpace X] {K : Set X} (k : ℕ) {x : X}
    (hx : x ∈ K) : max 0 (1 - ((k : ℝ) + 1) * infDist x K) = 1 := by
  simp [infDist_zero_of_mem hx]

/-- Off a nonempty closed set `K`, the cutoff `max 0 (1 - (k + 1) · infDist x K)` is `0` for all
large `k`. -/
theorem eventually_infDist_cutoff_eq_zero {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hK : IsClosed K) (hne : K.Nonempty) {x : X} (hx : x ∉ K) :
    ∀ᶠ k : ℕ in atTop, max 0 (1 - ((k : ℝ) + 1) * infDist x K) = 0 := by
  have hpos : 0 < infDist x K := (hK.notMem_iff_infDist_pos hne).1 hx
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / infDist x K)
  filter_upwards [eventually_ge_atTop N] with k hk
  refine max_eq_left ?_
  have h1 : 1 / infDist x K < (k : ℝ) + 1 := by
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [div_lt_iff₀ hpos] at h1
  nlinarith

/-- On a pseudometric space with a finite Borel measure `ρ`, a Borel function `f` with
`0 ≤ f ≤ M` is the `ρ`-almost everywhere limit of continuous functions `F n` with
`0 ≤ F n ≤ max M MG` which equal a given continuous `G`, `0 ≤ G ≤ MG`, on a nonempty closed set
`K` of `ρ`-measure zero. -/
theorem exists_continuous_tendsto_ae_eqOn_of_measure_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] {f : X → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {M : ℝ} (hfM : ∀ x, f x ≤ M)
    {K : Set X} (hK : IsClosed K) (hne : K.Nonempty) (hρK : ρ K = 0)
    {G : X → ℝ} (hG : Continuous G) (hG0 : ∀ x, 0 ≤ G x) {MG : ℝ} (hGM : ∀ x, G x ≤ MG) :
    ∃ F : ℕ → X → ℝ, (∀ n, Continuous (F n)) ∧ (∀ n x, 0 ≤ F n x) ∧
      (∀ n x, F n x ≤ max M MG) ∧ (∀ n, ∀ x ∈ K, F n x = G x) ∧
      ∀ᵐ x ∂ρ, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
  set c : ℕ → X → ℝ := fun k x => max 0 (1 - ((k : ℝ) + 1) * infDist x K) with hc
  have hM0 : 0 ≤ M := (hf0 hne.some).trans (hfM _)
  -- bounded continuous approximants in `L¹(ρ)`
  have hmem : MemLp f 1 ρ := by
    refine MemLp.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    exact hfM x
  have hex : ∀ n : ℕ, ∃ g : BoundedContinuousFunction X ℝ,
      eLpNorm (f - (g : X → ℝ)) 1 ρ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧ MemLp g 1 ρ := fun n =>
    hmem.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
  choose g hg _ using hex
  have hnorm : Tendsto (fun n => eLpNorm ((g n : X → ℝ) - f) 1 ρ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n => bot_le)
      (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact hg n
  have hmeas : TendstoInMeasure ρ (fun n => (g n : X → ℝ)) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hnorm
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  let clip : ℝ → ℝ := fun y => max 0 (min y M)
  have hclip : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have hclip0 : ∀ y, 0 ≤ clip y := fun y => le_max_left _ _
  have hclipM : ∀ y, clip y ≤ M := fun y => max_le hM0 (min_le_right _ _)
  have hclipf : ∀ x, clip (f x) = f x := fun x => by
    simp only [clip, min_eq_left (hfM x), max_eq_right (hf0 x)]
  refine ⟨fun k x => (1 - c k x) * clip (g (ns k) x) + c k x * G x,
    fun k => ?_, fun k x => ?_, fun k x => ?_, fun k x hx => ?_, ?_⟩
  · exact ((continuous_const.sub (continuous_infDist_cutoff K k)).mul
      (hclip.comp (g (ns k)).continuous)).add ((continuous_infDist_cutoff K k).mul hG)
  · have h1 := infDist_cutoff_le_one K k x
    have h2 := infDist_cutoff_nonneg K k x
    exact add_nonneg (mul_nonneg (by linarith) (hclip0 _)) (mul_nonneg h2 (hG0 x))
  · have h1 := infDist_cutoff_le_one K k x
    have h2 := infDist_cutoff_nonneg K k x
    have h3 := hclipM (g (ns k) x)
    have h4 := hGM x
    calc (1 - c k x) * clip (g (ns k) x) + c k x * G x
        ≤ (1 - c k x) * max M MG + c k x * max M MG := by
          refine add_le_add (mul_le_mul_of_nonneg_left (h3.trans (le_max_left _ _)) (by linarith))
            (mul_le_mul_of_nonneg_left (h4.trans (le_max_right _ _)) h2)
      _ = max M MG := by ring
  · simp [hc, infDist_cutoff_of_mem k hx]
  · have hK0 : ∀ᵐ x ∂ρ, x ∉ K := by
      rw [ae_iff]
      simpa using hρK
    filter_upwards [hK0, hae] with x hxK hx
    have hlim : Tendsto (fun k => clip (g (ns k) x)) atTop (𝓝 (f x)) := by
      have := (hclip.tendsto _).comp hx
      simpa [Function.comp_def, hclipf] using this
    have hev := eventually_infDist_cutoff_eq_zero hK hne hxK
    refine hlim.congr' ?_
    filter_upwards [hev] with k hk
    simp [hc, hk]

end AnalysisBase.Lp
