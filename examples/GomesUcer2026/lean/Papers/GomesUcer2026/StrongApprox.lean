/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Approximation of bounded Borel functions by continuous functions with a prescribed trace

Gomes and Üçer, Lemma `lem:dense.restr-cont` (`main.tex` 1196-1237), in the form used in the
proof of Lemma `lem:mu-improved` (`main.tex` 2178-2186): on a metric space with a finite Borel
measure `ρ`, a bounded nonnegative Borel function `f` is the `ρ`-a.e. limit of a uniformly bounded
sequence of nonnegative continuous functions which equal a given continuous `G` on a closed set `K`
of `ρ`-measure zero.

The paper builds the sequence from the density of continuous functions in measure and a Tietze
extension; here the density is Mathlib's `MemLp.exists_boundedContinuous_eLpNorm_sub_le` and the
Tietze extension is replaced by the explicit cutoff `max 0 (1 - n · infDist x K)`, which keeps the
sequence nonnegative (a convex combination of two nonnegative functions).

* `exists_continuous_approx`: the statement above.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace Papers.GomesUcer2026

noncomputable section

section Approx

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The cutoff, `1` on `K`, `0` at distance `≥ 1/(k+1)` from `K`. -/
def cutoff (K : Set X) (k : ℕ) (x : X) : ℝ :=
  max 0 (1 - ((k : ℝ) + 1) * infDist x K)

theorem cutoff_continuous (K : Set X) (k : ℕ) : Continuous (cutoff K k) :=
  continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_infDist_pt K)))

theorem cutoff_nonneg (K : Set X) (k : ℕ) (x : X) : 0 ≤ cutoff K k x := le_max_left _ _

theorem cutoff_le_one (K : Set X) (k : ℕ) (x : X) : cutoff K k x ≤ 1 := by
  unfold cutoff
  refine max_le zero_le_one ?_
  have : 0 ≤ ((k : ℝ) + 1) * infDist x K :=
    mul_nonneg (by positivity) infDist_nonneg
  linarith

theorem cutoff_of_mem {K : Set X} (k : ℕ) {x : X} (hx : x ∈ K) : cutoff K k x = 1 := by
  simp [cutoff, infDist_zero_of_mem hx]

theorem cutoff_eventually_zero {K : Set X} (hK : IsClosed K) (hne : K.Nonempty) {x : X}
    (hx : x ∉ K) : ∀ᶠ k : ℕ in atTop, cutoff K k x = 0 := by
  have hpos : 0 < infDist x K := (hK.notMem_iff_infDist_pos hne).1 hx
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / infDist x K)
  filter_upwards [eventually_ge_atTop N] with k hk
  unfold cutoff
  refine max_eq_left ?_
  have h1 : 1 / infDist x K < (k : ℝ) + 1 := by
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [div_lt_iff₀ hpos] at h1
  nlinarith

/-- **Lemma `lem:dense.restr-cont`** (`main.tex` 1196-1237), bounded nonnegative case: a bounded
nonnegative Borel `f` is a `ρ`-a.e. limit of uniformly bounded nonnegative continuous functions
equal to the continuous `G` on the closed `ρ`-null set `K`. -/
theorem exists_continuous_approx (ρ : Measure X) [IsFiniteMeasure ρ] {f : X → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {M : ℝ} (hfM : ∀ x, f x ≤ M)
    {K : Set X} (hK : IsClosed K) (hne : K.Nonempty) (hρK : ρ K = 0)
    {G : X → ℝ} (hG : Continuous G) (hG0 : ∀ x, 0 ≤ G x) {MG : ℝ} (hGM : ∀ x, G x ≤ MG) :
    ∃ F : ℕ → X → ℝ, (∀ n, Continuous (F n)) ∧ (∀ n x, 0 ≤ F n x) ∧
      (∀ n x, F n x ≤ max M MG) ∧ (∀ n, ∀ x ∈ K, F n x = G x) ∧
      ∀ᵐ x ∂ρ, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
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
  refine ⟨fun k x => (1 - cutoff K k x) * clip (g (ns k) x) + cutoff K k x * G x,
    fun k => ?_, fun k x => ?_, fun k x => ?_, fun k x hx => ?_, ?_⟩
  · exact ((continuous_const.sub (cutoff_continuous K k)).mul
      (hclip.comp (g (ns k)).continuous)).add ((cutoff_continuous K k).mul hG)
  · have h1 := cutoff_le_one K k x
    have h2 := cutoff_nonneg K k x
    exact add_nonneg (mul_nonneg (by linarith) (hclip0 _)) (mul_nonneg h2 (hG0 x))
  · have h1 := cutoff_le_one K k x
    have h2 := cutoff_nonneg K k x
    have h3 := hclipM (g (ns k) x)
    have h4 := hGM x
    have h5 := hclip0 (g (ns k) x)
    have hG0' := hG0 x
    calc (1 - cutoff K k x) * clip (g (ns k) x) + cutoff K k x * G x
        ≤ (1 - cutoff K k x) * max M MG + cutoff K k x * max M MG := by
          refine add_le_add (mul_le_mul_of_nonneg_left (h3.trans (le_max_left _ _)) (by linarith))
            (mul_le_mul_of_nonneg_left (h4.trans (le_max_right _ _)) h2)
      _ = max M MG := by ring
  · simp [cutoff_of_mem k hx]
  · have hK0 : ∀ᵐ x ∂ρ, x ∉ K := by
      rw [ae_iff]
      simpa using hρK
    filter_upwards [hK0, hae] with x hxK hx
    have hlim : Tendsto (fun k => clip (g (ns k) x)) atTop (𝓝 (f x)) := by
      have := (hclip.tendsto _).comp hx
      simpa [Function.comp_def, hclipf] using this
    have hev := cutoff_eventually_zero hK hne hxK
    refine hlim.congr' ?_
    filter_upwards [hev] with k hk
    simp [hk]

end Approx

end

end Papers.GomesUcer2026
