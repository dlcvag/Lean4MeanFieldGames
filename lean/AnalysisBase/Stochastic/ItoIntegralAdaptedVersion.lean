/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoContinuousPaths
import AnalysisBase.Stochastic.MartingaleUniformLimitAdapted

/-!
# An adapted continuous version of the Itô integral

The version of the Itô integral given by `exists_continuousOn_version_itoIntegral` is measurable
at each time but not adapted to the filtration, since it ends with a limit multiplied by the
indicator of an event that depends on whole paths. Here the same construction ends with the
pointwise limit of the indefinite integrals of the approximating elementary processes, without the
indicator. The version is adapted to `ℱ`, and almost every one of its paths is continuous on
`[0, T]`. This is what the solutions of stochastic differential equations need in Øksendal's
Theorem 5.2.1 when the filtration does not contain the null sets.

The file repeats the construction of the proof of `exists_continuousOn_version_itoIntegral`,
which a later refactor could share.

## Main results

* `AnalysisBase.Stochastic.exists_elementary_seq_itoIntegral`: the approximating elementary
  processes, with the `L²` facts that the limit lemmas need.
* `AnalysisBase.Stochastic.exists_adapted_continuousOn_itoIntegral`: the Itô integral has a
  version adapted to `ℱ` with almost surely continuous paths on `[0, T]`.
* `AnalysisBase.Stochastic.measurable_uncurry_elementaryIntegralProcess`: the indefinite integral
  of an elementary process is jointly measurable when `B` is.
* `AnalysisBase.Stochastic.exists_measurable_adapted_continuousOn_itoIntegral`: the same version,
  jointly measurable when `B` is.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The approximating elementary processes of the Itô integral** (Øksendal, proof of
Theorem 3.2.5): for `f ∈ V(0, T)` there are elementary processes `Φ n` whose indefinite
integrals have square-integrable value at `T`, increments at `T` with second moment at most
`4 · 64⁻ⁿ`, and `L²(P)` limit `∫_0^t f dB` at every `t ∈ [0, T]`. -/
theorem exists_elementary_seq_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    ∃ Φ : ℕ → (ElementaryGen ℱ 0 T →₀ ℝ),
      (∀ n, MemLp (elementaryIntegralProcess B (Φ n) T) 2 P) ∧
      (∀ n, ∫ ω, (elementaryIntegralProcess B (Φ (n + 1)) T ω -
        elementaryIntegralProcess B (Φ n) T ω) ^ 2 ∂P ≤ 4 * (1 / 64 : ℝ) ^ n) ∧
      ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ eLpNorm
        (elementaryIntegralProcess B (Φ n) t - ⇑(itoIntegral B ℱ P 0 t f)) 2 P) atTop (𝓝 0) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hdense : ∀ a b : ℝ≥0, itoClass ℱ P a b ≤ elementaryClosure ℱ P a b :=
    fun a b ↦ (elementaryClosure_eq_itoClass ℱ P a b).ge
  have hX : hf.toLp _ ∈ elementaryClosure ℱ P 0 T :=
    hdense 0 T (mem_itoClass.2 ⟨f, hfm, hfa, hf.coeFn_toLp⟩)
  -- Elementary processes `φₙ` with `‖φₙ - f‖ < 8⁻ⁿ` in `L²(dt ⊗ P)` on `[0, T] × Ω`.
  have happrox : ∀ n : ℕ, ∃ Φ : ElementaryGen ℱ 0 T →₀ ℝ,
      ‖elementaryEmbedding ℱ P 0 T Φ - hf.toLp _‖ < (1 / 8 : ℝ) ^ n := by
    intro n
    obtain ⟨Φ, hΦ⟩ := (denseRange_elementaryEmbedding_codRestrict ℱ P 0 T).exists_dist_lt
      ⟨hf.toLp _, hX⟩ (by positivity : (0 : ℝ) < (1 / 8) ^ n)
    refine ⟨Φ, ?_⟩
    rw [Subtype.dist_eq, dist_comm, dist_eq_norm] at hΦ
    exact hΦ
  choose Φ hΦ using happrox
  have hE : ∀ n, elementaryEmbedding ℱ P 0 T (Φ n) ∈ elementaryClosure ℱ P 0 T := fun n ↦
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ (Φ n))
  -- At time `T`, the indefinite integral of `φₙ` is its elementary integral.
  have hIT : ∀ n, elementaryIntegralProcess B (Φ n) T =ᵐ[P]
      elementaryIntegral B ℱ P 0 T (Φ n) := by
    intro n
    rw [elementaryIntegralProcess_of_le B (Φ n) le_rfl]
    exact (elementaryIntegral_ae_eq hB (Φ n)).symm
  have hL2 : ∀ n, MemLp (elementaryIntegralProcess B (Φ n) T) 2 P := fun n ↦
    (Lp.memLp (elementaryIntegral B ℱ P 0 T (Φ n))).ae_eq (hIT n).symm
  -- `E[(Iₙ₊₁(T) - Iₙ(T))²] ≤ 4 · 64⁻ⁿ`, by the Itô isometry for elementary processes.
  have hsq : ∀ n, ∫ ω, (elementaryIntegralProcess B (Φ (n + 1)) T ω -
      elementaryIntegralProcess B (Φ n) T ω) ^ 2 ∂P ≤ 4 * (1 / 64 : ℝ) ^ n := by
    intro n
    have hae : (fun ω ↦ (elementaryIntegralProcess B (Φ (n + 1)) T ω -
        elementaryIntegralProcess B (Φ n) T ω) ^ 2) =ᵐ[P]
        fun ω ↦ (elementaryIntegral B ℱ P 0 T (Φ (n + 1) - Φ n) ω) ^ 2 := by
      filter_upwards [hIT n, hIT (n + 1), Lp.coeFn_sub (elementaryIntegral B ℱ P 0 T (Φ (n + 1)))
        (elementaryIntegral B ℱ P 0 T (Φ n))] with ω h1 h2 h3
      rw [map_sub, h3, Pi.sub_apply, ← h1, ← h2]
    have hb : ‖elementaryIntegral B ℱ P 0 T (Φ (n + 1) - Φ n)‖ ≤ 2 * (1 / 8 : ℝ) ^ n := by
      rw [norm_elementaryIntegral hB, map_sub]
      calc _ = ‖(elementaryEmbedding ℱ P 0 T (Φ (n + 1)) - hf.toLp _) +
            (hf.toLp _ - elementaryEmbedding ℱ P 0 T (Φ n))‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖elementaryEmbedding ℱ P 0 T (Φ (n + 1)) - hf.toLp _‖ +
            ‖hf.toLp _ - elementaryEmbedding ℱ P 0 T (Φ n)‖ := norm_add_le _ _
        _ ≤ (1 / 8 : ℝ) ^ (n + 1) + (1 / 8 : ℝ) ^ n := by
          rw [norm_sub_rev (hf.toLp _)]
          exact add_le_add (hΦ (n + 1)).le (hΦ n).le
        _ ≤ 2 * (1 / 8 : ℝ) ^ n := by
          rw [pow_succ]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 8) n]
    calc ∫ ω, (elementaryIntegralProcess B (Φ (n + 1)) T ω -
          elementaryIntegralProcess B (Φ n) T ω) ^ 2 ∂P
        = ‖elementaryIntegral B ℱ P 0 T (Φ (n + 1) - Φ n)‖ ^ 2 := by
          rw [integral_congr_ae hae, ← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp only [RCLike.inner_apply, conj_trivial]
          ring
      _ ≤ (2 * (1 / 8 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = 4 * (1 / 64 : ℝ) ^ n := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
          norm_num
  -- For `t ≤ T`, `‖Iₙ(t) - ∫_0^t f dB‖_{L²(P)} ≤ ‖φₙ - f‖ < 8⁻ⁿ`.
  have hconv : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ eLpNorm
      (elementaryIntegralProcess B (Φ n) t - ⇑(itoIntegral B ℱ P 0 t f)) 2 P) atTop (𝓝 0) := by
    intro t ht
    have htT : t ≤ T := ht.2
    have hY := itoIntegral_eq_itoIntegralRestrict (B := B) hdense htT hfm hfa hf
    have hbound : ∀ n, eLpNorm (elementaryIntegralProcess B (Φ n) t -
        ⇑(itoIntegral B ℱ P 0 t f)) 2 P ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ n) := by
      intro n
      have hae : elementaryIntegralProcess B (Φ n) t - ⇑(itoIntegral B ℱ P 0 t f) =ᵐ[P]
          ⇑(itoIntegralRestrict B ℱ P hdense (le_refl (0 : ℝ≥0)) htT ⟨_, hE n⟩ -
            itoIntegralRestrict B ℱ P hdense (le_refl (0 : ℝ≥0)) htT ⟨_, hX⟩) := by
        filter_upwards [itoIntegralRestrict_elementaryEmbedding_ae_eq hB hdense zero_le htT (Φ n),
          Lp.coeFn_sub (itoIntegralRestrict B ℱ P hdense (le_refl (0 : ℝ≥0)) htT ⟨_, hE n⟩)
            (itoIntegralRestrict B ℱ P hdense (le_refl (0 : ℝ≥0)) htT ⟨_, hX⟩)] with ω h1 h2
        rw [h2, Pi.sub_apply, Pi.sub_apply, hY, h1]
      have hW : ‖itoIntegralRestrict B ℱ P hdense (le_refl (0 : ℝ≥0)) htT
          (⟨_, hE n⟩ - ⟨_, hX⟩)‖ ≤ (1 / 8 : ℝ) ^ n :=
        (norm_itoIntegralRestrict_le hB hdense _ _ _).trans (hΦ n).le
      rw [eLpNorm_congr_ae hae, ← map_sub, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal hW
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n ↦ zero_le)
      hbound
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact ⟨Φ, hL2, hsq, hconv⟩

/-- The indefinite integral of an elementary process is jointly measurable when `B` is. -/
theorem measurable_uncurry_elementaryIntegralProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0}
    (hBm : Measurable (Function.uncurry B)) (φ : ElementaryGen ℱ S T →₀ ℝ) :
    Measurable (Function.uncurry (elementaryIntegralProcess B φ)) := by
  have hB' : ∀ c : ℝ≥0, Measurable fun p : ℝ≥0 × Ω ↦ B (min c p.1) p.2 := fun c ↦
    hBm.comp ((measurable_const.min measurable_fst).prodMk measurable_snd)
  have : Function.uncurry (elementaryIntegralProcess B φ) = fun p ↦
      ∑ g ∈ φ.support, φ g * (g.e p.2 * (B (min g.b p.1) p.2 - B (min g.a p.1) p.2)) := by
    ext ⟨t, ω⟩
    rfl
  rw [this]
  refine Finset.measurable_sum _ fun g _ ↦ measurable_const.mul ?_
  exact ((g.measurable_e.mono (ℱ.le g.a) le_rfl).comp measurable_snd).mul
    ((hB' g.b).sub (hB' g.a))

/-- **An adapted continuous version of the Itô integral** (Øksendal, Theorem 3.2.5, with the
version adapted): for a real Brownian motion `B` for `ℱ` with almost surely continuous paths and
`f ∈ V(0, T)`, there is a process `J`, adapted to `ℱ`, with almost every path continuous on
`[0, T]`, such that `J t = ∫_0^t f dB` almost surely for every `t ∈ [0, T]`. -/
theorem exists_adapted_continuousOn_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    ∃ J : ℝ≥0 → Ω → ℝ, Adapted ℱ J ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ J t ω) (Set.Icc 0 T)) ∧
      ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] itoIntegral B ℱ P 0 t f := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Φ, hL2, hsq, hconv⟩ := exists_elementary_seq_itoIntegral hB hfm hfa hf
  have hmart : ∀ n, Martingale (elementaryIntegralProcess B (Φ n)) ℱ P := fun n ↦
    martingale_elementaryIntegralProcess hB (Φ n)
  have hcont : ∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ elementaryIntegralProcess B (Φ n) t ω :=
    fun n ↦ hBc.mono fun ω hω ↦ continuous_elementaryIntegralProcess (Φ n) hω
  refine ⟨fun t ω ↦ limUnder atTop (fun n ↦ elementaryIntegralProcess B (Φ n) t ω),
    adapted_limUnder fun n t ↦ ((hmart n).1 t).measurable, ?_, ?_⟩
  · exact ae_continuousOn_limUnder_of_martingale hmart hcont hL2 hsq
  · exact limUnder_ae_eq_of_martingale (Y := fun t ↦ ⇑(itoIntegral B ℱ P 0 t f))
      hmart hcont hL2 hsq hconv

/-- **The same version, jointly measurable when `B` is**: the process `J` of
`exists_adapted_continuousOn_itoIntegral` can be taken jointly measurable in `(t, ω)`. -/
theorem exists_measurable_adapted_continuousOn_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P))
    (hBm : Measurable (Function.uncurry B)) :
    ∃ J : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry J) ∧ Adapted ℱ J ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ J t ω) (Set.Icc 0 T)) ∧
      ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] itoIntegral B ℱ P 0 t f := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Φ, hL2, hsq, hconv⟩ := exists_elementary_seq_itoIntegral hB hfm hfa hf
  have hmart : ∀ n, Martingale (elementaryIntegralProcess B (Φ n)) ℱ P := fun n ↦
    martingale_elementaryIntegralProcess hB (Φ n)
  have hcont : ∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ elementaryIntegralProcess B (Φ n) t ω :=
    fun n ↦ hBc.mono fun ω hω ↦ continuous_elementaryIntegralProcess (Φ n) hω
  refine ⟨fun t ω ↦ limUnder atTop (fun n ↦ elementaryIntegralProcess B (Φ n) t ω),
    measurable_uncurry_limUnder fun n ↦ measurable_uncurry_elementaryIntegralProcess hBm (Φ n),
    adapted_limUnder fun n t ↦ ((hmart n).1 t).measurable, ?_, ?_⟩
  · exact ae_continuousOn_limUnder_of_martingale hmart hcont hL2 hsq
  · exact limUnder_ae_eq_of_martingale (Y := fun t ↦ ⇑(itoIntegral B ℱ P 0 t f))
      hmart hcont hL2 hsq hconv

end AnalysisBase.Stochastic
