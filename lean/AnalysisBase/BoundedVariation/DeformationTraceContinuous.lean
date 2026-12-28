/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceGreen

/-!
# The trace of a function continuous up to the graph

Temam and Strang, *Functions of bounded deformation* (1980), (1.11): if `f` is continuous up to the
graph, its trace is its boundary value, `g(y) = f(a y, y)` almost everywhere
(`TraceData.trace_ae_eq_of_continuousOn`). The slice averages `T_δ(y) = ∫ f(a y + t, y) ρ_δ'(t) dt`
are averages of `f` against a probability density supported in `[δ/2, δ]`, so they converge
uniformly to the boundary value.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ} {a : E d → ℝ} {f : ℝ × E d → ℝ} {μ : SignedMeasure (ℝ × E d)}

/-- **The trace of a function continuous up to the graph is its boundary value.** -/
theorem TraceData.trace_ae_eq_of_continuousOn (h : TraceData a f μ) {g : E d → ℝ}
    (hg : IsTrace a f g) {F : ℝ × E d → ℝ} (hF : ContinuousOn F {p | a p.2 ≤ p.1})
    (hF0 : ∃ M, ∀ p : ℝ × E d, M < ‖p‖ → F p = 0)
    (hfF : ∀ p : ℝ × E d, a p.2 < p.1 → f p = F p) :
    g =ᵐ[volume] fun y => F (a y, y) := by
  have ha := h.continuous
  obtain ⟨C, hC⟩ := h.lipschitz
  obtain ⟨Mf, hMf⟩ := h.bounded
  obtain ⟨MF, hMF⟩ := hF0
  set M₀ : ℝ := max (max Mf MF) 0 with hM₀
  have hM₀f : ∀ p : ℝ × E d, M₀ < ‖p‖ → f p = 0 := fun p hp =>
    hMf p (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hp)
  have hM₀F : ∀ p : ℝ × E d, M₀ < ‖p‖ → F p = 0 := fun p hp =>
    hMF p (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hp)
  have hM₀0 : 0 ≤ M₀ := le_max_right _ _
  have hΓ : Continuous fun y : E d => ((a y, y) : ℝ × E d) := ha.prodMk continuous_id
  have hΓmem : ∀ y : E d, ((a y, y) : ℝ × E d) ∈ {p : ℝ × E d | a p.2 ≤ p.1} := fun y =>
    (le_refl (a y) : a y ≤ a y)
  have hFΓc : Continuous fun y : E d => F (a y, y) := hF.comp_continuous hΓ hΓmem
  have hnorm : ∀ y : E d, ‖y‖ ≤ ‖((a y, y) : ℝ × E d)‖ := fun y => by
    rw [Prod.norm_def]; exact le_max_right _ _
  have hFΓ0 : ∀ y : E d, M₀ < ‖y‖ → F (a y, y) = 0 := fun y hy => hM₀F _ (hy.trans_le (hnorm y))
  have hFΓi : Integrable fun y : E d => F (a y, y) := by
    refine hFΓc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 M₀) fun y hy => ?_)
    rw [mem_closedBall_zero_iff]
    by_contra hn
    exact hy (hFΓ0 y (not_le.1 hn))
  set M₁ : ℝ := M₀ + |a 0| + C * M₀ + 1 with hM₁
  set K : Set (ℝ × E d) := closedBall (0 : ℝ × E d) M₁ ∩ {p | a p.2 ≤ p.1} with hKdef
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le (ha.comp continuous_snd) continuous_fst)
  have huc : UniformContinuousOn F K :=
    hK.uniformContinuousOn_of_continuous (hF.mono inter_subset_right)
  have hCM : 0 ≤ (C : ℝ) * M₀ := by positivity
  -- points of the slice lie in `K`
  have hKmem : ∀ y : E d, ‖y‖ ≤ M₀ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((a y + t, y) : ℝ × E d) ∈ K := fun y hy t ht0 ht1 => by
    refine ⟨?_, by simpa using ht0⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ (by simp only [hM₁]; linarith [abs_nonneg (a 0)])
    have h1 : |a y - a 0| ≤ C * M₀ := by
      have := hC.dist_le_mul y 0
      rw [Real.dist_eq, dist_zero_right] at this
      exact this.trans (mul_le_mul_of_nonneg_left hy C.2)
    have h2 : |a y| ≤ |a 0| + C * M₀ := by
      have := abs_sub_abs_le_abs_sub (a y) (a 0)
      linarith
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [abs_nonneg (a y), le_abs_self (a y), neg_abs_le (a y),
      abs_nonneg (a 0)]
  have hρ'int : ∀ δ : ℝ, 0 < δ → Integrable (deriv (traceRamp δ)) := fun δ hδ =>
    ((contDiff_traceRamp (δ := δ)).continuous_deriv (by simp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := δ / 2) (b := δ))
        fun t ht => by
          by_contra hn
          exact ht (deriv_traceRamp_eq_zero hδ hn))
  -- the pointwise estimate
  have hpt : ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ y : E d,
      |sliceAvg a f δ y - F (a y, y)| ≤ (closedBall (0 : E d) M₀).indicator (fun _ => ε) y := by
    intro ε hε
    obtain ⟨η, hη, hηF⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    refine ⟨min η 1, lt_min hη one_pos, fun δ hδ hδ₀ y => ?_⟩
    by_cases hy : ‖y‖ ≤ M₀
    · rw [indicator_of_mem (by simpa using hy)]
      have hρ := hρ'int δ hδ
      -- the slice average is the average of `F`
      have hT : sliceAvg a f δ y = ∫ t, F (a y + t, y) * deriv (traceRamp δ) t := by
        unfold sliceAvg sliceInt
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        by_cases ht : 0 < t
        · rw [hfF (a y + t, y) (by simpa using ht)]
        · have ht' : t ≤ 0 := not_lt.1 ht
          rw [deriv_traceRamp_eq_zero hδ (fun hm => by linarith [hm.1]), mul_zero, mul_zero]
      have hG : Integrable fun t => F (a y + t, y) * deriv (traceRamp δ) t := by
        have hco : ContinuousOn (fun t => F (a y + t, y) * deriv (traceRamp δ) t)
            (Icc (δ / 2) δ) := by
          refine ContinuousOn.mul ?_
            ((contDiff_traceRamp (δ := δ)).continuous_deriv (by simp)).continuousOn
          refine hF.comp (f := fun t : ℝ => ((a y + t, y) : ℝ × E d))
            (by fun_prop) (fun t ht => ?_)
          have : 0 < t := by linarith [ht.1]
          change a y ≤ a y + t
          linarith
        rw [← integrableOn_iff_integrable_of_support_subset (s := Icc (δ / 2) δ)]
        · exact hco.integrableOn_Icc
        · intro t ht
          by_contra hn
          exact ht (by simp only [deriv_traceRamp_eq_zero hδ hn, mul_zero])
      have hdiff : sliceAvg a f δ y - F (a y, y) =
          ∫ t, (F (a y + t, y) - F (a y, y)) * deriv (traceRamp δ) t := by
        simp_rw [sub_mul]
        rw [integral_sub hG (hρ.const_mul _), integral_const_mul, integral_deriv_traceRamp hδ,
          mul_one, hT]
      rw [hdiff, ← Real.norm_eq_abs]
      calc ‖∫ t, (F (a y + t, y) - F (a y, y)) * deriv (traceRamp δ) t‖
          ≤ ∫ t, ε * deriv (traceRamp δ) t := by
            refine norm_integral_le_of_norm_le (hρ.const_mul ε) (Eventually.of_forall fun t => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (deriv_traceRamp_nonneg hδ t)]
            by_cases ht : t ∈ Icc (δ / 2) δ
            · refine mul_le_mul_of_nonneg_right ?_ (deriv_traceRamp_nonneg hδ t)
              have hδ1 : δ < 1 := hδ₀.trans_le (min_le_right _ _)
              have hδη : δ < η := hδ₀.trans_le (min_le_left _ _)
              have ht0 : 0 ≤ t := by linarith [ht.1]
              have hp := hKmem y hy t ht0 (by linarith [ht.2])
              have hq := hKmem y hy 0 le_rfl zero_le_one
              have hdist : dist ((a y + t, y) : ℝ × E d) ((a y + 0, y) : ℝ × E d) < η := by
                rw [Prod.dist_eq, dist_self, Real.dist_eq]
                simp only [add_zero, add_sub_cancel_left]
                rw [abs_of_nonneg ht0, max_eq_left ht0]
                linarith [ht.2]
              have := hηF _ hp _ hq hdist
              rw [Real.dist_eq] at this
              simpa using this.le
            · rw [deriv_traceRamp_eq_zero hδ ht]; simp
        _ = ε := by rw [integral_const_mul, integral_deriv_traceRamp hδ, mul_one]
    · rw [indicator_of_notMem (by simpa using hy)]
      rw [h.sliceInt_eq_zero hM₀f _ (not_le.1 hy) |> fun e => show sliceAvg a f δ y = 0 from e,
        hFΓ0 y (not_le.1 hy)]
      simp
  -- the integral estimate
  set V : ℝ := volume.real (closedBall (0 : E d) M₀) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hint : ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∫ y, |sliceAvg a f δ y - F (a y, y)| ≤ ε * V := by
    intro ε hε
    obtain ⟨δ₀, hδ₀, hδ⟩ := hpt ε hε
    refine ⟨δ₀, hδ₀, fun δ hδ0 hδδ => ?_⟩
    have hT := h.integrable_sliceAvg hδ0
    calc ∫ y, |sliceAvg a f δ y - F (a y, y)|
        ≤ ∫ y, (closedBall (0 : E d) M₀).indicator (fun _ => ε) y :=
          integral_mono (hT.sub hFΓi).abs (((integrable_indicator_iff measurableSet_closedBall).2
            (integrableOn_const (measure_closedBall_lt_top.ne) ))) (fun y => hδ δ hδ0 hδδ y)
      _ = ε * V := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
  -- conclusion
  have hgF : Integrable fun y : E d => |g y - F (a y, y)| := (hg.1.sub hFΓi).abs
  have hzero : ∫ y, |g y - F (a y, y)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    set ε : ℝ := ε' / (2 * (V + 1)) with hε
    have hεpos : 0 < ε := by positivity
    obtain ⟨δ₀, hδ₀, hδ⟩ := hint ε hεpos
    have hI : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 δ₀ := Ioo_mem_nhdsGT hδ₀
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (δ < δ₀ ∧ 0 < δ) ∧ ∫ y, |sliceAvg a f δ y - g y| < ε' / 2 :=
      (hI.mono fun δ hδ => ⟨hδ.2, hδ.1⟩).and
        (hg.2.eventually (Iio_mem_nhds (half_pos hε')))
    obtain ⟨δ, ⟨⟨hδδ, hδ0⟩, hδg⟩⟩ := hev.exists
    have hT := h.integrable_sliceAvg hδ0
    have h1 : ∫ y, |g y - F (a y, y)| ≤
        (∫ y, |sliceAvg a f δ y - g y|) + ∫ y, |sliceAvg a f δ y - F (a y, y)| := by
      have e1 : Integrable (fun y => |sliceAvg a f δ y - g y|) := (hT.sub hg.1).abs
      have e2 : Integrable (fun y => |sliceAvg a f δ y - F (a y, y)|) := (hT.sub hFΓi).abs
      rw [← integral_add e1 e2]
      refine integral_mono hgF (e1.add e2) fun y => ?_
      have := abs_sub_le (g y) (sliceAvg a f δ y) (F (a y, y))
      rw [abs_sub_comm (g y) (sliceAvg a f δ y)] at this
      exact this
    have h2 := hδ δ hδ0 hδδ
    have h3 : ε * V ≤ ε' / 2 := by
      calc ε * V ≤ ε * (V + 1) := by nlinarith
        _ = ε' / 2 := by rw [hε]; field_simp
    linarith
  have h0 := (integral_eq_zero_iff_of_nonneg (fun y => abs_nonneg _) hgF).1
    (le_antisymm hzero (integral_nonneg fun y => abs_nonneg _))
  filter_upwards [h0] with y hy
  simpa [sub_eq_zero] using hy

end

end AnalysisBase.BoundedVariation
