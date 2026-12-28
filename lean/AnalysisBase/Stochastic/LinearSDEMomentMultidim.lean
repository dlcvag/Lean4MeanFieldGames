/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.MinkowskiIntegralTop
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim
import AnalysisBase.Stochastic.ElementaryApprox
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoContinuousVersion
import AnalysisBase.Stochastic.ItoIntegralProperties
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.ItoIntegrationByPartsDeterministic
import AnalysisBase.Stochastic.ItoProcess
import AnalysisBase.Stochastic.SDEEstimate
import AnalysisBase.TimeSpaces.CauchyLipschitz

/-! # Second moments of a linear system with additive noise

Groundwork for Øksendal, *Stochastic Differential Equations*, Section 6.3. The state of the
multidimensional linear filtering problem solves (6.3.1) `dX_t = F(t) X_t dt + C(t) dB_t`, with
matrices `F` and `C` that are bounded on bounded intervals. As in one dimension
(`AnalysisBase.Stochastic.IsContinuousItoProcess.memLp_two_of_linear`), its coordinates are square
integrable, with second moments bounded on bounded intervals, and continuous in `L²(P)`.

The proof follows the one-dimensional one, with norms in `L²(P)` in place of second moments. Let
`|F_ij|, |C_ij| ≤ M` on `[0, T]`, and let `K_i(s) = X_s^i - X_0^i - ∫_0^s ∑_j F_ij X^j dr` be the
noise part of the coordinate `X^i`. It is jointly measurable in `(s, ω)`, and for each `s ≤ T` it is
almost surely `∑_j ∫_0^s C_ij dB_j`, so `‖K_i(s)‖ ≤ m T^{1/2} M` by the Itô isometry for each `j`
and the triangle inequality. Along a continuous path, `ψ = ∑_i |X^i|` satisfies
`ψ(t) ≤ a(t) + n M ∫_0^t ψ` with `a = ∑_i (|X_0^i| + |K_i|)`, and Grönwall's inequality with the
forcing `a` gives `ψ(t) ≤ a(t) + n M e^{n M T} ∫_0^T a`. The norms `‖a(s)‖` are bounded on `[0, T]`,
so Minkowski's integral inequality bounds `‖ψ(t)‖`, and with it every `‖X_t^i‖`.

For `s ≤ u ≤ T`, almost surely `X_u^i - X_s^i = ∫_s^u ∑_j F_ij X^j dr + ∑_j ∫_s^u C_ij dB_j`. By
Minkowski's integral inequality the norm of the first term is at most a constant times `u - s`, and
so at most a constant times `(u - s)^{1/2}`, and by the Itô isometry that of the second is at most
`m M (u - s)^{1/2}`.

## Main results

In the namespace `AnalysisBase.Stochastic.IsItoProcessMultidim`:

* `memLp_two_of_linear`: `X_t^i ∈ L²(P)`, with `E[(X_t^i)²]` bounded on `[0, T]`.
* `memLp_uncurry_of_linear`: `X^i` is square integrable on `[0, T] × Ω`.
* `exists_eLpNorm_sub_le_of_linear`: `‖X_u^i - X_s^i‖_{L²(P)} ≤ K (u - s)^{1/2}` for `s ≤ u ≤ T`.
* `continuous_toLp_of_linear`: `t ↦ X_t^i` is continuous in `L²(P)`. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

/-! ### Grönwall's inequality with a forcing term -/

/-- **Grönwall's inequality with a nonnegative forcing term**: if `ψ` and `a` are integrable on
`[0, T]`, `a ≥ 0` there, and `ψ t ≤ a t + M ∫_0^t ψ` for `t ∈ [0, T]`, with `M ≥ 0`, then
`ψ t ≤ a t + M e^{M t} ∫_0^t a`. (The same as the private lemma
`le_add_mul_exp_mul_integral_of_le` of `AnalysisBase.Stochastic.LinearSDEMoment`.) -/
private lemma le_add_mul_exp_mul_integral_of_le_mdm {ψ a : ℝ → ℝ} {M T : ℝ} (hM : 0 ≤ M)
    (hψ : IntervalIntegrable ψ volume 0 T) (ha : IntervalIntegrable a volume 0 T)
    (ha0 : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (h : ∀ t ∈ Icc 0 T, ψ t ≤ a t + M * ∫ s in (0 : ℝ)..t, ψ s) :
    ∀ t ∈ Icc 0 T, ψ t ≤ a t + M * Real.exp (M * t) * ∫ s in (0 : ℝ)..t, a s := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hsub : ∀ t ∈ Icc 0 T, uIcc 0 t ⊆ uIcc 0 T := fun t ht ↦ by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  set I : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ψ s with hI
  have hIc : ContinuousOn I (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hψ left_mem_uIcc
    rwa [uIcc_of_le hT] at h
  have hIi : ∀ t ∈ Icc 0 T, IntervalIntegrable I volume 0 t := fun t ht ↦
    (hIc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hai : ∀ t ∈ Icc 0 T, IntervalIntegrable a volume 0 t := fun t ht ↦ ha.mono_set (hsub t ht)
  have hψi : ∀ t ∈ Icc 0 T, IntervalIntegrable ψ volume 0 t := fun t ht ↦ hψ.mono_set (hsub t ht)
  set A := ∫ s in (0 : ℝ)..t₀, a s with hA
  have hbound : ∀ t ∈ Icc 0 t₀, I t ≤ A + M * ∫ s in (0 : ℝ)..t, I s := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans ht₀.2⟩
    have hAt : ∫ s in (0 : ℝ)..t, a s ≤ A := by
      refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ (hai t₀ ht₀)
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
      exact ha0 s ⟨hs.1.le, hs.2.trans ht₀.2⟩
    calc I t = ∫ s in (0 : ℝ)..t, ψ s := rfl
      _ ≤ ∫ s in (0 : ℝ)..t, (a s + M * I s) := by
          refine intervalIntegral.integral_mono_on ht.1 (hψi t htT)
            ((hai t htT).add ((hIi t htT).const_mul M)) fun s hs ↦ ?_
          exact h s ⟨hs.1, hs.2.trans htT.2⟩
      _ = (∫ s in (0 : ℝ)..t, a s) + M * ∫ s in (0 : ℝ)..t, I s := by
          rw [intervalIntegral.integral_add (hai t htT) ((hIi t htT).const_mul M),
            intervalIntegral.integral_const_mul]
      _ ≤ A + M * ∫ s in (0 : ℝ)..t, I s := by linarith
  have hg := AnalysisBase.TimeSpaces.gronwall_integral_le hM
    (hIc.mono (Icc_subset_Icc_right ht₀.2)) hbound t₀ ⟨ht₀.1, le_rfl⟩
  rw [sub_zero] at hg
  calc ψ t₀ ≤ a t₀ + M * I t₀ := h t₀ ht₀
    _ ≤ a t₀ + M * (A * Real.exp (M * t₀)) := by gcongr
    _ = a t₀ + M * Real.exp (M * t₀) * A := by ring

/-- An integral against `timeVolume 0 t` is an interval integral over `[0, t] ⊆ ℝ`. (The same as
the private lemma `integral_timeVolume_eq_intervalIntegral` of
`AnalysisBase.Stochastic.LinearSDEMoment`.) -/
private lemma integral_timeVolume_eq_intervalIntegral_mdm (t : ℝ≥0) (g : ℝ≥0 → ℝ) :
    ∫ s, g s ∂(timeVolume 0 t) = ∫ r in (0 : ℝ)..t, g r.toNNReal := by
  have h := integral_timeVolume_eq_integral_Icc 0 t (fun r : ℝ ↦ g r.toNNReal)
  simp only [Real.toNNReal_coe, NNReal.coe_zero] at h
  rw [h, intervalIntegral.integral_of_le t.coe_nonneg, integral_Icc_eq_integral_Ioc]

/-- Almost every point for Lebesgue measure on `[a, b]` is in `[a, b]`. -/
private lemma ae_mem_Icc_timeVolume_mdm (a b : ℝ≥0) : ∀ᵐ r ∂(timeVolume a b), r ∈ Icc a b :=
  ae_restrict_mem measurableSet_Icc

/-- **Grönwall's inequality with a forcing term, on `[0, T] ⊆ ℝ≥0`**: if `ψ` is continuous, `a ≥ 0`
is measurable and bounded on `[0, T]`, and `ψ s ≤ a s + M ∫_0^s ψ` for `s ≤ T`, with `M ≥ 0`, then
`ψ t ≤ a t + M e^{M T} ∫_0^T a` for `t ≤ T`. -/
private lemma le_add_mul_integral_timeVolume_of_le_mdm {ψ a : ℝ≥0 → ℝ} {M L : ℝ} {T : ℝ≥0}
    (hM : 0 ≤ M) (hψ : Continuous ψ) (ha : Measurable a) (ha0 : ∀ s, 0 ≤ a s)
    (haL : ∀ s ≤ T, a s ≤ L)
    (h : ∀ s ≤ T, ψ s ≤ a s + M * ∫ r, ψ r ∂(timeVolume 0 s)) {t : ℝ≥0} (ht : t ≤ T) :
    ψ t ≤ a t + M * Real.exp (M * T) * ∫ s, a s ∂(timeVolume 0 T) := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
  have hψi : IntervalIntegrable (fun r : ℝ ↦ ψ r.toNNReal) volume 0 T :=
    (hψ.comp continuous_real_toNNReal).intervalIntegrable _ _
  have ham : Measurable fun r : ℝ ↦ a r.toNNReal := ha.comp measurable_real_toNNReal
  have hai : IntervalIntegrable (fun r : ℝ ↦ a r.toNNReal) volume 0 T := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (IntegrableOn.of_bound measure_Ioc_lt_top ham.aestronglyMeasurable L
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (ha0 _)]
    exact haL _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have hgr : ∀ r ∈ Icc (0 : ℝ) T,
      ψ r.toNNReal ≤ a r.toNNReal + M * ∫ q in (0 : ℝ)..r, ψ q.toNNReal := by
    intro r hr
    have hI := integral_timeVolume_eq_intervalIntegral_mdm r.toNNReal ψ
    rw [Real.coe_toNNReal r hr.1] at hI
    rw [← hI]
    exact h _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
  have hg := le_add_mul_exp_mul_integral_of_le_mdm (ψ := fun r ↦ ψ r.toNNReal)
    (a := fun r ↦ a r.toNNReal) hM hψi hai (fun r _ ↦ ha0 _) hgr t ⟨t.coe_nonneg, htT⟩
  rw [← integral_timeVolume_eq_intervalIntegral_mdm t a] at hg
  simp only [Real.toNNReal_coe] at hg
  have haT : Integrable a (timeVolume 0 T) := by
    refine Integrable.of_bound ha.aestronglyMeasurable L ?_
    filter_upwards [ae_mem_Icc_timeVolume_mdm 0 T] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (ha0 s)]
    exact haL s hs.2
  have hmono : ∫ s, a s ∂(timeVolume 0 t) ≤ ∫ s, a s ∂(timeVolume 0 T) :=
    integral_mono_measure (timeVolume_zero_mono ht) (ae_of_all _ ha0) haT
  have h0 : 0 ≤ ∫ s, a s ∂(timeVolume 0 t) := integral_nonneg ha0
  calc ψ t ≤ a t + M * Real.exp (M * t) * ∫ s, a s ∂(timeVolume 0 t) := hg
    _ ≤ a t + M * Real.exp (M * T) * ∫ s, a s ∂(timeVolume 0 T) := by gcongr

/-! ### The pathwise estimate -/

/-- **The pathwise estimate**: let `x_1, …, x_n` be continuous with
`x_i(s) = x_i(0) + ∫_0^s ∑_j f_ij x_j dr + k_i(s)` for `s ≤ T`, where `|f_ij| ≤ M` on `[0, T]` and
the `k_i` are measurable. Then `∑_i |x_i(t)| ≤ a(t) + n M e^{n M T} ∫_0^T a` for `t ≤ T`, with
`a = ∑_i (|x_i(0)| + |k_i|)`. -/
private lemma sum_abs_le_of_linear_mdm {n : ℕ} {x k : Fin n → ℝ≥0 → ℝ}
    {f : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ} {T : ℝ≥0} {M : ℝ} (hx : ∀ i, Continuous (x i))
    (hk : ∀ i, Measurable (k i)) (hM : 0 ≤ M) (hfM : ∀ s ≤ T, ∀ i j, |f s i j| ≤ M)
    (hxk : ∀ s ≤ T, ∀ i,
      x i s = x i 0 + ∫ r, ∑ j, f r i j * x j r ∂(timeVolume 0 s) + k i s)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∑ i, |x i t| ≤ ∑ i, (|x i 0| + |k i t|) +
      n * M * Real.exp (n * M * T) * ∫ s, ∑ i, (|x i 0| + |k i s|) ∂(timeVolume 0 T) := by
  -- `ψ = ∑ |x_i|` is continuous, and so bounded on `[0, T]`
  have hψc : Continuous fun s ↦ ∑ i, |x i s| :=
    continuous_finsetSum _ fun i _ ↦ continuous_abs.comp (hx i)
  have hψ0 : ∀ s, 0 ≤ ∑ i, |x i s| := fun s ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hψc.continuousOn
  have hψL : ∀ s ≤ T, ∑ i, |x i s| ≤ L := fun s hs ↦
    (Real.le_norm_self _).trans (hL s ⟨zero_le, hs⟩)
  have hxL : ∀ s ≤ T, ∀ i, |x i s| ≤ L := fun s hs i ↦
    (Finset.single_le_sum (f := fun i ↦ |x i s|) (fun i _ ↦ abs_nonneg _)
      (Finset.mem_univ i)).trans (hψL s hs)
  have hL0 : 0 ≤ L := (hψ0 0).trans (hψL 0 zero_le)
  have hψn : ∀ s ≤ T, ∀ᵐ r ∂(timeVolume 0 s), ‖∑ i, |x i r|‖ ≤ L := fun s hs ↦ by
    filter_upwards [ae_mem_Icc_timeVolume_mdm 0 s] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 r)]
    exact hψL r (hr.2.trans hs)
  -- the drift integral over `[0, s]` is at most `M ∫_0^s ψ`, and at most `M L T`
  have hdrift : ∀ s ≤ T, ∀ i, |∫ r, ∑ j, f r i j * x j r ∂(timeVolume 0 s)| ≤
      M * ∫ r, ∑ j, |x j r| ∂(timeVolume 0 s) := by
    intro s hs i
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((Integrable.of_bound hψc.aestronglyMeasurable L (hψn s hs)).const_mul M) ?_
    filter_upwards [ae_mem_Icc_timeVolume_mdm 0 s] with r hr
    calc ‖∑ j, f r i j * x j r‖ ≤ ∑ j, |f r i j * x j r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, M * |x j r| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hfM r (hr.2.trans hs) i j) (abs_nonneg _)
      _ = M * ∑ j, |x j r| := (Finset.mul_sum _ _ _).symm
  have hψI : ∀ s ≤ T, ∫ r, ∑ j, |x j r| ∂(timeVolume 0 s) ≤ L * T := by
    intro s hs
    have hvol : (timeVolume 0 s).real univ = s := by
      rw [measureReal_def, timeVolume_univ, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal s.coe_nonneg]
    have h := norm_integral_le_of_norm_le_const (hψn s hs)
    rw [hvol] at h
    exact ((Real.le_norm_self _).trans h).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) hL0)
  -- so each `k_i` is bounded on `[0, T]`
  have hkL : ∀ s ≤ T, ∀ i, |k i s| ≤ L + L + M * (L * T) := by
    intro s hs i
    obtain ⟨h1a, h1b⟩ := abs_le.1 (hxL s hs i)
    obtain ⟨h2a, h2b⟩ := abs_le.1 (hxL 0 zero_le i)
    obtain ⟨h3a, h3b⟩ := abs_le.1
      ((hdrift s hs i).trans (mul_le_mul_of_nonneg_left (hψI s hs) hM))
    have h := hxk s hs i
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine le_add_mul_integral_timeVolume_of_le_mdm (ψ := fun s ↦ ∑ i, |x i s|)
    (a := fun s ↦ ∑ i, (|x i 0| + |k i s|)) (M := n * M)
    (L := ∑ _i : Fin n, (L + (L + L + M * (L * T)))) (by positivity) hψc
    (Finset.measurable_fun_sum _ fun i _ ↦
      measurable_const.add (continuous_abs.measurable.comp (hk i)))
    (fun s ↦ Finset.sum_nonneg fun i _ ↦ by positivity)
    (fun s hs ↦ Finset.sum_le_sum fun i _ ↦ add_le_add (hxL 0 zero_le i) (hkL s hs i))
    (fun s hs ↦ ?_) ht
  calc ∑ i, |x i s|
      ≤ ∑ i, ((|x i 0| + |k i s|) + M * ∫ r, ∑ j, |x j r| ∂(timeVolume 0 s)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := hdrift s hs i
        rw [hxk s hs i]
        calc |x i 0 + ∫ r, ∑ j, f r i j * x j r ∂(timeVolume 0 s) + k i s|
            ≤ |x i 0| + |∫ r, ∑ j, f r i j * x j r ∂(timeVolume 0 s)| + |k i s| :=
              abs_add_three _ _ _
          _ ≤ (|x i 0| + |k i s|) + M * ∫ r, ∑ j, |x j r| ∂(timeVolume 0 s) := by linarith
    _ = ∑ i, (|x i 0| + |k i s|) + n * M * ∫ r, ∑ j, |x j r| ∂(timeVolume 0 s) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-- Lebesgue measure on `[a, c]` is the sum of Lebesgue measure on `[a, b]` and on `[b, c]`. (The
same as the private lemma `timeVolume_add_timeVolume_sc` of
`AnalysisBase.Stochastic.LinearFilteringStateContinuity`.) -/
private lemma timeVolume_add_timeVolume_mdm {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) :
    timeVolume a b + timeVolume b c = timeVolume a c := by
  have hb : Measure.comap ((↑) : ℝ≥0 → ℝ) volume {b} = 0 := by
    rw [measurableEmbedding_coe_nnreal'.comap_apply, Set.image_singleton]
    exact Real.volume_singleton
  simp only [timeVolume]
  rw [← Measure.restrict_union_add_inter _ measurableSet_Icc, Set.Icc_union_Icc_eq_Icc hab hbc,
    Set.Icc_inter_Icc_eq_singleton hab hbc, Measure.restrict_eq_zero.2 hb, add_zero]

/-! ### Norms in `L²(P)` -/

/-- The triangle inequality in `L²(P)` for a finite sum, written pointwise. -/
private lemma eLpNorm_fun_sum_le_mdm {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) 2 P ≤ ∑ i ∈ s, eLpNorm (f i) 2 P := by
  have h : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by
    funext ω
    rw [Finset.sum_apply]
  rw [h]
  exact eLpNorm_sum_le one_le_two

/-- **Minkowski's integral inequality on `[a, b]`**: for a jointly measurable `Y` with
`‖Y_r‖_{L²(P)} ≤ R` for `r ≤ b`, `‖∫_a^b Y_r dr‖_{L²(P)} ≤ (b - a) R`. -/
private lemma eLpNorm_integral_timeVolume_le_mdm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hY : Measurable (Function.uncurry Y)) {a b : ℝ≥0} {R : ℝ≥0∞}
    (hR : ∀ r ≤ b, eLpNorm (Y r) 2 P ≤ R) :
    eLpNorm (fun ω ↦ ∫ r, Y r ω ∂(timeVolume a b)) 2 P ≤ ENNReal.ofReal ((b : ℝ) - a) * R := by
  have hF : Measurable (Function.uncurry fun (ω : Ω) (r : ℝ≥0) ↦ ‖Y r ω‖ₑ) :=
    (hY.comp measurable_swap).enorm
  have hm : Measurable fun ω ↦ ∫ r, Y r ω ∂(timeVolume a b) :=
    (StronglyMeasurable.integral_prod_left (μ := timeVolume a b) (f := Y)
      hY.stronglyMeasurable).measurable
  calc eLpNorm (fun ω ↦ ∫ r, Y r ω ∂(timeVolume a b)) 2 P
      ≤ eLpNorm (fun ω ↦ ∫⁻ r, ‖Y r ω‖ₑ ∂(timeVolume a b)) 2 P :=
        eLpNorm_mono_enorm hm.aestronglyMeasurable fun ω ↦ by
          rw [enorm_eq_self]
          exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ r, eLpNorm (fun ω ↦ ‖Y r ω‖ₑ) 2 P ∂(timeVolume a b) :=
        AnalysisBase.Lp.eLpNorm_lintegral_le one_le_two hF
    _ ≤ ∫⁻ _, R ∂(timeVolume a b) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_mem_Icc_timeVolume_mdm a b] with r hr
        have hYr : Measurable (Y r) := hY.comp measurable_prodMk_left
        rw [eLpNorm_enorm _ hYr.aestronglyMeasurable]
        exact hR r hr.2
    _ = ENNReal.ofReal ((b : ℝ) - a) * R := by rw [lintegral_const, timeVolume_univ, mul_comm]

/-- `u - s ≤ T^{1/2} (u - s)^{1/2}` for `u ≤ T`, in `ℝ≥0∞`. -/
private lemma ofReal_sub_le_mul_rpow_mdm {s u T : ℝ≥0} (huT : u ≤ T) :
    ENNReal.ofReal ((u : ℝ) - s) ≤
      ENNReal.ofReal T ^ (2⁻¹ : ℝ) * ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) := by
  have h : (u : ℝ) - s ≤ T := (sub_le_self _ s.coe_nonneg).trans (NNReal.coe_le_coe.2 huT)
  calc ENNReal.ofReal ((u : ℝ) - s) =
        ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) * ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal T ^ (2⁻¹ : ℝ) * ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) := by
        gcongr

/-! ### Itô integrals of bounded deterministic functions -/

/-- A measurable `g` with `|g| ≤ M` on `[0, b]` has `‖g‖_{L²[a, b]} ≤ (b - a)^{1/2} M`. (Adapted
from the private lemma `eLpNorm_timeVolume_le_sc` of
`AnalysisBase.Stochastic.LinearFilteringStateContinuity`, which bounds `g` on `[a, b]` only.) -/
private lemma eLpNorm_timeVolume_le_mdm {g : ℝ≥0 → ℝ} (hg : Measurable g) {a b : ℝ≥0} {M : ℝ}
    (hgM : ∀ t ≤ b, |g t| ≤ M) :
    eLpNorm g 2 (timeVolume a b) ≤
      ENNReal.ofReal ((b : ℝ) - a) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M := by
  have hae : ∀ᵐ t ∂(timeVolume a b), ‖g t‖ ≤ M := by
    filter_upwards [ae_mem_Icc_timeVolume_mdm a b] with t ht
    rw [Real.norm_eq_abs]
    exact hgM t ht.2
  have h := eLpNorm_le_of_ae_bound (p := 2) hg.aestronglyMeasurable hae
  rwa [timeVolume_univ, ENNReal.toReal_ofNat] at h

/-- A measurable `g` that is bounded on `[0, b]`, as a process that doesn't depend on `ω`, is square
integrable on `[a, b] × Ω`. -/
private lemma memLp_uncurry_const_mdm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {g : ℝ≥0 → ℝ} (hg : Measurable g) {a b : ℝ≥0} {M : ℝ}
    (hgM : ∀ t ≤ b, |g t| ≤ M) :
    MemLp (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ g t) 2 ((timeVolume a b).prod P) := by
  have h : MemLp g 2 (timeVolume a b) := by
    refine MemLp.of_bound hg.aestronglyMeasurable M ?_
    filter_upwards [ae_mem_Icc_timeVolume_mdm a b] with t ht
    rw [Real.norm_eq_abs]
    exact hgM t ht.2
  exact h.comp_measurePreserving measurePreserving_fst

/-- **The Itô integral of a bounded deterministic function**: for a real Brownian motion `B` for
`ℱ` and a measurable `g` with `|g| ≤ M` on `[0, b]`, `‖∫_a^b g dB‖_{L²(P)} ≤ (b - a)^{1/2} M`, by
the Itô isometry. (Adapted from the private lemma `eLpNorm_itoIntegral_deterministic_sc` of
`AnalysisBase.Stochastic.LinearFilteringStateContinuity`.) -/
private lemma eLpNorm_itoIntegral_le_mdm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredPreBrownianReal B ℱ P) {g : ℝ≥0 → ℝ} (hg : Measurable g) {a b : ℝ≥0}
    {M : ℝ} (hgM : ∀ t ≤ b, |g t| ≤ M) :
    eLpNorm (itoIntegral B ℱ P a b (fun t _ ↦ g t)) 2 P ≤
      ENNReal.ofReal ((b : ℝ) - a) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M := by
  have hm : Measurable (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ g t) := hg.comp measurable_fst
  have ha : Adapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ g t) := fun _ ↦ measurable_const
  have hL : MemLp (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ g t) 2 ((timeVolume a b).prod P) :=
    memLp_uncurry_const_mdm hg hgM
  have hg2 : MemLp g 2 (timeVolume a b) :=
    (eLpNorm_timeVolume_le_mdm hg hgM).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_lt_top)
  have hI := Lp.memLp (itoIntegral B ℱ P a b (fun t _ ↦ g t))
  have hsq : eLpNorm (itoIntegral B ℱ P a b (fun t _ ↦ g t)) 2 P ^ 2 =
      eLpNorm g 2 (timeVolume a b) ^ 2 := by
    rw [eLpNorm_two_sq_eq_lintegral hI.aestronglyMeasurable,
      eLpNorm_two_sq_eq_lintegral hg.aestronglyMeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hI.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hg2.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
      integral_sq_itoIntegral hB hm ha hL]
    simp
  exact ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq.le).trans
    (eLpNorm_timeVolume_le_mdm hg hgM)

/-- **The noise of one coordinate**: for an `m`-dimensional Brownian motion `B` for `ℱ` and
measurable `c_1, …, c_m` with `|c_j| ≤ M` on `[0, b]`,
`‖∑_j ∫_a^b c_j dB_j‖_{L²(P)} ≤ m (b - a)^{1/2} M`. -/
private lemma eLpNorm_sum_itoIntegral_le_mdm {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hB : IsFilteredPreBrownianMotion B ℱ P) {c : Fin m → ℝ≥0 → ℝ}
    (hc : ∀ j, Measurable (c j)) {a b : ℝ≥0} {M : ℝ} (hcM : ∀ t ≤ b, ∀ j, |c j t| ≤ M) :
    eLpNorm (fun ω ↦ ∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P a b (fun t _ ↦ c j t) ω) 2 P ≤
      m * (ENNReal.ofReal ((b : ℝ) - a) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M) := by
  calc eLpNorm (fun ω ↦ ∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P a b (fun t _ ↦ c j t) ω) 2 P
      ≤ ∑ j, eLpNorm (itoIntegral (fun t ω ↦ B t ω j) ℱ P a b (fun t _ ↦ c j t)) 2 P :=
        eLpNorm_fun_sum_le_mdm _ _
    _ ≤ ∑ _j : Fin m, ENNReal.ofReal ((b : ℝ) - a) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M :=
        Finset.sum_le_sum fun j _ ↦ eLpNorm_itoIntegral_le_mdm
          (hB.isFilteredPreBrownianReal_coord j) (hc j) fun t ht ↦ hcM t ht j
    _ = m * (ENNReal.ofReal ((b : ℝ) - a) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Additivity over intervals for a bounded deterministic integrand**: almost surely
`∫_0^u g dB = ∫_0^s g dB + ∫_s^u g dB` for `s ≤ u`, with the integral (3.3.1) on `[0, s]` and
`[0, u]` and that of Definition 3.1.6 on `[s, u]`. -/
private lemma itoIntegralW_ae_eq_add_mdm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredPreBrownianReal B ℱ P) {g : ℝ≥0 → ℝ} (hg : Measurable g) {s u : ℝ≥0}
    (hsu : s ≤ u) {M : ℝ} (hgM : ∀ t ≤ u, |g t| ≤ M) :
    itoIntegralW B ℱ P 0 u (fun t _ ↦ g t) =ᵐ[P] fun ω ↦
      itoIntegralW B ℱ P 0 s (fun t _ ↦ g t) ω + itoIntegral B ℱ P s u (fun t _ ↦ g t) ω := by
  have hm : Measurable (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ g t) := hg.comp measurable_fst
  have ha : Adapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ g t) := fun _ ↦ measurable_const
  have hLu : MemLp (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ g t) 2 ((timeVolume 0 u).prod P) :=
    memLp_uncurry_const_mdm hg hgM
  have hLs : MemLp (Function.uncurry fun (t : ℝ≥0) (_ : Ω) ↦ g t) 2 ((timeVolume 0 s).prod P) :=
    memLp_uncurry_const_mdm hg fun t ht ↦ hgM t (ht.trans hsu)
  have hadd : itoIntegral B ℱ P 0 u (fun t _ ↦ g t) =
      itoIntegral B ℱ P 0 s (fun t _ ↦ g t) + itoIntegral B ℱ P s u (fun t _ ↦ g t) := by
    rcases (zero_le : (0 : ℝ≥0) ≤ s).lt_or_eq with hs0 | hs0
    · rcases hsu.lt_or_eq with hlt | rfl
      · exact itoIntegral_add_itoIntegral hB hs0 hlt hm ha hLu
      · rw [itoIntegral_self, add_zero]
    · rw [← hs0, itoIntegral_self, zero_add]
  have hadd' : (itoIntegral B ℱ P 0 u (fun t _ ↦ g t) : Ω → ℝ) =ᵐ[P]
      ⇑(itoIntegral B ℱ P 0 s (fun t _ ↦ g t)) + ⇑(itoIntegral B ℱ P s u (fun t _ ↦ g t)) := by
    rw [hadd]
    exact Lp.coeFn_add _ _
  filter_upwards [itoIntegralW_ae_eq_itoIntegral hB zero_le hm ha hLu,
    itoIntegralW_ae_eq_itoIntegral hB zero_le hm ha hLs, hadd'] with ω h1 h2 h3
  rw [h1, h2, h3, Pi.add_apply]

/-! ### The noise part -/

/-- **The noise part is jointly measurable**: for jointly measurable real processes `Y` and `D`
there is a jointly measurable `K` with `Y_s = Y_0 + ∫_0^s D dr + K_s` for all `s ≤ T` and all `ω`.
The time integral in `K` is taken over `[0, T]` against the indicator of `[0, s]`, as in the private
definition `noisePart` of `AnalysisBase.Stochastic.LinearSDEMoment`. -/
private lemma exists_measurable_noise_mdm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Y D : ℝ≥0 → Ω → ℝ} (hY : Measurable (Function.uncurry Y))
    (hD : Measurable (Function.uncurry D)) (T : ℝ≥0) :
    ∃ K : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry K) ∧
      ∀ s ≤ T, ∀ ω, Y s ω = Y 0 ω + ∫ r, D r ω ∂(timeVolume 0 s) + K s ω := by
  refine ⟨fun s ω ↦ Y s ω - Y 0 ω -
    ∫ r, (Icc 0 s).indicator (fun r ↦ D r ω) r ∂(timeVolume 0 T), ?_, fun s hs ω ↦ ?_⟩
  · have h0 : Measurable fun p : ℝ≥0 × Ω ↦ Y 0 p.2 :=
      hY.comp (measurable_const.prodMk measurable_snd)
    have hset : MeasurableSet {q : (ℝ≥0 × Ω) × ℝ≥0 | q.2 ≤ q.1.1} :=
      measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)
    have hfun : Measurable fun q : (ℝ≥0 × Ω) × ℝ≥0 ↦ D q.2 q.1.2 :=
      hD.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have hg : StronglyMeasurable (Function.uncurry fun (p : ℝ≥0 × Ω) (r : ℝ≥0) ↦
        (Icc 0 p.1).indicator (fun r ↦ D r p.2) r) := by
      refine Measurable.stronglyMeasurable ?_
      convert hfun.indicator hset using 1
      funext q
      simp only [Function.uncurry, Set.indicator_apply, Set.mem_Icc, zero_le, true_and,
        Set.mem_ofPred_eq]
    exact (hY.sub h0).sub (hg.integral_prod_right (ν := timeVolume 0 T)).measurable
  · beta_reduce
    rw [timeVolume_eq_restrict le_rfl hs, integral_indicator measurableSet_Icc]
    ring

/-! ### Norms of the coordinates in `L²(P)` -/

/-- The coordinates of a jointly measurable process in `ℝⁿ` are jointly measurable. -/
private lemma measurable_coord_mdm {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hXm : Measurable (Function.uncurry X))
    (i : Fin n) : Measurable (Function.uncurry fun t ω ↦ X t ω i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hXm

/-- The drift `∑_j F_ij X^j` of a coordinate is jointly measurable. -/
private lemma measurable_drift_mdm {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
    (hXm : Measurable (Function.uncurry X)) (hF : ∀ i j, Measurable fun t ↦ F t i j)
    (i : Fin n) : Measurable (Function.uncurry fun t ω ↦ ∑ j, F t i j * X t ω j) :=
  Finset.measurable_fun_sum _ fun j _ ↦
    ((hF i j).comp measurable_fst).mul (measurable_coord_mdm hXm j)

/-- The common bound of the entries of `F` and `C` on `[0, T]` can be taken nonnegative. (It need
not be when there are no entries.) -/
private lemma exists_nonneg_bound_mdm {n m : ℕ} {F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ}
    (hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, (∀ i j, |F t i j| ≤ M) ∧ ∀ i j, |C t i j| ≤ M)
    (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, (∀ i j, |F t i j| ≤ M) ∧ ∀ i j, |C t i j| ≤ M := by
  obtain ⟨M, hM⟩ := hbdd T
  exact ⟨|M|, abs_nonneg M, fun t ht ↦ ⟨fun i j ↦ ((hM t ht).1 i j).trans (le_abs_self M),
    fun i j ↦ ((hM t ht).2 i j).trans (le_abs_self M)⟩⟩

/-- **The norms `‖X_t^i‖_{L²(P)}` are bounded on `[0, T]`**, under the hypotheses of
`IsItoProcessMultidim.memLp_two_of_linear`. -/
private lemma exists_eLpNorm_le_of_linear_mdm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hX : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, F t i j * X t ω j) (fun i j t _ ↦ C t i j)
      B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hF : ∀ i j, Measurable fun t ↦ F t i j) (hC : ∀ i j, Measurable fun t ↦ C t i j)
    (hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, (∀ i j, |F t i j| ≤ M) ∧ ∀ i j, |C t i j| ≤ M)
    (hX0 : ∀ i, MemLp (fun ω ↦ X 0 ω i) 2 P) (T : ℝ≥0) :
    ∃ R : ℝ≥0∞, R ≠ ∞ ∧ ∀ t ≤ T, ∀ i, eLpNorm (fun ω ↦ X t ω i) 2 P ≤ R := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound_mdm hbdd T
  have hXi := measurable_coord_mdm hXm
  -- the noise parts `K_i`, jointly measurable in `(s, ω)`
  have hnoise : ∀ i, ∃ K : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry K) ∧ ∀ s ≤ T, ∀ ω,
      X s ω i = X 0 ω i + ∫ r, ∑ j, F r i j * X r ω j ∂(timeVolume 0 s) + K s ω := fun i ↦
    exists_measurable_noise_mdm (hXi i) (measurable_drift_mdm hXm hF i) T
  choose K hKm hK using hnoise
  -- `K_i(s)` is almost surely `∑_j ∫_0^s C_ij dB_j`
  set N : ℝ≥0∞ := m * (ENNReal.ofReal T ^ (2⁻¹ : ℝ) * ENNReal.ofReal M) with hN
  have hNtop : N ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hKb : ∀ s ≤ T, ∀ i, eLpNorm (K i s) 2 P ≤ N := by
    intro s hs i
    have hCs : ∀ t ≤ s, ∀ j, |C t i j| ≤ M := fun t ht j ↦ (hM t (ht.trans hs)).2 i j
    have hW : ∀ j, itoIntegralW (fun t ω ↦ B t ω j) ℱ P 0 s (fun t _ ↦ C t i j) =ᵐ[P]
        itoIntegral (fun t ω ↦ B t ω j) ℱ P 0 s (fun t _ ↦ C t i j) := fun j ↦
      itoIntegralW_ae_eq_itoIntegral (hB.isFilteredPreBrownianReal_coord j) zero_le
        ((hC i j).comp measurable_fst) (fun _ ↦ measurable_const)
        (memLp_uncurry_const_mdm (hC i j) fun t ht ↦ hCs t ht j)
    have hae : K i s =ᵐ[P] fun ω ↦
        ∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P 0 s (fun t _ ↦ C t i j) ω := by
      filter_upwards [hX.ae_eq i s, ae_all_iff.2 hW] with ω h1 h2
      have h3 := hK i s hs ω
      rw [← Finset.sum_congr rfl fun j _ ↦ h2 j]
      linarith
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_sum_itoIntegral_le_mdm hB (c := fun j t ↦ C t i j) (hC i) hCs).trans ?_
    rw [hN, NNReal.coe_zero, sub_zero]
    gcongr
  -- the forcing `a_s = ∑_i (|X_0^i| + |K_i(s)|)`
  have ham : Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦ ∑ i, (|X 0 ω i| + |K i s ω|)) :=
    Finset.measurable_fun_sum _ fun i _ ↦
      (continuous_abs.measurable.comp ((hXi i).comp (measurable_const.prodMk measurable_snd))).add
        (continuous_abs.measurable.comp (hKm i))
  set A : ℝ≥0∞ := ∑ i, (eLpNorm (fun ω ↦ X 0 ω i) 2 P + N)
  have hAtop : A ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ ↦
    ENNReal.add_ne_top.2 ⟨(hX0 i).eLpNorm_ne_top, hNtop⟩
  have hab : ∀ s ≤ T, eLpNorm (fun ω ↦ ∑ i, (|X 0 ω i| + |K i s ω|)) 2 P ≤ A := by
    intro s hs
    refine (eLpNorm_fun_sum_le_mdm _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hKs : Measurable (K i s) := (hKm i).comp measurable_prodMk_left
    calc eLpNorm (fun ω ↦ |X 0 ω i| + |K i s ω|) 2 P
        ≤ eLpNorm (fun ω ↦ ‖X 0 ω i‖) 2 P + eLpNorm (fun ω ↦ ‖K i s ω‖) 2 P :=
          eLpNorm_add_le one_le_two
      _ = eLpNorm (fun ω ↦ X 0 ω i) 2 P + eLpNorm (K i s) 2 P := by
          rw [eLpNorm_norm _ (hX0 i).aestronglyMeasurable,
            eLpNorm_norm _ hKs.aestronglyMeasurable]
      _ ≤ eLpNorm (fun ω ↦ X 0 ω i) 2 P + N := by
          gcongr
          exact hKb s hs i
  -- Minkowski's integral inequality, and the pathwise estimate along almost every path
  have hJ := eLpNorm_integral_timeVolume_le_mdm (a := 0) ham hab
  set c : ℝ := n * M * Real.exp (n * M * T)
  refine ⟨A + ‖c‖ₑ * (ENNReal.ofReal ((T : ℝ) - (0 : ℝ≥0)) * A), ?_, fun t ht i ↦ ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨hAtop, ENNReal.mul_ne_top enorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAtop)⟩
  have hXt : Measurable fun ω ↦ X t ω i := (hXi i).comp measurable_prodMk_left
  calc eLpNorm (fun ω ↦ X t ω i) 2 P
      ≤ eLpNorm ((fun ω ↦ ∑ i, (|X 0 ω i| + |K i t ω|)) +
          c • fun ω ↦ ∫ s, ∑ i, (|X 0 ω i| + |K i s ω|) ∂(timeVolume 0 T)) 2 P := by
        refine eLpNorm_mono_ae_real hXt.aestronglyMeasurable ?_
        filter_upwards [hXc] with ω hω
        have h := sum_abs_le_of_linear_mdm (x := fun i s ↦ X s ω i) (k := fun i s ↦ K i s ω)
          (f := F) (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω)
          (fun i ↦ (hKm i).comp measurable_prodMk_right) hM0 (fun s hs ↦ (hM s hs).1)
          (fun s hs i ↦ hK i s hs ω) ht
        exact (Finset.single_le_sum (f := fun i ↦ |X t ω i|) (fun i _ ↦ abs_nonneg _)
          (Finset.mem_univ i)).trans h
    _ ≤ eLpNorm (fun ω ↦ ∑ i, (|X 0 ω i| + |K i t ω|)) 2 P +
          eLpNorm (c • fun ω ↦ ∫ s, ∑ i, (|X 0 ω i| + |K i s ω|) ∂(timeVolume 0 T)) 2 P :=
        eLpNorm_add_le one_le_two
    _ ≤ A + ‖c‖ₑ * (ENNReal.ofReal ((T : ℝ) - (0 : ℝ≥0)) * A) := by
        refine add_le_add (hab t ht) (eLpNorm_const_smul_le.trans ?_)
        gcongr

/-! ### The four statements -/

/-- **Second moments of a linear system with additive noise** (groundwork for Øksendal,
Theorem 6.3.1): let `X` be an `n`-dimensional Itô process `dX_t = F(t) X_t dt + C(t) dB_t`, jointly
measurable and with almost every path continuous, for an `m`-dimensional Brownian motion `B` for
`ℱ`, with the entries of `F` and `C` measurable and bounded on bounded intervals, and
`X_0 ∈ L²(P)`. Then on each interval `[0, T]`, every coordinate `X_t^i` is in `L²(P)` and
`E[(X_t^i)²]` is bounded. -/
theorem IsItoProcessMultidim.memLp_two_of_linear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hX : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, F t i j * X t ω j) (fun i j t _ ↦ C t i j)
      B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hF : ∀ i j, Measurable fun t ↦ F t i j) (hC : ∀ i j, Measurable fun t ↦ C t i j)
    (hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, (∀ i j, |F t i j| ≤ M) ∧ ∀ i j, |C t i j| ≤ M)
    (hX0 : ∀ i, MemLp (fun ω ↦ X 0 ω i) 2 P) (T : ℝ≥0) :
    ∃ R : ℝ, ∀ t ≤ T, ∀ i, MemLp (fun ω ↦ X t ω i) 2 P ∧ ∫ ω, X t ω i ^ 2 ∂P ≤ R := by
  obtain ⟨R, hR, hle⟩ := exists_eLpNorm_le_of_linear_mdm hB hX hXm hXc hF hC hbdd hX0 T
  refine ⟨(R ^ 2).toReal, fun t ht i ↦ ?_⟩
  have hL : MemLp (fun ω ↦ X t ω i) 2 P := (hle t ht i).trans_lt hR.lt_top
  refine ⟨hL, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg _)
    (hL.aestronglyMeasurable.pow 2), ← eLpNorm_two_sq_eq_lintegral hL.aestronglyMeasurable]
  exact ENNReal.toReal_mono (ENNReal.pow_ne_top hR) (pow_le_pow_left' (hle t ht i) 2)

/-- **A linear system with additive noise is square integrable on `[0, T] × Ω`**: under the
hypotheses of `IsItoProcessMultidim.memLp_two_of_linear`, each `(t, ω) ↦ X_t^i(ω)` is in `L²` for
the product of Lebesgue measure on `[0, T]` and `P`. -/
theorem IsItoProcessMultidim.memLp_uncurry_of_linear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hX : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, F t i j * X t ω j) (fun i j t _ ↦ C t i j)
      B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hF : ∀ i j, Measurable fun t ↦ F t i j) (hC : ∀ i j, Measurable fun t ↦ C t i j)
    (hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, (∀ i j, |F t i j| ≤ M) ∧ ∀ i j, |C t i j| ≤ M)
    (hX0 : ∀ i, MemLp (fun ω ↦ X 0 ω i) 2 P) (T : ℝ≥0) (i : Fin n) :
    MemLp (Function.uncurry fun t ω ↦ X t ω i) 2 ((timeVolume 0 T).prod P) := by
  obtain ⟨R, hR, hle⟩ := exists_eLpNorm_le_of_linear_mdm hB hX hXm hXc hF hC hbdd hX0 T
  have hm := measurable_coord_mdm hXm i
  have hsq : eLpNorm (Function.uncurry fun t ω ↦ X t ω i) 2 ((timeVolume 0 T).prod P) ^ 2 ≤
      R ^ 2 * timeVolume 0 T univ := by
    rw [eLpNorm_two_sq_eq_lintegral hm.aestronglyMeasurable,
      lintegral_prod _ (hm.pow_const 2).ennreal_ofReal.aemeasurable, ← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_Icc_timeVolume_mdm 0 T] with s hs
    have hXs : Measurable fun ω ↦ X s ω i := hm.comp measurable_prodMk_left
    exact (eLpNorm_two_sq_eq_lintegral hXs.aestronglyMeasurable).symm.trans_le
      (pow_le_pow_left' (hle s hs.2 i) 2)
  have hlt := hsq.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hR.lt_top) (measure_lt_top (timeVolume 0 T) univ))
  exact (ENNReal.pow_lt_top_iff.1 hlt).resolve_right two_ne_zero

/-- **The increments of a linear system in `L²(P)`**: under the hypotheses of
`IsItoProcessMultidim.memLp_two_of_linear`, for every `T` there is a finite constant `K` with
`‖X_u^i - X_s^i‖_{L²(P)} ≤ K (u - s)^{1/2}` for `s ≤ u ≤ T` and every `i`. -/
theorem IsItoProcessMultidim.exists_eLpNorm_sub_le_of_linear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hX : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, F t i j * X t ω j) (fun i j t _ ↦ C t i j)
      B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hF : ∀ i j, Measurable fun t ↦ F t i j) (hC : ∀ i j, Measurable fun t ↦ C t i j)
    (hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, (∀ i j, |F t i j| ≤ M) ∧ ∀ i j, |C t i j| ≤ M)
    (hX0 : ∀ i, MemLp (fun ω ↦ X 0 ω i) 2 P) (T : ℝ≥0) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ s u : ℝ≥0, s ≤ u → u ≤ T → ∀ i,
      eLpNorm (fun ω ↦ X u ω i - X s ω i) 2 P ≤ K * ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound_mdm hbdd T
  obtain ⟨R, hR, hle⟩ := exists_eLpNorm_le_of_linear_mdm hB hX hXm hXc hF hC hbdd hX0 T
  have hDm := measurable_drift_mdm hXm hF
  -- the drift of each coordinate is bounded in `L²(P)` on `[0, T]`
  set D : ℝ≥0∞ := n * (ENNReal.ofReal M * R)
  have hDb : ∀ r ≤ T, ∀ i, eLpNorm (fun ω ↦ ∑ j, F r i j * X r ω j) 2 P ≤ D := by
    intro r hr i
    calc eLpNorm (fun ω ↦ ∑ j, F r i j * X r ω j) 2 P
        ≤ ∑ j, eLpNorm (fun ω ↦ F r i j * X r ω j) 2 P := eLpNorm_fun_sum_le_mdm _ _
      _ ≤ ∑ _j : Fin n, ENNReal.ofReal M * R := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : eLpNorm (fun ω ↦ F r i j * X r ω j) 2 P ≤
              ‖F r i j‖ₑ * eLpNorm (fun ω ↦ X r ω j) 2 P :=
            eLpNorm_const_smul_le (c := F r i j) (f := fun ω ↦ X r ω j)
          refine h1.trans (mul_le_mul' ?_ (hle r hr j))
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal ((hM r hr).1 i j)
      _ = D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨ENNReal.ofReal T ^ (2⁻¹ : ℝ) * D + m * ENNReal.ofReal M, ?_, fun s u hsu huT i ↦ ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) ?_,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) ENNReal.ofReal_ne_top⟩
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR)
  have hCu : ∀ t ≤ u, ∀ j, |C t i j| ≤ M := fun t ht j ↦ (hM t (ht.trans huT)).2 i j
  -- almost surely, `X_u^i - X_s^i = ∫_s^u ∑_j F_ij X^j dr + ∑_j ∫_s^u C_ij dB_j`
  have hdecomp : (fun ω ↦ X u ω i - X s ω i) =ᵐ[P]
      (fun ω ↦ ∫ r, ∑ j, F r i j * X r ω j ∂(timeVolume s u)) +
        fun ω ↦ ∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P s u (fun t _ ↦ C t i j) ω := by
    filter_upwards [hX.ae_eq i u, hX.ae_eq i s, hX.ae_lintegral_drift_lt_top i,
      ae_all_iff.2 fun j ↦ itoIntegralW_ae_eq_add_mdm (hB.isFilteredPreBrownianReal_coord j)
        (hC i j) hsu fun t ht ↦ hCu t ht j] with ω h1 h2 h3 h4
    have hint : Integrable (fun r ↦ ∑ j, F r i j * X r ω j) (timeVolume 0 s + timeVolume s u) := by
      rw [timeVolume_add_timeVolume_mdm zero_le hsu]
      exact ⟨((hDm i).comp measurable_prodMk_right).aestronglyMeasurable, h3 u⟩
    have hsplit : ∫ r, ∑ j, F r i j * X r ω j ∂(timeVolume 0 u) =
        ∫ r, ∑ j, F r i j * X r ω j ∂(timeVolume 0 s) +
          ∫ r, ∑ j, F r i j * X r ω j ∂(timeVolume s u) := by
      rw [← timeVolume_add_timeVolume_mdm zero_le hsu]
      exact integral_add_measure (integrable_add_measure.1 hint).1
        (integrable_add_measure.1 hint).2
    rw [Pi.add_apply, h1, h2, hsplit, Finset.sum_congr rfl fun j _ ↦ h4 j,
      Finset.sum_add_distrib]
    ring
  calc eLpNorm (fun ω ↦ X u ω i - X s ω i) 2 P
      = eLpNorm ((fun ω ↦ ∫ r, ∑ j, F r i j * X r ω j ∂(timeVolume s u)) +
          fun ω ↦ ∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P s u (fun t _ ↦ C t i j) ω) 2 P :=
        eLpNorm_congr_ae hdecomp
    _ ≤ eLpNorm (fun ω ↦ ∫ r, ∑ j, F r i j * X r ω j ∂(timeVolume s u)) 2 P +
          eLpNorm (fun ω ↦ ∑ j,
            itoIntegral (fun t ω ↦ B t ω j) ℱ P s u (fun t _ ↦ C t i j) ω) 2 P :=
        eLpNorm_add_le one_le_two
    _ ≤ ENNReal.ofReal ((u : ℝ) - s) * D +
          m * (ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M) :=
        add_le_add (eLpNorm_integral_timeVolume_le_mdm (hDm i) fun r hr ↦ hDb r (hr.trans huT) i)
          (eLpNorm_sum_itoIntegral_le_mdm hB (c := fun j t ↦ C t i j) (hC i) hCu)
    _ ≤ ENNReal.ofReal T ^ (2⁻¹ : ℝ) * ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) * D +
          m * (ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) * ENNReal.ofReal M) := by
        gcongr
        exact ofReal_sub_le_mul_rpow_mdm huT
    _ = (ENNReal.ofReal T ^ (2⁻¹ : ℝ) * D + m * ENNReal.ofReal M) *
          ENNReal.ofReal ((u : ℝ) - s) ^ (2⁻¹ : ℝ) := by ring

/-- **A linear system with additive noise is continuous in `L²(P)`**: under the hypotheses of
`IsItoProcessMultidim.memLp_two_of_linear`, `t ↦ X_t^i` is continuous from `ℝ≥0` to `L²(P)`. -/
theorem IsItoProcessMultidim.continuous_toLp_of_linear {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {F : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ≥0 → Matrix (Fin n) (Fin m) ℝ} {ℱ : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hX : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, F t i j * X t ω j) (fun i j t _ ↦ C t i j)
      B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hF : ∀ i j, Measurable fun t ↦ F t i j) (hC : ∀ i j, Measurable fun t ↦ C t i j)
    (hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, (∀ i j, |F t i j| ≤ M) ∧ ∀ i j, |C t i j| ≤ M)
    (hX0 : ∀ i, MemLp (fun ω ↦ X 0 ω i) 2 P) (i : Fin n)
    (hXt : ∀ t, MemLp (fun ω ↦ X t ω i) 2 P) :
    Continuous fun t ↦ (hXt t).toLp (fun ω ↦ X t ω i) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨K, hK, hle⟩ :=
    hX.exists_eLpNorm_sub_le_of_linear hB hXm hXc hF hC hbdd hX0 (s₀ + 1)
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have hbound : ∀ u ≤ s₀ + 1, edist ((hXt u).toLp (fun ω ↦ X u ω i))
      ((hXt s₀).toLp (fun ω ↦ X s₀ ω i)) ≤
        K * ENNReal.ofReal |(u : ℝ) - s₀| ^ (2⁻¹ : ℝ) := by
    intro u hu
    rw [Lp.edist_toLp_toLp]
    rcases le_total s₀ u with hsu | hus
    · rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsu))]
      exact hle s₀ u hsu hu i
    · rw [eLpNorm_sub_comm, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hus)), neg_sub]
      exact hle u s₀ hus le_self_add i
  have h1 : Filter.Tendsto (fun u : ℝ≥0 ↦ |(u : ℝ) - s₀|) (𝓝 s₀) (𝓝 0) := by
    have := ((NNReal.continuous_coe.tendsto s₀).sub_const (s₀ : ℝ)).abs
    simpa using this
  have h2 : Filter.Tendsto (fun u : ℝ≥0 ↦ ENNReal.ofReal |(u : ℝ) - s₀| ^ (2⁻¹ : ℝ)) (𝓝 s₀)
      (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := 2⁻¹)).tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto _).comp h1)
    rwa [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at this
  have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr hK)
  rw [mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_le_nhds (lt_add_one s₀)] with u hu
  exact hbound u hu

end AnalysisBase.Stochastic
