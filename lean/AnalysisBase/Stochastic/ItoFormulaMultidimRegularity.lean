/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim
import AnalysisBase.Stochastic.ItoIsometry

/-!
# Regularity of `g(t, X_t)` for the general Itô formula (Øksendal, Theorem 4.2.1)

Groundwork for Øksendal's Theorem 4.2.1, the `n`-dimensional analogue of
`ItoFormulaRegularity`. Let `X` be an `n`-dimensional Itô process with continuous paths, and let
the coefficients `G₀`, `G₁ i`, `G₂ i j` be continuous on `[0, ∞) × ℝⁿ`. Then the integrands
`∑ i, G₁ i (t, X_t) v_il` and the drift
`G₀ (t, X_t) + ∑ i, G₁ i (t, X_t) u_i + ½ ∑ i j, G₂ i j (t, X_t) ∑ l, v_il v_jl`
of the general Itô formula have the regularity that `IsItoProcessMultidim` asks for: joint
measurability, adaptedness, the integrability (4.1.4) of the squared integrands and (4.1.5) of the
drift. The bounds are path-wise: along a continuous path, a coefficient continuous on
`[0, ∞) × ℝⁿ` is bounded on each `[0, T]`.

## Main results

* `AnalysisBase.Stochastic.measurable_uncurry_comp_of_continuousOn_multidim`,
  `AnalysisBase.Stochastic.adapted_comp_of_continuousOn_multidim`: `G(t, X_t)` is jointly
  measurable and adapted.
* `AnalysisBase.Stochastic.sum_mul_mem_itoClassW_multidim`: `∑ i, G i (t, X_t) w_i ∈ W(0, T)`.
* `AnalysisBase.Stochastic.measurable_drift_comp_multidim`,
  `AnalysisBase.Stochastic.adapted_drift_comp_multidim`,
  `AnalysisBase.Stochastic.ae_lintegral_drift_comp_multidim_lt_top`: the regularity of the new
  drift.
* `AnalysisBase.Stochastic.isItoProcessMultidim_comp_of_ae_eq`: assembly into
  `IsItoProcessMultidim`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : Fin n → ℝ≥0 → Ω → ℝ}
  {v : Fin n → Fin m → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}

private lemma continuous_clamp_multidim
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ)) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ G (max p.1 0) p.2 :=
  hG.comp_continuous
    (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (max p.1 0, p.2))
    fun p ↦ ⟨Set.mem_Ici.2 (le_max_right _ _), Set.mem_univ _⟩

private lemma clamp_eq_multidim (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    G (max (t : ℝ) 0) x = G t x := by
  rw [max_eq_left (NNReal.coe_nonneg t)]

/-- If `G` is continuous on `[0, ∞) × ℝⁿ` and `X` is jointly measurable, then
`(t, ω) ↦ G t (X t ω)` is jointly measurable. -/
theorem measurable_uncurry_comp_of_continuousOn_multidim
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ))
    (hXm : Measurable (Function.uncurry X)) :
    Measurable (Function.uncurry fun (t : ℝ≥0) ω ↦ G t (X t ω)) := by
  have h : Measurable fun p : ℝ≥0 × Ω ↦ ((p.1 : ℝ), X p.1 p.2) :=
    (measurable_coe_nnreal_real.comp measurable_fst).prodMk hXm
  have hm : Measurable fun p : ℝ≥0 × Ω ↦ G (max (p.1 : ℝ) 0) (X p.1 p.2) :=
    (continuous_clamp_multidim hG).measurable.comp h
  have e : (fun p : ℝ≥0 × Ω ↦ G (max (p.1 : ℝ) 0) (X p.1 p.2)) =
      Function.uncurry fun (t : ℝ≥0) ω ↦ G t (X t ω) :=
    funext fun p ↦ clamp_eq_multidim _ _
  rw [← e]
  exact hm

/-- If `G` is continuous on `[0, ∞) × ℝⁿ` and `X` is adapted, then so is `t ↦ G t (X t)`. -/
theorem adapted_comp_of_continuousOn_multidim
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ))
    (hXa : Adapted ℱ X) : Adapted ℱ fun (t : ℝ≥0) ω ↦ G t (X t ω) := fun t ↦ by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ G t x := by
    have := (continuous_clamp_multidim hG).comp (Continuous.prodMk_right (t : ℝ))
    simpa [Function.comp_def, clamp_eq_multidim] using this
  exact hc.measurable.comp (hXa t)

/-- Along a continuous path `x`, `s ↦ G s (x s)` is continuous. -/
private lemma continuous_comp_path_multidim
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ))
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) :
    Continuous fun s : ℝ≥0 ↦ G s (x s) := by
  have := (continuous_clamp_multidim hG).comp (NNReal.continuous_coe.prodMk hx)
  simpa [Function.comp_def, clamp_eq_multidim] using this

/-- A path-wise bound: along a continuous path `x`, `G s (x s)` is bounded for `s ≤ T`. -/
private lemma exists_bound_comp_multidim
    (hG : ContinuousOn (Function.uncurry G) (Set.Ici 0 ×ˢ Set.univ))
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} (hx : Continuous x) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, s ≤ T → ‖G s (x s)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (continuous_comp_path_multidim hG hx).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs ↦
    (hC s ⟨bot_le, hs⟩).trans (le_max_left _ _)⟩

/-- For a measurable real function of time, `∫⁻ f² < ∞` gives `f ∈ L²`. -/
private lemma memLp_two_of_lintegral_sq_lt_top {μ : Measure ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : Measurable f) (h : ∫⁻ s, ENNReal.ofReal (f s ^ 2) ∂μ < ∞) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    ⟨(hf.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦ sq_nonneg (f s))).2 h⟩

/-- For `f ∈ L²`, `∫⁻ f² < ∞`. -/
private lemma lintegral_sq_lt_top_of_memLp {μ : Measure ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : MemLp f 2 μ) : ∫⁻ s, ENNReal.ofReal (f s ^ 2) ∂μ < ∞ :=
  (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s ↦ sq_nonneg (f s))).1
    hf.integrable_sq.hasFiniteIntegral

/-- **`∑ i, G_i(t, X_t) w_i ∈ W(0, T)`**: for integrands `w_i` in the class `W(0, T)` of
Definition 3.3.2 and coefficients `G_i` continuous on `[0, ∞) × ℝⁿ`, the sum
`∑ i, G_i(t, X_t) w_i(t)` is in `W(0, T)`. -/
theorem sum_mul_mem_itoClassW_multidim {ι : Type*} [Fintype ι]
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {G : ι → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ∀ i, ContinuousOn (Function.uncurry (G i)) (Set.Ici 0 ×ˢ Set.univ))
    {w : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hw : ∀ i, w i ∈ itoClassW ℱ P 0 T) :
    (fun (t : ℝ≥0) ω ↦ ∑ i, G i t (X t ω) * w i t ω) ∈ itoClassW ℱ P 0 T := by
  refine ⟨?_, fun t ↦ ?_, ?_⟩
  · exact Finset.measurable_sum _ fun i _ ↦
      (measurable_uncurry_comp_of_continuousOn_multidim (hG i) hXm).mul (hw i).1
  · exact Finset.measurable_sum _ fun i _ ↦
      (adapted_comp_of_continuousOn_multidim (hG i) hXa t).mul ((hw i).2.1 t)
  · have hall : ∀ᵐ ω ∂P, ∀ i, ∫⁻ s, ENNReal.ofReal (w i s ω ^ 2) ∂(timeVolume 0 T) < ∞ :=
      ae_all_iff.2 fun i ↦ (hw i).2.2
    filter_upwards [hXc, hall] with ω hω hwω
    have hae : ∀ᵐ s ∂(timeVolume 0 T), s ∈ Set.Icc (0 : ℝ≥0) T :=
      ae_restrict_mem measurableSet_Icc
    refine lintegral_sq_lt_top_of_memLp (memLp_finsetSum _ fun i _ ↦ ?_)
    obtain ⟨C, -, hC⟩ := exists_bound_comp_multidim (hG i) hω T
    have hwm : Measurable fun s ↦ w i s ω := Measurable.of_uncurry_right (hw i).1
    refine (memLp_two_of_lintegral_sq_lt_top hwm (hwω i)).of_le_mul (c := C)
      ((continuous_comp_path_multidim (hG i) hω).measurable.mul hwm).aestronglyMeasurable
      (hae.mono fun s hs ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC s hs.2) (norm_nonneg _)

variable {G₀ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {G₁ : Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {G₂ : Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Measurability of the new drift of the general Itô formula. -/
theorem measurable_drift_comp_multidim
    (hX : IsItoProcessMultidim X u v B ℱ P) (hXm : Measurable (Function.uncurry X))
    (hG₀ : ContinuousOn (Function.uncurry G₀) (Set.Ici 0 ×ˢ Set.univ))
    (hG₁ : ∀ i, ContinuousOn (Function.uncurry (G₁ i)) (Set.Ici 0 ×ˢ Set.univ))
    (hG₂ : ∀ i j, ContinuousOn (Function.uncurry (G₂ i j)) (Set.Ici 0 ×ˢ Set.univ)) :
    Measurable (Function.uncurry fun (t : ℝ≥0) ω ↦
      G₀ t (X t ω) + ∑ i, G₁ i t (X t ω) * u i t ω +
        (∑ i, ∑ j, G₂ i j t (X t ω) * ∑ l, v i l t ω * v j l t ω) / 2) :=
  ((measurable_uncurry_comp_of_continuousOn_multidim hG₀ hXm).add
    (Finset.measurable_sum _ fun i _ ↦
      (measurable_uncurry_comp_of_continuousOn_multidim (hG₁ i) hXm).mul
        (hX.measurable_drift i))).add
    ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_uncurry_comp_of_continuousOn_multidim (hG₂ i j) hXm).mul
        (Finset.measurable_sum _ fun l _ ↦
          (hX.mem_itoClassW i l 0).1.mul (hX.mem_itoClassW j l 0).1)).div_const 2)

/-- Adaptedness of the new drift of the general Itô formula. -/
theorem adapted_drift_comp_multidim
    (hX : IsItoProcessMultidim X u v B ℱ P) (hXa : Adapted ℱ X)
    (hG₀ : ContinuousOn (Function.uncurry G₀) (Set.Ici 0 ×ˢ Set.univ))
    (hG₁ : ∀ i, ContinuousOn (Function.uncurry (G₁ i)) (Set.Ici 0 ×ˢ Set.univ))
    (hG₂ : ∀ i j, ContinuousOn (Function.uncurry (G₂ i j)) (Set.Ici 0 ×ˢ Set.univ)) :
    Adapted ℱ fun (t : ℝ≥0) ω ↦
      G₀ t (X t ω) + ∑ i, G₁ i t (X t ω) * u i t ω +
        (∑ i, ∑ j, G₂ i j t (X t ω) * ∑ l, v i l t ω * v j l t ω) / 2 := fun t ↦
  ((adapted_comp_of_continuousOn_multidim hG₀ hXa t).add
    (Finset.measurable_sum _ fun i _ ↦
      (adapted_comp_of_continuousOn_multidim (hG₁ i) hXa t).mul (hX.adapted_drift i t))).add
    ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (adapted_comp_of_continuousOn_multidim (hG₂ i j) hXa t).mul
        (Finset.measurable_sum _ fun l _ ↦
          ((hX.mem_itoClassW i l 0).2.1 t).mul ((hX.mem_itoClassW j l 0).2.1 t))).div_const 2)

/-- **(4.1.5) for the new drift**: almost surely, for all `t`,
`∫_0^t |G₀ + ∑ i, G₁ i u_i + ½ ∑ i j, G₂ i j ∑ l, v_il v_jl| ds < ∞`, the coefficients taken at
`(s, X_s)`. -/
theorem ae_lintegral_drift_comp_multidim_lt_top
    (hX : IsItoProcessMultidim X u v B ℱ P) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hG₀ : ContinuousOn (Function.uncurry G₀) (Set.Ici 0 ×ˢ Set.univ))
    (hG₁ : ∀ i, ContinuousOn (Function.uncurry (G₁ i)) (Set.Ici 0 ×ˢ Set.univ))
    (hG₂ : ∀ i j, ContinuousOn (Function.uncurry (G₂ i j)) (Set.Ici 0 ×ˢ Set.univ)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s,
      ‖G₀ s (X s ω) + ∑ i, G₁ i s (X s ω) * u i s ω +
        (∑ i, ∑ j, G₂ i j s (X s ω) * ∑ l, v i l s ω * v j l s ω) / 2‖ₑ
        ∂(timeVolume 0 t) < ∞ := by
  have hv : ∀ᵐ ω ∂P, ∀ (i : Fin n) (l : Fin m) (N : ℕ),
      ∫⁻ s, ENNReal.ofReal (v i l s ω ^ 2) ∂(timeVolume 0 N) < ∞ :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun l ↦ ae_all_iff.2 fun N ↦
      (hX.mem_itoClassW i l N).2.2
  have hu : ∀ᵐ ω ∂P, ∀ i, ∀ t : ℝ≥0, ∫⁻ s, ‖u i s ω‖ₑ ∂(timeVolume 0 t) < ∞ :=
    ae_all_iff.2 hX.ae_lintegral_drift_lt_top
  filter_upwards [hv, hu, hXc] with ω hvω huω hω t
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hae : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc (0 : ℝ≥0) t :=
    ae_restrict_mem measurableSet_Icc
  have hmono : timeVolume 0 t ≤ timeVolume 0 (N : ℝ≥0) :=
    Measure.restrict_mono (Set.Icc_subset_Icc le_rfl hN) le_rfl
  have hvL2 : ∀ i l, MemLp (fun s ↦ v i l s ω) 2 (timeVolume 0 t) := fun i l ↦
    memLp_two_of_lintegral_sq_lt_top (Measurable.of_uncurry_right (hX.mem_itoClassW i l 0).1)
      ((lintegral_mono' hmono le_rfl).trans_lt (hvω i l N))
  have hbdd : ∀ {H : ℝ → EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn (Function.uncurry H) (Set.Ici 0 ×ˢ Set.univ) → ∀ {f : ℝ≥0 → ℝ},
      Integrable f (timeVolume 0 t) →
      Integrable (fun s : ℝ≥0 ↦ H s (X s ω) * f s) (timeVolume 0 t) := by
    intro H hH f hf
    obtain ⟨C, -, hC⟩ := exists_bound_comp_multidim hH hω t
    exact hf.bdd_mul (continuous_comp_path_multidim hH hω).measurable.aestronglyMeasurable
      (hae.mono fun s hs ↦ hC s hs.2)
  have h₀ : Integrable (fun s : ℝ≥0 ↦ G₀ s (X s ω)) (timeVolume 0 t) := by
    obtain ⟨C, -, hC⟩ := exists_bound_comp_multidim hG₀ hω t
    exact Integrable.of_bound
      (continuous_comp_path_multidim hG₀ hω).measurable.aestronglyMeasurable C
      (hae.mono fun s hs ↦ hC s hs.2)
  have h₁ : Integrable (fun s : ℝ≥0 ↦ ∑ i, G₁ i s (X s ω) * u i s ω) (timeVolume 0 t) :=
    integrable_finsetSum _ fun i _ ↦ hbdd (hG₁ i)
      ⟨(Measurable.of_uncurry_right (hX.measurable_drift i)).aestronglyMeasurable, huω i t⟩
  have h₂ : Integrable
      (fun s : ℝ≥0 ↦ ∑ i, ∑ j, G₂ i j s (X s ω) * ∑ l, v i l s ω * v j l s ω)
      (timeVolume 0 t) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hbdd (hG₂ i j)
      (integrable_finsetSum _ fun l _ ↦ (hvL2 i l).integrable_mul (hvL2 j l))
  exact ((h₀.add h₁).add (h₂.div_const 2)).hasFiniteIntegral

/-- **`g(t, X_t)` is an `n`-dimensional Itô process** (the regularity part of Øksendal,
Theorem 4.2.1): if each component `Y_k(t)` agrees almost surely with the Itô formula expression,
then `Y` is a `p`-dimensional Itô process with drift
`G₀ k + ∑ i, G₁ k i u_i + ½ ∑ i j, G₂ k i j ∑ l, v_il v_jl` and diffusion `∑ i, G₁ k i v_il`. -/
theorem isItoProcessMultidim_comp_of_ae_eq {p : ℕ} (hX : IsItoProcessMultidim X u v B ℱ P)
    (hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {G₀ : Fin p → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G₁ : Fin p → Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G₂ : Fin p → Fin n → Fin n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG₀ : ∀ k, ContinuousOn (Function.uncurry (G₀ k)) (Set.Ici 0 ×ˢ Set.univ))
    (hG₁ : ∀ k i, ContinuousOn (Function.uncurry (G₁ k i)) (Set.Ici 0 ×ˢ Set.univ))
    (hG₂ : ∀ k i j, ContinuousOn (Function.uncurry (G₂ k i j)) (Set.Ici 0 ×ˢ Set.univ))
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin p)}
    (hY : ∀ k, ∀ t : ℝ≥0, (fun ω ↦ Y t ω k) =ᵐ[P] fun ω ↦ Y 0 ω k +
      ∫ s, (G₀ k s (X s ω) + ∑ i, G₁ k i s (X s ω) * u i s ω +
        (∑ i, ∑ j, G₂ k i j s (X s ω) * ∑ l, v i l s ω * v j l s ω) / 2) ∂(timeVolume 0 t) +
      ∑ l, itoIntegralW (fun s ω ↦ B s ω l) ℱ P 0 t
        (fun s ω ↦ ∑ i, G₁ k i s (X s ω) * v i l s ω) ω) :
    IsItoProcessMultidim Y
      (fun k t ω ↦ G₀ k t (X t ω) + ∑ i, G₁ k i t (X t ω) * u i t ω +
        (∑ i, ∑ j, G₂ k i j t (X t ω) * ∑ l, v i l t ω * v j l t ω) / 2)
      (fun k l t ω ↦ ∑ i, G₁ k i t (X t ω) * v i l t ω) B ℱ P :=
  ⟨fun k l T ↦ sum_mul_mem_itoClassW_multidim hXm hXa hXc (hG₁ k) fun i ↦
      hX.mem_itoClassW i l T,
    fun k ↦ measurable_drift_comp_multidim hX hXm (hG₀ k) (hG₁ k) (hG₂ k),
    fun k ↦ adapted_drift_comp_multidim hX hXa (hG₀ k) (hG₁ k) (hG₂ k),
    fun k ↦ ae_lintegral_drift_comp_multidim_lt_top hX hXc (hG₀ k) (hG₁ k) (hG₂ k), hY⟩

end AnalysisBase.Stochastic
