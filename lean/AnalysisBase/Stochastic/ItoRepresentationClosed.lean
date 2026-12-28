/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Stochastic.ItoClass
import AnalysisBase.Stochastic.ItoContinuousVersion
import AnalysisBase.Stochastic.ItoDensity
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.ItoIntegralMatrixIsometry

/-!
# The Itô-representable variables are closed in `L²(P)`

For a real Brownian motion `B` for a filtration `ℱ`, the random variables `c + ∫_0^T f dB`, with
`c ∈ ℝ` and `f ∈ V(0, T)`, form a closed set in `L²(P)`. The Itô integral is an isometry on the
closure of the elementary processes, a complete space, so its range is closed; and a variable `X`
has that form exactly when `X - E[X]` lies in that range. This is the closing step of Øksendal's
proof of Theorem 4.3.3. The same holds in `n` dimensions for the variables
`c + ∑_j ∫_0^T f_j dB_j`, since the integrals against distinct coordinates are orthogonal.

## Main results

* `exists_itoIntegral_representation_of_forall_approx`: a variable `F ∈ L²(P)` that is, for each
  `ε > 0`, within `ε` of a variable `c + ∫_0^T f dB`, is `E[F] + ∫_0^T f dB` for some
  `f ∈ V(0, T)`.
* `exists_itoIntegral_representation_sum`: linear combinations of such variables are of the same
  form.
* `exists_itoIntegral_representation_multidim_of_forall_approx` and
  `exists_itoIntegral_representation_multidim_sum`: the same for an `m`-dimensional Brownian
  motion and the variables `c + ∑_j ∫_0^T f_j dB_j`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace AnalysisBase.Stochastic

/-- The Itô integral of a square integrable process whose class lies in the closure of the
elementary processes is `itoIntegralCLM` at that class. -/
private lemma itoIntegral_eq_itoIntegralCLM_toLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {S T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P))
    (hcl : hf.toLp _ ∈ elementaryClosure ℱ P S T) :
    itoIntegral B ℱ P S T f = itoIntegralCLM B ℱ P S T ⟨hf.toLp _, hcl⟩ := by
  rw [itoIntegral, dite_eq_left hf, dite_eq_left hcl]

/-- **The Itô-representable variables are closed in `L²(P)`** (Øksendal, proof of
Theorem 4.3.3): if `F ∈ L²(P)` is, for every `ε > 0`, within `ε` in `L²(P)` of a variable
`c + ∫_0^T f dB` with `c ∈ ℝ` and `f ∈ V(0, T)`, then `F = E[F] + ∫_0^T f dB` almost surely for
some `f ∈ V(0, T)`. -/
theorem exists_itoIntegral_representation_of_forall_approx {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {F : Ω → ℝ} (hF : MemLp F 2 P)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (f : ℝ≥0 → Ω → ℝ),
      Measurable (Function.uncurry f) ∧ Adapted ℱ f ∧
      MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P) ∧
      eLpNorm (fun ω ↦ F ω - (c + itoIntegral B ℱ P 0 T f ω)) 2 P < ENNReal.ofReal ε) :
    ∃ f : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry f) ∧ Adapted ℱ f ∧
      MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P) ∧
      F =ᵐ[P] fun ω ↦ (∫ ω', F ω' ∂P) + itoIntegral B ℱ P 0 T f ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  -- The class of a process of `V(0, T)` lies in the closure of the elementary processes.
  have hmemV : ∀ {f : ℝ≥0 → Ω → ℝ}, Measurable (Function.uncurry f) → Adapted ℱ f →
      ∀ hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P),
        hf.toLp _ ∈ elementaryClosure ℱ P 0 T := by
    intro f hfm hfa hf
    rw [elementaryClosure_eq_itoClass]
    exact mem_itoClass.2 ⟨f, hfm, hfa, MemLp.coeFn_toLp hf⟩
  -- The range of the Itô integral is closed: it is an isometry on a complete space.
  have hVc : IsClosed (elementaryClosure ℱ P 0 T : Set (Lp ℝ 2 ((timeVolume 0 T).prod P))) :=
    Submodule.isClosed_topologicalClosure _
  have : CompleteSpace (elementaryClosure ℱ P 0 T) := hVc.completeSpace_coe
  have hJiso : Isometry (itoIntegralCLM B ℱ P 0 T) :=
    AddMonoidHomClass.isometry_of_norm _ fun x ↦ norm_itoIntegralCLM hB x
  have hJcl : IsClosed (Set.range (itoIntegralCLM B ℱ P 0 T)) :=
    hJiso.antilipschitzWith.isClosed_range hJiso.uniformContinuous
  -- A variable `X` is representable when `X - E[X]` lies in that range.
  set Q : Lp ℝ 2 P → Lp ℝ 2 P := fun X ↦ X - Lp.const 2 P (∫ ω, X ω ∂P) with hQ_def
  have hQc : Continuous Q := by
    have h1 := continuous_setIntegral_L2 P MeasurableSet.univ
    simp only [Measure.restrict_univ] at h1
    have h2 : Continuous fun X : Lp ℝ 2 P ↦ Lp.const 2 P (∫ ω, X ω ∂P) :=
      (Lp.constL 2 P ℝ).continuous.comp h1
    exact continuous_id.sub h2
  have hS : IsClosed (Q ⁻¹' Set.range (itoIntegralCLM B ℱ P 0 T)) := hJcl.preimage hQc
  -- The mean of `c + ∫ f dB` is `c`.
  have hint : ∀ X : Lp ℝ 2 P, Integrable X P := fun X ↦ (Lp.memLp X).integrable one_le_two
  have hmean : ∀ (c : ℝ) (x : elementaryClosure ℱ P 0 T),
      ∫ ω, (Lp.const 2 P c + itoIntegralCLM B ℱ P 0 T x) ω ∂P = c := by
    intro c x
    have h0 : ∫ ω, itoIntegralCLM B ℱ P 0 T x ω ∂P = 0 := by
      simpa using setIntegral_itoIntegralCLM hB x (A := Set.univ) MeasurableSet.univ
    have hc : ∫ ω, (Lp.const 2 P c : Lp ℝ 2 P) ω ∂P = c := by
      rw [integral_congr_ae (Lp.coeFn_const 2 P c)]
      simp
    rw [integral_congr_ae (Lp.coeFn_add _ _), integral_add' (hint _) (hint _), hc, h0, add_zero]
  -- `F` is a limit of representable variables, so it is representable.
  have hF' : hF.toLp F ∈ Q ⁻¹' Set.range (itoIntegralCLM B ℱ P 0 T) := by
    rw [← hS.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨c, f, hfm, hfa, hf, hfε⟩ := happrox ε hε
    set x : elementaryClosure ℱ P 0 T := ⟨hf.toLp _, hmemV hfm hfa hf⟩ with hx_def
    refine ⟨Lp.const 2 P c + itoIntegralCLM B ℱ P 0 T x, ⟨x, ?_⟩, ?_⟩
    · simp only [hQ_def, hmean]
      abel
    · rw [dist_eq_norm, Lp.norm_def]
      have hae : ⇑(hF.toLp F - (Lp.const 2 P c + itoIntegralCLM B ℱ P 0 T x)) =ᵐ[P]
          fun ω ↦ F ω - (c + itoIntegral B ℱ P 0 T f ω) := by
        rw [itoIntegral_eq_itoIntegralCLM_toLp hf (hmemV hfm hfa hf)]
        filter_upwards [Lp.coeFn_sub (hF.toLp F) (Lp.const 2 P c + itoIntegralCLM B ℱ P 0 T x),
          Lp.coeFn_add (Lp.const 2 P c) (itoIntegralCLM B ℱ P 0 T x), Lp.coeFn_const 2 P c,
          MemLp.coeFn_toLp hF] with ω h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4]
        rfl
      rw [eLpNorm_congr_ae hae]
      exact ENNReal.toReal_lt_of_lt_ofReal hfε
  obtain ⟨x, hx⟩ := hF'
  obtain ⟨f, hfm, hfa, hxf⟩ := mem_itoClass.1 (elementaryClosure_le_itoClass ℱ P 0 T x.2)
  have hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P) := (Lp.memLp _).ae_eq hxf
  have hxeq : hf.toLp _ = (x : Lp ℝ 2 ((timeVolume 0 T).prod P)) :=
    Lp.ext ((MemLp.coeFn_toLp hf).trans hxf.symm)
  have hI : itoIntegral B ℱ P 0 T f = itoIntegralCLM B ℱ P 0 T x := by
    rw [itoIntegral_eq_itoIntegralCLM_toLp hf (hmemV hfm hfa hf)]
    congr 1
    exact Subtype.ext hxeq
  refine ⟨f, hfm, hfa, hf, ?_⟩
  have hmeanF : ∫ ω, (hF.toLp F) ω ∂P = ∫ ω, F ω ∂P := integral_congr_ae (MemLp.coeFn_toLp hF)
  rw [hI, hx]
  filter_upwards [MemLp.coeFn_toLp hF,
    Lp.coeFn_sub (hF.toLp F) (Lp.const 2 P (∫ ω, (hF.toLp F) ω ∂P)),
    Lp.coeFn_const 2 P (∫ ω, (hF.toLp F) ω ∂P)] with ω h1 h2 h3
  simp only [hQ_def]
  rw [h2, Pi.sub_apply, h3, h1, hmeanF, Function.const_apply]
  ring

/-- **Linear combinations of Itô-representable variables are Itô-representable**: if, for each
`j < k`, `G_j = c_j + ∫_0^T f_j dB` almost surely with `c_j ∈ ℝ` and `f_j ∈ V(0, T)`, then
`∑_j d_j G_j = c + ∫_0^T f dB` almost surely for some `c ∈ ℝ` and `f ∈ V(0, T)`. -/
theorem exists_itoIntegral_representation_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {k : ℕ} (d : Fin k → ℝ)
    (G : Fin k → Ω → ℝ)
    (hG : ∀ j, ∃ (c : ℝ) (f : ℝ≥0 → Ω → ℝ), Measurable (Function.uncurry f) ∧ Adapted ℱ f ∧
      MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P) ∧
      G j =ᵐ[P] fun ω ↦ c + itoIntegral B ℱ P 0 T f ω) :
    ∃ (c : ℝ) (f : ℝ≥0 → Ω → ℝ), Measurable (Function.uncurry f) ∧ Adapted ℱ f ∧
      MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P) ∧
      (fun ω ↦ ∑ j, d j * G j ω) =ᵐ[P] fun ω ↦ c + itoIntegral B ℱ P 0 T f ω := by
  induction k with
  | zero =>
    refine ⟨0, fun _ _ ↦ 0, measurable_const, fun _ ↦ measurable_const, MemLp.zero', ?_⟩
    have h := itoIntegral_const_mul_add hB (S := 0) (T := T) (f := fun _ _ ↦ (0 : ℝ))
      (g := fun _ _ ↦ (0 : ℝ)) measurable_const (fun _ ↦ measurable_const) MemLp.zero'
      measurable_const (fun _ ↦ measurable_const) MemLp.zero' 1
    simp only [mul_zero, add_zero, one_smul] at h
    have h0 : itoIntegral B ℱ P 0 T (fun _ _ ↦ (0 : ℝ)) = 0 := by simpa using h
    rw [h0]
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    rw [hω]
    simp
  | succ k ih =>
    obtain ⟨c₁, f₁, hf₁m, hf₁a, hf₁, h₁⟩ :=
      ih (fun j ↦ d j.castSucc) (fun j ↦ G j.castSucc) fun j ↦ hG j.castSucc
    obtain ⟨c₂, f₂, hf₂m, hf₂a, hf₂, h₂⟩ := hG (Fin.last k)
    refine ⟨d (Fin.last k) * c₂ + c₁, fun t ω ↦ d (Fin.last k) * f₂ t ω + f₁ t ω,
      (hf₂m.const_mul _).add hf₁m, fun t ↦ ((hf₂a t).const_mul _).add (hf₁a t), ?_, ?_⟩
    · have : Function.uncurry (fun t ω ↦ d (Fin.last k) * f₂ t ω + f₁ t ω) =
          (fun z ↦ d (Fin.last k) * Function.uncurry f₂ z) + Function.uncurry f₁ := by
        ext ⟨t, ω⟩
        simp
      rw [this]
      exact (hf₂.const_mul _).add hf₁
    · rw [itoIntegral_const_mul_add hB hf₂m hf₂a hf₂ hf₁m hf₁a hf₁]
      filter_upwards [h₁, h₂,
        Lp.coeFn_add (d (Fin.last k) • itoIntegral B ℱ P 0 T f₂) (itoIntegral B ℱ P 0 T f₁),
        Lp.coeFn_smul (d (Fin.last k)) (itoIntegral B ℱ P 0 T f₂)] with ω h1 h2 h3 h4
      rw [Fin.sum_univ_castSucc, h1, h2, h3, Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul]
      ring

/-- **The `n`-dimensional Itô-representable variables are closed in `L²(P)`** (Øksendal, proof
of Theorem 4.3.3, in `n` dimensions): for an `m`-dimensional Brownian motion `B` for `ℱ`, if
`F ∈ L²(P)` is, for every `ε > 0`, within `ε` in `L²(P)` of a variable
`c + ∑_j ∫_0^T f_j dB_j` with `c ∈ ℝ` and every `f_j ∈ V(0, T)`, then
`F = E[F] + ∑_j ∫_0^T f_j dB_j` almost surely for some family `f` in `V(0, T)`.

On the closure of the elementary processes, the map `x ↦ ∑_j ∫ x_j dB_j` has
`‖x_j‖ ≤ ‖∑_k ∫ x_k dB_k‖`, by the orthogonality of the integrals against distinct coordinates,
so its range is closed. -/
theorem exists_itoIntegral_representation_multidim_of_forall_approx {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianMotion B ℱ P)
    {T : ℝ≥0} {F : Ω → ℝ} (hF : MemLp F 2 P)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (f : Fin m → ℝ≥0 → Ω → ℝ),
      (∀ j, Measurable (Function.uncurry (f j)) ∧ Adapted ℱ (f j) ∧
        MemLp (Function.uncurry (f j)) 2 ((timeVolume 0 T).prod P)) ∧
      eLpNorm (fun ω ↦ F ω - (c + ∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f j) ω)) 2 P <
        ENNReal.ofReal ε) :
    ∃ f : Fin m → ℝ≥0 → Ω → ℝ,
      (∀ j, Measurable (Function.uncurry (f j)) ∧ Adapted ℱ (f j) ∧
        MemLp (Function.uncurry (f j)) 2 ((timeVolume 0 T).prod P)) ∧
      F =ᵐ[P] fun ω ↦ (∫ ω', F ω' ∂P) +
        ∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f j) ω := by
  have := hB.toIsPreBrownianMotion.isProbabilityMeasure
  have hBj := hB.isFilteredPreBrownianReal_coord
  -- The class of a process of `V(0, T)` lies in the closure of the elementary processes.
  have hmemV : ∀ {f : ℝ≥0 → Ω → ℝ}, Measurable (Function.uncurry f) → Adapted ℱ f →
      ∀ hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P),
        hf.toLp _ ∈ elementaryClosure ℱ P 0 T := by
    intro f hfm hfa hf
    rw [elementaryClosure_eq_itoClass]
    exact mem_itoClass.2 ⟨f, hfm, hfa, MemLp.coeFn_toLp hf⟩
  have hVc : IsClosed (elementaryClosure ℱ P 0 T : Set (Lp ℝ 2 ((timeVolume 0 T).prod P))) :=
    Submodule.isClosed_topologicalClosure _
  have : CompleteSpace (elementaryClosure ℱ P 0 T) := hVc.completeSpace_coe
  -- The sum of the integrals against the coordinates, on the closure.
  set J : (Fin m → elementaryClosure ℱ P 0 T) →L[ℝ] Lp ℝ 2 P :=
    ∑ j, (itoIntegralCLM (fun s ω ↦ B s ω j) ℱ P 0 T).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ elementaryClosure ℱ P 0 T) j)
    with hJ_def
  have hJ : ∀ x, J x = ∑ j, itoIntegralCLM (fun s ω ↦ B s ω j) ℱ P 0 T (x j) := by
    intro x
    simp [hJ_def]
  -- `‖x_j‖ ≤ ‖J x‖`, by orthogonality and the Cauchy–Schwarz inequality.
  have hJb : ∀ x j, ‖x j‖ ≤ ‖J x‖ := by
    intro x j
    have horth : ⟪J x, itoIntegralCLM (fun s ω ↦ B s ω j) ℱ P 0 T (x j)⟫ = ‖x j‖ ^ 2 := by
      rw [hJ, sum_inner, Finset.sum_eq_single j
        (fun k _ hkj ↦ inner_itoIntegralCLM_coord hB hkj (x k) (x j))
        (fun h ↦ absurd (Finset.mem_univ j) h), real_inner_self_eq_norm_sq,
        norm_itoIntegralCLM (hBj j)]
      rfl
    have hcs := real_inner_le_norm (J x) (itoIntegralCLM (fun s ω ↦ B s ω j) ℱ P 0 T (x j))
    rw [horth, norm_itoIntegralCLM (hBj j), sq] at hcs
    rcases (norm_nonneg (x j)).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_right hcs hpos
  have hJa : AntilipschitzWith 1 J := J.antilipschitz_of_bound fun x ↦ by
    rw [NNReal.coe_one, one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ hJb x j
  have hJcl : IsClosed (Set.range J) := hJa.isClosed_range J.uniformContinuous
  -- A variable `X` is representable when `X - E[X]` lies in that range.
  set Q : Lp ℝ 2 P → Lp ℝ 2 P := fun X ↦ X - Lp.const 2 P (∫ ω, X ω ∂P) with hQ_def
  have hQc : Continuous Q := by
    have h1 := continuous_setIntegral_L2 P MeasurableSet.univ
    simp only [Measure.restrict_univ] at h1
    have h2 : Continuous fun X : Lp ℝ 2 P ↦ Lp.const 2 P (∫ ω, X ω ∂P) :=
      (Lp.constL 2 P ℝ).continuous.comp h1
    exact continuous_id.sub h2
  have hS : IsClosed (Q ⁻¹' Set.range J) := hJcl.preimage hQc
  -- `J x` is the sum of the integrals, pointwise.
  have hJae : ∀ x, ⇑(J x) =ᵐ[P]
      fun ω ↦ ∑ j, itoIntegralCLM (fun s ω ↦ B s ω j) ℱ P 0 T (x j) ω := by
    intro x
    rw [hJ]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      fun j ↦ itoIntegralCLM (fun s ω ↦ B s ω j) ℱ P 0 T (x j)] with ω hω
    rw [hω, Finset.sum_apply]
  -- The mean of `c + J x` is `c`.
  have hint : ∀ X : Lp ℝ 2 P, Integrable X P := fun X ↦ (Lp.memLp X).integrable one_le_two
  have hmean : ∀ (c : ℝ) (x : Fin m → elementaryClosure ℱ P 0 T),
      ∫ ω, (Lp.const 2 P c + J x) ω ∂P = c := by
    intro c x
    have h0 : ∫ ω, J x ω ∂P = 0 := by
      rw [integral_congr_ae (hJae x), integral_finsetSum _ fun j _ ↦ hint _]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simpa using setIntegral_itoIntegralCLM (hBj j) (x j) (A := Set.univ) MeasurableSet.univ
    have hc : ∫ ω, (Lp.const 2 P c : Lp ℝ 2 P) ω ∂P = c := by
      rw [integral_congr_ae (Lp.coeFn_const 2 P c)]
      simp
    rw [integral_congr_ae (Lp.coeFn_add _ _), integral_add' (hint _) (hint _), hc, h0, add_zero]
  -- `F` is a limit of representable variables, so it is representable.
  have hF' : hF.toLp F ∈ Q ⁻¹' Set.range J := by
    rw [← hS.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨c, f, hf, hfε⟩ := happrox ε hε
    set x : Fin m → elementaryClosure ℱ P 0 T :=
      fun j ↦ ⟨(hf j).2.2.toLp _, hmemV (hf j).1 (hf j).2.1 (hf j).2.2⟩ with hx_def
    refine ⟨Lp.const 2 P c + J x, ⟨x, ?_⟩, ?_⟩
    · simp only [hQ_def, hmean]
      abel
    · rw [dist_eq_norm, Lp.norm_def]
      have hI : ∀ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f j) =
          itoIntegralCLM (fun s ω ↦ B s ω j) ℱ P 0 T (x j) := fun j ↦
        itoIntegral_eq_itoIntegralCLM_toLp (hf j).2.2 (hmemV (hf j).1 (hf j).2.1 (hf j).2.2)
      have hae : ⇑(hF.toLp F - (Lp.const 2 P c + J x)) =ᵐ[P]
          fun ω ↦ F ω - (c + ∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f j) ω) := by
        simp only [hI]
        filter_upwards [Lp.coeFn_sub (hF.toLp F) (Lp.const 2 P c + J x),
          Lp.coeFn_add (Lp.const 2 P c) (J x), Lp.coeFn_const 2 P c,
          MemLp.coeFn_toLp hF, hJae x] with ω h1 h2 h3 h4 h5
        rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, h5]
        rfl
      rw [eLpNorm_congr_ae hae]
      exact ENNReal.toReal_lt_of_lt_ofReal hfε
  obtain ⟨x, hx⟩ := hF'
  choose f hfm hfa hxf using fun j ↦
    mem_itoClass.1 (elementaryClosure_le_itoClass ℱ P 0 T (x j).2)
  have hf : ∀ j, MemLp (Function.uncurry (f j)) 2 ((timeVolume 0 T).prod P) :=
    fun j ↦ (Lp.memLp _).ae_eq (hxf j)
  have hI : ∀ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f j) =
      itoIntegralCLM (fun s ω ↦ B s ω j) ℱ P 0 T (x j) := by
    intro j
    rw [itoIntegral_eq_itoIntegralCLM_toLp (hf j) (hmemV (hfm j) (hfa j) (hf j))]
    congr 1
    exact Subtype.ext (Lp.ext ((MemLp.coeFn_toLp (hf j)).trans (hxf j).symm))
  refine ⟨f, fun j ↦ ⟨hfm j, hfa j, hf j⟩, ?_⟩
  have hmeanF : ∫ ω, (hF.toLp F) ω ∂P = ∫ ω, F ω ∂P := integral_congr_ae (MemLp.coeFn_toLp hF)
  simp only [hI]
  filter_upwards [MemLp.coeFn_toLp hF,
    Lp.coeFn_sub (hF.toLp F) (Lp.const 2 P (∫ ω, (hF.toLp F) ω ∂P)),
    Lp.coeFn_const 2 P (∫ ω, (hF.toLp F) ω ∂P), hJae x] with ω h1 h2 h3 h4
  rw [← h4, hx]
  simp only [hQ_def]
  rw [h2, Pi.sub_apply, h3, h1, hmeanF, Function.const_apply]
  ring

/-- **Linear combinations of `n`-dimensionally Itô-representable variables are representable**:
for an `m`-dimensional Brownian motion `B` for `ℱ`, if, for each `l < k`,
`G_l = c_l + ∑_j ∫_0^T f_{l,j} dB_j` almost surely with `c_l ∈ ℝ` and every `f_{l,j} ∈ V(0, T)`,
then `∑_l d_l G_l = c + ∑_j ∫_0^T f_j dB_j` almost surely for some `c ∈ ℝ` and some family `f`
in `V(0, T)`. -/
theorem exists_itoIntegral_representation_multidim_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {T : ℝ≥0} {k : ℕ} (d : Fin k → ℝ)
    (G : Fin k → Ω → ℝ)
    (hG : ∀ l, ∃ (c : ℝ) (f : Fin m → ℝ≥0 → Ω → ℝ),
      (∀ j, Measurable (Function.uncurry (f j)) ∧ Adapted ℱ (f j) ∧
        MemLp (Function.uncurry (f j)) 2 ((timeVolume 0 T).prod P)) ∧
      G l =ᵐ[P] fun ω ↦ c + ∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f j) ω) :
    ∃ (c : ℝ) (f : Fin m → ℝ≥0 → Ω → ℝ),
      (∀ j, Measurable (Function.uncurry (f j)) ∧ Adapted ℱ (f j) ∧
        MemLp (Function.uncurry (f j)) 2 ((timeVolume 0 T).prod P)) ∧
      (fun ω ↦ ∑ l, d l * G l ω) =ᵐ[P]
        fun ω ↦ c + ∑ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f j) ω := by
  induction k with
  | zero =>
    refine ⟨0, fun _ _ _ ↦ 0,
      fun _ ↦ ⟨measurable_const, fun _ ↦ measurable_const, MemLp.zero'⟩, ?_⟩
    have h0 : ∀ j, itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (fun _ _ ↦ (0 : ℝ)) = 0 := by
      intro j
      have h := itoIntegral_const_mul_add (hB.isFilteredPreBrownianReal_coord j) (S := 0)
        (T := T) (f := fun _ _ ↦ (0 : ℝ)) (g := fun _ _ ↦ (0 : ℝ)) measurable_const
        (fun _ ↦ measurable_const) MemLp.zero' measurable_const (fun _ ↦ measurable_const)
        MemLp.zero' 1
      simp only [mul_zero, add_zero, one_smul] at h
      simpa using h
    simp only [h0]
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    rw [hω]
    simp
  | succ k ih =>
    obtain ⟨c₁, f₁, hf₁, h₁⟩ :=
      ih (fun l ↦ d l.castSucc) (fun l ↦ G l.castSucc) fun l ↦ hG l.castSucc
    obtain ⟨c₂, f₂, hf₂, h₂⟩ := hG (Fin.last k)
    refine ⟨d (Fin.last k) * c₂ + c₁, fun j t ω ↦ d (Fin.last k) * f₂ j t ω + f₁ j t ω,
      fun j ↦ ⟨((hf₂ j).1.const_mul _).add (hf₁ j).1,
        fun t ↦ (((hf₂ j).2.1 t).const_mul _).add ((hf₁ j).2.1 t), ?_⟩, ?_⟩
    · have : Function.uncurry (fun t ω ↦ d (Fin.last k) * f₂ j t ω + f₁ j t ω) =
          (fun z ↦ d (Fin.last k) * Function.uncurry (f₂ j) z) + Function.uncurry (f₁ j) := by
        ext ⟨t, ω⟩
        simp
      rw [this]
      exact ((hf₂ j).2.2.const_mul _).add (hf₁ j).2.2
    · have hlin : ∀ j, (itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T
          (fun t ω ↦ d (Fin.last k) * f₂ j t ω + f₁ j t ω) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ d (Fin.last k) * itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f₂ j) ω +
            itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f₁ j) ω := by
        intro j
        rw [itoIntegral_const_mul_add (hB.isFilteredPreBrownianReal_coord j) (hf₂ j).1
          (hf₂ j).2.1 (hf₂ j).2.2 (hf₁ j).1 (hf₁ j).2.1 (hf₁ j).2.2]
        filter_upwards [Lp.coeFn_add
            (d (Fin.last k) • itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f₂ j))
            (itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f₁ j)),
          Lp.coeFn_smul (d (Fin.last k)) (itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 T (f₂ j))]
          with ω h3 h4
        rw [h3, Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul]
      filter_upwards [h₁, h₂, ae_all_iff.2 hlin] with ω h1 h2 h3
      rw [Fin.sum_univ_castSucc, h1, h2]
      simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

end AnalysisBase.Stochastic
