/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Interface.Sobolev.WholeSpace
import AnalysisBase.Sobolev.LipschitzExtension

/-!
# Compactness of `W^{1,p}(Ω) → L^∞(Ω)` for `p > n + 1` on bounded Lipschitz domains

For a bounded open `Ω ⊆ ℝ^(n+1)` with Lipschitz boundary and `n + 1 < p ≤ ∞`, the map sending a
Sobolev class to its (essentially bounded) value is a compact operator
`W^{1,p}(Ω) → L^∞(Ω)`. For finite `p` this is Morrey's inequality combined with the extension
theorem and the Arzelà–Ascoli theorem (compare Gilbarg and Trudinger, *Elliptic Partial
Differential Equations of Second Order*, 2nd ed., Theorem 7.26 (ii), p. 171, which gives
compactness into `C^{0,β}(Ω̄)` for finite `p`). The case `p = ∞` factors through `p = n + 2`.

## Main declarations

* `AnalysisBase.Sobolev.exists_norm_le_eps_mul_add_of_isCompactOperator`: the abstract Ehrling
  lemma: for a compact operator `T` and an injective bounded `J`, `‖T x‖ ≤ ε ‖x‖ + C ‖J (T x)‖`.
* `AnalysisBase.Sobolev.exists_LpTopToOne`: the inclusion `L^∞ → L^1` on a finite measure space
  as an injective continuous linear map.
* `AnalysisBase.Sobolev.exists_isCompactOperator_holderToLpTop`: the Hölder space embeds
  compactly into `L^∞(Ω)` for bounded `Ω`, by Arzelà–Ascoli.
* `AnalysisBase.Sobolev.exists_isCompactOperator_valueTop_of_hasLipschitzBoundary`: the compact
  embedding `W^{1,p}(Ω) → L^∞(Ω)` for `n + 1 < p ≤ ∞`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Theorem 7.26 (ii), p. 171.
* The Arzelà–Ascoli theorem (`BoundedContinuousFunction.arzela_ascoli`).
-/

open MeasureTheory TopologicalSpace Metric Module Filter
open scoped ENNReal NNReal Distributions Topology BoundedContinuousFunction
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

/-! ### The abstract Ehrling lemma -/

/-- **Ehrling's lemma.** Let `T : X →L Y` be a compact operator and `J : Y →L Z` an injective
bounded operator. Then for every `ε > 0` there is `C ≥ 0` with
`‖T x‖ ≤ ε ‖x‖ + C ‖J (T x)‖` for all `x`. -/
theorem exists_norm_le_eps_mul_add_of_isCompactOperator
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) {J : Y →L[ℝ] Z} (hJ : Function.Injective J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ ε * ‖x‖ + C * ‖J (T x)‖ := by
  by_contra hcon
  have hcon' : ∀ C : ℝ, 0 ≤ C → ∃ x, ε * ‖x‖ + C * ‖J (T x)‖ < ‖T x‖ := by
    intro C hC
    by_contra h
    push Not at h
    exact hcon ⟨C, hC, h⟩
  choose x hx using fun k : ℕ => hcon' ((k : ℝ) + 1) (by positivity)
  have hxpos : ∀ k, 0 < ‖x k‖ := by
    intro k
    refine norm_pos_iff.2 fun h0 => ?_
    have := hx k
    rw [h0, map_zero, map_zero] at this
    simp at this
  set y : ℕ → X := fun k => (‖x k‖)⁻¹ • x k with hy
  have hy1 : ∀ k, ‖y k‖ = 1 := by
    intro k
    simp only [hy, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hxpos k).ne'
  have hTy : ∀ k : ℕ, ε + ((k : ℝ) + 1) * ‖J (T (y k))‖ < ‖T (y k)‖ := by
    intro k
    have h := hx k
    have hpos := hxpos k
    have h2 : ‖T (y k)‖ = ‖x k‖⁻¹ * ‖T (x k)‖ := by
      simp only [hy, map_smul, norm_smul, norm_inv, norm_norm]
    have h3 : ‖J (T (y k))‖ = ‖x k‖⁻¹ * ‖J (T (x k))‖ := by
      simp only [hy, map_smul, norm_smul, norm_inv, norm_norm]
    rw [h2, h3]
    have : ε + ((k : ℝ) + 1) * (‖x k‖⁻¹ * ‖J (T (x k))‖) =
        ‖x k‖⁻¹ * (ε * ‖x k‖ + ((k : ℝ) + 1) * ‖J (T (x k))‖) := by
      field_simp
    rw [this]
    exact mul_lt_mul_of_pos_left h (inv_pos.2 hpos)
  have hTle : ∀ k, ‖T (y k)‖ ≤ ‖T‖ := by
    intro k
    simpa [hy1 k] using T.le_opNorm (y k)
  have hbdd : Bornology.IsBounded (Set.range y) := by
    refine isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hy1 k).le
  obtain ⟨K, hK, hKS⟩ := IsCompactOperator.image_subset_compact_of_bounded
    (f := (T : X →ₗ[ℝ] Y)) hT hbdd
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun k => T (y k))
    (fun k => hKS ⟨y k, ⟨k, rfl⟩, rfl⟩)
  -- `J (T (y (φ k))) → 0`
  have hlim0 : Tendsto (fun k : ℕ => ‖T‖ * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖T‖
  have hJ0 : Tendsto (fun k => ‖J (T (y (φ k)))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim0
    have hk : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
    have h1 := hTy (φ k)
    have h2 := hTle (φ k)
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg (J (T (y (φ k)))),
      mul_nonneg (sub_nonneg.2 hk) (norm_nonneg (J (T (y (φ k))))), norm_nonneg T]
  have hJa : J a = 0 := by
    have h1 : Tendsto (fun k => J (T (y (φ k)))) atTop (𝓝 (J a)) :=
      (J.continuous.tendsto a).comp hlim
    have h2 : Tendsto (fun k => J (T (y (φ k)))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hJ0
    exact tendsto_nhds_unique h1 h2
  have ha : a = 0 := hJ (by rw [hJa, map_zero])
  have hnorm : Tendsto (fun k => ‖T (y (φ k))‖) atTop (𝓝 ‖a‖) := hlim.norm
  have hge : ε ≤ ‖a‖ := by
    refine ge_of_tendsto hnorm (Eventually.of_forall fun k => ?_)
    have := hTy (φ k)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (φ k : ℝ) + 1)
      (norm_nonneg (J (T (y (φ k)))))]
  rw [ha, norm_zero] at hge
  linarith

/-! ### The inclusion `L^∞ → L^1` -/

section LpTop

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

/-- An element of `L^∞` is bounded almost everywhere by its norm. -/
theorem ae_norm_le_norm_lpTop (f : Lp ℝ ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  filter_upwards [enorm_ae_le_eLpNormEssSup (f : α → ℝ) μ] with x hx
  have h : ‖f x‖ₑ ≤ ‖f‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_exponent_top]
    exact hx
    exact Lp.aestronglyMeasurable f
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at h
  exact h

/-- The inclusion `L^∞ → L^1` on a finite measure space, as a continuous linear map, is injective
and does not change the representative. -/
theorem exists_LpTopToOne :
    ∃ J : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ, Function.Injective J ∧ ∀ f, (J f : α → ℝ) =ᵐ[μ] f := by
  have hmem : ∀ f : Lp ℝ ⊤ μ, MemLp (f : α → ℝ) 1 μ := fun f =>
    (Lp.memLp f).mono_exponent le_top
  let L : Lp ℝ ⊤ μ →ₗ[ℝ] Lp ℝ 1 μ :=
    { toFun := fun f => (hmem f).toLp (f : α → ℝ)
      map_add' := fun f g => by
        apply Lp.ext
        refine (MemLp.coeFn_toLp (hmem _)).trans ?_
        refine (Lp.coeFn_add f g).trans ?_
        refine EventuallyEq.trans ?_
          (Lp.coeFn_add ((hmem f).toLp f) ((hmem g).toLp g)).symm
        filter_upwards [MemLp.coeFn_toLp (hmem f), MemLp.coeFn_toLp (hmem g)] with x h1 h2
        simp [h1, h2]
      map_smul' := fun c f => by
        apply Lp.ext
        refine (MemLp.coeFn_toLp (hmem _)).trans ?_
        refine (Lp.coeFn_smul c f).trans ?_
        refine EventuallyEq.trans ?_
          (Lp.coeFn_smul c ((hmem f).toLp f)).symm
        filter_upwards [MemLp.coeFn_toLp (hmem f)] with x h1
        simp [h1] }
  have hL : ∀ f, (L f : α → ℝ) =ᵐ[μ] f := fun f => MemLp.coeFn_toLp (hmem f)
  have hbound : ∀ f, ‖L f‖ ≤ (μ Set.univ).toReal * ‖f‖ := by
    intro f
    have h1 : eLpNorm (f : α → ℝ) 1 μ ≤ μ Set.univ ^ (1 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal ‖f‖ :=
      eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable f) (ae_norm_le_norm_lpTop μ f)
    rw [Lp.norm_def, eLpNorm_congr_ae (hL f)]
    have h2 : (eLpNorm (f : α → ℝ) 1 μ).toReal ≤ (μ Set.univ).toReal * ‖f‖ := by
      have hne : μ Set.univ ^ (1 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal ‖f‖ ≠ ⊤ := by
        refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
        simp
      refine (ENNReal.toReal_mono hne h1).trans_eq ?_
      simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg f)]
    exact h2
  refine ⟨L.mkContinuous _ hbound, ?_, hL⟩
  intro f g hfg
  apply Lp.ext
  have h1 := hL f
  have h2 := hL g
  have h3 : (L f : α → ℝ) =ᵐ[μ] L g := by
    have : L f = L g := hfg
    rw [this]
  filter_upwards [h1, h2, h3] with x a b c
  rw [← a, ← b, c]

end LpTop

/-! ### Compactness of `C^{0,α} → L^∞(Ω)` -/

section Holder

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- The `ℓ^∞`-restriction of a bounded continuous function to a set. -/
private noncomputable def restrictBCF (K : Set (Ambient (n + 1))) (g : Ambient (n + 1) →ᵇ ℝ) :
    K →ᵇ ℝ :=
  g.compContinuous ⟨Subtype.val, continuous_subtype_val⟩

private theorem restrictBCF_apply (K : Set (Ambient (n + 1))) (g : Ambient (n + 1) →ᵇ ℝ)
    (x : K) : restrictBCF K g x = g x := rfl

/-- The image of the unit ball of the Hölder space, restricted to a compact set, has compact
closure in `C(K)`. This is the Arzelà–Ascoli argument. -/
private theorem isCompact_closure_restrict_ball {a : ℝ≥0} (ha : 0 < a)
    {K : Set (Ambient (n + 1))} (hK : IsCompact K) :
    IsCompact (closure ((fun g : HolderSpace a (Ambient (n + 1)) ℝ =>
      restrictBCF K g.toBoundedContinuousFunction) '' Metric.ball 0 1)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1 : ℝ) 1) isCompact_Icc _ ?_ ?_
  · rintro f x ⟨g, hg, rfl⟩
    have h1 : ‖g.toBoundedContinuousFunction (x : Ambient (n + 1))‖ ≤ ‖g‖ :=
      (g.toBoundedContinuousFunction.norm_coe_le_norm _).trans
        g.norm_toBoundedContinuousFunction_le
    have h2 : ‖g‖ < 1 := by simpa using hg
    have := abs_le.1 (show |g.toBoundedContinuousFunction (x : Ambient (n + 1))| ≤ 1 by
      rw [← Real.norm_eq_abs]; linarith)
    exact ⟨this.1, this.2⟩
  · intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε ^ ((a : ℝ)⁻¹), Real.rpow_pos_of_pos hε _, fun x hx => ?_⟩
    rintro ⟨_, g, hg, rfl⟩
    have h2 : ‖g‖ < 1 := by simpa using hg
    have hC : (nnHolderNorm a (g.toBoundedContinuousFunction : Ambient (n + 1) → ℝ) : ℝ) ≤ 1 := by
      have := TauCeti.nnHolderNorm_le_holderNorm (α := a) g.toBoundedContinuousFunction
      rw [TauCeti.HolderSpace.norm_eq_holderNorm] at h2
      linarith
    have hh := (g.memHolder.holderWith).dist_le (x₀ : Ambient (n + 1)) x
    have hd : dist (x₀ : Ambient (n + 1)) (x : Ambient (n + 1)) < ε ^ ((a : ℝ)⁻¹) := by
      have h' := hx
      rw [Subtype.dist_eq] at h'
      rw [dist_comm]
      exact h'
    have h3 : dist (x₀ : Ambient (n + 1)) x ^ (a : ℝ) < ε := by
      calc dist (x₀ : Ambient (n + 1)) x ^ (a : ℝ)
          < (ε ^ ((a : ℝ)⁻¹)) ^ (a : ℝ) :=
            Real.rpow_lt_rpow dist_nonneg hd (by exact_mod_cast ha)
        _ = ε := Real.rpow_inv_rpow hε.le (by exact_mod_cast ha.ne')
    calc dist (restrictBCF K g.toBoundedContinuousFunction x₀)
          (restrictBCF K g.toBoundedContinuousFunction x)
        = dist (g.toBoundedContinuousFunction (x₀ : Ambient (n + 1)))
            (g.toBoundedContinuousFunction x) := rfl
      _ ≤ (nnHolderNorm a (g.toBoundedContinuousFunction : Ambient (n + 1) → ℝ) : ℝ) *
            dist (x₀ : Ambient (n + 1)) x ^ (a : ℝ) := hh
      _ ≤ 1 * dist (x₀ : Ambient (n + 1)) x ^ (a : ℝ) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg dist_nonneg _)
      _ < ε := by rw [one_mul]; exact h3

/-- **Compactness of the Hölder space in `L^∞(Ω)`.** For a bounded open `Ω ⊆ ℝ^(n+1)` and
`a > 0`, the map sending a Hölder function to its class in `L^∞(Ω)` is a compact operator. -/
theorem exists_isCompactOperator_holderToLpTop
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1)))) {a : ℝ≥0} (ha : 0 < a) :
    ∃ S : HolderSpace a (Ambient (n + 1)) ℝ →L[ℝ]
        Lp ℝ ⊤ (volume.restrict (Ω : Set (Ambient (n + 1)))),
      IsCompactOperator S ∧ ∀ g : HolderSpace a (Ambient (n + 1)) ℝ,
        (S g : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))] g := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  set μ : Measure (Ambient (n + 1)) := volume.restrict (Ω : Set (Ambient (n + 1))) with hμ
  let toL : (Ambient (n + 1) →ᵇ ℝ) →L[ℝ] Lp ℝ ⊤ μ := BoundedContinuousFunction.toLp ⊤ μ ℝ
  let S : HolderSpace a (Ambient (n + 1)) ℝ →L[ℝ] Lp ℝ ⊤ μ :=
    toL.comp TauCeti.HolderSpace.toBoundedContinuousFunctionCLM
  have hcoe : ∀ g, (S g : Ambient (n + 1) → ℝ) =ᵐ[μ] g := fun g =>
    BoundedContinuousFunction.coeFn_toLp ⊤ μ ℝ g.toBoundedContinuousFunction
  refine ⟨S, ?_, hcoe⟩
  set K : Set (Ambient (n + 1)) := closure (Ω : Set (Ambient (n + 1))) with hK
  have hKc : IsCompact K := hb.isCompact_closure
  -- key estimate: the `L^∞(Ω)` norm is controlled by the sup over `K`
  have hkey : ∀ g h : HolderSpace a (Ambient (n + 1)) ℝ,
      ‖S g - S h‖ ≤ ‖restrictBCF K g.toBoundedContinuousFunction -
        restrictBCF K h.toBoundedContinuousFunction‖ := by
    intro g h
    have hae : ∀ᵐ x ∂μ, x ∈ (Ω : Set (Ambient (n + 1))) := by
      rw [hμ]; exact ae_restrict_mem Ω.isOpen.measurableSet
    have hnn := norm_nonneg (restrictBCF K g.toBoundedContinuousFunction -
        restrictBCF K h.toBoundedContinuousFunction)
    have := Lp.norm_le_of_ae_bound (μ := μ) (f := S g - S h) hnn (by
      filter_upwards [Lp.coeFn_sub (S g) (S h), hcoe g, hcoe h, hae] with x h1 h2 h3 h4
      have hxK : x ∈ K := subset_closure h4
      rw [h1, Pi.sub_apply, h2, h3]
      have := (restrictBCF K g.toBoundedContinuousFunction -
        restrictBCF K h.toBoundedContinuousFunction).norm_coe_le_norm ⟨x, hxK⟩
      simpa [restrictBCF_apply] using this)
    simpa using this
  refine (isCompactOperator_iff_isCompact_closure_image_ball S.toLinearMap zero_lt_one).2 ?_
  have hA := isCompact_closure_restrict_ball ha hKc
  have htb : TotallyBounded (closure (⇑S '' Metric.ball (0 : HolderSpace a
      (Ambient (n + 1)) ℝ) 1)) := by
    rw [totallyBounded_closure]
    have hAtb : TotallyBounded ((fun g : HolderSpace a (Ambient (n + 1)) ℝ =>
        restrictBCF K g.toBoundedContinuousFunction) '' Metric.ball 0 1) :=
      hA.totallyBounded.subset subset_closure
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨t, htA, htf, hcov⟩ :=
      totallyBounded_iff_subset.1 hAtb _ (Metric.dist_mem_uniformity hε)
    choose g hg using fun f : t => htA f.2
    refine ⟨Set.range fun f : t => S (g f), (by haveI := htf.to_subtype; exact Set.finite_range _),
      ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      have hmem : restrictBCF K u.toBoundedContinuousFunction ∈
          (fun g : HolderSpace a (Ambient (n + 1)) ℝ =>
            restrictBCF K g.toBoundedContinuousFunction) '' Metric.ball 0 1 := ⟨u, hu, rfl⟩
      obtain ⟨f, hft, hlt⟩ := Set.mem_iUnion₂.1 (hcov hmem)
      simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
      refine ⟨S (g ⟨f, hft⟩), ⟨⟨f, hft⟩, rfl⟩, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hgf : restrictBCF K (g ⟨f, hft⟩).toBoundedContinuousFunction = f := (hg ⟨f, hft⟩).2
      have hd : dist (restrictBCF K u.toBoundedContinuousFunction) f < ε := hlt
      refine lt_of_le_of_lt (hkey u (g ⟨f, hft⟩)) ?_
      rw [hgf, ← dist_eq_norm]
      exact hd
  exact htb.isCompact_of_isClosed isClosed_closure

end Holder

/-! ### The Sobolev embedding -/

section Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

set_option maxHeartbeats 400000 in
-- the elaboration of the Sobolev-space coercions is heavy
/-- The finite-exponent case of the compact embedding `W^{1,p}(Ω) → L^∞(Ω)`. -/
private theorem exists_isCompactOperator_valueTop_of_ne_top
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p) (hp' : p ≠ ⊤) :
    ∃ T : W1p volume Ω p →L[ℝ] Lp ℝ ⊤ (volume.restrict (Ω : Set (Ambient (n + 1)))),
      IsCompactOperator T ∧ ∀ u : W1p volume Ω p,
        (T u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
          TauCeti.W1p.value u := by
  lift p to ℝ≥0 using hp'
  have hfr : (finrank ℝ (Ambient (n + 1)) : ℝ≥0) < p := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hp
  have ha : 0 < 1 - (finrank ℝ (Ambient (n + 1)) : ℝ≥0) / p := by
    refine tsub_pos_of_lt ?_
    exact (div_lt_one (zero_le.trans_lt hfr)).2 hfr
  obtain ⟨ext, hext⟩ := exists_extensionL_of_hasLipschitzBoundary hb hΩ isOpen_univ
    (Set.subset_univ _) (p : ℝ≥0∞)
  obtain ⟨S, hS, hSv⟩ := exists_isCompactOperator_holderToLpTop (Ω := Ω) hb ha
  let M := morreyEmbedding (mu := (volume : Measure (Ambient (n + 1)))) hfr
  refine ⟨S.comp (M.comp ext), ?_, fun u => ?_⟩
  · have := hS.comp_clm (M.comp ext)
    exact this
  · have h1 := hSv (M (ext u))
    have h2 : TauCeti.W1p.value (w1p_restrictL le_top (ext u)) =ᵐ[volume.restrict
        (Ω : Set (Ambient (n + 1)))] TauCeti.W1p.value (ext u) :=
      w1p_value_restrictL_ae le_top (ext u)
    have h3 : TauCeti.W1p.value (ext u) =ᵐ[volume] M (ext u) :=
      value_ae_eq_morreyEmbedding hfr (ext u)
    have h3' : TauCeti.W1p.value (ext u) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        M (ext u) := ae_restrict_of_ae h3
    have h4 := (hext u).1
    have h5 : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict
        (Ω : Set (Ambient (n + 1)))] TauCeti.W1p.value (ext u) :=
      (Filter.EventuallyEq.of_eq (congrArg (fun v : W1p volume Ω p =>
        (TauCeti.W1p.value v : Ambient (n + 1) → ℝ)) h4)).symm.trans h2
    exact h1.trans (h3'.symm.trans h5.symm)

/-- Lowering the exponent from `∞` to `r` on a bounded domain, as a continuous linear map. -/
private theorem exists_clm_ofExponentLE_top
    [IsFiniteMeasure (volume.restrict (Ω : Set (Ambient (n + 1))))]
    {r : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ (⊤ : ℝ≥0∞))] :
    ∃ L : W1p volume Ω ⊤ →L[ℝ] W1p volume Ω r,
      ∀ u, L u = TauCeti.W1p.ofExponentLE (le_top : r ≤ ⊤) u := by
  set μ : Measure (Ambient (n + 1)) := volume.restrict (Ω : Set (Ambient (n + 1))) with hμ
  let L₀ : W1p volume Ω ⊤ →ₗ[ℝ] W1p volume Ω r :=
    { toFun := TauCeti.W1p.ofExponentLE (le_top : r ≤ ⊤)
      map_add' := TauCeti.W1p.ofExponentLE_add _
      map_smul' := TauCeti.W1p.ofExponentLE_smul _ }
  set K : ℝ≥0∞ := μ Set.univ ^ (1 / r.toReal - 1 / (⊤ : ℝ≥0∞).toReal) with hK
  have h0 : (0 : ℝ) ≤ 1 / r.toReal - 1 / (⊤ : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_top, div_zero, sub_zero]
    positivity
  have hKt : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h0 (measure_ne_top μ _)
  refine ⟨L₀.mkContinuous K.toReal fun u => ?_, fun u => rfl⟩
  have h1 : ‖L₀ u‖ = (eLpNorm (⇑(u : TauCeti.Sobolev1JetLp volume Ω ⊤)) r μ).toReal := by
    change ‖((TauCeti.W1p.ofExponentLE (le_top : r ≤ ⊤) u : W1p volume Ω r) :
      TauCeti.Sobolev1JetLp volume Ω r)‖ = _
    rw [TauCeti.W1p.coe_ofExponentLE, Lp.norm_def]
  have h2 : ‖u‖ = (eLpNorm (⇑(u : TauCeti.Sobolev1JetLp volume Ω ⊤)) ⊤ μ).toReal := by
    change ‖(u : TauCeti.Sobolev1JetLp volume Ω ⊤)‖ = _
    rw [Lp.norm_def]
  have h3 : eLpNorm (⇑(u : TauCeti.Sobolev1JetLp volume Ω ⊤)) r μ ≤
      K * eLpNorm (⇑(u : TauCeti.Sobolev1JetLp volume Ω ⊤)) ⊤ μ := by
    rw [mul_comm]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top (Lp.aestronglyMeasurable _)
  rw [h1, h2, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hKt (Lp.eLpNorm_ne_top _)) h3

set_option maxHeartbeats 1000000 in
-- the elaboration of the Sobolev-space coercions is heavy
/-- **Compact embedding `W^{1,p}(Ω) → L^∞(Ω)` for `n + 1 < p ≤ ∞`.** On a bounded open
`Ω ⊆ ℝ^(n+1)` with Lipschitz boundary the value map is a compact operator into `L^∞(Ω)`
(compare Gilbarg and Trudinger, *Elliptic Partial Differential Equations of Second Order*,
2nd ed., Theorem 7.26 (ii), p. 171, which gives compactness into `C^{0,β}(Ω̄)` for finite `p`).
The case `p = ∞` factors through the exponent `n + 2`. -/
theorem exists_isCompactOperator_valueTop_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p) :
    ∃ T : W1p volume Ω p →L[ℝ] Lp ℝ ⊤ (volume.restrict (Ω : Set (Ambient (n + 1)))),
      IsCompactOperator T ∧ ∀ u : W1p volume Ω p,
        (T u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
          TauCeti.W1p.value u := by
  by_cases hpt : p = ⊤
  · subst hpt
    have hr1 : (1 : ℝ≥0∞) ≤ ((n + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    have : Fact (1 ≤ ((n + 2 : ℕ) : ℝ≥0∞)) := ⟨hr1⟩
    have : IsFiniteMeasure (volume.restrict (Ω : Set (Ambient (n + 1)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
    have hlt : ((n + 1 : ℕ) : ℝ≥0∞) < ((n + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self _
    have hrt : ((n + 2 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    obtain ⟨L, hL⟩ := exists_clm_ofExponentLE_top (Ω := Ω) (r := ((n + 2 : ℕ) : ℝ≥0∞))
    obtain ⟨T, hTc, hT⟩ := exists_isCompactOperator_valueTop_of_ne_top hb hΩ hlt hrt
    refine ⟨T.comp L, hTc.comp_clm L, fun u => ?_⟩
    have h1 := hT (L u)
    rw [hL] at h1
    change (T (L u) : Ambient (n + 1) → ℝ) =ᵐ[_] _
    rw [hL]
    exact h1.trans (TauCeti.W1p.value_ofExponentLE_ae _ u)
  · exact exists_isCompactOperator_valueTop_of_ne_top hb hΩ hp hpt

end Sobolev

end AnalysisBase.Sobolev
