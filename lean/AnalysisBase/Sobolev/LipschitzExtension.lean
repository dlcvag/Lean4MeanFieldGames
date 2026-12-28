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
import AnalysisBase.Sobolev.LipschitzExtensionAux
import AnalysisBase.Sobolev.LipschitzExtensionOps
import AnalysisBase.Sobolev.LipschitzExtensionChart

/-!
# Extension, density, embedding and compactness on bounded Lipschitz domains

Let `Ω` be a bounded open subset of `ℝ^(n+1)` with Lipschitz boundary
(`AnalysisBase.Domains.HasLipschitzBoundary`).  Following Evans, *Partial Differential Equations*,
§5.4, Theorem 1 and its corollaries (§5.5, §5.6, §5.7), we prove:

* `exists_extensionL_of_hasLipschitzBoundary`: a bounded linear extension operator
  `W^{1,p}(Ω) → W^{1,p}(ℝ^(n+1))`, `1 ≤ p ≤ ∞`, inverse to restriction, with values vanishing
  outside a given neighbourhood of `closure Ω`.
* `dense_contDiff_hasCompactSupport_of_hasLipschitzBoundary`: density of restrictions of smooth
  compactly supported functions, `p < ∞`.
* `exists_eLpNorm_le_of_hasLipschitzBoundary`: the Sobolev embedding `W^{1,p}(Ω) ⊆ L^{p⋆}(Ω)`.
* `isCompactOperator_valueL_of_hasLipschitzBoundary`: Rellich–Kondrachov compactness.

The extension is a finite sum of continuous linear pieces: a smooth partition of unity on
`closure Ω` subordinate to `Ω` and finitely many chart balls; the interior piece is a localization
(`w1p_localizeL`), and each boundary piece is `exists_localExtension`.
-/

open MeasureTheory TopologicalSpace Filter Module
open scoped ContDiff ENNReal Topology Manifold
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

set_option maxHeartbeats 1000000 in
-- the statement and proof involve large instance unification problems
/-- Extension: a bounded linear operator `W^{1,p}(Ω) → W^{1,p}(ℝ^(n+1))`, `1 ≤ p ≤ ∞`, inverse to
restriction, whose values vanish outside a given open neighbourhood `V` of `closure Ω`. -/
theorem exists_extensionL_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {V : Set (Ambient (n + 1))} (hVo : IsOpen V) (hV : closure (Ω : Set (Ambient (n + 1))) ⊆ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ ext : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (Ambient (n + 1))) p,
      ∀ u : W1p volume Ω p, w1p_restrictL le_top (ext u) = u ∧
        ∀ᵐ x ∂(volume : Measure (Ambient (n + 1))), x ∉ V → TauCeti.W1p.value (ext u) x = 0 := by
  classical
  have hfr : IsCompact (frontier (Ω : Set (Ambient (n + 1)))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  choose c hc using fun x : frontier (Ω : Set (Ambient (n + 1))) => hΩ x x.2
  obtain ⟨t, ht⟩ := hfr.elim_finite_subcover
    (fun x : frontier (Ω : Set (Ambient (n + 1))) =>
      Metric.ball (x : Ambient (n + 1)) (c x).radius ∩ V)
    (fun x => Metric.isOpen_ball.inter hVo)
    (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (c ⟨y, hy⟩).radius_pos,
      hV (frontier_subset_closure hy)⟩)
  -- the open cover of `closure Ω`, indexed by `Option t`
  let U : Option t → Set (Ambient (n + 1)) := fun i =>
    i.elim (Ω : Set (Ambient (n + 1))) fun x =>
      Metric.ball ((x.1 : frontier (Ω : Set (Ambient (n + 1)))) : Ambient (n + 1))
        (c x.1).radius ∩ V
  have hUo : ∀ i, IsOpen (U i) := by
    rintro (_ | x)
    · exact Ω.isOpen
    · exact Metric.isOpen_ball.inter hVo
  have hUb : ∀ i, Bornology.IsBounded (U i) := by
    rintro (_ | x)
    · exact hb
    · exact Metric.isBounded_ball.subset Set.inter_subset_left
  have hcov : closure (Ω : Set (Ambient (n + 1))) ⊆ ⋃ i, U i := by
    intro y hy
    by_cases hyΩ : y ∈ (Ω : Set (Ambient (n + 1)))
    · exact Set.mem_iUnion.2 ⟨none, hyΩ⟩
    · have hyf : y ∈ frontier (Ω : Set (Ambient (n + 1))) := by
        rw [Ω.isOpen.frontier_eq]
        exact ⟨hy, hyΩ⟩
      have h := ht hyf
      simp only [Set.mem_iUnion] at h
      obtain ⟨x, hx, hyx⟩ := h
      exact Set.mem_iUnion.2 ⟨some ⟨x, hx⟩, hyx⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := Option t)
    𝓘(ℝ, Ambient (n + 1)) isClosed_closure U hUo hcov
  have hψ : ∀ i, ContDiff ℝ ∞ (fun y => f i y) := fun i =>
    contMDiff_iff_contDiff.1 (f i).contMDiff
  have hψc : ∀ i, HasCompactSupport (fun y => f i y) := fun i =>
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb i).subset (hf i))
  have hsum : ∀ y ∈ (Ω : Set (Ambient (n + 1))), ∑ i, f i y = 1 := fun y hy => by
    have := f.sum_eq_one (subset_closure hy)
    rwa [finsum_eq_sum_of_fintype] at this
  have hpiece : ∀ i : Option t, ∃ T : W1p volume Ω p →L[ℝ]
      W1p volume (⊤ : Opens (Ambient (n + 1))) p, ∀ u : W1p volume Ω p,
      (∀ᵐ y ∂(volume.restrict (Ω : Set (Ambient (n + 1)))),
        TauCeti.W1p.value (T u) y = f i y * TauCeti.W1p.value u y) ∧
      ∀ᵐ y ∂(volume : Measure (Ambient (n + 1))), y ∉ V → TauCeti.W1p.value (T u) y = 0 := by
    rintro (_ | x)
    · -- the interior piece
      have hsub : tsupport (fun y => f none y) ⊆ (Ω : Set (Ambient (n + 1))) := hf none
      obtain ⟨T, hT⟩ := exists_localizeL (p := p) (U := Ω) (Ω := ⊤) (le_top : Ω ≤ ⊤)
        (hψ none) (hψc none) (fun y hy => hsub hy.2)
      refine ⟨T, fun u => ⟨?_, ?_⟩⟩
      · have h' := ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)) (hT u)
        filter_upwards [h', ae_restrict_mem Ω.isOpen.measurableSet] with y e hy
        exact e.trans (Set.indicator_of_mem hy _)
      · filter_upwards [ae_of_ae_restrict_top (hT u)] with y e hy
        have hyΩ : y ∉ (Ω : Set (Ambient (n + 1))) := fun h' => hy (hV (subset_closure h'))
        exact e.trans (Set.indicator_of_notMem hyΩ _)
    · -- a boundary piece
      have hWo : IsOpen (U (some x)) := hUo (some x)
      have hWb : Bornology.IsBounded (U (some x)) := hUb (some x)
      obtain ⟨η, hη, hηc, hηs, hη1⟩ := exists_smooth_one_on (isClosed_tsupport _) hWo hWb
        (hf (some x))
      have hWsub : U (some x) ⊆ Metric.ball ((x.1 : frontier (Ω : Set (Ambient (n + 1)))) :
          Ambient (n + 1)) (c x.1).radius := Set.inter_subset_left
      obtain ⟨T, hT⟩ := exists_localExtension Ω (c x.1) (hc x.1) (p := p)
        (ψ := fun y => f (some x) y) (η := η) (hψ _) (hψc _)
        ((hf (some x)).trans hWsub) hη hηc (hηs.trans hWsub) hη1
      refine ⟨T, fun u => ⟨(hT u).1, ?_⟩⟩
      filter_upwards [(hT u).2] with y e hy
      exact e (fun h => hy (Set.inter_subset_right (hηs h)))
  choose T hT using hpiece
  exact exists_extensionL_of_pieces T (fun i y => f i y) hsum
    (fun i u => (hT i u).1) (fun i u => (hT i u).2)

/-- A neighbourhood of the closure of a bounded set: a ball. -/
private theorem exists_ball_closure_subset (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1)))) :
    ∃ R : ℝ, closure (Ω : Set (Ambient (n + 1))) ⊆ Metric.ball (0 : Ambient (n + 1)) R := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : Ambient (n + 1))
  exact ⟨R + 1, (closure_mono hR).trans (Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (by linarith)))⟩

set_option maxHeartbeats 1000000 in
-- the statement and proof involve large instance unification problems
/-- Density, for `p < ∞`, of the restrictions to `Ω` of smooth functions with compact support. -/
theorem dense_contDiff_hasCompactSupport_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Dense {u : W1p volume Ω p | ∃ f : Ambient (n + 1) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        f} := by
  obtain ⟨R, hR⟩ := exists_ball_closure_subset hb
  obtain ⟨ext, hext⟩ := exists_extensionL_of_hasLipschitzBoundary hb hΩ
    (Metric.isOpen_ball (x := (0 : Ambient (n + 1))) (ε := R)) hR p
  intro u
  have hu : w1p_restrictL (le_top : Ω ≤ ⊤) (ext u) = u := (hext u).1
  have hmem : ext u ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ (volume :
      Measure (Ambient (n + 1))) ⊤ p)) := TauCeti.W1p.denseRange_ofTestFunctionₗ_top hp (ext u)
  have h1 := image_closure_subset_closure_image
    (w1p_restrictL (le_top : Ω ≤ ⊤) (mu := (volume : Measure (Ambient (n + 1))))
      (p := p)).continuous ⟨_, hmem, rfl⟩
  rw [hu] at h1
  refine closure_mono ?_ h1
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  refine ⟨φ, φ.contDiff, φ.hasCompactSupport, ?_⟩
  have e1 := w1p_value_restrictL_ae (le_top : Ω ≤ ⊤)
    (TauCeti.W1p.ofTestFunctionₗ (volume : Measure (Ambient (n + 1))) ⊤ p φ)
  have e2 := ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤))
    (TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure (Ambient (n + 1))))
      (Omega := ⊤) p φ)
  rw [TauCeti.W1p.value_ofTestFunctionₗ] at e1
  filter_upwards [e1, e2] with y a b
  exact a.trans b

set_option maxHeartbeats 1000000 in
-- the statement and proof involve large instance unification problems
/-- Sobolev embedding: for `1 ≤ p < n + 1` and `1 / p⋆ = 1 / p - 1 / (n + 1)`,
`‖u‖_{L^{p⋆}(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}`. -/
theorem exists_eLpNorm_le_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = p⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) pstar
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ C * ‖u‖ₑ := by
  obtain ⟨R, hR⟩ := exists_ball_closure_subset hb
  obtain ⟨ext, hext⟩ := exists_extensionL_of_hasLipschitzBoundary hb hΩ
    (Metric.isOpen_ball (x := (0 : Ambient (n + 1))) (ε := R)) hR p
  have hexp' : pstar⁻¹ + (finrank ℝ (Ambient (n + 1)) : ℝ≥0∞)⁻¹ = p⁻¹ := by
    rwa [finrank_euclideanSpace_fin]
  refine ⟨(SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Ambient (n + 1))) p.toReal : ℝ≥0∞)
    * ‖ext‖ₑ, ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top, fun u => ?_⟩
  have e : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        (TauCeti.W1p.value (ext u) : Ambient (n + 1) → ℝ) := by
    have := w1p_value_restrictL_ae (le_top : Ω ≤ ⊤) (ext u)
    rwa [(hext u).1] at this
  calc eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) pstar
        (volume.restrict (Ω : Set (Ambient (n + 1))))
      = eLpNorm (TauCeti.W1p.value (ext u) : Ambient (n + 1) → ℝ) pstar
        (volume.restrict (Ω : Set (Ambient (n + 1)))) := eLpNorm_congr_ae e
    _ ≤ eLpNorm (TauCeti.W1p.value (ext u) : Ambient (n + 1) → ℝ) pstar volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Ambient (n + 1))) p.toReal : ℝ≥0∞)
          * ‖TauCeti.W1p.gradient (ext u)‖ₑ :=
        gagliardo_nirenberg_sobolev_wholeSpace hpstar hexp' (ext u)
    _ ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Ambient (n + 1))) p.toReal : ℝ≥0∞)
          * ‖ext u‖ₑ :=
        by gcongr; exact enorm_le_iff_norm_le.2 (TauCeti.W1p.norm_gradient_le _)
    _ ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Ambient (n + 1))) p.toReal : ℝ≥0∞)
          * (‖ext‖ₑ * ‖u‖ₑ) :=
        by gcongr; exact ext.le_opENorm u
    _ = _ := (mul_assoc _ _ _).symm

set_option maxHeartbeats 1000000 in
-- the statement and proof involve large instance unification problems
/-- Rellich–Kondrachov: for `p < ∞`, the value map `W^{1,p}(Ω) → Lᵖ(Ω)` is compact. -/
theorem isCompactOperator_valueL_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsCompactOperator (TauCeti.W1p.valueL : W1p volume Ω p →L[ℝ]
      Lp ℝ p (volume.restrict (Ω : Set (Ambient (n + 1))))) := by
  obtain ⟨R, hR⟩ := exists_ball_closure_subset hb
  obtain ⟨ext, hext⟩ := exists_extensionL_of_hasLipschitzBoundary hb hΩ
    (Metric.isOpen_ball (x := (0 : Ambient (n + 1))) (ε := R)) hR p
  obtain ⟨V', hV'⟩ : ∃ V' : Opens (Ambient (n + 1)),
      (V' : Set (Ambient (n + 1))) = Metric.ball (0 : Ambient (n + 1)) (R + 1) :=
    ⟨⟨_, Metric.isOpen_ball⟩, rfl⟩
  have hΩV' : (Ω : Set (Ambient (n + 1))) ⊆ (V' : Set (Ambient (n + 1))) := by
    rw [hV']
    exact fun y hy => Metric.ball_subset_ball (by linarith) (hR (subset_closure hy))
  have hKV' : Metric.closedBall (0 : Ambient (n + 1)) R ⊆ (V' : Set (Ambient (n + 1))) := by
    rw [hV']
    exact Metric.closedBall_subset_ball (by linarith)
  have hV'b : Bornology.IsBounded (V' : Set (Ambient (n + 1))) := by
    rw [hV']
    exact Metric.isBounded_ball
  obtain ⟨F, hF⟩ : ∃ F : W1p volume Ω p →L[ℝ] W1p volume V' p, ∀ u : W1p volume Ω p,
      ∀ᵐ x ∂(volume.restrict (V' : Set (Ambient (n + 1)))),
        TauCeti.W1p.value (F u) x = TauCeti.W1p.value (ext u) x :=
    ⟨(w1p_restrictL (le_top : V' ≤ ⊤)).comp ext,
      fun u => w1p_value_restrictL_ae (le_top : V' ≤ ⊤) (ext u)⟩
  have hFmem : ∀ u, F u ∈ (w1p0Submodule volume V' p).toSubmodule := fun u => by
    have h : F u ∈ w1p0Submodule volume V' p := by
      refine w1p_mem_w1p0Submodule_of_isCompact hp (isCompact_closedBall (0 : Ambient (n + 1)) R)
        hKV' ?_
      filter_upwards [hF u, ae_restrict_of_ae (hext u).2] with x e1 e2 hx
      rw [e1]
      exact e2 fun h => hx (Metric.ball_subset_closedBall h)
    simpa using h
  obtain ⟨F0, hF0⟩ : ∃ F0 : W1p volume Ω p →L[ℝ] W1p0 volume V' p, ∀ u : W1p volume Ω p,
      ((F0 u : W1p0 volume V' p) : W1p volume V' p) = F u :=
    ⟨F.codRestrict (w1p0Submodule volume V' p).toSubmodule hFmem, fun u => rfl⟩
  have hcomp := (w1p0_isCompactOperator_valueL (mu := (volume : Measure (Ambient (n + 1))))
    (Omega := V') hp hV'b).comp_clm F0
  obtain ⟨Rst, hRst⟩ := exists_restrictLpL (p := p) (U := Ω) (V := V')
    (SetLike.coe_subset_coe.1 hΩV')
  have hEq : (TauCeti.W1p.valueL : W1p volume Ω p →L[ℝ]
      Lp ℝ p (volume.restrict (Ω : Set (Ambient (n + 1))))) =
        Rst.comp ((TauCeti.W1p0.valueL (mu := (volume : Measure (Ambient (n + 1))))
          (Omega := V') (p := p)).comp F0) := by
    ext u : 1
    apply Lp.ext
    have e1 : (TauCeti.W1p.value u : Ambient (n + 1) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
          (TauCeti.W1p.value (ext u) : Ambient (n + 1) → ℝ) := by
      have := w1p_value_restrictL_ae (le_top : Ω ≤ ⊤) (ext u)
      rwa [(hext u).1] at this
    have e6 := ae_restrict_of_ae_restrict_of_subset hΩV' (hF u)
    simp only [ContinuousLinearMap.comp_apply]
    filter_upwards [e1, hRst (TauCeti.W1p0.valueL (mu := (volume : Measure (Ambient (n + 1))))
      (Omega := V') (p := p) (F0 u)), e6] with y a b c
    have d : TauCeti.W1p0.valueL (mu := (volume : Measure (Ambient (n + 1)))) (Omega := V')
        (p := p) (F0 u) = TauCeti.W1p.value (F u) := by
      rw [TauCeti.W1p0.valueL_apply, hF0]
    have d' : (TauCeti.W1p0.valueL (mu := (volume : Measure (Ambient (n + 1)))) (Omega := V')
        (p := p) (F0 u) : Ambient (n + 1) → ℝ) y =
          (TauCeti.W1p.value (F u) : Ambient (n + 1) → ℝ) y :=
      congrFun (congrArg (fun f : Lp ℝ p (volume.restrict (V' : Set (Ambient (n + 1)))) =>
        (f : Ambient (n + 1) → ℝ)) d) y
    exact ((a.trans c.symm).trans d'.symm).trans b.symm
  rw [hEq]
  exact hcomp.clm_comp Rst

end AnalysisBase.Sobolev
