/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.AlmostPeriodic
import PDEBase.Spec.HamiltonJacobi.AlmostPeriodicHamiltonian

/-!
# Almost Periodic Hamiltonians and a Quasi-Periodic Example

This module formalizes Definition 5.3 (`def: almost periodic H`, `chapter-almostperiodic.tex`,
lines 95–102), the separable Hamiltonian construction `H(y, p) = G(p) - V(y)`, and Example 5.4
(`chapter-almostperiodic.tex`, lines 115–123; basic assumptions lines 105–113) from Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*.

## Main definitions

Both are in `PDEBase.Spec.HamiltonJacobi.AlmostPeriodicHamiltonian`.

* `PDEBase.HamiltonJacobi.translateInSpace`: translates a bounded continuous function on
  `ℝⁿ × closedBall 0 R` in the space variable `y`.
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicInSpace`: Definition 5.3 — for every `R > 0`, `H`
  restricts to a bounded uniformly continuous function on `ℝⁿ × closedBall 0 R` whose family of
  space-translates is relatively compact in the uniform norm.

## Main results

* `isAlmostPeriodicInSpace_iff_totallyBounded`: equivalence with total boundedness of translates.
* `isAlmostPeriodicInSpace_const_momentum_iff`: for `p`-independent Hamiltonians `(y, p) ↦ V y`,
  `IsAlmostPeriodicInSpace` agrees with `AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic V`.
* `isAlmostPeriodicInSpace_sub`: if `G` is continuous and `V` is almost periodic, then
  `H(y, p) = G(p) - V(y)` is almost periodic in space.
* `example_quasiperiodic_isAlmostPeriodicInSpace` and `example_quasiperiodic_coercive`:
  Example 5.4, `H(y, p) = |p| - (2 - cos y - cos(√2 y))` in dimension `1`.
-/

open BoundedContinuousFunction Filter Metric Set Topology
open AnalysisBase.FunctionalAnalysis

namespace PDEBase.HamiltonJacobi

@[simp]
private lemma translateInSpace_apply {n : ℕ} {R : ℝ}
    (h : (EuclideanSpace ℝ (Fin n) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    translateInSpace h z q = h (q.1 + z, q.2) := rfl

/-! `translateInSpace` and `IsAlmostPeriodicInSpace` (Definition 5.3) are in
`PDEBase.Spec.HamiltonJacobi.AlmostPeriodicHamiltonian`. -/

/-- Since `(ℝⁿ × closedBall 0 R) →ᵇ ℝ` is complete, `IsAlmostPeriodicInSpace H` is equivalent to
total boundedness of the family of space-translates on each `ℝⁿ × closedBall 0 R`. -/
theorem isAlmostPeriodicInSpace_iff_totallyBounded {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAlmostPeriodicInSpace H ↔
      ∀ R : ℝ, 0 < R →
        ∃ h : (EuclideanSpace ℝ (Fin n) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →ᵇ ℝ,
          (∀ y p, h (y, p) = H y p.1) ∧
          UniformContinuous h ∧
          TotallyBounded (Set.range (translateInSpace h)) := by
  unfold IsAlmostPeriodicInSpace
  constructor
  · intro hAP R hR
    obtain ⟨h, hEq, huc, hcomp⟩ := hAP R hR
    exact ⟨h, hEq, huc, hcomp.totallyBounded.subset subset_closure⟩
  · intro hTB R hR
    obtain ⟨h, hEq, huc, htb⟩ := hTB R hR
    exact ⟨h, hEq, huc, isCompact_iff_totallyBounded_isComplete.mpr
      ⟨htb.closure, isClosed_closure.isComplete⟩⟩

/-! ### Lifting and restricting between `ℝⁿ →ᵇ ℝ` and `(ℝⁿ × closedBall 0 R) →ᵇ ℝ` -/

private noncomputable def liftSpace {n : ℕ} (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    (EuclideanSpace ℝ (Fin n) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun q => f q.1, f.continuous.comp continuous_fst⟩
    (2 * ‖f‖) (fun q₁ q₂ => by
      dsimp only [ContinuousMap.coe_mk]
      calc dist (f q₁.1) (f q₂.1)
          ≤ ‖f q₁.1‖ + ‖f q₂.1‖ := dist_le_norm_add_norm _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ = 2 * ‖f‖ := (two_mul _).symm)

private lemma continuous_liftSpace {n : ℕ} (R : ℝ) :
    Continuous (liftSpace (n := n) R) := by
  refine LipschitzWith.continuous (K := 1) fun f g => ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun q => ?_
  exact BoundedContinuousFunction.dist_coe_le_dist q.1

private lemma translateInSpace_liftSpace {n : ℕ} (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    translateInSpace (liftSpace R f) z =
      liftSpace R (AnalysisBase.FunctionalAnalysis.translate f z) := by
  ext q
  rfl

private noncomputable def evalZeroMomentum {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (h : (EuclideanSpace ℝ (Fin n) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →ᵇ ℝ) :
    EuclideanSpace ℝ (Fin n) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => h (y, ⟨0, Metric.mem_closedBall_self hR⟩),
      h.continuous.comp (continuous_id.prodMk continuous_const)⟩
    (2 * ‖h‖) (fun y₁ y₂ => by
      dsimp only [ContinuousMap.coe_mk]
      calc dist (h (y₁, ⟨0, Metric.mem_closedBall_self hR⟩))
              (h (y₂, ⟨0, Metric.mem_closedBall_self hR⟩))
          ≤ ‖h (y₁, ⟨0, Metric.mem_closedBall_self hR⟩)‖ +
              ‖h (y₂, ⟨0, Metric.mem_closedBall_self hR⟩)‖ := dist_le_norm_add_norm _ _
        _ ≤ ‖h‖ + ‖h‖ := add_le_add (h.norm_coe_le_norm _) (h.norm_coe_le_norm _)
        _ = 2 * ‖h‖ := (two_mul _).symm)

private lemma continuous_evalZeroMomentum {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    Continuous (evalZeroMomentum (n := n) hR) := by
  refine LipschitzWith.continuous (K := 1) fun h₁ h₂ => ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun y => ?_
  let p₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := ⟨0, Metric.mem_closedBall_self hR⟩
  exact BoundedContinuousFunction.dist_coe_le_dist (y, p₀)

/-- For a Hamiltonian independent of the momentum variable `p`, `IsAlmostPeriodicInSpace` agrees
with `AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic`. -/
theorem isAlmostPeriodicInSpace_const_momentum_iff {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    IsAlmostPeriodicInSpace (fun y _ => V y) ↔
      AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic V := by
  constructor
  · intro hAP
    obtain ⟨h, hEq, huc, hcomp⟩ := hAP 1 zero_lt_one
    let p₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hV_uc : UniformContinuous V := by
      have h1 : UniformContinuous (fun y : EuclideanSpace ℝ (Fin n) => (y, p₀)) :=
        uniformContinuous_id.prodMk uniformContinuous_const
      have hfun : (fun y : EuclideanSpace ℝ (Fin n) => h (y, p₀)) = (V : _ → ℝ) :=
        funext fun y => hEq y p₀
      rw [← hfun]
      exact huc.comp h1
    have hV_comp :
        IsCompact (closure (Set.range (AnalysisBase.FunctionalAnalysis.translate V))) := by
      have himg : IsCompact (evalZeroMomentum zero_le_one ''
          closure (Set.range (translateInSpace h))) :=
        hcomp.image (continuous_evalZeroMomentum zero_le_one)
      have hsub : Set.range (AnalysisBase.FunctionalAnalysis.translate V) ⊆
          evalZeroMomentum zero_le_one '' closure (Set.range (translateInSpace h)) := by
        rintro _ ⟨z, rfl⟩
        refine ⟨translateInSpace h z, subset_closure ⟨z, rfl⟩, ?_⟩
        ext y
        exact hEq (y + z) p₀
      exact himg.of_isClosed_subset isClosed_closure (closure_minimal hsub himg.isClosed)
    exact ⟨hV_uc, hV_comp⟩
  · rintro ⟨huc, hcomp⟩ R _hR
    refine ⟨liftSpace R V, fun _ _ => rfl, huc.comp uniformContinuous_fst, ?_⟩
    have himg : IsCompact
        (liftSpace R '' closure (Set.range (AnalysisBase.FunctionalAnalysis.translate V))) :=
      hcomp.image (continuous_liftSpace R)
    have hsub : Set.range (translateInSpace (liftSpace R V)) ⊆
        liftSpace R '' closure (Set.range (AnalysisBase.FunctionalAnalysis.translate V)) := by
      rintro _ ⟨z, rfl⟩
      exact ⟨AnalysisBase.FunctionalAnalysis.translate V z, subset_closure ⟨z, rfl⟩,
        (translateInSpace_liftSpace R V z).symm⟩
    exact himg.of_isClosed_subset isClosed_closure (closure_minimal hsub himg.isClosed)

/-! ### Separable Hamiltonians `H(y, p) = G(p) - V(y)` -/

/-- If `G : ℝⁿ → ℝ` is continuous and `V : ℝⁿ →ᵇ ℝ` is almost periodic, then the separable
Hamiltonian `H(y, p) = G(p) - V(y)` is almost periodic in the space variable `y`. -/
theorem isAlmostPeriodicInSpace_sub {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG : Continuous G)
    {V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ}
    (hV : AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic V) :
    IsAlmostPeriodicInSpace (fun y p => G p - V y) := by
  intro R hR
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall 0 R
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_iff_compactSpace.mp hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hC0 : 0 ≤ C := by
    have h0 := hC 0 (Metric.mem_closedBall_self hR.le)
    exact le_trans (norm_nonneg _) h0
  let gR : (EuclideanSpace ℝ (Fin n) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun q => G q.2.1, hG.comp (continuous_subtype_val.comp continuous_snd)⟩
      (2 * C) (fun q₁ q₂ => by
        dsimp only [ContinuousMap.coe_mk]
        calc dist (G q₁.2.1) (G q₂.2.1)
            ≤ ‖G q₁.2.1‖ + ‖G q₂.2.1‖ := dist_le_norm_add_norm _ _
          _ ≤ C + C := add_le_add (hC q₁.2.1 q₁.2.2) (hC q₂.2.1 q₂.2.2)
          _ = 2 * C := (two_mul C).symm)
  have hgR_uc : UniformContinuous gR := by
    have hG_sub : UniformContinuous (fun p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R =>
        G p.1) :=
      CompactSpace.uniformContinuous_of_continuous (hG.comp continuous_subtype_val)
    exact hG_sub.comp uniformContinuous_snd
  let vR := liftSpace R V
  have hvR_uc : UniformContinuous vR := hV.1.comp uniformContinuous_fst
  refine ⟨gR - vR, fun _ _ => rfl, hgR_uc.sub hvR_uc, ?_⟩
  let φ : (EuclideanSpace ℝ (Fin n) →ᵇ ℝ) →
      ((EuclideanSpace ℝ (Fin n) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →ᵇ ℝ) :=
    fun w => gR - liftSpace R w
  have hφ_cont : Continuous φ := continuous_const.sub (continuous_liftSpace R)
  have himg : IsCompact
      (φ '' closure (Set.range (AnalysisBase.FunctionalAnalysis.translate V))) :=
    hV.2.image hφ_cont
  have hsub : Set.range (translateInSpace (gR - vR)) ⊆
      φ '' closure (Set.range (AnalysisBase.FunctionalAnalysis.translate V)) := by
    rintro _ ⟨z, rfl⟩
    refine ⟨AnalysisBase.FunctionalAnalysis.translate V z, subset_closure ⟨z, rfl⟩, ?_⟩
    ext q
    rfl
  exact himg.of_isClosed_subset isClosed_closure (closure_minimal hsub himg.isClosed)

/-! ### Example 5.4: Quasi-periodic Hamiltonian `H(y, p) = |p| - (2 - cos y - cos(√2 y))` -/

private noncomputable def cosScaledBCF (ω : ℝ) : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => Real.cos (ω * y 0),
      Real.continuous_cos.comp (continuous_const.mul (EuclideanSpace.proj 0).continuous)⟩
    2 (fun y₁ y₂ => by
      dsimp only [ContinuousMap.coe_mk]
      calc dist (Real.cos (ω * y₁ 0)) (Real.cos (ω * y₂ 0))
          ≤ ‖Real.cos (ω * y₁ 0)‖ + ‖Real.cos (ω * y₂ 0)‖ := dist_le_norm_add_norm _ _
        _ ≤ 1 + 1 := add_le_add (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
            (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
        _ = 2 := by norm_num)

private lemma isAlmostPeriodic_cosScaledBCF {ω : ℝ} (hω : 0 < ω) :
    AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic (cosScaledBCF ω) := by
  have huc : UniformContinuous (cosScaledBCF ω) := by
    have hcoord : UniformContinuous (fun y : EuclideanSpace ℝ (Fin 1) => y 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).uniformContinuous
    have hmul : UniformContinuous (fun y : EuclideanSpace ℝ (Fin 1) => ω * y 0) :=
      (uniformContinuous_const_smul ω).comp hcoord
    exact Real.lipschitzWith_cos.uniformContinuous.comp hmul
  have hs : 0 < (2 * Real.pi) / ω := div_pos Real.two_pi_pos hω
  refine isAlmostPeriodic_of_periodic_scale hs huc fun k y => ?_
  change Real.cos (ω * (y 0 + (2 * Real.pi / ω) * (k 0 : ℝ))) = Real.cos (ω * y 0)
  have harg : ω * (y 0 + (2 * Real.pi / ω) * (k 0 : ℝ)) =
      ω * y 0 + (k 0 : ℤ) * (2 * Real.pi) := by
    field_simp [hω.ne']
  rw [harg]
  exact Real.cos_add_int_mul_two_pi (ω * y 0) (k 0)

private lemma isAlmostPeriodic_const_bcf (n : ℕ) (c : ℝ) :
    AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic
      (BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin n)) c) := by
  rw [isAlmostPeriodic_iff_seq]
  refine ⟨uniformContinuous_const, fun _ => ⟨id,
    BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin n)) c, strictMono_id, ?_⟩⟩
  have hconst : ∀ z : EuclideanSpace ℝ (Fin n),
      AnalysisBase.FunctionalAnalysis.translate
        (BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin n)) c) z =
        BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin n)) c := fun _ => by ext x; rfl
  simp only [hconst]
  exact tendsto_const_nhds

private lemma isAlmostPeriodic_neg_bcf {n : ℕ} {f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ}
    (hf : AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic f) :
    AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic (-f) := by
  rw [isAlmostPeriodic_iff_seq] at hf ⊢
  refine ⟨hf.1.neg, fun z => ?_⟩
  obtain ⟨φ, g, hφ_mono, hφ_lim⟩ := hf.2 z
  refine ⟨φ, -g, hφ_mono, ?_⟩
  have hfun : (fun k => AnalysisBase.FunctionalAnalysis.translate (-f) (z (φ k))) =
      fun k => -AnalysisBase.FunctionalAnalysis.translate f (z (φ k)) := by
    ext k x
    rfl
  rw [hfun]
  exact hφ_lim.neg

/-- **Example 5.4, almost periodicity** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-almostperiodic.tex`, lines 115–123):

In dimension `1`, `H(y, p) = ‖p‖ - (2 - cos y - cos(√2 y))` is almost periodic in `y`. -/
theorem example_quasiperiodic_isAlmostPeriodicInSpace :
    IsAlmostPeriodicInSpace
      (fun y p : EuclideanSpace ℝ (Fin 1) =>
        ‖p‖ - (2 - Real.cos (y 0) - Real.cos (Real.sqrt 2 * y 0))) := by
  let V : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ :=
    BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin 1)) 2 +
      (-cosScaledBCF 1) + (-cosScaledBCF (Real.sqrt 2))
  have hV_ap : AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic V :=
    ((isAlmostPeriodic_const_bcf 1 2).add
      (isAlmostPeriodic_neg_bcf (isAlmostPeriodic_cosScaledBCF zero_lt_one))).add
      (isAlmostPeriodic_neg_bcf (isAlmostPeriodic_cosScaledBCF (Real.sqrt_pos.mpr zero_lt_two)))
  have hEq : (fun y p : EuclideanSpace ℝ (Fin 1) =>
      ‖p‖ - (2 - Real.cos (y 0) - Real.cos (Real.sqrt 2 * y 0))) =
      fun y p => ‖p‖ - V y := by
    funext y p
    change ‖p‖ - (2 - Real.cos (y 0) - Real.cos (Real.sqrt 2 * y 0)) =
      ‖p‖ - (2 + -Real.cos (1 * y 0) + -Real.cos (Real.sqrt 2 * y 0))
    simp only [one_mul]
    ring
  rw [hEq]
  exact isAlmostPeriodicInSpace_sub continuous_norm hV_ap

/-- **Example 5.4, uniform coercivity** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-almostperiodic.tex`, lines 106–123):

In dimension `1`, `H(y, p) = ‖p‖ - (2 - cos y - cos(√2 y))` tends to `+∞` as `‖p‖ → ∞`, uniformly
in `y ∈ ℝ`. -/
theorem example_quasiperiodic_coercive :
    Filter.Tendsto
      (fun p : EuclideanSpace ℝ (Fin 1) =>
        ⨅ y : EuclideanSpace ℝ (Fin 1),
          (‖p‖ - (2 - Real.cos (y 0) - Real.cos (Real.sqrt 2 * y 0))))
      (Filter.comap norm Filter.atTop) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop (M + 4)] with r hr p hp
  subst hp
  refine le_ciInf fun y => ?_
  have h1 : -1 ≤ Real.cos (y 0) := Real.neg_one_le_cos (y 0)
  have h2 : -1 ≤ Real.cos (Real.sqrt 2 * y 0) := Real.neg_one_le_cos (Real.sqrt 2 * y 0)
  linarith

end PDEBase.HamiltonJacobi
