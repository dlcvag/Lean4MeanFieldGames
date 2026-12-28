/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.CollarGaussGreen
import AnalysisBase.Domains.LipschitzGaussGreen

/-!
# The collar surface measure is the Hausdorff surface measure

For a bounded open `Ω ⊆ ℝ^(n+1)` with a `C²` collar, the collar surface measure
(`collarSurfaceMeasure Ω volume`, built from strip limits and the Riesz–Markov–Kakutani theorem)
is the surface measure `boundaryMeasure Ω = (surfaceHausdorff n).restrict (frontier Ω)` of the
Lipschitz theory, hence `μHE[n]` restricted to the frontier.

The Lipschitz boundary and the fact that `outerNormal Ω` is an outward normal in the sense of
`IsOutwardNormal` are hypotheses here.  The proof compares the two Gauss–Green formulas
(`gaussGreen` and `integral_fderiv_apply_eq_integral_boundaryMeasure`) for the field
`φ • v`, and uses `‖∇d‖ = 1` on the frontier to extract `∫ ψ dσ = ∫ ψ dH` for `C¹` functions `ψ`,
and then for all bounded continuous ones by uniform approximation.

* `C2Collar.collarSurfaceMeasure_eq_boundaryMeasure_of_lipschitz`
* `C2Collar.collarSurfaceMeasure_eq_euclideanHausdorff_of_lipschitz`
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient

namespace AnalysisBase.Domains

open AnalysisBase.Sobolev

noncomputable section

/-- Two finite measures carried by a compact set that agree on the integrals of `C¹` functions
are equal. -/
theorem measure_eq_of_integral_contDiff_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E]
    {K : Set E} (hK : IsCompact K) {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K)
    (h : ∀ g : E → ℝ, ContDiff ℝ 1 g → ∫ x, g x ∂μ = ∫ x, g x ∂ν) : μ = ν := by
  have hint : ∀ (m : Measure E) [IsFiniteMeasure m], (∀ᵐ x ∂m, x ∈ K) → ∀ f : E → ℝ,
      Continuous f → Integrable f m := fun m _ hm f hf => by
    rw [← Measure.restrict_eq_self_of_ae_mem hm]
    exact hf.continuousOn.integrableOn_compact hK
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  obtain ⟨f', hf'c, hf'k, hf'eq⟩ := exists_hasCompactSupport_eqOn hK.isBounded f.continuous
  have hunif : UniformContinuous f' := hf'k.uniformContinuous_of_continuous hf'c
  have hef : ∀ (m : Measure E), (∀ᵐ x ∂m, x ∈ K) → ∫ x, f x ∂m = ∫ x, f' x ∂m := fun m hm =>
    integral_congr_ae (hm.mono fun x hx => (hf'eq x (subset_closure hx)).symm)
  rw [hef μ hμ, hef ν hν]
  set C : ℝ := μ.real univ + ν.real univ
  have hC : 0 ≤ C := add_nonneg measureReal_nonneg measureReal_nonneg
  have key : ∀ η > 0, |∫ x, f' x ∂μ - ∫ x, f' x ∂ν| ≤ η * C := by
    intro η hη
    obtain ⟨g, hg, hgd⟩ := hunif.exists_contDiff_dist_le hη
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
    have hbd : ∀ (m : Measure E) [IsFiniteMeasure m], (∀ᵐ x ∂m, x ∈ K) →
        |∫ x, f' x ∂m - ∫ x, g x ∂m| ≤ η * m.real univ := fun m _ hm => by
      rw [← integral_sub (hint m hm _ hf'c) (hint m hm _ hg1.continuous)]
      have := norm_integral_le_of_norm_le_const (μ := m) (f := fun x => f' x - g x) (C := η)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_sub_comm]; exact (Real.dist_eq _ _ ▸ (hgd x).le))
      simpa [Real.norm_eq_abs] using this
    have h1 := hbd μ hμ
    have h2 := hbd ν hν
    rw [h g hg1] at h1
    have : ∫ x, f' x ∂μ - ∫ x, f' x ∂ν =
        (∫ x, f' x ∂μ - ∫ x, g x ∂ν) - (∫ x, f' x ∂ν - ∫ x, g x ∂ν) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    unfold C
    nlinarith
  by_contra hne
  have hpos : 0 < |∫ x, f' x ∂μ - ∫ x, f' x ∂ν| := abs_pos.2 (sub_ne_zero.2 hne)
  set A := |∫ x, f' x ∂μ - ∫ x, f' x ∂ν|
  have := key (A / (2 * (C + 1))) (by positivity)
  have h3 : A / (2 * (C + 1)) * C ≤ A / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- A continuous function is integrable for a finite measure carried by a compact set. -/
theorem integrable_of_continuous_of_ae_mem {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {K : Set E} (hK : IsCompact K) {m : Measure E} [IsFiniteMeasure m]
    (hm : ∀ᵐ x ∂m, x ∈ K) {f : E → ℝ} (hf : Continuous f) : Integrable f m := by
  rw [← Measure.restrict_eq_self_of_ae_mem hm]
  exact hf.continuousOn.integrableOn_compact hK

variable {n : ℕ} {Ω : Set (Ambient (n + 1))} {δ : ℝ} {U : Set (Ambient (n + 1))}

/-- The two Gauss–Green formulas agree: for `C¹` `φ` and any `v`,
`∫ φ ⟪ν, v⟫ dσ = ∫ φ ⟪ν, v⟫ dH`, with `ν = outerNormal Ω`. -/
theorem C2Collar.integral_mul_inner_eq (h : C2Collar Ω δ U) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) (hν : IsOutwardNormal Ω (outerNormal Ω))
    {φ : Ambient (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (v : Ambient (n + 1)) :
    ∫ x, φ x * ⟪outerNormal Ω x, v⟫_ℝ ∂(collarSurfaceMeasure Ω volume) =
      ∫ x, φ x * ⟪outerNormal Ω x, v⟫_ℝ ∂(boundaryMeasure Ω) := by
  have h1 := gaussGreen (μ := volume) h hb hφ v
  have h2 := integral_fderiv_apply_eq_integral_boundaryMeasure
    (Ω := (⟨Ω, h.isOpen_domain⟩ : TopologicalSpace.Opens (Ambient (n + 1)))) hb hL hν hφ v
  exact (h1.symm.trans h2 : _)

/-- The surface measures have the same integral against every `C¹` function. -/
theorem C2Collar.integral_eq_of_contDiff (h : C2Collar Ω δ U) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) (hν : IsOutwardNormal Ω (outerNormal Ω))
    {ψ : Ambient (n + 1) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ x, ψ x ∂(collarSurfaceMeasure Ω volume) = ∫ x, ψ x ∂(boundaryMeasure Ω) := by
  have := isFiniteMeasure_collarSurfaceMeasure (μ := volume) h hb
  have := isFiniteMeasure_boundaryMeasure h.isOpen_domain hb hL
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_collar_cutoff h
  have hG := (contDiff_smul_gradient h hχ hχs).neg
  have hσa : ∀ᵐ x ∂(collarSurfaceMeasure Ω volume), x ∈ frontier Ω :=
    ae_mem_frontier h hb
  have hHa : ∀ᵐ x ∂(boundaryMeasure Ω), x ∈ frontier Ω :=
    ae_restrict_mem isClosed_frontier.measurableSet
  set e : Fin (n + 1) → Ambient (n + 1) := fun i => EuclideanSpace.single i 1 with he
  set φ : Fin (n + 1) → Ambient (n + 1) → ℝ := fun i x =>
    ψ x * ⟪-(χ x • gradient (signedDist Ω) x), e i⟫_ℝ with hφdef
  have hφ : ∀ i, ContDiff ℝ 1 (φ i) := fun i =>
    hψ.mul (hG.inner ℝ contDiff_const)
  have hsum : ∀ x ∈ frontier Ω, ∑ i, φ i x * ⟪outerNormal Ω x, e i⟫_ℝ = ψ x := by
    intro x hx
    have hd : |signedDist Ω x| ≤ δ / 2 := by
      rw [(signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hx, abs_zero]
      linarith [h.delta_pos]
    have hn := norm_outerNormal_eq_one h hx
    have hn2 : ∑ i, (outerNormal Ω x i) ^ 2 = 1 := by
      have := EuclideanSpace.real_norm_sq_eq (outerNormal Ω x)
      rw [hn] at this
      simpa using this.symm
    have hi : ∀ (w : Ambient (n + 1)) (i : Fin (n + 1)), ⟪w, e i⟫_ℝ = w i := fun w i => by
      simp [he, EuclideanSpace.inner_single_right]
    have : ∀ i, φ i x * ⟪outerNormal Ω x, e i⟫_ℝ = ψ x * (outerNormal Ω x i) ^ 2 := fun i => by
      have h1 : φ i x = ψ x * outerNormal Ω x i := by
        simp only [hφdef, hχ1 x hd, one_smul, hi]
        rfl
      rw [h1, hi]
      ring
    simp_rw [this]
    rw [← Finset.mul_sum, hn2, mul_one]
  have hint : ∀ (m : Measure (Ambient (n + 1))) [IsFiniteMeasure m],
      (∀ᵐ x ∂m, x ∈ frontier Ω) → ∀ i, Integrable (fun x => φ i x * ⟪outerNormal Ω x, e i⟫_ℝ) m
      := by
    intro m _ hm i
    have hc : Continuous fun x => φ i x * ⟪-(χ x • gradient (signedDist Ω) x), e i⟫_ℝ :=
      (hφ i).continuous.mul (hG.continuous.inner continuous_const)
    refine (integrable_of_continuous_of_ae_mem h.isCompact_frontier hm hc).congr ?_
    filter_upwards [hm] with x hx
    have hd : |signedDist Ω x| ≤ δ / 2 := by
      rw [(signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hx, abs_zero]
      linarith [h.delta_pos]
    simp only [hχ1 x hd, one_smul]
    rfl
  have key : ∀ (m : Measure (Ambient (n + 1))) [IsFiniteMeasure m],
      (∀ᵐ x ∂m, x ∈ frontier Ω) →
      ∫ x, ψ x ∂m = ∑ i, ∫ x, φ i x * ⟪outerNormal Ω x, e i⟫_ℝ ∂m := by
    intro m _ hm
    rw [← integral_finsetSum _ (fun i _ => hint m hm i)]
    exact integral_congr_ae (hm.mono fun x hx => (hsum x hx).symm)
  rw [key _ hσa, key _ hHa]
  exact Finset.sum_congr rfl fun i _ => h.integral_mul_inner_eq hb hL hν (hφ i) (e i)

/-- The surface measures agree. -/
theorem C2Collar.collarSurfaceMeasure_eq_boundaryMeasure_of_lipschitz (h : C2Collar Ω δ U)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω)
    (hν : IsOutwardNormal Ω (outerNormal Ω)) :
    collarSurfaceMeasure Ω volume = boundaryMeasure Ω := by
  have := isFiniteMeasure_collarSurfaceMeasure (μ := volume) h hb
  have := isFiniteMeasure_boundaryMeasure h.isOpen_domain hb hL
  exact measure_eq_of_integral_contDiff_eq h.isCompact_frontier (ae_mem_frontier h hb)
    (ae_restrict_mem isClosed_frontier.measurableSet) fun g hg =>
      h.integral_eq_of_contDiff hb hL hν hg

/-- The collar surface measure is `μHE[n]` restricted to the frontier. -/
theorem C2Collar.collarSurfaceMeasure_eq_euclideanHausdorff_of_lipschitz (h : C2Collar Ω δ U)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω)
    (hν : IsOutwardNormal Ω (outerNormal Ω)) :
    collarSurfaceMeasure Ω volume =
      (μHE[n] : Measure (Ambient (n + 1))).restrict (frontier Ω) := by
  rw [h.collarSurfaceMeasure_eq_boundaryMeasure_of_lipschitz hb hL hν, boundaryMeasure,
    surfaceHausdorff_eq_euclideanHausdorffMeasure]

end

end AnalysisBase.Domains
