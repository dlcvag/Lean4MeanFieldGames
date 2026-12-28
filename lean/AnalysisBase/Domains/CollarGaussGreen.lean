/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.CollarSurfaceMeasure

/-!
# The Gauss–Green formula for a `C²` domain

Let `Ω` be a bounded `C²` domain with collar `C2Collar Ω δ U`, `d = signedDist Ω`, `μ` an additive
Haar measure and `σ = collarSurfaceMeasure Ω μ`.  The outer unit normal on `frontier Ω` is
`ν = -∇d`.

* `gaussGreen_vector`: for a `C¹` vector field `F : E → E`,
  `∫_Ω div F dμ = ∫ ⟪F, ν⟫ dσ`.
* `gaussGreen`: for `φ : E → ℝ` of class `C¹` and `v : E`,
  `∫_Ω D φ(x) v dμ = ∫ φ(x) ⟪-∇d x, v⟫ dσ(x)`.
* `norm_outerNormal_eq_one`: `‖ν‖ = 1` on `frontier Ω`.
* `collarSurfaceMeasure_univ_pos`: `σ(E) > 0`.

The proof applies the ramp identity (`ramp_identity`) to `F` and passes to the limit with the
strip limit `stripLimit`, which is integration against `σ` (`integral_collarSurfaceMeasure`).  The
field `∇d` is only `C¹` on `U`, so a cutoff `χ` (equal to `1` on `{|d| ≤ δ/2}`, supported in `U`)
is used to produce a continuous integrand on all of `E`; its values off `frontier Ω` do not matter
since `σ` lives on the frontier.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff CompactlySupported

namespace AnalysisBase.Domains

set_option linter.unusedSectionVars false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E}

/-- The outer unit normal field `ν = -∇d` of a domain (meaningful on the frontier). -/
def outerNormal (Ω : Set E) (x : E) : E := -gradient (signedDist Ω) x

section Collar

variable [Nontrivial E] {δ : ℝ} {U : Set E} {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The normal has unit length** on the frontier. -/
theorem norm_outerNormal_eq_one (h : C2Collar Ω δ U) {x : E} (hx : x ∈ frontier Ω) :
    ‖outerNormal Ω x‖ = 1 := by
  have hd : signedDist Ω x = 0 := (signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hx
  have hxU : x ∈ U := h.collar_subset (by
    change |signedDist Ω x| ≤ δ
    rw [hd, abs_zero]; exact h.delta_pos.le)
  rw [outerNormal, norm_neg]
  exact h.norm_gradient_eq_one hxU

/-- A smooth cutoff equal to `1` on `{|d| ≤ δ/2}`, with compact support in `U`. -/
theorem exists_collar_cutoff (h : C2Collar Ω δ U) :
    ∃ χ : E → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ x, |signedDist Ω x| ≤ δ / 2 → χ x = 1 := by
  have hcont : Continuous (signedDist Ω) := (signedDist_lipschitz Ω).continuous
  have hK : IsCompact {x | |signedDist Ω x| ≤ δ / 2} :=
    h.isCompact_collar.of_isClosed_subset (isClosed_le hcont.abs continuous_const)
      fun x (hx : |signedDist Ω x| ≤ δ / 2) => show |signedDist Ω x| ≤ δ from
        hx.trans (by linarith [h.delta_pos])
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_cutoff_one hK h.isOpen
    (fun x (hx : |signedDist Ω x| ≤ δ / 2) => h.collar_subset
      (show |signedDist Ω x| ≤ δ from hx.trans (by linarith [h.delta_pos])))
  exact ⟨χ, hχ.of_le (by exact_mod_cast le_top), hχc, hχs, fun x hx => hχ1 x hx⟩

theorem ae_mem_frontier (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) :
    ∀ᵐ x ∂(collarSurfaceMeasure Ω μ), x ∈ frontier Ω := by
  have := collarSurfaceMeasure_compl_frontier (μ := μ) h hbdd
  exact (measure_eq_zero_iff_ae_notMem.1 this).mono fun x hx => by simpa using hx

/-- **Gauss–Green, vector form.**  For a `C¹` field `F`, `∫_Ω div F = ∫ ⟪F, ν⟫ dσ`, where
`ν = -∇d` is the outer unit normal and `σ` the collar surface measure. -/
theorem gaussGreen_vector (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {F : E → E}
    (hF : ContDiff ℝ 1 F) :
    ∫ x in Ω, divergence F x ∂μ =
      ∫ x, inner ℝ (F x) (outerNormal Ω x) ∂(collarSurfaceMeasure Ω μ) := by
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_collar_cutoff h
  have hG := contDiff_smul_gradient h hχ hχs
  set g : E → ℝ := fun x => inner ℝ (χ x • gradient (signedDist Ω) x) (F x) with hgdef
  have hg : Continuous g := hG.continuous.inner hF.continuous
  have hlim1 := tendsto_strip_integral_div (μ := μ) h hbdd hF
  have hlim2 := tendsto_stripLimit (μ := μ) h hbdd hg
  have hev : (fun ε : ℝ => ε⁻¹ * ∫ x in innerStrip Ω ε,
        inner ℝ (gradient (signedDist Ω) x) (F x) ∂μ) =ᶠ[𝓝[>] 0] stripAvg Ω μ g := by
    filter_upwards [Ioc_mem_nhdsGT (half_pos h.delta_pos)] with ε hε
    unfold stripAvg
    congr 1
    refine setIntegral_congr_fun (isOpen_innerStrip Ω ε).measurableSet fun x hx => ?_
    have hd : |signedDist Ω x| ≤ δ / 2 := by
      rw [abs_of_pos hx.1]; linarith [hx.2, hε.2]
    simp only [hgdef, real_inner_smul_left, hχ1 x hd, one_mul]
  have hEq : -∫ x in Ω, divergence F x ∂μ = stripLimit Ω μ g :=
    tendsto_nhds_unique (hlim1.congr' hev) hlim2
  rw [← integral_collarSurfaceMeasure h hbdd hg] at hEq
  have h2 : ∫ x, g x ∂(collarSurfaceMeasure Ω μ) =
      ∫ x, inner ℝ (gradient (signedDist Ω) x) (F x) ∂(collarSurfaceMeasure Ω μ) := by
    refine integral_congr_ae ((ae_mem_frontier (μ := μ) h hbdd).mono fun x hx => ?_)
    have hd : |signedDist Ω x| ≤ δ / 2 := by
      rw [(signedDist_eq_zero_iff h.isOpen_domain h.frontier_nonempty).2 hx, abs_zero]
      linarith [h.delta_pos]
    simp only [hgdef, real_inner_smul_left, hχ1 x hd, one_mul]
  have h3 : ∫ x, inner ℝ (F x) (outerNormal Ω x) ∂(collarSurfaceMeasure Ω μ) =
      -∫ x, inner ℝ (gradient (signedDist Ω) x) (F x) ∂(collarSurfaceMeasure Ω μ) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [outerNormal, inner_neg_right]
  rw [h3, ← h2, ← hEq, neg_neg]

/-- The divergence of `φ • v` is the directional derivative `D φ v`. -/
theorem divergence_smul_const {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (v : E) (x : E) :
    divergence (fun y => φ y • v) x = fderiv ℝ φ x v := by
  have hd : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
  rw [divergence_eq_sum]
  simp_rw [fderiv_smul_const hd v]
  set b := stdOrthonormalBasis ℝ E
  have : ∀ i, inner ℝ (b i) ((fderiv ℝ φ x).smulRight v (b i)) =
      inner ℝ (b i) v * fderiv ℝ φ x (b i) := fun i => by
    simp [ContinuousLinearMap.smulRight_apply, real_inner_smul_right]
    ring
  simp_rw [this]
  conv_rhs => rw [← b.sum_repr' v]
  simp [map_sum, map_smul, mul_comm]

/-- **Gauss–Green formula.**  For `φ` of class `C¹` and a direction `v`,
`∫_Ω D φ(x) v dμ = ∫ φ(x) ⟪-∇d x, v⟫ dσ(x)`, where `σ` is the collar surface measure. -/
theorem gaussGreen (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (v : E) :
    ∫ x in Ω, fderiv ℝ φ x v ∂μ =
      ∫ x, φ x * inner ℝ (-gradient (signedDist Ω) x) v ∂(collarSurfaceMeasure Ω μ) := by
  have hF : ContDiff ℝ 1 (fun y => φ y • v) := hφ.smul contDiff_const
  have := gaussGreen_vector (μ := μ) h hbdd hF
  simp_rw [divergence_smul_const hφ v] at this
  rw [this]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [outerNormal]

/-- The total surface measure is positive: `σ(E) > 0`. -/
theorem collarSurfaceMeasure_univ_pos (h : C2Collar Ω δ U) (hbdd : Bornology.IsBounded Ω) :
    0 < (collarSurfaceMeasure Ω μ).real univ := by
  have := isFiniteMeasure_collarSurfaceMeasure (μ := μ) h hbdd
  by_contra hle
  have h0 : collarSurfaceMeasure Ω μ univ = 0 := by
    have : (collarSurfaceMeasure Ω μ).real univ = 0 :=
      le_antisymm (not_lt.1 hle) measureReal_nonneg
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at this
    exact this.resolve_right (measure_ne_top _ _)
  have hσ : collarSurfaceMeasure Ω μ = 0 := Measure.measure_univ_eq_zero.1 h0
  have hid : ContDiff ℝ 1 (fun x : E => x) := contDiff_id
  have hG := gaussGreen_vector (μ := μ) h hbdd hid
  rw [hσ] at hG
  simp only [integral_zero_measure] at hG
  have hdiv : ∀ x, divergence (fun x : E => x) x = (Module.finrank ℝ E : ℝ) := fun x => by
    simp [divergence]
  simp_rw [hdiv] at hG
  have hne : Ω.Nonempty := by
    obtain ⟨x, hx⟩ := h.frontier_nonempty
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, frontier_empty] at hx
    exact hx
  have hpos : 0 < μ Ω := h.isOpen_domain.measure_pos μ hne
  have hfin : μ Ω < ⊤ := hbdd.measure_lt_top
  have hfr : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Module.finrank_pos
  rw [setIntegral_const, smul_eq_mul] at hG
  have : 0 < μ.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  nlinarith

end Collar

end

end AnalysisBase.Domains
