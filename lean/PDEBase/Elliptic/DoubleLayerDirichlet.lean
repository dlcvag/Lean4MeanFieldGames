/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.CollarGaussGreen
import AnalysisBase.Domains.LipschitzArea
import AnalysisBase.FunctionalAnalysis.CompactOperators
import AnalysisBase.Sobolev.LipschitzTraceInequality
import PDEBase.Elliptic.HarmonicMaximum

/-!
# Solvability of the Dirichlet problem via the double-layer potential

Following A. Friedman, *Foundations of Modern Analysis* (Dover, 1982), Section 5.4, eq. (5.4.6)
and Theorem 5.4.2 (printed pp. 198–199), for a nonempty bounded open set `Ω ⊆ ℝ³`, this file defines
`doubleLayerKernel`, `doubleLayerPotential`, `HasUpperGrowth`, `surfaceWeaklySingularOp`, and
`HasDoubleLayerJumpRelation`; proves off-diagonal continuity, weak singularity (`IsC2Domain`),
harmonicity outside `S`, upper `2`-dimensional growth of `boundaryMeasure Ω`, and compactness of
surface weakly singular operators on `C(S, ℝ)`; and deduces Theorem 5.4.2 via `fredholm_alternative`
and `harmonic_dirichlet_uniqueness`.
-/

open AnalysisBase.Domains AnalysisBase.FunctionalAnalysis AnalysisBase.Sobolev
open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology

open scoped ContinuousMap BoundedContinuousFunction BigOperators ENNReal

namespace PDEBase.Elliptic

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev innerCLM : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
private lemma innerCLM_apply (u w : E3) : innerCLM u w = ⟪u, w⟫_ℝ := rfl

/-! ## 1. Double-layer kernel and potential -/

/-- **Double-layer kernel** on `ℝ³` (A. Friedman, *Foundations of Modern Analysis*, §5.4, p. 198):
for a normal field `ν : ℝ³ → ℝ³`, `K(x, y) = (2π)⁻¹ ⟪ν y, x - y⟫ / ‖x - y‖³`. -/
def doubleLayerKernel (ν : E3 → E3) (x y : E3) : ℝ :=
  (2 * Real.pi)⁻¹ * (⟪ν y, x - y⟫_ℝ / ‖x - y‖ ^ 3)

private lemma hasFDerivAt_norm_sq_rpow (a : E3) (p : ℝ) {z : E3} (hz : z ≠ a) :
    HasFDerivAt (fun w : E3 => (‖w - a‖ ^ 2) ^ p)
      (((2 * p) * (‖z - a‖ ^ 2) ^ (p - 1)) • innerSL ℝ (z - a)) z := by
  have hsq : HasFDerivAt (fun w : E3 => ‖w - a‖ ^ 2) (2 • innerSL ℝ (z - a)) z := by
    simpa [ContinuousLinearMap.comp_id] using ((hasFDerivAt_id z).sub_const a).norm_sq
  have hne : ‖z - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  convert hsq.rpow_const (p := p) (Or.inl hne) using 1
  ext w; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]; ring

private lemma norm_sq_rpow_neg_half_eq {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (r ^ 2) ^ (-(k : ℝ) / 2) = (r ^ k)⁻¹ := by
  have h1 : (r ^ 2) ^ (-(k : ℝ) / 2) = (r ^ (2 : ℝ)) ^ (-(k : ℝ) / 2) := by norm_cast
  rw [h1, ← Real.rpow_mul hr.le, show (2 : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by ring,
    Real.rpow_neg hr.le, Real.rpow_natCast]

/-- Normal derivative expression for `doubleLayerKernel`: for `x ≠ y`,
`doubleLayerKernel ν x y = (2π)⁻¹ * fderiv ℝ (fun z => ‖x - z‖⁻¹) y (ν y)` (Friedman §5.4,
p. 198). -/
theorem doubleLayerKernel_eq_fderiv (ν : E3 → E3) {x y : E3} (hxy : x ≠ y) :
    doubleLayerKernel ν x y =
      (2 * Real.pi)⁻¹ * fderiv ℝ (fun z : E3 => ‖x - z‖⁻¹) y (ν y) := by
  have hyx : y ≠ x := hxy.symm
  have heq : (fun z : E3 => ‖x - z‖⁻¹) =ᶠ[𝓝 y] fun z => (‖z - x‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
    filter_upwards [isOpen_ne.mem_nhds hyx] with z hz
    have h := norm_sq_rpow_neg_half_eq (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) 1
    simp only [Nat.cast_one, pow_one] at h; rw [h, norm_sub_rev]
  have hfd : HasFDerivAt (fun z : E3 => ‖x - z‖⁻¹)
      ((-1 * (‖y - x‖ ^ 2) ^ (-(3 : ℝ) / 2)) • innerSL ℝ (y - x)) y := by
    refine ((hasFDerivAt_norm_sq_rpow x (-(1 : ℝ) / 2) hyx).congr_of_eventuallyEq heq).congr_fderiv
      ?_
    ext w; simp only [smul_apply, smul_eq_mul]; norm_num
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hp3 : (‖y - x‖ ^ 2) ^ (-(3 : ℝ) / 2) = (‖x - y‖ ^ 3)⁻¹ := by
    rw [norm_sub_rev]; simpa using norm_sq_rpow_neg_half_eq hpos 3
  rw [hfd.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, hp3, doubleLayerKernel]
  have hcomm : ⟪y - x, ν y⟫_ℝ = -⟪ν y, x - y⟫_ℝ := by
    rw [real_inner_comm, show y - x = -(x - y) from by abel, inner_neg_right]
  rw [hcomm]; ring

open Classical in
/-- **Double-layer potential** `W(x) = ∫_S K(x, y) μ(y) dσ(y)` on `ℝ³` (Friedman §5.4, p. 198). -/
def doubleLayerPotential (S : Set E3) (ν : E3 → E3) (σ : Measure E3) (μ : C(S, ℝ))
    (x : E3) : ℝ :=
  ∫ y in S, doubleLayerKernel ν x y * (if hy : y ∈ S then μ ⟨y, hy⟩ else 0) ∂σ

/-! ## 2. Weak singularity of `doubleLayerKernel` on a `C²` boundary -/

private lemma continuousOn_doubleLayerKernel_of_continuousOn {S : Set E3} {ν : E3 → E3}
    (hν : ContinuousOn ν S) :
    ContinuousOn (Function.uncurry (doubleLayerKernel ν))
      {p : E3 × E3 | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2} := by
  intro p hp
  let D := {q : E3 × E3 | q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 ≠ q.2}
  have hν_w : ContinuousWithinAt (fun q : E3 × E3 => ν q.2) D p :=
    (hν p.2 hp.2.1).comp continuousWithinAt_snd fun q hq => hq.2.1
  have hdiff : ContinuousWithinAt (fun q : E3 × E3 => q.1 - q.2) D p :=
    (continuousAt_fst.sub continuousAt_snd).continuousWithinAt
  have hden_ne : ‖p.1 - p.2‖ ^ 3 ≠ 0 :=
    pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.2.2))
  exact continuousWithinAt_const.mul ((hν_w.inner hdiff).div (hdiff.norm.pow 3) hden_ne)

private lemma frontier_subset_collar_open {Ω : Set E3} {δ : ℝ} {U : Set E3}
    (hcol : C2Collar Ω δ U) : frontier Ω ⊆ U := fun x hx =>
  hcol.collar_subset (by simp [abs_signedDist, infDist_zero_of_mem hx, hcol.delta_pos.le])

/-- The double-layer kernel `doubleLayerKernel (outerNormal Ω)` is continuous off the diagonal on
`frontier Ω × frontier Ω` whenever `Ω ⊆ ℝ³` is a nonempty `C²` domain. -/
theorem continuousOn_doubleLayerKernel_of_isC2Domain {Ω : Set E3}
    (hC2 : IsC2Domain Ω) (hne : Ω.Nonempty) :
    ContinuousOn (Function.uncurry (doubleLayerKernel (outerNormal Ω)))
      {p : E3 × E3 | p.1 ∈ frontier Ω ∧ p.2 ∈ frontier Ω ∧ p.1 ≠ p.2} := by
  obtain ⟨δ, U, hcol⟩ := hC2.exists_collar hne
  exact continuousOn_doubleLayerKernel_of_continuousOn
    (((contDiffOn_gradient hcol.isOpen hcol.contDiffOn).continuousOn.neg).mono
      (frontier_subset_collar_open hcol))

/-- Weak singularity bound for the double-layer kernel on a nonempty `C²` domain `Ω ⊆ ℝ³`:
`‖K(x, y)‖ ≤ C ‖x - y‖⁻¹` for all distinct `x, y ∈ frontier Ω` (Friedman §5.4, p. 199). -/
theorem exists_doubleLayerKernel_bound_of_isC2Domain {Ω : Set E3}
    (hC2 : IsC2Domain Ω) (hne : Ω.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, x ≠ y →
      |doubleLayerKernel (outerNormal Ω) x y| ≤ C * ‖x - y‖ ^ (-(1 : ℝ)) := by
  obtain ⟨δ, U, hcol⟩ := hC2.exists_collar hne
  obtain ⟨M, hM⟩ := hcol.exists_hessian_bound
  set M' : ℝ := max M 0; have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hδ_pos : 0 < δ := hcol.delta_pos; set A : ℝ := max M' (2 / δ)
  have hA_nn : 0 ≤ A := le_trans hM'_nn (le_max_left _ _)
  refine ⟨(2 * Real.pi)⁻¹ * A, by positivity, fun x hx y hy hxy => ?_⟩
  set h : E3 := x - y
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hinner_le : |⟪outerNormal Ω y, h⟫_ℝ| ≤ A * ‖h‖ ^ 2 := by
    by_cases hbig : δ / 2 < ‖h‖
    · have hν1 : ‖outerNormal Ω y‖ = 1 := norm_outerNormal_eq_one hcol hy
      have hcs : |⟪outerNormal Ω y, h⟫_ℝ| ≤ ‖h‖ := by
        simpa [hν1] using abs_real_inner_le_norm (outerNormal Ω y) h
      have h1 : ‖h‖ ≤ (2 / δ) * ‖h‖ ^ 2 := by
        have hlt1 : 1 ≤ (2 / δ) * ‖h‖ := by
          rw [← div_le_iff₀' (by positivity : (0 : ℝ) < 2 / δ)]
          simpa [div_eq_mul_inv] using hbig.le
        simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right hlt1 hh_pos.le
      exact hcs.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    · have hh_le : ‖h‖ ≤ δ / 2 := not_lt.mp hbig
      let d := signedDist Ω
      let γ : ℝ → E3 := fun t => y + t • h
      have hγ_col : ∀ t ∈ Icc (0 : ℝ) 1, |d (γ t)| ≤ δ := fun t ht => by
        have hdist : dist (γ t) y ≤ δ / 2 := by
          simp only [γ, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ht.1]; nlinarith [ht.2, hh_le]
        rw [show d = signedDist Ω from rfl, abs_signedDist]
        exact (infDist_le_dist_of_mem hy).trans (hdist.trans (by linarith))
      have hγ_U : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht => hcol.collar_subset (hγ_col t ht)
      have hγ_deriv : ∀ t : ℝ, HasDerivAt γ h t := fun t =>
        ((by simpa using (hasDerivAt_id t).smul_const h :
          HasDerivAt (fun u : ℝ => u • h) h t).const_add y)
      have hgrad_diff : ∀ t ∈ Icc (0 : ℝ) 1, ‖gradient d (γ t) - gradient d y‖ ≤ M' * ‖h‖ :=
        fun t ht => by
          have hgd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => gradient d (γ u))
              (fderiv ℝ (gradient d) (γ s) h) (Icc 0 1) s := fun s hs =>
            ((differentiableAt_gradient hcol.isOpen hcol.contDiffOn
              (hγ_U s hs)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).hasDerivWithinAt
          have hgb : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (gradient d) (γ s) h‖ ≤ M' * ‖h‖ :=
            fun s hs => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
              ((hM (γ s) (hγ_col s hs)).trans (le_max_left _ _)) hh_pos.le)
          have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hgd hgb
            (left_mem_Icc.mpr zero_le_one) ht
          rw [show γ 0 = y by simp [γ]] at hmvt
          exact hmvt.trans (mul_le_of_le_one_right (by positivity)
            (by simp [Real.norm_eq_abs, abs_of_nonneg ht.1, ht.2]))
      let g : ℝ → ℝ := fun t => d (γ t) - t * ⟪gradient d y, h⟫_ℝ
      have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
          (⟪gradient d (γ t) - gradient d y, h⟫_ℝ) (Icc 0 1) t := fun t ht => by
        have h1 : HasDerivAt (fun u => d (γ u)) (fderiv ℝ d (γ t) h) t :=
          (hcol.differentiableAt (hγ_U t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        rw [fderiv_apply_eq_inner] at h1
        have hsub := h1.sub ((hasDerivAt_id t).mul_const ⟪gradient d y, h⟫_ℝ)
        rw [one_mul, ← inner_sub_left] at hsub
        exact hsub.hasDerivWithinAt
      have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1,
          ‖⟪gradient d (γ t) - gradient d y, h⟫_ℝ‖ ≤ M' * ‖h‖ ^ 2 := fun t ht => by
        have h1 : ‖⟪gradient d (γ t) - gradient d y, h⟫_ℝ‖ ≤
            ‖gradient d (γ t) - gradient d y‖ * ‖h‖ := by
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _
        exact h1.trans ((mul_le_mul_of_nonneg_right (hgrad_diff t ht) hh_pos.le).trans_eq (by ring))
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
        hg_bound (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hy0 := (signedDist_eq_zero_iff hcol.isOpen_domain hcol.frontier_nonempty).mpr hy
      have hx0 := (signedDist_eq_zero_iff hcol.isOpen_domain hcol.frontier_nonempty).mpr hx
      have hg0 : g 0 = 0 := by simp [g, γ, d, hy0]
      have hg1 : g 1 = ⟪outerNormal Ω y, h⟫_ℝ := by simp [g, γ, d, h, hx0, outerNormal]
      rw [hg0, hg1, sub_zero, Real.norm_eq_abs] at hmvt
      simp only [sub_zero, norm_one, mul_one] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  rw [doubleLayerKernel, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_div, abs_of_pos (pow_pos hh_pos 3), Real.rpow_neg_one]
  calc (2 * Real.pi)⁻¹ * (|⟪outerNormal Ω y, h⟫_ℝ| / ‖h‖ ^ 3)
      ≤ (2 * Real.pi)⁻¹ * ((A * ‖h‖ ^ 2) / ‖h‖ ^ 3) := by gcongr
    _ = (2 * Real.pi)⁻¹ * A * ‖h‖⁻¹ := by field_simp [hh_pos.ne']

/-! ## 3. Harmonicity of `doubleLayerPotential` outside `S` -/

private def dlTerm (a : ℝ) (v y x : E3) : ℝ :=
  a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 2) ^ (-(3 : ℝ) / 2)

private def dlFderiv1 (a : ℝ) (v y x : E3) : E3 →L[ℝ] ℝ :=
  (a * (‖x - y‖ ^ 2) ^ (-(3 : ℝ) / 2)) • innerSL ℝ v +
    (-3 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • innerSL ℝ (x - y)

private def dlFderiv2 (a : ℝ) (v y x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  ((-3 * a * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • innerSL ℝ (x - y)).smulRight (innerSL ℝ v) +
    (((-3 * a * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • innerSL ℝ v +
      (15 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 2) ^ (-(7 : ℝ) / 2)) • innerSL ℝ (x - y)).smulRight
        (innerSL ℝ (x - y)) +
      (-3 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • innerCLM)

private lemma hasFDerivAt_inner_sub (v y x : E3) :
    HasFDerivAt (fun z : E3 => ⟪v, z - y⟫_ℝ) (innerSL ℝ v) x := by
  simpa [Function.comp_def, ContinuousLinearMap.comp_id, innerSL_apply_apply] using
    (innerSL ℝ v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)

private lemma opNorm_innerSL_le (v : E3) : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => by
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm v w

private lemma opNorm_smulRight_le (f g : E3 →L[ℝ] ℝ) : ‖f.smulRight g‖ ≤ ‖f‖ * ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
    simpa [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, mul_assoc, mul_comm,
      mul_left_comm] using mul_le_mul_of_nonneg_right (f.le_opNorm u) (norm_nonneg g)

open Classical in
private lemma dlTerm_eq (S : Set E3) (ν : E3 → E3) (μ : C(S, ℝ)) {x y : E3} (hxy : x ≠ y) :
    dlTerm ((2 * Real.pi)⁻¹ * if hy : y ∈ S then μ ⟨y, hy⟩ else 0) (ν y) y x =
      doubleLayerKernel ν x y * (if hy : y ∈ S then μ ⟨y, hy⟩ else 0) := by
  rw [dlTerm, doubleLayerKernel, show (‖x - y‖ ^ 2) ^ (-(3 : ℝ) / 2) = (‖x - y‖ ^ 3)⁻¹ from by
    simpa using norm_sq_rpow_neg_half_eq (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 3, div_eq_mul_inv]
  ring

private lemma hasFDerivAt_dlTerm (a : ℝ) (v y : E3) {x : E3} (hx : x ≠ y) :
    HasFDerivAt (dlTerm a v y) (dlFderiv1 a v y x) x := by
  have hpow : HasFDerivAt (fun z : E3 => (‖z - y‖ ^ 2) ^ (-(3 : ℝ) / 2))
      ((-3 * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • innerSL ℝ (x - y)) x := by
    refine (hasFDerivAt_norm_sq_rpow y (-(3 : ℝ) / 2) hx).congr_fderiv ?_
    ext w; rw [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by norm_num]
    simp only [smul_apply, smul_eq_mul]; ring
  refine (((hasFDerivAt_inner_sub v y x).const_mul a).mul hpow).congr_fderiv ?_
  ext w; simp only [dlFderiv1, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]; ring

private lemma hasFDerivAt_dlFderiv1 (a : ℝ) (v y : E3) {x : E3} (hx : x ≠ y) :
    HasFDerivAt (dlFderiv1 a v y) (dlFderiv2 a v y x) x := by
  have hc1 : HasFDerivAt (fun z : E3 => a * (‖z - y‖ ^ 2) ^ (-(3 : ℝ) / 2))
      ((-3 * a * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • innerSL ℝ (x - y)) x := by
    refine ((hasFDerivAt_norm_sq_rpow y (-(3 : ℝ) / 2) hx).const_mul a).congr_fderiv ?_
    ext w; rw [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by norm_num]
    simp only [smul_apply, smul_eq_mul]; ring
  have hpow5 : HasFDerivAt (fun z : E3 => (‖z - y‖ ^ 2) ^ (-(5 : ℝ) / 2))
      ((-5 * (‖x - y‖ ^ 2) ^ (-(7 : ℝ) / 2)) • innerSL ℝ (x - y)) x := by
    refine (hasFDerivAt_norm_sq_rpow y (-(5 : ℝ) / 2) hx).congr_fderiv ?_
    ext w; rw [show -(5 : ℝ) / 2 - 1 = -(7 : ℝ) / 2 by norm_num]
    simp only [smul_apply, smul_eq_mul]; ring
  have hc2 : HasFDerivAt (fun z : E3 => -3 * a * ⟪v, z - y⟫_ℝ * (‖z - y‖ ^ 2) ^ (-(5 : ℝ) / 2))
      ((-3 * a * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • innerSL ℝ v +
        (15 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 2) ^ (-(7 : ℝ) / 2)) • innerSL ℝ (x - y)) x := by
    refine (((hasFDerivAt_inner_sub v y x).const_mul (-3 * a)).mul hpow5).congr_fderiv ?_
    ext w; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  have hL2 : HasFDerivAt (fun z : E3 => (innerSL ℝ (z - y) : E3 →L[ℝ] ℝ)) innerCLM x := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using
      innerCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  refine ((hc1.smul (hasFDerivAt_const (innerSL ℝ v) x)).add (hc2.smul hL2)).congr_fderiv ?_
  ext u w
  simp only [dlFderiv2, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, smul_zero, zero_add]
  ring

private lemma trace_dlFderiv2_eq_zero (a : ℝ) (v y x : E3) (hx : x ≠ y) :
    ∑ i : Fin 3, dlFderiv2 a v y x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0 := by
  set d : E3 := x - y
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hp5 : (‖d‖ ^ 2) ^ (-(5 : ℝ) / 2) = (‖d‖ ^ 5)⁻¹ := by
    simpa using norm_sq_rpow_neg_half_eq hd_pos 5
  have hp7 : (‖d‖ ^ 2) ^ (-(7 : ℝ) / 2) = (‖d‖ ^ 7)⁻¹ := by
    simpa using norm_sq_rpow_neg_half_eq hd_pos 7
  have hnorm_sq : ‖d‖ ^ 2 = (d 0) ^ 2 + (d 1) ^ 2 + (d 2) ^ 2 := by
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using EuclideanSpace.real_norm_sq_eq d
  have hinner : ⟪v, d⟫_ℝ = v 0 * d 0 + v 1 * d 1 + v 2 * d 2 := by
    have h1 : ⟪v, d⟫_ℝ = ∑ i : Fin 3, ⟪v i, d i⟫_ℝ :=
      PiLp.inner_apply (f := fun _ : Fin 3 => ℝ) v d
    rw [Fin.sum_univ_three] at h1
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using h1
  rw [Fin.sum_univ_three]
  simp only [dlFderiv2, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, innerCLM_apply, innerSL_apply_apply]
  have hss : ∀ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      1 := fun i => by simp
  have hs : ∀ (w : E3) (i : Fin 3), ⟪w, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = w i :=
    fun w i => by simpa using EuclideanSpace.inner_single_right i (1 : ℝ) w
  simp only [hss]; simp only [hs]
  simp_rw [show x - y = d from rfl]
  rw [hp5, hp7, hinner]
  have h5 : (‖d‖ ^ 5)⁻¹ = (‖d‖ ^ 7)⁻¹ * ‖d‖ ^ 2 := by field_simp [hd_pos.ne']
  rw [h5, hnorm_sq]; ring

private lemma norm_dlFderiv1_le {a r : ℝ} (hr : 0 < r) {v y x : E3} (hdist : r ≤ ‖x - y‖) :
    ‖dlFderiv1 a v y x‖ ≤ 4 * |a| * ‖v‖ * (r ^ 3)⁻¹ := by
  have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le hr hdist
  have hp3 : (‖x - y‖ ^ 2) ^ (-(3 : ℝ) / 2) = (‖x - y‖ ^ 3)⁻¹ := by
    simpa using norm_sq_rpow_neg_half_eq hpos 3
  have hp5 : (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2) = (‖x - y‖ ^ 5)⁻¹ := by
    simpa using norm_sq_rpow_neg_half_eq hpos 5
  have hinv3 : (‖x - y‖ ^ 3)⁻¹ ≤ (r ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos hr 3) (pow_le_pow_left₀ hr.le hdist 3)
  have h1 : ‖(a * (‖x - y‖ ^ 2) ^ (-(3 : ℝ) / 2)) • innerSL ℝ v‖ ≤
      |a| * ‖v‖ * (r ^ 3)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hp3, abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
    exact (mul_le_mul_of_nonneg_left (opNorm_innerSL_le v) (by positivity)).trans
      ((by ring_nf : |a| * (‖x - y‖ ^ 3)⁻¹ * ‖v‖ = |a| * ‖v‖ * (‖x - y‖ ^ 3)⁻¹).le.trans
        (mul_le_mul_of_nonneg_left hinv3 (by positivity)))
  have h2 : ‖(-3 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) •
      innerSL ℝ (x - y)‖ ≤ 3 * |a| * ‖v‖ * (r ^ 3)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, hp5]
    have hcs := abs_real_inner_le_norm v (x - y)
    have hpow : (‖x - y‖ ^ 5)⁻¹ * ‖x - y‖ * ‖x - y‖ = (‖x - y‖ ^ 3)⁻¹ := by
      field_simp [hpos.ne']
    have h3 : |-3 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 5)⁻¹| ≤
        3 * |a| * (‖v‖ * ‖x - y‖) * (‖x - y‖ ^ 5)⁻¹ := by
      simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (inv_pos.mpr (pow_pos hpos 5))]; gcongr
    exact (mul_le_mul h3 (opNorm_innerSL_le _) (norm_nonneg _) (by positivity)).trans
      (by calc 3 * |a| * (‖v‖ * ‖x - y‖) * (‖x - y‖ ^ 5)⁻¹ * ‖x - y‖
            = 3 * |a| * ‖v‖ * ((‖x - y‖ ^ 5)⁻¹ * ‖x - y‖ * ‖x - y‖) := by ring
          _ ≤ 3 * |a| * ‖v‖ * (r ^ 3)⁻¹ := by rw [hpow]; gcongr)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by linarith))

private lemma norm_dlFderiv2_le {a r : ℝ} (hr : 0 < r) {v y x : E3} (hdist : r ≤ ‖x - y‖) :
    ‖dlFderiv2 a v y x‖ ≤ 24 * |a| * ‖v‖ * (r ^ 4)⁻¹ := by
  have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le hr hdist
  have hne : ‖x - y‖ ≠ 0 := hpos.ne'
  have hp5 : (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2) = (‖x - y‖ ^ 5)⁻¹ := by
    simpa using norm_sq_rpow_neg_half_eq hpos 5
  have hp7 : (‖x - y‖ ^ 2) ^ (-(7 : ℝ) / 2) = (‖x - y‖ ^ 7)⁻¹ := by
    simpa using norm_sq_rpow_neg_half_eq hpos 7
  have hi_id : ‖innerCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w =>
    (opNorm_innerSL_le w).trans_eq (by ring)
  have hinv4 : (‖x - y‖ ^ 4)⁻¹ ≤ (r ^ 4)⁻¹ :=
    inv_anti₀ (pow_pos hr 4) (pow_le_pow_left₀ hr.le hdist 4)
  have hcs := abs_real_inner_le_norm v (x - y)
  have hpow54 : (‖x - y‖ ^ 5)⁻¹ * ‖x - y‖ = (‖x - y‖ ^ 4)⁻¹ := by field_simp [hne]
  have hpow74 : (‖x - y‖ ^ 7)⁻¹ * ‖x - y‖ * ‖x - y‖ * ‖x - y‖ = (‖x - y‖ ^ 4)⁻¹ := by
    field_simp [hne]
  have ha3 : |-3 * a * (‖x - y‖ ^ 5)⁻¹| = 3 * |a| * (‖x - y‖ ^ 5)⁻¹ := by
    simp [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hpos 5))]
  have ha3in : |-3 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 5)⁻¹| ≤
      3 * |a| * (‖v‖ * ‖x - y‖) * (‖x - y‖ ^ 5)⁻¹ := by
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (inv_pos.mpr (pow_pos hpos 5))]; gcongr
  have hi_s := opNorm_innerSL_le (x - y); have hi_v := opNorm_innerSL_le v
  have h3a : ∀ {p q : E3 →L[ℝ] ℝ}, ‖p‖ * ‖q‖ ≤ ‖x - y‖ * ‖v‖ →
      ‖(-3 * a * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • p‖ * ‖q‖ ≤ 3 * |a| * ‖v‖ * (r ^ 4)⁻¹ :=
    fun {p q} hpq => by
      rw [norm_smul, Real.norm_eq_abs, hp5, ha3]
      calc 3 * |a| * (‖x - y‖ ^ 5)⁻¹ * ‖p‖ * ‖q‖
          = 3 * |a| * (‖x - y‖ ^ 5)⁻¹ * (‖p‖ * ‖q‖) := by ring
        _ ≤ 3 * |a| * (‖x - y‖ ^ 5)⁻¹ * (‖x - y‖ * ‖v‖) := by gcongr
        _ = 3 * |a| * ‖v‖ * ((‖x - y‖ ^ 5)⁻¹ * ‖x - y‖) := by ring
        _ ≤ 3 * |a| * ‖v‖ * (r ^ 4)⁻¹ := by rw [hpow54]; gcongr
  have h1 : ‖((-3 * a * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • innerSL ℝ (x - y)).smulRight
      (innerSL ℝ v)‖ ≤ 3 * |a| * ‖v‖ * (r ^ 4)⁻¹ :=
    (opNorm_smulRight_le _ _).trans (h3a (mul_le_mul hi_s hi_v (norm_nonneg _) hpos.le))
  have ht1 : ‖(-3 * a * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • innerSL ℝ v‖ *
      ‖innerSL ℝ (x - y)‖ ≤ 3 * |a| * ‖v‖ * (r ^ 4)⁻¹ :=
    h3a ((mul_comm _ _).le.trans (mul_le_mul hi_s hi_v (norm_nonneg _) hpos.le))
  have ht2 : ‖(15 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 2) ^ (-(7 : ℝ) / 2)) •
      innerSL ℝ (x - y)‖ * ‖innerSL ℝ (x - y)‖ ≤ 15 * |a| * ‖v‖ * (r ^ 4)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, hp7]
    have ha15 : |15 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 7)⁻¹| ≤
        15 * |a| * (‖v‖ * ‖x - y‖) * (‖x - y‖ ^ 7)⁻¹ := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15),
        abs_of_pos (inv_pos.mpr (pow_pos hpos 7))]; gcongr
    calc |15 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 7)⁻¹| * ‖innerSL ℝ (x - y)‖ * ‖innerSL ℝ (x - y)‖
        ≤ (15 * |a| * (‖v‖ * ‖x - y‖) * (‖x - y‖ ^ 7)⁻¹) * ‖x - y‖ * ‖x - y‖ := by gcongr
      _ = 15 * |a| * ‖v‖ * ((‖x - y‖ ^ 7)⁻¹ * ‖x - y‖ * ‖x - y‖ * ‖x - y‖) := by ring
      _ ≤ 15 * |a| * ‖v‖ * (r ^ 4)⁻¹ := by rw [hpow74]; gcongr
  have h2a : ‖((-3 * a * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • innerSL ℝ v +
      (15 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 2) ^ (-(7 : ℝ) / 2)) • innerSL ℝ (x - y)).smulRight
        (innerSL ℝ (x - y))‖ ≤ 18 * |a| * ‖v‖ * (r ^ 4)⁻¹ := by
    refine (opNorm_smulRight_le _ _).trans
      ((mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_)
    rw [add_mul]; linarith [ht1, ht2]
  have h2b : ‖(-3 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 2) ^ (-(5 : ℝ) / 2)) • innerCLM‖ ≤
      3 * |a| * ‖v‖ * (r ^ 4)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, hp5]
    calc |-3 * a * ⟪v, x - y⟫_ℝ * (‖x - y‖ ^ 5)⁻¹| * ‖innerCLM‖
        ≤ (3 * |a| * (‖v‖ * ‖x - y‖) * (‖x - y‖ ^ 5)⁻¹) * 1 := by gcongr
      _ = 3 * |a| * ‖v‖ * ((‖x - y‖ ^ 5)⁻¹ * ‖x - y‖) := by ring
      _ ≤ 3 * |a| * ‖v‖ * (r ^ 4)⁻¹ := by rw [hpow54]; gcongr
  have h2 := (norm_add_le _ _).trans (add_le_add h2a h2b)
  refine ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq ?_; ring

open Classical in
private lemma continuousOn_extendVal {n : ℕ} {S : Set (En n)} (hS : IsCompact S) (f : C(S, ℝ)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    ContinuousOn (fun y => if hy : y ∈ S then f ⟨y, hy⟩ else 0) S := fun y hy => by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro r hr
  obtain ⟨η, hη, hfη⟩ := (Metric.continuous_iff.mp f.continuous) ⟨y, hy⟩ r hr
  refine ⟨η, hη, fun y' hy' hdist => ?_⟩
  simp only [dite_eq_left hy, dite_eq_left hy']
  exact hfη ⟨y', hy'⟩ hdist

private lemma meas_norm_sub_sq_rpow (x : E3) (p : ℝ) :
    Measurable (fun y : E3 => (‖x - y‖ ^ 2) ^ p) :=
  (((continuous_const.sub continuous_id).norm.pow 2).measurable.pow_const p)

/-- **Harmonicity of the double-layer potential** (Friedman §5.4, p. 198): if `S ⊆ ℝ³` is compact,
`ν` is continuous on `S`, `σ` is a finite measure, and `μ ∈ C(S, ℝ)`, then
`doubleLayerPotential S ν σ μ` is harmonic on `Sᶜ`. -/
theorem harmonicOnNhd_doubleLayerPotential {S : Set E3} (hS : IsCompact S)
    {ν : E3 → E3} (hν : ContinuousOn ν S) {σ : Measure E3} [IsFiniteMeasure σ] (μ : C(S, ℝ)) :
    HarmonicOnNhd (doubleLayerPotential S ν σ μ) Sᶜ := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS; classical
  intro x₀ hx₀
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.isOpen_iff.mp hS.isClosed.isOpen_compl x₀ hx₀
  let r : ℝ := ρ / 2
  have hr_pos : 0 < r := by positivity
  have hS_meas : MeasurableSet S := hS.isClosed.measurableSet
  have hν_bdd : ∃ Mv : ℝ, 0 ≤ Mv ∧ ∀ y ∈ S, ‖ν y‖ ≤ Mv := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun _ hy => hy.elim⟩
    · obtain ⟨y₀, _, hy₀⟩ := hS.exists_isMaxOn hne hν.norm
      exact ⟨max ‖ν y₀‖ 0, le_max_right _ _, fun y hy => (hy₀ hy).trans (le_max_left _ _)⟩
  obtain ⟨Mv, hMv_nn, hMv⟩ := hν_bdd
  let a : E3 → ℝ := fun y => (2 * Real.pi)⁻¹ * if hy : y ∈ S then μ ⟨y, hy⟩ else 0
  have ha_le : ∀ y ∈ S, |a y| ≤ (2 * Real.pi)⁻¹ * ‖μ‖ := fun y hy => by
    simpa only [a, dite_eq_left hy, abs_mul, abs_inv,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm μ ⟨y, hy⟩) (by positivity)
  set Ma : ℝ := (2 * Real.pi)⁻¹ * ‖μ‖
  have hMa_nn : 0 ≤ Ma := by positivity
  have hdist_r : ∀ x ∈ ball x₀ r, ∀ y ∈ S, r ≤ ‖x - y‖ := fun x hx y hy => by
    have h1 : ρ ≤ dist y x₀ := not_lt.mp fun h => hρ h hy
    have h2 : dist x x₀ < r := hx
    have h3 : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle _ _ _
    rw [dist_comm y x, dist_eq_norm x y] at h3; dsimp [r] at h2 ⊢; linarith
  have hne_xy : ∀ x ∈ ball x₀ r, ∀ y ∈ S, x ≠ y := fun x hx y hy heq => by
    have h := hdist_r x hx y hy; subst heq; simp at h; linarith
  have ha_m : AEStronglyMeasurable a (σ.restrict S) :=
    (continuousOn_const.mul (continuousOn_extendVal hS μ)).aestronglyMeasurable hS_meas
  have hν_m : AEStronglyMeasurable ν (σ.restrict S) := hν.aestronglyMeasurable hS_meas
  have hinn_m : ∀ x : E3, AEStronglyMeasurable (fun y => ⟪ν y, x - y⟫_ℝ) (σ.restrict S) :=
    fun x => (Continuous.inner continuous_fst continuous_snd).comp_aestronglyMeasurable₂ hν_m
      (continuous_const.sub continuous_id).measurable.aestronglyMeasurable
  have hi1_m : AEStronglyMeasurable (fun y => (innerCLM (ν y) : E3 →L[ℝ] ℝ)) (σ.restrict S) :=
    innerCLM.continuous.comp_aestronglyMeasurable hν_m
  have hi2_m : ∀ x : E3, AEStronglyMeasurable (fun y => (innerCLM (x - y) : E3 →L[ℝ] ℝ))
      (σ.restrict S) := fun x =>
    (innerCLM.continuous.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable
  have hF_meas : ∀ x : E3, AEStronglyMeasurable (fun y => dlTerm (a y) (ν y) y x)
      (σ.restrict S) := fun x =>
    (ha_m.mul (hinn_m x)).mul (meas_norm_sub_sq_rpow x _).aestronglyMeasurable
  have hF'_meas : ∀ x : E3, AEStronglyMeasurable (fun y => dlFderiv1 (a y) (ν y) y x)
      (σ.restrict S) := fun x =>
    ((ha_m.mul (meas_norm_sub_sq_rpow x _).aestronglyMeasurable).smul hi1_m).add
      ((((ha_m.const_mul (-3)).mul (hinn_m x)).mul
        (meas_norm_sub_sq_rpow x _).aestronglyMeasurable).smul (hi2_m x))
  have hsmR : Continuous (fun p : (E3 →L[ℝ] ℝ) × (E3 →L[ℝ] ℝ) => p.1.smulRight p.2) :=
    (ContinuousLinearMap.smulRightL ℝ E3 (E3 →L[ℝ] ℝ)).continuous₂
  have hF''_meas : ∀ x : E3, AEStronglyMeasurable (fun y => dlFderiv2 (a y) (ν y) y x)
      (σ.restrict S) := fun x => by
    dsimp only [dlFderiv2]
    have m5 := (meas_norm_sub_sq_rpow x (-(5 : ℝ) / 2)).aestronglyMeasurable (μ := σ.restrict S)
    have m7 := (meas_norm_sub_sq_rpow x (-(7 : ℝ) / 2)).aestronglyMeasurable (μ := σ.restrict S)
    have hm1 := ((ha_m.const_mul (-3)).mul m5).smul (hi2_m x)
    have hm2 := ((ha_m.const_mul (-3)).mul m5).smul hi1_m
    have hm3 := (((ha_m.const_mul 15).mul (hinn_m x)).mul m7).smul (hi2_m x)
    have hm4 := (((ha_m.const_mul (-3)).mul (hinn_m x)).mul m5).smul
      (aestronglyMeasurable_const (b := innerCLM))
    exact (hsmR.comp_aestronglyMeasurable₂ hm1 hi1_m).add
      ((hsmR.comp_aestronglyMeasurable₂ (hm2.add hm3) (hi2_m x)).add hm4)
  have hW_eq : ∀ x ∈ ball x₀ r,
      doubleLayerPotential S ν σ μ x = ∫ y in S, dlTerm (a y) (ν y) y x ∂σ := fun x hx =>
    setIntegral_congr_fun hS_meas fun y hy => (dlTerm_eq S ν μ (hne_xy x hx y hy)).symm
  let W₁ : E3 → E3 →L[ℝ] ℝ := fun x => ∫ y in S, dlFderiv1 (a y) (ν y) y x ∂σ
  let W₂ : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun x => ∫ y in S, dlFderiv2 (a y) (ν y) y x ∂σ
  have hF_int : ∀ x ∈ ball x₀ r, Integrable (fun y => dlTerm (a y) (ν y) y x) (σ.restrict S) :=
    fun x hx => by
      refine Integrable.mono' (integrable_const (Ma * Mv * (r ^ 2)⁻¹)) (hF_meas x) ?_
      filter_upwards [ae_restrict_mem hS_meas] with y hy
      have hd := hdist_r x hx y hy
      have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le hr_pos hd
      have hp3 : (‖x - y‖ ^ 2) ^ (-(3 : ℝ) / 2) = (‖x - y‖ ^ 3)⁻¹ := by
        simpa using norm_sq_rpow_neg_half_eq hpos 3
      have hpow : ‖x - y‖ * (‖x - y‖ ^ 3)⁻¹ = (‖x - y‖ ^ 2)⁻¹ := by field_simp [hpos.ne']
      have hinv2 : (‖x - y‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hr_pos 2) (pow_le_pow_left₀ hr_pos.le hd 2)
      rw [Real.norm_eq_abs, dlTerm, abs_mul, abs_mul, hp3,
        abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
      calc |a y| * |⟪ν y, x - y⟫_ℝ| * (‖x - y‖ ^ 3)⁻¹
          ≤ Ma * (Mv * ‖x - y‖) * (‖x - y‖ ^ 3)⁻¹ := by
            gcongr
            · exact ha_le y hy
            · exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hMv y hy) hpos.le)
        _ = Ma * Mv * (‖x - y‖ * (‖x - y‖ ^ 3)⁻¹) := by ring
        _ ≤ Ma * Mv * (r ^ 2)⁻¹ := by rw [hpow]; gcongr
  have hF1_bd : ∀ᵐ y ∂(σ.restrict S), ∀ z ∈ ball x₀ r,
      ‖dlFderiv1 (a y) (ν y) y z‖ ≤ 4 * Ma * Mv * (r ^ 3)⁻¹ := by
    filter_upwards [ae_restrict_mem hS_meas] with y hy z hz
    exact (norm_dlFderiv1_le hr_pos (hdist_r z hz y hy)).trans
      (by have := ha_le y hy; have := hMv y hy; gcongr)
  have hF2_bd : ∀ᵐ y ∂(σ.restrict S), ∀ z ∈ ball x₀ r,
      ‖dlFderiv2 (a y) (ν y) y z‖ ≤ 24 * Ma * Mv * (r ^ 4)⁻¹ := by
    filter_upwards [ae_restrict_mem hS_meas] with y hy z hz
    exact (norm_dlFderiv2_le hr_pos (hdist_r z hz y hy)).trans
      (by have := ha_le y hy; have := hMv y hy; gcongr)
  have hF1_fd : ∀ x ∈ ball x₀ r, HasFDerivAt (doubleLayerPotential S ν σ μ) (W₁ x) x := fun x hx =>
    (hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z y => dlFderiv1 (a y) (ν y) y z)
      (isOpen_ball.mem_nhds hx) (Filter.Eventually.of_forall hF_meas) (hF_int x hx)
      (hF'_meas x) hF1_bd (integrable_const (4 * Ma * Mv * (r ^ 3)⁻¹))
      (by filter_upwards [ae_restrict_mem hS_meas] with y hy z hz
          exact hasFDerivAt_dlTerm (a y) (ν y) y (hne_xy z hz y hy))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hW_eq)
  have hF2_fd : ∀ x ∈ ball x₀ r, HasFDerivAt W₁ (W₂ x) x := fun x hx =>
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z y => dlFderiv2 (a y) (ν y) y z)
      (isOpen_ball.mem_nhds hx) (Filter.Eventually.of_forall hF'_meas)
      (Integrable.mono' (integrable_const (4 * Ma * Mv * (r ^ 3)⁻¹)) (hF'_meas x)
        (hF1_bd.mono fun y hy => hy x hx))
      (hF''_meas x) hF2_bd (integrable_const (24 * Ma * Mv * (r ^ 4)⁻¹))
      (by filter_upwards [ae_restrict_mem hS_meas] with y hy z hz
          exact hasFDerivAt_dlFderiv1 (a y) (ν y) y (hne_xy z hz y hy))
  have hF2_cont : ∀ x ∈ ball x₀ r, ContinuousAt W₂ x := fun x hx =>
    continuousAt_of_dominated (Filter.Eventually.of_forall hF''_meas)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx)
        fun z hz => hF2_bd.mono fun y hy => hy z hz)
      (integrable_const (24 * Ma * Mv * (r ^ 4)⁻¹)) (by
        filter_upwards [ae_restrict_mem hS_meas] with y hy
        have hne_z := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne_xy x hx y hy)))
        have hpow : ∀ p : ℝ, ContinuousAt (fun z => (‖z - y‖ ^ 2) ^ p) x := fun p =>
          ((continuousAt_id.sub continuousAt_const).norm.pow 2).rpow_const (Or.inl hne_z)
        have hi2 : ContinuousAt (fun z => (innerCLM (z - y) : E3 →L[ℝ] ℝ)) x :=
          innerCLM.continuous.continuousAt.comp (continuousAt_id.sub continuousAt_const)
        have hinn : ContinuousAt (fun z => ⟪ν y, z - y⟫_ℝ) x :=
          continuousAt_const.inner (continuousAt_id.sub continuousAt_const)
        exact (hsmR.continuousAt.comp
          ((((continuousAt_const.mul (hpow _)).smul hi2).prodMk continuousAt_const))).add
          ((hsmR.continuousAt.comp
            ((((continuousAt_const.mul (hpow _)).smul continuousAt_const).add
              (((continuousAt_const.mul hinn).mul (hpow _)).smul hi2)).prodMk hi2)).add
            (((continuousAt_const.mul hinn).mul (hpow _)).smul continuousAt_const)))
  have hB0 : ball x₀ r ∈ 𝓝 x₀ := isOpen_ball.mem_nhds (mem_ball_self hr_pos)
  have hC2 : ContDiffAt ℝ 2 (doubleLayerPotential S ν σ μ) x₀ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ⟨W₁, ⟨ball x₀ r, hB0, hF1_fd⟩,
      (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr ⟨W₂, ⟨ball x₀ r, hB0, hF2_fd⟩,
        contDiffAt_zero.mpr ⟨ball x₀ r, hB0, fun z hz => (hF2_cont z hz).continuousWithinAt⟩⟩⟩
  have hlap : Δ (doubleLayerPotential S ν σ μ) =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [hB0] with z hz
    have hfd_eq : fderiv ℝ (doubleLayerPotential S ν σ μ) =ᶠ[𝓝 z] W₁ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact (hF1_fd w hw).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ (doubleLayerPotential S ν σ μ)) z = W₂ z := by
      rw [hfd_eq.fderiv_eq, (hF2_fd z hz).fderiv]
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hfd2,
      Pi.zero_apply]
    have hF2_int : Integrable (fun y => dlFderiv2 (a y) (ν y) y z) (σ.restrict S) :=
      Integrable.mono' (integrable_const (24 * Ma * Mv * (r ^ 4)⁻¹)) (hF''_meas z)
        (hF2_bd.mono fun y hy => hy z hz)
    have hterm : ∀ i : Fin 3, W₂ z (e i) (e i) =
        ∫ y in S, dlFderiv2 (a y) (ν y) y z (e i) (e i) ∂σ := fun i => by
      have hi1 : Integrable (fun y => dlFderiv2 (a y) (ν y) y z (e i)) (σ.restrict S) :=
        (ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) (e i)).integrable_comp hF2_int
      rw [show W₂ z = ∫ y in S, dlFderiv2 (a y) (ν y) y z ∂σ from rfl,
        ContinuousLinearMap.integral_apply hF2_int, ContinuousLinearMap.integral_apply hi1]
    simp_rw [hterm]
    have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun y => dlFderiv2 (a y) (ν y) y z (e i) (e i)) (σ.restrict S) :=
      fun i _ => (ContinuousLinearMap.apply ℝ ℝ (e i)).integrable_comp
        ((ContinuousLinearMap.apply ℝ (E3 →L[ℝ] ℝ) (e i)).integrable_comp hF2_int)
    rw [← integral_finsetSum Finset.univ hsum_int]
    exact integral_eq_zero_of_ae ((ae_restrict_mem hS_meas).mono fun y hy =>
      trace_dlFderiv2_eq_zero (a y) (ν y) y z (hne_xy z hz y hy))
  exact ⟨hC2, hlap⟩

/-! ## 4. Upper `d`-dimensional measure growth -/

/-- Upper `d`-dimensional growth condition for a Borel measure `σ` on a set `S`:
there exists `A ≥ 0` such that `σ.real (S ∩ ball x r) ≤ A * r ^ d` for all `x ∈ S` and `r > 0`. -/
def HasUpperGrowth {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (σ : Measure (EuclideanSpace ℝ (Fin n))) (d : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → σ.real (S ∩ ball x r) ≤ A * r ^ d

/-- For a bounded open set `Ω ⊆ ℝ³` with Lipschitz boundary, the boundary surface measure
`boundaryMeasure Ω` satisfies upper `2`-dimensional growth on `frontier Ω`. -/
theorem hasUpperGrowth_boundaryMeasure {Ω : Set E3}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hLip : HasLipschitzBoundary Ω) :
    HasUpperGrowth (frontier Ω) (boundaryMeasure Ω) 2 := by
  have : IsFiniteMeasure (boundaryMeasure Ω) := isFiniteMeasure_boundaryMeasure hΩ hb hLip
  rcases (frontier Ω).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_rfl, fun x hx => by rw [hemp] at hx; exact hx.elim⟩
  have hfc : IsCompact (frontier Ω) := isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier, hb.closure.subset frontier_subset_closure⟩
  choose c hfits using hLip
  have hcov : frontier Ω ⊆ ⋃ p : frontier Ω, ball p.1 ((c p.1 p.2).radius / 2) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by have := (c x hx).radius_pos; positivity)⟩
  obtain ⟨t, ht⟩ := hfc.elim_finite_subcover
    (fun p : frontier Ω => ball p.1 ((c p.1 p.2).radius / 2)) (fun _ => isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (ht hx₀); exact ⟨p, hp⟩
  let ρ : ℝ := t.inf' ht_ne fun p => (c p.1 p.2).radius / 2
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff ht_ne).mpr fun p _ => by
    have := (c p.1 p.2).radius_pos; positivity
  let f_loc : frontier Ω → ℝ := fun p => √(1 + ((c p.1 p.2).lip : ℝ) ^ 2) * Real.pi
  let A_loc : ℝ := t.sup' ht_ne f_loc
  have hAloc_nn : 0 ≤ A_loc := (mul_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le).trans
    (Finset.le_sup' f_loc ht_ne.choose_spec)
  set A : ℝ := max A_loc ((boundaryMeasure Ω).real univ / ρ ^ 2)
  have hA_nn : 0 ≤ A := le_trans hAloc_nn (le_max_left _ _)
  refine ⟨A, hA_nn, fun z hz r hr => ?_⟩; rw [Real.rpow_two]
  by_cases hr_le : r ≤ ρ
  · obtain ⟨p, hpt, hzp⟩ := mem_iUnion₂.mp (ht hz)
    let ch := c p.1 p.2; have hch_fits : ch.Fits Ω p.1 := hfits p.1 p.2
    have hr_half : r ≤ ch.radius / 2 := hr_le.trans (Finset.inf'_le _ hpt)
    have hball_sub : ball z r ⊆ ball p.1 ch.radius := fun w hw => by
      rw [mem_ball]; linarith [dist_triangle w z p.1, mem_ball.mp hw, mem_ball.mp hzp, hr_half]
    have hm1 : boundaryMeasure Ω (frontier Ω ∩ ball z r) ≤
        ∫⁻ w in ball p.1 ch.radius, (ball z r).indicator (fun _ => 1) w ∂boundaryMeasure Ω := by
      refine (measure_mono inter_subset_right).trans_eq ?_
      rw [lintegral_indicator isOpen_ball.measurableSet, setLIntegral_one,
        Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr hball_sub]
    rw [lintegral_boundaryMeasure_ball_of_fits hch_fits
      (measurable_const.indicator isOpen_ball.measurableSet)] at hm1
    have hpt_le : ∀ y : Ambient 2,
        (ball p.1 ch.radius).indicator ((ball z r).indicator (fun _ => (1 : ℝ≥0∞)))
            (ch.motion.symm (WithLp.toLp 2 (ch.graph y, y))) *
          ENNReal.ofReal (√(1 + ‖gradient ch.graph y‖ ^ 2)) ≤
        (ball (ch.motion z).snd r).indicator
          (fun _ => ENNReal.ofReal (√(1 + (ch.lip : ℝ) ^ 2))) y := fun y => by
      by_cases hy : y ∈ ball (ch.motion z).snd r
      · rw [indicator_of_mem hy]
        have hind_le : (ball p.1 ch.radius).indicator ((ball z r).indicator (fun _ => (1 : ℝ≥0∞)))
            (ch.motion.symm (WithLp.toLp 2 (ch.graph y, y))) ≤ 1 :=
          (Set.indicator_le_self' (fun _ _ => zero_le) _).trans
            (Set.indicator_le_self' (fun _ _ => zero_le) _)
        have hgrad_le : ‖gradient ch.graph y‖ ≤ (ch.lip : ℝ) := by
          rw [norm_gradient_eq_norm_fderiv]; exact norm_fderiv_le_of_lipschitz ℝ ch.lipschitz
        have hfac : √(1 + ‖gradient ch.graph y‖ ^ 2) ≤ √(1 + (ch.lip : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2) 1)
        exact (mul_le_mul' hind_le (ENNReal.ofReal_le_ofReal hfac)).trans_eq (one_mul _)
      · have hnot : ch.motion.symm (WithLp.toLp 2 (ch.graph y, y)) ∉ ball z r := fun hmem =>
          hy (by
            rw [mem_ball] at hmem ⊢
            calc dist y (ch.motion z).snd
                ≤ dist (WithLp.toLp 2 (ch.graph y, y) : WithLp 2 (ℝ × Ambient 2)) (ch.motion z) :=
                  WithLp.dist_snd_le
                    (WithLp.toLp 2 (ch.graph y, y) : WithLp 2 (ℝ × Ambient 2)) (ch.motion z)
              _ = dist (ch.motion.symm (WithLp.toLp 2 (ch.graph y, y))) z := by
                  rw [← ch.motion.dist_map, ch.motion.apply_symm_apply]
              _ < r := hmem)
        by_cases h1 : ch.motion.symm (WithLp.toLp 2 (ch.graph y, y)) ∈ ball p.1 ch.radius
        · rw [indicator_of_mem h1, indicator_of_notMem hnot, zero_mul]; exact zero_le
        · rw [indicator_of_notMem h1, zero_mul]; exact zero_le
    have hm4 : boundaryMeasure Ω (frontier Ω ∩ ball z r) ≤
        ENNReal.ofReal (√(1 + (ch.lip : ℝ) ^ 2) * (r ^ 2 * Real.pi)) := by
      refine (hm1.trans (lintegral_mono hpt_le)).trans_eq ?_
      rw [lintegral_indicator isOpen_ball.measurableSet, setLIntegral_const,
        EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr.le,
        ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    have hm5 : (boundaryMeasure Ω).real (frontier Ω ∩ ball z r) ≤
        √(1 + (ch.lip : ℝ) ^ 2) * Real.pi * r ^ 2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm4
      rw [ENNReal.toReal_ofReal (by positivity)] at this; exact this.trans_eq (by ring)
    exact hm5.trans (mul_le_mul_of_nonneg_right
      ((Finset.le_sup' f_loc hpt).trans (le_max_left A_loc _)) (sq_nonneg _))
  · calc (boundaryMeasure Ω).real (frontier Ω ∩ ball z r)
        ≤ (boundaryMeasure Ω).real univ := measureReal_mono (subset_univ _)
      _ = ((boundaryMeasure Ω).real univ / ρ ^ 2) * ρ ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hρ_pos.ne')).symm
      _ ≤ ((boundaryMeasure Ω).real univ / ρ ^ 2) * r ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le (not_le.mp hr_le).le 2)
            (by positivity)
      _ ≤ A * r ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-! ## 5. Weakly singular integral operators with respect to surface measures -/

private lemma tendsto_mul_one_div_add_rpow_zero {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ => a * ((1 : ℝ) / ((k : ℝ) + 1)) ^ b) atTop (𝓝 0) := by
  have h2 : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1)) ^ b) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hb.ne'] using
      (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [mul_zero] using h2.const_mul a

private lemma measure_singleton_eq_zero_of_hasUpperGrowth {n : ℕ} {S : Set (En n)}
    {σ : Measure (En n)} [IsFiniteMeasure σ] {d : ℝ} (hd : 0 < d) (hgrowth : HasUpperGrowth S σ d)
    {x : En n} (hx : x ∈ S) : σ {x} = 0 := by
  obtain ⟨A, hA_nn, hA⟩ := hgrowth
  have hle : ∀ k : ℕ, σ.real {x} ≤ A * (1 / ((k : ℝ) + 1)) ^ d := fun k =>
    (measureReal_mono fun y hy => by rw [mem_singleton_iff.mp hy]; exact ⟨hx,
      mem_ball_self (by positivity)⟩).trans (hA x hx _ (by positivity))
  exact (measureReal_eq_zero_iff (measure_ne_top σ {x})).mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_mul_one_div_add_rpow_zero hd) hle)
    measureReal_nonneg)

private lemma lintegral_rpow_neg_le_of_hasUpperGrowth {n : ℕ} {S : Set (En n)}
    {σ : Measure (En n)} [IsFiniteMeasure σ] (hS : IsClosed S) {d α A : ℝ} (hA : 0 ≤ A)
    (hgrowth : ∀ x ∈ S, ∀ r : ℝ, 0 < r → σ.real (S ∩ ball x r) ≤ A * r ^ d)
    (hα_pos : 0 < α) (hα_lt : α < d) {x : En n} (hx : x ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y in S ∩ ball x ε, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ ≤
      ENNReal.ofReal (2 ^ (α + d) * A / (1 - 2 ^ (-(d - α))) * ε ^ (d - α)) := by
  have hd_pos : 0 < d := hα_pos.trans hα_lt
  have hσx : σ {x} = 0 :=
    measure_singleton_eq_zero_of_hasUpperGrowth hd_pos ⟨A, hA, hgrowth⟩ hx
  let ann : ℕ → Set (En n) := fun k =>
    S ∩ (ball x (2 * ε * (2 : ℝ) ^ (-(k : ℝ))) \
      closedBall x (ε * (2 : ℝ) ^ (-((k : ℝ) + 1))))
  have hann_meas : ∀ k : ℕ, MeasurableSet (ann k) := fun k =>
    hS.measurableSet.inter (isOpen_ball.measurableSet.diff measurableSet_closedBall)
  have hann_cov : S ∩ ball x ε ⊆ (⋃ k : ℕ, ann k) ∪ {x} := by
    intro y ⟨hyS, hy_ball⟩
    by_cases hyx : y = x
    · exact Or.inr hyx
    have hyx_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
    have hyx_lt : ‖x - y‖ < ε := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy_ball
    have hq_pos : 0 < Real.logb 2 (ε / ‖x - y‖) :=
      Real.logb_pos (by norm_num) ((one_lt_div hyx_pos).mpr hyx_lt)
    let k : ℕ := Nat.floor (Real.logb 2 (ε / ‖x - y‖))
    have h2q : (2 : ℝ) ^ Real.logb 2 (ε / ‖x - y‖) = ε / ‖x - y‖ :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have hlow : ε / ‖x - y‖ < (2 : ℝ) ^ ((k : ℝ) + 1) := by
      rw [← h2q]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.lt_floor_add_one _)
    have hup : (2 : ℝ) ^ (k : ℝ) ≤ ε / ‖x - y‖ := by
      rw [← h2q]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hq_pos.le)
    refine Or.inl (mem_iUnion.mpr ⟨k, hyS, ?_, ?_⟩)
    · rw [mem_ball, dist_eq_norm, norm_sub_rev]; rw [le_div_iff₀ hyx_pos, mul_comm] at hup
      have hle' : ‖x - y‖ ≤ ε * (2 : ℝ) ^ (-(k : ℝ)) := by
        calc ‖x - y‖ = ‖x - y‖ * (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
          _ ≤ ε * (2 : ℝ) ^ (-(k : ℝ)) := by gcongr
      linarith [show (0 : ℝ) < ε * (2 : ℝ) ^ (-(k : ℝ)) by positivity]
    · rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le]
      rw [div_lt_iff₀ hyx_pos, mul_comm] at hlow
      calc ε * (2 : ℝ) ^ (-((k : ℝ) + 1))
          < ‖x - y‖ * (2 : ℝ) ^ ((k : ℝ) + 1) * (2 : ℝ) ^ (-((k : ℝ) + 1)) := by gcongr
        _ = ‖x - y‖ := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
  let r_geom : ℝ := (2 : ℝ) ^ (-(d - α))
  have hr_nn : 0 ≤ r_geom := by positivity
  have hr_lt1 : r_geom < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm_le : ∀ k : ℕ, ∫⁻ y in ann k, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ ≤
      ENNReal.ofReal (2 ^ (α + d) * A * ε ^ (d - α) * r_geom ^ k) := by
    intro k
    have hbd_y : ∀ y ∈ ann k, ENNReal.ofReal (‖x - y‖ ^ (-α)) ≤
        ENNReal.ofReal (2 ^ α * ε ^ (-α) * (2 ^ α) ^ (k : ℝ)) := fun y hy => by
      apply ENNReal.ofReal_le_ofReal
      have hlow : ε * (2 : ℝ) ^ (-((k : ℝ) + 1)) < ‖x - y‖ := by
        simpa [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] using hy.2.2
      calc ‖x - y‖ ^ (-α) ≤ (ε * (2 : ℝ) ^ (-((k : ℝ) + 1))) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlow.le (by linarith)
        _ = 2 ^ α * ε ^ (-α) * (2 ^ α) ^ (k : ℝ) := by
            rw [Real.mul_rpow hε.le (by positivity), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num),
              show -((k : ℝ) + 1) * -α = α + α * (k : ℝ) by ring, Real.rpow_add (by norm_num)]
            ring
    have hm : σ (ann k) ≤ ENNReal.ofReal (A * (2 * ε * (2 : ℝ) ^ (-(k : ℝ))) ^ d) := by
      rw [← MeasureTheory.ofReal_measureReal (measure_ne_top σ (ann k))]
      have hsub : ann k ⊆ S ∩ ball x (2 * ε * (2 : ℝ) ^ (-(k : ℝ))) :=
        fun _ hy => ⟨hy.1, hy.2.1⟩
      exact ENNReal.ofReal_le_ofReal
        ((measureReal_mono hsub).trans (hgrowth x hx _ (by positivity)))
    have halg : 2 ^ α * ε ^ (-α) * (2 ^ α) ^ (k : ℝ) *
        (A * (2 * ε * (2 : ℝ) ^ (-(k : ℝ))) ^ d) =
        2 ^ (α + d) * A * ε ^ (d - α) * r_geom ^ k := by
      have h1 : (2 * ε * (2 : ℝ) ^ (-(k : ℝ))) ^ d =
          2 ^ d * ε ^ d * (2 : ℝ) ^ (-d * (k : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hε.le,
          ← Real.rpow_mul (by norm_num)]; ring_nf
      have h2 : (2 ^ α) ^ (k : ℝ) * (2 : ℝ) ^ (-d * (k : ℝ)) = r_geom ^ k := by
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
          show α * (k : ℝ) + -d * (k : ℝ) = -(d - α) * (k : ℝ) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [h1, show 2 ^ α * ε ^ (-α) * (2 ^ α) ^ (k : ℝ) *
          (A * (2 ^ d * ε ^ d * (2 : ℝ) ^ (-d * (k : ℝ)))) =
          2 ^ (α + d) * A * ε ^ (d - α) * ((2 ^ α) ^ (k : ℝ) * (2 : ℝ) ^ (-d * (k : ℝ))) by
        rw [Real.rpow_add (by norm_num), show d - α = -α + d by ring, Real.rpow_add hε]
        ring, h2]
    calc ∫⁻ y in ann k, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ
        ≤ ∫⁻ _ in ann k, ENNReal.ofReal (2 ^ α * ε ^ (-α) * (2 ^ α) ^ (k : ℝ)) ∂σ :=
          setLIntegral_mono' (hann_meas k) hbd_y
      _ = ENNReal.ofReal (2 ^ α * ε ^ (-α) * (2 ^ α) ^ (k : ℝ)) * σ (ann k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 ^ α * ε ^ (-α) * (2 ^ α) ^ (k : ℝ)) *
            ENNReal.ofReal (A * (2 * ε * (2 : ℝ) ^ (-(k : ℝ))) ^ d) := mul_le_mul_right hm _
      _ = ENNReal.ofReal (2 ^ (α + d) * A * ε ^ (d - α) * r_geom ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity), halg]
  calc ∫⁻ y in S ∩ ball x ε, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ
      ≤ ∫⁻ y in (⋃ k : ℕ, ann k) ∪ {x}, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ :=
        lintegral_mono_set hann_cov
    _ ≤ (∫⁻ y in ⋃ k : ℕ, ann k, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ) +
          ∫⁻ y in {x}, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ := lintegral_union_le _ _ _
    _ = ∫⁻ y in ⋃ k : ℕ, ann k, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ := by
        rw [setLIntegral_measure_zero _ _ hσx, add_zero]
    _ ≤ ∑' k : ℕ, ∫⁻ y in ann k, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 ^ (α + d) * A * ε ^ (d - α) * r_geom ^ k) :=
        ENNReal.tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (∑' k : ℕ, 2 ^ (α + d) * A * ε ^ (d - α) * r_geom ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _)).symm
    _ = ENNReal.ofReal (2 ^ (α + d) * A / (1 - r_geom) * ε ^ (d - α)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1, div_eq_mul_inv]; ring_nf

private lemma integrableOn_rpow_neg_subset {n : ℕ} {S T : Set (En n)} {σ : Measure (En n)}
    [IsFiniteMeasure σ] (hS : IsClosed S) {d α A c ε : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hgrowth : ∀ x ∈ S, ∀ r : ℝ, 0 < r → σ.real (S ∩ ball x r) ≤ A * r ^ d)
    (hα_pos : 0 < α) (hα_lt : α < d) {x : En n} (hx : x ∈ S)
    (hε : 0 < ε) (hT : T ⊆ S ∩ ball x ε) :
    IntegrableOn (fun y => c * ‖x - y‖ ^ (-α)) T σ := by
  have hmeas : Measurable (fun y : En n => ‖x - y‖ ^ (-α)) :=
    (continuous_const.sub continuous_id).norm.measurable.pow_const (-α)
  refine ⟨(hmeas.const_mul c).aestronglyMeasurable, ?_⟩
  have hl := lintegral_rpow_neg_le_of_hasUpperGrowth hS hA hgrowth hα_pos hα_lt hx hε
  have hrew : (∫⁻ y in S ∩ ball x ε, ‖c * ‖x - y‖ ^ (-α)‖ₑ ∂σ) =
      ENNReal.ofReal c * ∫⁻ y in S ∩ ball x ε, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂σ := by
    rw [← lintegral_const_mul _ hmeas.ennreal_ofReal]
    refine setLIntegral_congr_fun (hS.measurableSet.inter isOpen_ball.measurableSet) fun y _ => ?_
    rw [Real.enorm_of_nonneg (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _)),
      ENNReal.ofReal_mul hc]
  exact ((lintegral_mono_set hT).trans_eq hrew).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hl.trans_lt ENNReal.ofReal_lt_top))

private lemma one_sub_two_rpow_neg_pos {r : ℝ} (hr : 0 < r) : 0 < 1 - (2 : ℝ) ^ (-r) :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

private lemma setIntegral_rpow_neg_le_of_hasUpperGrowth {n : ℕ} {S : Set (En n)}
    {σ : Measure (En n)} [IsFiniteMeasure σ] (hS : IsClosed S) {d α A : ℝ} (hA : 0 ≤ A)
    (hgrowth : ∀ x ∈ S, ∀ r : ℝ, 0 < r → σ.real (S ∩ ball x r) ≤ A * r ^ d)
    (hα_pos : 0 < α) (hα_lt : α < d) {x : En n} (hx : x ∈ S) {ε : ℝ} (hε : 0 < ε) :
    (∫ y in S ∩ ball x ε, ‖x - y‖ ^ (-α) ∂σ) ≤
      2 ^ (α + d) * A / (1 - 2 ^ (-(d - α))) * ε ^ (d - α) := by
  have := one_sub_two_rpow_neg_pos (sub_pos.mpr hα_lt)
  have hl := lintegral_rpow_neg_le_of_hasUpperGrowth hS hA hgrowth hα_pos hα_lt hx hε
  have hmeas : Measurable (fun y : En n => ‖x - y‖ ^ (-α)) :=
    (continuous_const.sub continuous_id).norm.measurable.pow_const (-α)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y =>
      Real.rpow_nonneg (norm_nonneg _) _) hmeas.aestronglyMeasurable]
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
  rwa [ENNReal.toReal_ofReal (by positivity)] at h1

open Classical in
private lemma integrableOn_surfContKernel {n : ℕ} {S : Set (En n)} (hS : IsCompact S)
    (σ : Measure (En n)) [IsFiniteMeasure σ] {L : En n → En n → ℝ}
    (hL : ContinuousOn (Function.uncurry L) (S ×ˢ S)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    ∀ (f : C(S, ℝ)) (x : S),
      IntegrableOn (fun y => L x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0)) S σ := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  intro f x
  exact ((hL.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨x.2, hy⟩).mul
    (continuousOn_extendVal hS f)).integrableOn_compact' hS hS.isClosed.measurableSet

open Classical in
private lemma abs_surfContKernel_sub_lt {n : ℕ} {S : Set (En n)} (hS : IsCompact S)
    (σ : Measure (En n)) [IsFiniteMeasure σ] {L : En n → En n → ℝ}
    (hL : ContinuousOn (Function.uncurry L) (S ×ˢ S)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    ∀ (f : C(S, ℝ)) {B M δ : ℝ}, ‖f‖ ≤ B → 0 < M → ∀ {x x' : S},
      (∀ y ∈ S, |L x'.1 y - L x.1 y| < δ) → 0 < δ → σ.real S * (δ * B) < M →
      |(∫ y in S, L x'.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ) -
        ∫ y in S, L x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ| < M := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  intro f B M δ hB hM x x' hdiff hδ hfin
  have hS_meas := hS.isClosed.measurableSet
  have hS_fin : σ S < ⊤ := measure_lt_top σ S
  have hint := integrableOn_surfContKernel hS σ hL
  rw [← integral_sub (hint f x') (hint f x), ← Real.norm_eq_abs]
  have hle : ‖∫ y in S, (L x'.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) -
      L x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0)) ∂σ‖ ≤
      ∫ _ in S, (δ * B) ∂σ := by
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      ((hint f x').sub (hint f x)).norm (integrableOn_const hS_fin.ne) hS_meas fun y hy => ?_)
    rw [dite_eq_left hy, ← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hf_le : |f ⟨y, hy⟩| ≤ B := by
      have h0 : |f ⟨y, hy⟩| ≤ ‖f‖ := by
        simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
      exact h0.trans hB
    exact mul_le_mul (hdiff y hy).le hf_le (abs_nonneg _) hδ.le
  rw [setIntegral_const, smul_eq_mul] at hle
  exact hle.trans_lt hfin

open Classical in
private noncomputable def surfIntegralLM {n : ℕ} {S : Set (En n)} (hS : IsCompact S)
    (σ : Measure (En n)) (K : En n → En n → ℝ)
    (hint : letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
      ∀ (f : C(S, ℝ)) (x : S),
        IntegrableOn (fun y => K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0)) S σ)
    (hcont : letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
      ∀ f : C(S, ℝ), Continuous (fun x : S =>
        ∫ y in S, K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    C(S, ℝ) →ₗ[ℝ] C(S, ℝ) :=
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  { toFun := fun f => ⟨_, hcont f⟩
    map_add' := fun f g => by
      ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
      have hpt : ∀ y ∈ S, K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ + g ⟨y, hy⟩ else 0) =
          K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) +
            K x.1 y * (if hy : y ∈ S then g ⟨y, hy⟩ else 0) := fun y hy => by
        simp only [dite_eq_left hy]; ring
      rw [setIntegral_congr_fun hS.isClosed.measurableSet hpt, integral_add (hint f x) (hint g x)]
    map_smul' := fun c f => by
      ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      have hpt : ∀ y ∈ S, K x.1 y * (if hy : y ∈ S then c * f ⟨y, hy⟩ else 0) =
          c * (K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0)) := fun y hy => by
        simp only [dite_eq_left hy]; ring
      rw [setIntegral_congr_fun hS.isClosed.measurableSet hpt, integral_const_mul] }

private lemma continuousOn_prod_diff_lt {n : ℕ} {S : Set (En n)} {L : En n → En n → ℝ}
    {δ r : ℝ} (huc : ∀ a ∈ S ×ˢ S, ∀ b ∈ S ×ˢ S, dist a b < δ →
      dist (Function.uncurry L a) (Function.uncurry L b) < r)
    {x x' : S} (hx' : dist x' x < δ) : ∀ y ∈ S, |L x'.1 y - L x.1 y| < r := fun y hy => by
  have hdist : dist (x'.1, y) (x.1, y) < δ := by
    simpa [Prod.dist_eq, max_eq_left (dist_nonneg (x := x'.1) (y := x.1)), ← Subtype.dist_eq]
      using hx'
  simpa only [Function.uncurry, Real.dist_eq] using
    huc (x'.1, y) ⟨x'.2, hy⟩ (x.1, y) ⟨x.2, hy⟩ hdist

open Classical in
private noncomputable def surfContKernelCLM {n : ℕ} {S : Set (En n)} (hS : IsCompact S)
    (σ : Measure (En n)) [IsFiniteMeasure σ] {L : En n → En n → ℝ}
    (hL : ContinuousOn (Function.uncurry L) (S ×ˢ S)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    C(S, ℝ) →L[ℝ] C(S, ℝ) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hS_meas := hS.isClosed.measurableSet; have hS_fin : σ S < ⊤ := measure_lt_top σ S
  have hL_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ∀ y ∈ S, |L x y| ≤ M := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun _ hx => hx.elim⟩
    · obtain ⟨p, _, hp_max⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne) hL.norm
      exact ⟨max ‖L p.1 p.2‖ 0, le_max_right _ _, fun x hx y hy => by
        simpa only [Function.uncurry, Real.norm_eq_abs] using
          (hp_max (⟨hx, hy⟩ : (x, y) ∈ S ×ˢ S)).trans (le_max_left _ _)⟩
  let M : ℝ := hL_bdd.choose; have hM_nn := hL_bdd.choose_spec.1; have hM := hL_bdd.choose_spec.2
  have hint_f := integrableOn_surfContKernel hS σ hL
  have hcont_eval : ∀ f : C(S, ℝ), Continuous (fun x : S =>
      ∫ y in S, L x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ) := fun f => by
    have hL_uc := (hS.prod hS).uniformContinuousOn_of_continuous hL
    rw [Metric.continuous_iff]; intro x ε hε
    let Mf : ℝ := ‖f‖ + 1; let σS : ℝ := σ.real S; have hσS_nn : 0 ≤ σS := measureReal_nonneg
    have hδ_pos : 0 < ε / (Mf * (σS + 1)) := by positivity
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hL_uc (ε / (Mf * (σS + 1))) hδ_pos
    refine ⟨δ, hδ, fun x' hx' => abs_surfContKernel_sub_lt hS σ hL f le_rfl hε
        (continuousOn_prod_diff_lt huc hx') hδ_pos ?_⟩
    have h1 : σS * ‖f‖ < Mf * (σS + 1) := by dsimp [Mf]; nlinarith [norm_nonneg f]
    have hlt1 : σS * ‖f‖ / (Mf * (σS + 1)) < 1 := (div_lt_one (by positivity)).mpr h1
    rw [show σS * (ε / (Mf * (σS + 1)) * ‖f‖) = ε * (σS * ‖f‖ / (Mf * (σS + 1))) by ring]
    nlinarith
  refine LinearMap.mkContinuous (surfIntegralLM hS σ L hint_f hcont_eval) (M * σ.real S) fun f => by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    dsimp only [surfIntegralLM, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
    have h1 : ‖∫ y in S, L x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ‖ ≤
        ∫ _ in S, M * ‖f‖ ∂σ := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (hint_f f x).norm (integrableOn_const hS_fin.ne) hS_meas fun y hy => ?_)
      rw [dite_eq_left hy, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hf_le : |f ⟨y, hy⟩| ≤ ‖f‖ := by
        simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
      exact mul_le_mul (hM x.1 x.2 y hy) hf_le (abs_nonneg _) hM_nn
    rw [setIntegral_const, smul_eq_mul] at h1; linarith

private lemma isCompactOperator_surfContKernelCLM {n : ℕ} {S : Set (En n)} (hS : IsCompact S)
    (σ : Measure (En n)) [IsFiniteMeasure σ] {L : En n → En n → ℝ}
    (hL : ContinuousOn (Function.uncurry L) (S ×ˢ S)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    IsCompactOperator (surfContKernelCLM hS σ hL) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let T := surfContKernelCLM hS σ hL
  change IsCompactOperator (T.toLinearMap)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one]
  let e : C(S, ℝ) → (S →ᵇ ℝ) := BoundedContinuousFunction.mkOfCompact
  have he_iso : Isometry e := fun _ _ => rfl
  let A : Set (S →ᵇ ℝ) := e '' (T '' closedBall 0 1)
  have hL_uc := (hS.prod hS).uniformContinuousOn_of_continuous hL
  have hA_bdd : ∀ g ∈ A, ∀ x : S, g x ∈ Icc (-‖T‖) ‖T‖ := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩ x
    have hf1 : ‖f‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hf
    have hnorm : ‖T f‖ ≤ ‖T‖ := (T.le_opNorm f).trans (by nlinarith [norm_nonneg T])
    have hT_le : |T f x| ≤ ‖T‖ := by
      simpa only [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm (T f) x).trans hnorm
    exact abs_le.mp hT_le
  have hA_equi : Equicontinuous ((↑) : A → S → ℝ) := fun x => by
    rw [Metric.equicontinuousAt_iff]; intro ε hε
    let σS : ℝ := σ.real S; have hσS_nn : 0 ≤ σS := measureReal_nonneg
    have hδ_pos : 0 < ε / (σS + 1) := by positivity
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hL_uc (ε / (σS + 1)) hδ_pos
    refine ⟨δ, hδ, fun x' hx' i => ?_⟩
    rcases i with ⟨g, ⟨_, ⟨f, hf, rfl⟩, rfl⟩⟩
    rw [dist_comm]; change |T f x' - T f x| < ε
    refine abs_surfContKernel_sub_lt hS σ hL f
      (by simpa [mem_closedBall_zero_iff] using hf) hε (continuousOn_prod_diff_lt huc hx') hδ_pos ?_
    have hlt1 : σS / (σS + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [mul_one, show σS * (ε / (σS + 1)) = ε * (σS / (σS + 1)) by ring]; nlinarith
  have hcomp_A := BoundedContinuousFunction.arzela_ascoli (Icc (-‖T‖) ‖T‖) isCompact_Icc A
    (fun f x hf => hA_bdd f hf x) hA_equi
  have he_closed := he_iso.isClosedEmbedding
  have hpre_eq : closure (T '' closedBall 0 1) = e ⁻¹' closure A := by
    rw [he_closed.closure_image_eq]; exact (he_iso.injective.preimage_image _).symm
  change IsCompact (closure (T '' closedBall 0 1)); rw [hpre_eq]
  exact he_closed.isCompact_preimage hcomp_A

private noncomputable def surfTruncKernel {n : ℕ} (K : En n → En n → ℝ) (d α ε : ℝ)
    (x y : En n) : ℝ :=
  if ‖x - y‖ ≤ ε then
    if x = y then 0 else K x y * ‖x - y‖ ^ ((α + d) / 2) * ε ^ (-((α + d) / 2))
  else K x y

private lemma continuousOn_surfTruncKernel {n : ℕ} {S : Set (En n)} {K : En n → En n → ℝ}
    {C α d ε : ℝ} (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < d) (hε : 0 < ε)
    (hK_cont : ContinuousOn (Function.uncurry K) {p : En n × En n | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    ContinuousOn (Function.uncurry (surfTruncKernel K d α ε)) (S ×ˢ S) := by
  let β : ℝ := (α + d) / 2
  have hβ_gt : α < β := by dsimp [β]; linarith
  have hβ_pos : 0 < β := lt_trans hα_pos hβ_gt
  have hba_pos : 0 < β - α := sub_pos.mpr hβ_gt
  intro p hp
  by_cases hdiag : p.1 = p.2
  · have hp0 : Function.uncurry (surfTruncKernel K d α ε) p = 0 := by
      simp [Function.uncurry, surfTruncKernel, hdiag, hε.le]
    rw [ContinuousWithinAt, hp0, Metric.tendsto_nhdsWithin_nhds]; intro r hr
    let A : ℝ := C * ε ^ (-β) + 1; have hA_pos : 0 < A := by positivity
    let δ : ℝ := min (ε / 2) ((r / A) ^ ((β - α)⁻¹) / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity)
      (div_pos (Real.rpow_pos_of_pos (div_pos hr hA_pos) _) zero_lt_two)
    refine ⟨δ, hδ_pos, fun q hq hdist => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hnorm_q : ‖q.1 - q.2‖ < 2 * δ := by
      have h1 : dist q.1 p.2 < δ := hdiag ▸ (le_max_left _ _).trans_lt hdist
      calc ‖q.1 - q.2‖ = dist q.1 q.2 := (dist_eq_norm _ _).symm
        _ ≤ dist q.1 p.2 + dist q.2 p.2 := dist_triangle_right _ _ _
        _ < δ + δ := add_lt_add h1 ((le_max_right _ _).trans_lt hdist)
        _ = 2 * δ := by ring
    have hle_ε : ‖q.1 - q.2‖ ≤ ε := by
      linarith [min_le_left (ε / 2) ((r / A) ^ ((β - α)⁻¹) / 2)]
    by_cases hq_diag : q.1 = q.2
    · simpa [Function.uncurry, surfTruncKernel, hq_diag, hε.le] using hr
    · have hq_pos : 0 < ‖q.1 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq_diag)
      have hval : |Function.uncurry (surfTruncKernel K d α ε) q| ≤
          C * ε ^ (-β) * ‖q.1 - q.2‖ ^ (β - α) := by
        simp only [Function.uncurry, surfTruncKernel, ite_eq_left hle_ε, ite_eq_right hq_diag,
          abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          abs_of_nonneg (Real.rpow_nonneg hε.le _)]
        have hKb := hK_bound q.1 hq.1 q.2 hq.2 hq_diag
        calc |K q.1 q.2| * ‖q.1 - q.2‖ ^ β * ε ^ (-β)
            ≤ (C * ‖q.1 - q.2‖ ^ (-α)) * ‖q.1 - q.2‖ ^ β * ε ^ (-β) := by gcongr
          _ = C * ε ^ (-β) * (‖q.1 - q.2‖ ^ (-α) * ‖q.1 - q.2‖ ^ β) := by ring
          _ = C * ε ^ (-β) * ‖q.1 - q.2‖ ^ (β - α) := by
              rw [← Real.rpow_add hq_pos, neg_add_eq_sub]
      have hpow_lt : ‖q.1 - q.2‖ ^ (β - α) < r / A := by
        have h2 : 2 * δ ≤ (r / A) ^ ((β - α)⁻¹) := by
          linarith [min_le_right (ε / 2) ((r / A) ^ ((β - α)⁻¹) / 2)]
        calc ‖q.1 - q.2‖ ^ (β - α)
            < ((r / A) ^ ((β - α)⁻¹)) ^ (β - α) :=
              Real.rpow_lt_rpow (norm_nonneg _) (lt_of_lt_of_le hnorm_q h2) hba_pos
          _ = r / A := by
              rw [← Real.rpow_mul (div_pos hr hA_pos).le, inv_mul_cancel₀ hba_pos.ne',
                Real.rpow_one]
      have hCε_le : C * ε ^ (-β) ≤ A := by dsimp [A]; linarith
      exact hval.trans_lt ((mul_le_mul_of_nonneg_right hCε_le (Real.rpow_nonneg
        (norm_nonneg _) _)).trans_lt
          ((mul_lt_mul_of_pos_left hpow_lt hA_pos).trans_eq (mul_div_cancel₀ r hA_pos.ne')))
  · let g : En n × En n → ℝ := fun q => Function.uncurry K q * (min 1 (‖q.1 - q.2‖ / ε)) ^ β
    have hopen : IsOpen {q : En n × En n | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
    have hK_p : ContinuousWithinAt (Function.uncurry K) (S ×ˢ S) p :=
      (continuousWithinAt_inter (s := S ×ˢ S) (hopen.mem_nhds hdiag)).mp
        ((hK_cont p ⟨hp.1, hp.2, hdiag⟩).mono fun q (hq : q ∈ S ×ˢ S ∩ _) =>
          ⟨hq.1.1, hq.1.2, hq.2⟩)
    have hg_cont : ContinuousWithinAt g (S ×ˢ S) p :=
      hK_p.mul (((continuous_const.min ((continuous_fst.sub continuous_snd).norm.div_const
        ε)).rpow_const fun _ => Or.inr hβ_pos.le).continuousWithinAt)
    have hformula : ∀ q : En n × En n, q.1 ≠ q.2 →
        Function.uncurry (surfTruncKernel K d α ε) q = g q := fun q hq_ne => by
      by_cases hle : ‖q.1 - q.2‖ ≤ ε
      · simp only [Function.uncurry, surfTruncKernel, g, β, ite_eq_left hle, ite_eq_right hq_ne]
        rw [min_eq_right ((div_le_one hε).mpr hle), Real.div_rpow (norm_nonneg _) hε.le,
          Real.rpow_neg hε.le, div_eq_mul_inv]; ring
      · simp only [Function.uncurry, surfTruncKernel, g, ite_eq_right hle,
          min_eq_left ((one_le_div hε).mpr (not_le.mp hle).le), Real.one_rpow, mul_one]
    exact hg_cont.congr_of_eventuallyEq
      (Filter.Eventually.mono (nhdsWithin_le_nhds (hopen.mem_nhds hdiag)) hformula)
      (hformula p hdiag)

open Classical in
private lemma ae_norm_weaklySingular_le {n : ℕ} {S T : Set (En n)} (hS : IsCompact S)
    {σ : Measure (En n)} [IsFiniteMeasure σ] {L : En n → En n → ℝ} {d C α : ℝ}
    (hd_pos : 0 < d) (hgrowth : HasUpperGrowth S σ d) (hC : 0 ≤ C) {x : En n} (hx : x ∈ S)
    (hT : T ⊆ S) (hT_meas : MeasurableSet T)
    (hL_bd : ∀ y ∈ T, y ≠ x → |L x y| ≤ C * ‖x - y‖ ^ (-α)) (f : C(S, ℝ)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    ∀ᵐ y ∂(σ.restrict T), ‖L x y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0)‖ ≤
      C * ‖f‖ * ‖x - y‖ ^ (-α) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hσx : σ {x} = 0 := measure_singleton_eq_zero_of_hasUpperGrowth hd_pos hgrowth hx
  have hae_ne : ∀ᵐ y ∂(σ.restrict T), y ≠ x := ae_iff.mpr
    (measure_mono_null (t := {x}) (fun y hy => by simpa using hy)
      (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {x}).trans (by simp [hσx]))))
  filter_upwards [ae_restrict_mem hT_meas, hae_ne] with y hy hne
  have hyS : y ∈ S := hT hy
  rw [dite_eq_left hyS, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hf_le : |f ⟨y, hyS⟩| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hyS⟩
  calc |L x y| * |f ⟨y, hyS⟩| ≤ (C * ‖x - y‖ ^ (-α)) * ‖f‖ :=
        mul_le_mul (hL_bd y hy hne) hf_le (abs_nonneg _)
          (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _))
    _ = C * ‖f‖ * ‖x - y‖ ^ (-α) := by ring

open Classical in
private lemma integrableOn_surfaceWeaklySingular {n : ℕ} {S : Set (En n)} (hS : IsCompact S)
    {σ : Measure (En n)} [IsFiniteMeasure σ] {K : En n → En n → ℝ}
    {d C α : ℝ} (hgrowth : HasUpperGrowth S σ d) (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < d)
    (hK_cont : ContinuousOn (Function.uncurry K) {p : En n × En n | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    ∀ {x : En n}, x ∈ S → ∀ f : C(S, ℝ),
      IntegrableOn (fun y => K x y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0)) S σ := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨A, hA_nn, hA⟩ := hgrowth
  have hd_pos : 0 < d := hα_pos.trans hα_lt
  intro x hx f
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall x
  let R' : ℝ := max R 0 + 1
  have hS_sub : S ⊆ S ∩ ball x R' := fun y hy => ⟨hy, by
    rw [mem_ball]
    exact (mem_closedBall.mp (hR hy)).trans_lt (by dsimp [R']; linarith [le_max_left R 0])⟩
  have hrpow_int := integrableOn_rpow_neg_subset (T := S) hS.isClosed hA_nn
    (mul_nonneg hC (norm_nonneg f)) hA hα_pos hα_lt hx (by dsimp [R']; positivity) hS_sub
  have hσx : σ {x} = 0 := measure_singleton_eq_zero_of_hasUpperGrowth hd_pos ⟨A, hA_nn, hA⟩ hx
  have hmeas_Kx : AEStronglyMeasurable (fun y => K x y) (σ.restrict S) := by
    have hcont_off : ContinuousOn (fun y => K x y) (S \ {x}) :=
      hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy.1, Ne.symm hy.2⟩
    have hrestrict : σ.restrict (S \ {x}) = σ.restrict S :=
      Measure.restrict_congr_set (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hσx))
    rw [← hrestrict]
    exact hcont_off.aestronglyMeasurable
      (hS.isClosed.measurableSet.diff (measurableSet_singleton x))
  have hmeas_f : AEStronglyMeasurable _ (σ.restrict S) :=
    (continuousOn_extendVal hS f).aestronglyMeasurable hS.isClosed.measurableSet
  exact hrpow_int.mono' (hmeas_Kx.mul hmeas_f) (ae_norm_weaklySingular_le hS hd_pos
    ⟨A, hA_nn, hA⟩ hC hx Subset.rfl hS.isClosed.measurableSet
    (fun y hy hne => hK_bound x hx y hy hne.symm) f)

open Classical in
private lemma norm_setIntegral_weaklySingular_le {n : ℕ} {S T : Set (En n)} (hS : IsCompact S)
    {σ : Measure (En n)} [IsFiniteMeasure σ] {L : En n → En n → ℝ}
    {d C α ρ : ℝ} (hgrowth : HasUpperGrowth S σ d) (hC : 0 ≤ C) (hα_pos : 0 < α)
    (hα_lt : α < d) (hρ : 0 < ρ) {x : En n} (hx : x ∈ S)
    (hT : T ⊆ S ∩ ball x ρ) (hT_meas : MeasurableSet T)
    (hL_bd : ∀ y ∈ T, y ≠ x → |L x y| ≤ C * ‖x - y‖ ^ (-α)) (f : C(S, ℝ))
    (hInt : IntegrableOn (fun y => L x y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0)) T σ) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    ‖∫ y in T, L x y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ‖ ≤
      C * (2 ^ (α + d) * max hgrowth.choose 0 / (1 - 2 ^ (-(d - α)))) * ρ ^ (d - α) * ‖f‖ := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hA_nn := hgrowth.choose_spec.1; have hA := hgrowth.choose_spec.2
  rw [max_eq_left hA_nn]
  have hint_rpow_B := integrableOn_rpow_neg_subset hS.isClosed hA_nn
    (mul_nonneg hC (norm_nonneg f)) hA hα_pos hα_lt hx hρ Subset.rfl
  have hle_int : ‖∫ y in T, L x y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ‖ ≤
      ∫ y in T, C * ‖f‖ * ‖x - y‖ ^ (-α) ∂σ :=
    (norm_integral_le_integral_norm _).trans (integral_mono_ae hInt.norm
      (hint_rpow_B.mono_set hT) (ae_norm_weaklySingular_le hS (hα_pos.trans hα_lt)
        hgrowth hC hx (fun _ hy => (hT hy).1) hT_meas hL_bd f))
  have hmono := setIntegral_mono_set hint_rpow_B (Filter.Eventually.of_forall fun _ =>
      mul_nonneg (mul_nonneg hC (norm_nonneg f)) (Real.rpow_nonneg (norm_nonneg _) _))
    hT.eventuallyLE
  have hlin : ∫ y in S ∩ ball x ρ, C * ‖f‖ * ‖x - y‖ ^ (-α) ∂σ ≤
      C * (2 ^ (α + d) * hgrowth.choose / (1 - 2 ^ (-(d - α)))) * ρ ^ (d - α) * ‖f‖ := by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (setIntegral_rpow_neg_le_of_hasUpperGrowth hS.isClosed
      hA_nn hA hα_pos hα_lt hx hρ) (mul_nonneg hC (norm_nonneg f))).trans_eq (by ring)
  exact (hle_int.trans hmono).trans hlin

open Classical in
private lemma surfaceWeaklySingular_trunc_diff_bound {n : ℕ} {S : Set (En n)} (hS : IsCompact S)
    {σ : Measure (En n)} [IsFiniteMeasure σ] {K : En n → En n → ℝ}
    {d C α ε : ℝ} (hgrowth : HasUpperGrowth S σ d) (hC : 0 ≤ C) (hα_pos : 0 < α)
    (hα_lt : α < d) (hε : 0 < ε) (hK_cont : ContinuousOn (Function.uncurry K)
      {p : En n × En n | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    ∀ (f : C(S, ℝ)) (x : S),
      |(∫ y in S, K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ) -
        surfContKernelCLM hS σ
          (continuousOn_surfTruncKernel hC hα_pos hα_lt hε hK_cont hK_bound) f x| ≤
        C * (2 ^ (α + d) * max hgrowth.choose 0 / (1 - 2 ^ (-(d - α)))) *
          ε ^ (d - α) * ‖f‖ := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  intro f x
  have hL := continuousOn_surfTruncKernel hC hα_pos hα_lt hε hK_cont hK_bound
  have hint_K :=
    integrableOn_surfaceWeaklySingular hS hgrowth hC hα_pos hα_lt hK_cont hK_bound x.2 f
  have hint_L := integrableOn_surfContKernel hS σ hL f x
  change |(∫ y in S, K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ) -
      ∫ y in S, surfTruncKernel K d α ε x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ| ≤ _
  rw [← integral_sub hint_K hint_L, ← Real.norm_eq_abs]
  have hS_meas := hS.isClosed.measurableSet
  have hres : (∫ y in S, (K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) -
        surfTruncKernel K d α ε x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0)) ∂σ) =
      ∫ y in S ∩ ball x.1 ε, (K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) -
        surfTruncKernel K d α ε x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0)) ∂σ := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS_meas.nullMeasurableSet
      inter_subset_left ?_
    filter_upwards with y hy
    have hnot : ¬‖x.1 - y‖ < ε := fun hlt =>
      hy.2 ⟨hy.1, by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hlt⟩
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hgt | heq
    · simp [surfTruncKernel, not_le.mpr hgt]
    · have hne : x.1 ≠ y := fun h => by subst h; simp at heq; linarith
      have hk : surfTruncKernel K d α ε x.1 y = K x.1 y := by
        dsimp only [surfTruncKernel]; rw [← heq]
        simp only [ite_eq_left (le_refl ε), ite_eq_right hne, mul_assoc,
          ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, mul_one]
      rw [hk, sub_self]
  rw [hres]; simp_rw [← sub_mul]
  refine norm_setIntegral_weaklySingular_le (L := fun a b => K a b - surfTruncKernel K d α ε a b)
    hS hgrowth hC hα_pos hα_lt hε x.2 Subset.rfl
    (hS_meas.inter isOpen_ball.measurableSet) (fun y hy hne => ?_) f ?_
  · have hle : ‖x.1 - y‖ ≤ ε :=
      le_of_lt (by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy.2)
    have hβ_pos : 0 < (α + d) / 2 := by linarith
    simp only [surfTruncKernel, ite_eq_left hle, ite_eq_right hne.symm]
    rw [show K x.1 y - K x.1 y * ‖x.1 - y‖ ^ ((α + d) / 2) * ε ^ (-((α + d) / 2)) =
        K x.1 y * (1 - (‖x.1 - y‖ / ε) ^ ((α + d) / 2)) by
      rw [Real.div_rpow (norm_nonneg _) hε.le, Real.rpow_neg hε.le, div_eq_mul_inv]; ring, abs_mul]
    have hratio_le1 : (‖x.1 - y‖ / ε) ^ ((α + d) / 2) ≤ 1 :=
      Real.rpow_le_one (div_nonneg (norm_nonneg _) hε.le) ((div_le_one hε).mpr hle) hβ_pos.le
    have hsub1 : 1 - (‖x.1 - y‖ / ε) ^ ((α + d) / 2) ≤ 1 := by
      linarith [Real.rpow_nonneg (div_nonneg (norm_nonneg (x.1 - y)) hε.le) ((α + d) / 2)]
    rw [abs_of_nonneg (sub_nonneg.mpr hratio_le1)]
    exact (mul_le_mul_of_nonneg_left hsub1 (abs_nonneg _)).trans
      ((mul_one _).le.trans (hK_bound x.1 x.2 y hy.1 hne.symm))
  · simp_rw [sub_mul]; exact (hint_K.sub hint_L).mono_set inter_subset_left

open Classical in
/-- **Surface weakly singular integral operator on `C(S, ℝ)`** (Friedman, §5.4, p. 199): for
compact `S ⊆ ℝⁿ`, a finite measure `σ` with upper `d`-dimensional growth, and a kernel `K`
continuous off the diagonal on `S × S` with `|K x y| ≤ C ‖x - y‖ ^ (-α)` (`0 < α < d`),
`(T f)(x) = ∫_S K(x, y) f(y) dσ(y)` is a bounded linear operator `C(S, ℝ) →L[ℝ] C(S, ℝ)`. -/
def surfaceWeaklySingularOp {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S)
    {σ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure σ]
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {d C α : ℝ} (hgrowth : HasUpperGrowth S σ d) (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < d)
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    C(S, ℝ) →L[ℝ] C(S, ℝ) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hS_meas := hS.isClosed.measurableSet
  let M_geo : ℝ := 2 ^ (α + d) * max hgrowth.choose 0 / (1 - 2 ^ (-(d - α)))
  have hM_nn : 0 ≤ M_geo := by
    have := one_sub_two_rpow_neg_pos (sub_pos.mpr hα_lt); dsimp [M_geo]; positivity
  let Tseq : ℕ → C(S, ℝ) →L[ℝ] C(S, ℝ) := fun k =>
    surfContKernelCLM hS σ (continuousOn_surfTruncKernel hC hα_pos hα_lt
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hK_cont hK_bound)
  have hcont_f : ∀ f : C(S, ℝ), Continuous (fun x : S =>
      ∫ y in S, K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ) := fun f => by
    have hunif : TendstoUniformly (fun k x => Tseq k f x)
        (fun x : S => ∫ y in S, K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ) atTop := by
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      have hlim :=
        (tendsto_mul_one_div_add_rpow_zero (a := C * M_geo) (sub_pos.mpr hα_lt)).mul_const ‖f‖
      rw [zero_mul] at hlim
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk x
      rw [Real.dist_eq]
      exact (surfaceWeaklySingular_trunc_diff_bound hS hgrowth hC hα_pos hα_lt
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hK_cont hK_bound f x).trans_lt hk
    exact hunif.continuous (Filter.Eventually.of_forall fun k => (Tseq k f).continuous).frequently
  have hbdd := hS.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := hbdd.choose; have hR : S ⊆ closedBall 0 R := hbdd.choose_spec
  let D : ℝ := 2 * max R 0 + 1; have hD_pos : 0 < D := by positivity
  have hint_f := fun (f : C(S, ℝ)) (x : S) =>
    integrableOn_surfaceWeaklySingular hS hgrowth hC hα_pos hα_lt hK_cont hK_bound x.2 f
  refine LinearMap.mkContinuous (surfIntegralLM hS σ K hint_f hcont_f)
    (C * M_geo * D ^ (d - α)) fun f => by
      rw [ContinuousMap.norm_le _ (by positivity)]; intro x
      dsimp only [surfIntegralLM, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      have hS_sub : S ⊆ S ∩ ball x.1 D := fun y hy => ⟨hy, by
        rw [mem_ball]
        have hdyx : dist y x.1 ≤ 2 * max R 0 := (dist_triangle y 0 x.1).trans (by
          rw [dist_comm 0 x.1]
          linarith [mem_closedBall.mp (hR hy), mem_closedBall.mp (hR x.2), le_max_left R 0])
        dsimp [D]; linarith⟩
      exact norm_setIntegral_weaklySingular_le hS hgrowth hC hα_pos hα_lt hD_pos x.2 hS_sub
        hS_meas (fun y hy hne => hK_bound x.1 x.2 y hy hne.symm) f (hint_f f x)

open Classical in
/-- Pointwise evaluation formula for `surfaceWeaklySingularOp`. -/
theorem surfaceWeaklySingularOp_apply {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsCompact S) {σ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure σ]
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {d C α : ℝ} (hgrowth : HasUpperGrowth S σ d) (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < d)
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    ∀ (f : C(S, ℝ)) (x : S),
      surfaceWeaklySingularOp hS hgrowth hC hα_pos hα_lt hK_cont hK_bound f x =
        ∫ y in S, K x.1 y * (if hy : y ∈ S then f ⟨y, hy⟩ else 0) ∂σ :=
  fun _ _ => rfl

/-- **Compactness of surface weakly singular integral operators** (Friedman, §5.4, p. 199,
`(S, dS)` variant of Theorem 5.4.1): `surfaceWeaklySingularOp` is compact on `C(S, ℝ)`. -/
theorem isCompactOperator_surfaceWeaklySingularOp {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsCompact S) {σ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure σ]
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {d C α : ℝ} (hgrowth : HasUpperGrowth S σ d) (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < d)
    (hK_cont : ContinuousOn (Function.uncurry K)
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2})
    (hK_bound : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |K x y| ≤ C * ‖x - y‖ ^ (-α)) :
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    IsCompactOperator (surfaceWeaklySingularOp hS hgrowth hC hα_pos hα_lt hK_cont hK_bound) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let T := surfaceWeaklySingularOp hS hgrowth hC hα_pos hα_lt hK_cont hK_bound
  let Tseq : ℕ → C(S, ℝ) →L[ℝ] C(S, ℝ) := fun k =>
    surfContKernelCLM hS σ (continuousOn_surfTruncKernel hC hα_pos hα_lt
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hK_cont hK_bound)
  have hcomp : ∀ k, IsCompactOperator (Tseq k) := fun k =>
    isCompactOperator_surfContKernelCLM hS σ (continuousOn_surfTruncKernel hC hα_pos hα_lt
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hK_cont hK_bound)
  let M_geo : ℝ := 2 ^ (α + d) * max hgrowth.choose 0 / (1 - 2 ^ (-(d - α)))
  have hM_nn : 0 ≤ M_geo := by
    have := one_sub_two_rpow_neg_pos (sub_pos.mpr hα_lt); dsimp [M_geo]; positivity
  have htend : Tendsto Tseq atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ k, ‖Tseq k - T‖ ≤ C * M_geo * (1 / ((k : ℝ) + 1)) ^ (d - α) := fun k => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
      rw [ContinuousMap.norm_le _ (by positivity)]; intro x
      change |(Tseq k f x) - (T f x)| ≤ _; rw [abs_sub_comm]
      exact surfaceWeaklySingular_trunc_diff_bound hS hgrowth hC hα_pos hα_lt
        (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) hK_cont hK_bound f x
    exact squeeze_zero (fun _ => norm_nonneg _) hbound
      (tendsto_mul_one_div_add_rpow_zero (sub_pos.mpr hα_lt))
  exact isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall hcomp)

/-! ## 6. Jump relation and Friedman Theorem 5.4.2 -/

open Classical in
/-- **Interior jump relation for the double-layer potential** (Friedman, §5.4, p. 198):
for every continuous density `μ ∈ C(∂Ω, ℝ)` and boundary point `x₀ ∈ ∂Ω`, the interior limit of
`doubleLayerPotential (frontier Ω) ν σ μ` equals `-μ x₀ + ∫_{∂Ω} K(x₀, y) μ(y) dσ(y)`. -/
def HasDoubleLayerJumpRelation (Ω : Set E3) (ν : E3 → E3) (σ : Measure E3) : Prop :=
  ∀ (μ : C(frontier Ω, ℝ)) (x₀ : frontier Ω),
    Tendsto (doubleLayerPotential (frontier Ω) ν σ μ) (𝓝[Ω] x₀.1)
      (𝓝 (-μ x₀ + ∫ y in frontier Ω, doubleLayerKernel ν x₀.1 y *
        (if hy : y ∈ frontier Ω then μ ⟨y, hy⟩ else 0) ∂σ))

open Classical in
/-- **Friedman, Theorem 5.4.2 (p. 199), general surface-measure form**:
let `Ω ⊆ ℝ³` be a nonempty bounded open set, `σ` a finite measure with upper `d`-dimensional growth
on `frontier Ω`, `ν` continuous on `frontier Ω` whose double-layer kernel satisfies the weak
singularity bound `|K(x, y)| ≤ C ‖x - y‖^(-α)` (`0 < α < d`) and the interior jump relation. If
`λ = 1` is not an eigenvalue of `μ ↦ ∫_{∂Ω} K(·, y) μ(y) dσ(y)` on `C(∂Ω, ℝ)`, then for every
continuous boundary datum `g ∈ C(∂Ω, ℝ)` there exists a unique solution `u` to the Dirichlet problem
for Laplace's equation on `Ω`, given on `Ω` by a double-layer potential solving eq. (5.4.6). -/
theorem exists_unique_dirichlet_doubleLayer {Ω : Set E3}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    {ν : E3 → E3} (hν : ContinuousOn ν (frontier Ω))
    {σ : Measure E3} [IsFiniteMeasure σ] {d C α : ℝ}
    (hgrowth : HasUpperGrowth (frontier Ω) σ d) (hC : 0 ≤ C) (hα_pos : 0 < α) (hα_lt : α < d)
    (hK_bound : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, x ≠ y →
      |doubleLayerKernel ν x y| ≤ C * ‖x - y‖ ^ (-α))
    (hjump : HasDoubleLayerJumpRelation Ω ν σ)
    (hnoeig : ∀ μ : C(frontier Ω, ℝ),
      (∀ x₀ : frontier Ω, μ x₀ = ∫ y in frontier Ω, doubleLayerKernel ν x₀.1 y *
        (if hy : y ∈ frontier Ω then μ ⟨y, hy⟩ else 0) ∂σ) → μ = 0)
    (g : C(frontier Ω, ℝ)) :
    (∃ μ : C(frontier Ω, ℝ),
      (∀ x₀ : frontier Ω, μ x₀ = -g x₀ + ∫ y in frontier Ω, doubleLayerKernel ν x₀.1 y *
        (if hy : y ∈ frontier Ω then μ ⟨y, hy⟩ else 0) ∂σ) ∧
      ∃ u : E3 → ℝ,
        (∀ x ∈ Ω, u x = doubleLayerPotential (frontier Ω) ν σ μ x) ∧
        HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧ ∀ x : frontier Ω, u x.1 = g x) ∧
    (∀ u₁ u₂ : E3 → ℝ, HarmonicOnNhd u₁ Ω → HarmonicOnNhd u₂ Ω →
      ContinuousOn u₁ (closure Ω) → ContinuousOn u₂ (closure Ω) →
      (∀ x : frontier Ω, u₁ x.1 = g x) → (∀ x : frontier Ω, u₂ x.1 = g x) →
      ∀ x ∈ closure Ω, u₁ x = u₂ x) := by
  have hfc : IsCompact (frontier Ω) := isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier, hb.closure.subset frontier_subset_closure⟩
  let : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp hfc
  have hK_cont := continuousOn_doubleLayerKernel_of_continuousOn hν
  let T := surfaceWeaklySingularOp hfc hgrowth hC hα_pos hα_lt hK_cont hK_bound
  have hT_comp := isCompactOperator_surfaceWeaklySingularOp hfc hgrowth hC hα_pos hα_lt hK_cont
    hK_bound
  have hinj_surj := (fredholm_alternative T hT_comp).2.2.2.1
  have hinj : Function.Injective (ContinuousLinearMap.id ℝ C(frontier Ω, ℝ) - T) := by
    rw [injective_iff_map_eq_zero]
    intro μ hμ
    have hμ_eq : ∀ x₀ : frontier Ω, μ x₀ = T μ x₀ := fun x₀ =>
      sub_eq_zero.mp (congrArg (fun f : C(frontier Ω, ℝ) => f x₀) hμ)
    exact hnoeig μ fun x₀ => (hμ_eq x₀).trans (surfaceWeaklySingularOp_apply hfc hgrowth hC
      hα_pos hα_lt hK_cont hK_bound μ x₀)
  obtain ⟨μ, hμ_sol⟩ := hinj_surj.mp hinj (-g)
  have hμ_pt : ∀ x₀ : frontier Ω, μ x₀ = -g x₀ + ∫ y in frontier Ω, doubleLayerKernel ν x₀.1 y *
      (if hy : y ∈ frontier Ω then μ ⟨y, hy⟩ else 0) ∂σ := fun x₀ => by
    have h0 := congrArg (fun f : C(frontier Ω, ℝ) => f x₀) hμ_sol
    change μ x₀ - T μ x₀ = -g x₀ at h0
    rw [surfaceWeaklySingularOp_apply hfc hgrowth hC hα_pos hα_lt hK_cont hK_bound μ x₀] at h0
    linarith
  let W : E3 → ℝ := doubleLayerPotential (frontier Ω) ν σ μ
  have hW_harm : HarmonicOnNhd W (frontier Ω)ᶜ :=
    harmonicOnNhd_doubleLayerPotential hfc hν μ
  let u : E3 → ℝ := fun x => if x ∈ Ω then W x else if hx : x ∈ frontier Ω then g ⟨x, hx⟩ else 0
  have hu_in : ∀ x ∈ Ω, u x = W x := fun x hx => ite_eq_left hx
  have hdisj : Disjoint Ω (frontier Ω) := (disjoint_frontier_iff_isOpen.mpr hΩ).symm
  have hu_harm : HarmonicOnNhd u Ω := fun x hx => by
    have heq : u =ᶠ[𝓝 x] W := Filter.eventually_of_mem (hΩ.mem_nhds hx) hu_in
    exact (harmonicAt_congr_nhds heq).mpr (hW_harm x (hdisj.notMem_of_mem_left hx))
  have hu_bd : ∀ x : frontier Ω, u x.1 = g x := fun x => by
    have hnot : x.1 ∉ Ω := hdisj.notMem_of_mem_right x.2
    simp only [u, ite_eq_right hnot, dite_eq_left x.2]
  have hu_cont : ContinuousOn u (closure Ω) := by
    have hclos : closure Ω = Ω ∪ frontier Ω := by
      rw [closure_eq_interior_union_frontier, hΩ.interior_eq]
    intro x hx; rw [hclos] at hx
    rcases hx with hxΩ | hxf
    · exact ((hW_harm x (hdisj.notMem_of_mem_left hxΩ)).1.continuousAt.congr
        (Filter.eventually_of_mem (hΩ.mem_nhds hxΩ)
          fun y hy => (ite_eq_left hy).symm)).continuousWithinAt
    · rw [ContinuousWithinAt, hclos, nhdsWithin_union]
      refine Filter.Tendsto.sup ?_ ?_
      · have heq : W =ᶠ[𝓝[Ω] x] u :=
          eventually_nhdsWithin_of_forall fun y hy => (ite_eq_left hy).symm
        have hlim := hjump μ ⟨x, hxf⟩
        have hval : -μ ⟨x, hxf⟩ + ∫ y in frontier Ω, doubleLayerKernel ν x y *
            (if hy : y ∈ frontier Ω then μ ⟨y, hy⟩ else 0) ∂σ = u x := by
          rw [hu_bd ⟨x, hxf⟩, hμ_pt ⟨x, hxf⟩]; ring
        rw [hval] at hlim
        exact hlim.congr' heq
      · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
        obtain ⟨η, hη, hgη⟩ := (Metric.continuous_iff.mp g.continuous) ⟨x, hxf⟩ ε hε
        refine ⟨η, hη, fun y hy hdist => ?_⟩
        rw [hu_bd ⟨x, hxf⟩, show u y = g ⟨y, hy⟩ from hu_bd ⟨y, hy⟩]
        exact hgη ⟨y, hy⟩ hdist
  refine ⟨⟨μ, hμ_pt, u, hu_in, hu_harm, hu_cont, hu_bd⟩, fun u₁ u₂ hu₁ hu₂ hu₁c hu₂c hb₁ hb₂ => ?_⟩
  exact harmonic_dirichlet_uniqueness (by decide : 0 < 3) hΩ hb hne hu₁ hu₂ hu₁c hu₂c
    fun x hx => by rw [hb₁ ⟨x, hx⟩, hb₂ ⟨x, hx⟩]

open Classical in
/-- **Friedman, Theorem 5.4.2 (p. 199), `C²` boundary specialization**:
for a nonempty `C²` domain `Ω ⊆ ℝ³` with Lipschitz boundary `HasLipschitzBoundary Ω`, surface
measure `σ = boundaryMeasure Ω`, and outward unit normal `ν = outerNormal Ω`, the kernel weak
singularity `|K(x, y)| ≤ C ‖x - y‖⁻¹` and `2`-dimensional measure growth are verified directly;
hence assuming the interior jump relation and that `λ = 1` is not an eigenvalue of the boundary
integral operator, the Dirichlet problem for `Δ u = 0` on `Ω` has a unique solution given by a
double-layer potential. -/
theorem exists_unique_dirichlet_doubleLayer_isC2Domain {Ω : Set E3}
    (hC2 : IsC2Domain Ω) (hne : Ω.Nonempty) (hLip : HasLipschitzBoundary Ω)
    (hjump : HasDoubleLayerJumpRelation Ω (outerNormal Ω) (boundaryMeasure Ω))
    (hnoeig : ∀ μ : C(frontier Ω, ℝ),
      (∀ x₀ : frontier Ω, μ x₀ = ∫ y in frontier Ω,
        doubleLayerKernel (outerNormal Ω) x₀.1 y *
          (if hy : y ∈ frontier Ω then μ ⟨y, hy⟩ else 0) ∂(boundaryMeasure Ω)) → μ = 0)
    (g : C(frontier Ω, ℝ)) :
    (∃ μ : C(frontier Ω, ℝ),
      (∀ x₀ : frontier Ω, μ x₀ = -g x₀ + ∫ y in frontier Ω,
        doubleLayerKernel (outerNormal Ω) x₀.1 y *
          (if hy : y ∈ frontier Ω then μ ⟨y, hy⟩ else 0) ∂(boundaryMeasure Ω)) ∧
      ∃ u : E3 → ℝ,
        (∀ x ∈ Ω, u x = doubleLayerPotential (frontier Ω) (outerNormal Ω)
          (boundaryMeasure Ω) μ x) ∧
        HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧ ∀ x : frontier Ω, u x.1 = g x) ∧
    (∀ u₁ u₂ : E3 → ℝ, HarmonicOnNhd u₁ Ω → HarmonicOnNhd u₂ Ω →
      ContinuousOn u₁ (closure Ω) → ContinuousOn u₂ (closure Ω) →
      (∀ x : frontier Ω, u₁ x.1 = g x) → (∀ x : frontier Ω, u₂ x.1 = g x) →
      ∀ x ∈ closure Ω, u₁ x = u₂ x) := by
  obtain ⟨δ, U, hcol⟩ := hC2.exists_collar hne
  have hν : ContinuousOn (outerNormal Ω) (frontier Ω) :=
    ((contDiffOn_gradient hcol.isOpen hcol.contDiffOn).continuousOn.neg).mono
      (frontier_subset_collar_open hcol)
  have : IsFiniteMeasure (boundaryMeasure Ω) :=
    isFiniteMeasure_boundaryMeasure hC2.1 hC2.2.1 hLip
  obtain ⟨C, hC, hK_bound⟩ := exists_doubleLayerKernel_bound_of_isC2Domain hC2 hne
  exact exists_unique_dirichlet_doubleLayer hC2.1 hC2.2.1 hne hν
    (hasUpperGrowth_boundaryMeasure hC2.1 hC2.2.1 hLip) hC zero_lt_one one_lt_two
    hK_bound hjump hnoeig g

end

end PDEBase.Elliptic
