/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Sobolev.IntervalWeakDerivative
import PDEBase.HamiltonJacobi.StaticViscosity

/-!
# One-dimensional lift helpers and Example 4.41

First part of `PDEBase.HamiltonJacobi.CorrectorExamples`: the one-dimensional lift helpers (in
namespace `OneDim`, shared with `EffectiveHamiltonianOneDim`) and Example 4.41.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Domains AnalysisBase.Sobolev
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! The one-dimensional lift helpers below are shared with `EffectiveHamiltonianOneDim`. -/

namespace OneDim

/-- The line as the Euclidean space `ℝ¹`. -/
abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-! ### 1D lift helpers for `IsStaticViscositySolution` on `EuclideanSpace ℝ (Fin 1)` -/

/-- A function of one real variable, read as a function on `ℝ¹`. -/
abbrev lift1D (v : ℝ → ℝ) : E1 → ℝ := fun y => v (y 0)

/-- The unit vector of `ℝ¹`. -/
def e0 : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

lemma e0_zero : e0 0 = 1 := by simp [e0]

lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

lemma inner_e0 (q : E1) : inner ℝ q e0 = q 0 := by
  simp [e0, PiLp.inner_apply]

lemma hasFDerivAt_proj0 (x : E1) :
    HasFDerivAt (fun y : E1 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

lemma hasDerivAt_lift1D {v : ℝ → ℝ} {x : E1} {d : ℝ}
    (h : HasDerivAt v d (x 0)) :
    DifferentiableAt ℝ (lift1D v) x ∧ gradient (lift1D v) x 0 = d := by
  have hcomp : HasFDerivAt (lift1D v) (d • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
    have h1 := h.hasFDerivAt.comp x (hasFDerivAt_proj0 x)
    refine h1.congr_fderiv ?_
    ext w
    simp [mul_comm]
  refine ⟨hcomp.differentiableAt, ?_⟩
  have hgrad_inner : ∀ w : E1, inner ℝ (gradient (lift1D v) x) w = d * w 0 := fun w => by
    unfold gradient
    rw [InnerProductSpace.toDual_symm_apply, hcomp.fderiv]
    simp [smul_eq_mul]
  have h0 := hgrad_inner e0
  rw [inner_e0, e0_zero, mul_one] at h0
  exact h0

lemma contDiff_lift1D {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (lift1D v) :=
  hv.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

lemma isStaticViscositySolution_lift1D_of_contDiff {F : ℝ → ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 1 v) (hpde : ∀ y : ℝ, F y (v y) (deriv v y) = 0) :
    IsStaticViscositySolution Set.univ (fun y r q => F (y 0) r (q 0)) (lift1D v) := by
  refine isStaticViscositySolution_of_contDiffOn isOpen_univ (contDiff_lift1D hv).contDiffOn ?_
  intro x _
  have hd : HasDerivAt v (deriv v (x 0)) (x 0) :=
    (hv.differentiable one_ne_zero (x 0)).hasDerivAt
  rw [(hasDerivAt_lift1D hd).2]
  exact hpde (x 0)

lemma hasDerivAt_of_left_right {f : ℝ → ℝ} {d y : ℝ}
    (hL : HasDerivWithinAt f d (Set.Iic y) y) (hR : HasDerivWithinAt f d (Set.Ici y) y) :
    HasDerivAt f d y :=
  hasDerivWithinAt_univ.mp (by simpa [Set.Iic_union_Ici] using hL.union hR)

lemma frechetSuperdiff_lift1D_bounds {v : ℝ → ℝ} {x q : E1} {dL dR : ℝ}
    (hL : HasDerivWithinAt v dL (Set.Iic (x 0)) (x 0))
    (hR : HasDerivWithinAt v dR (Set.Ici (x 0)) (x 0))
    (hq : q ∈ AnalysisBase.Convex.frechetSuperdiff (lift1D v) x) :
    dR ≤ q 0 ∧ q 0 ≤ dL := by
  rw [AnalysisBase.Convex.mem_frechetSuperdiff] at hq
  constructor
  · by_contra hlt
    push Not at hlt
    set ε := (dR - q 0) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hq_ev := hq ε hε
    have h1 : Tendsto (fun t : ℝ => t • e0) (𝓝[>] 0) (𝓝 (0 : E1)) := by
      have hc : Continuous (fun t : ℝ => t • e0) := continuous_id.smul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        v (x 0 + t) - v (x 0) - t * q 0 ≤ ε * t := by
      filter_upwards [h1.eventually hq_ev, self_mem_nhdsWithin] with t ht ht_pos
      have htx : (x + t • e0) 0 = x 0 + t := by simp [e0]
      have hin : inner ℝ q (t • e0) = t * q 0 := by
        rw [inner_smul_right, inner_e0]
      have hnorm : ‖t • e0‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, norm_e0, mul_one]
      simp only [lift1D, htx, hin, hnorm] at ht
      linarith
    have hslope : Tendsto (fun t : ℝ => (v (x 0 + t) - v (x 0)) / t) (𝓝[>] 0) (𝓝 dR) := by
      have hR' := (hasDerivWithinAt_iff_tendsto_slope.mp hR).mono_left
        (nhdsWithin_mono (x 0)
          (fun y hy => ⟨(Set.mem_Ioi.mp hy).le, (Set.mem_Ioi.mp hy).ne'⟩))
      have hshift : Tendsto (fun t : ℝ => x 0 + t) (𝓝[>] 0) (𝓝[>] (x 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht⟩
        have hc : Tendsto (fun t : ℝ => x 0 + t) (𝓝 0) (𝓝 (x 0 + 0)) :=
          tendsto_const_nhds.add tendsto_id
        rw [add_zero] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      have hc := hR'.comp hshift
      refine hc.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [slope, div_eq_inv_mul])
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), dR - ε < (v (x 0 + t) - v (x 0)) / t :=
      hslope.eventually (Ioi_mem_nhds (by linarith))
    have hcomb : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < t ∧ v (x 0 + t) - v (x 0) - t * q 0 ≤ ε * t ∧
          dR - ε < (v (x 0 + t) - v (x 0)) / t := by
      filter_upwards [self_mem_nhdsWithin, hev1, hev2] with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨t, ht_pos, ht1, ht2⟩ := hcomb.exists
    have hmul : (dR - ε) * t < v (x 0 + t) - v (x 0) := (lt_div_iff₀ ht_pos).mp ht2
    dsimp [ε] at hmul ht1
    nlinarith
  · by_contra hlt
    push Not at hlt
    set ε := (q 0 - dL) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hq_ev := hq ε hε
    have h1 : Tendsto (fun t : ℝ => (-t) • e0) (𝓝[>] 0) (𝓝 (0 : E1)) := by
      have hc : Continuous (fun t : ℝ => (-t) • e0) := continuous_id.neg.smul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        v (x 0 - t) - v (x 0) + t * q 0 ≤ ε * t := by
      filter_upwards [h1.eventually hq_ev, self_mem_nhdsWithin] with t ht ht_pos
      have htx : (x + (-t) • e0) 0 = x 0 - t := by simp [e0, sub_eq_add_neg]
      have hin : inner ℝ q ((-t) • e0) = -t * q 0 := by
        rw [inner_smul_right, inner_e0]
      have hnorm : ‖(-t) • e0‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, norm_e0, mul_one]
      simp only [lift1D, htx, hin, hnorm] at ht
      linarith
    have hslope : Tendsto (fun t : ℝ => (v (x 0) - v (x 0 - t)) / t) (𝓝[>] 0) (𝓝 dL) := by
      have hL' := (hasDerivWithinAt_iff_tendsto_slope.mp hL).mono_left
        (nhdsWithin_mono (x 0)
          (fun y hy => ⟨(Set.mem_Iio.mp hy).le, (Set.mem_Iio.mp hy).ne⟩))
      have hshift : Tendsto (fun t : ℝ => x 0 - t) (𝓝[>] 0) (𝓝[<] (x 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, by
          filter_upwards [self_mem_nhdsWithin] with t ht; simpa [Set.mem_Iio] using ht⟩
        have hc : Tendsto (fun t : ℝ => x 0 - t) (𝓝 0) (𝓝 (x 0 - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      have hc := hL'.comp hshift
      refine hc.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : (t : ℝ) ≠ 0 := (Set.mem_Ioi.mp ht).ne'
        simp only [Function.comp_apply, slope_def_field]
        field_simp [ht0]
        ring)
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (v (x 0) - v (x 0 - t)) / t < dL + ε :=
      hslope.eventually (Iio_mem_nhds (by linarith))
    have hcomb : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < t ∧ v (x 0 - t) - v (x 0) + t * q 0 ≤ ε * t ∧
          (v (x 0) - v (x 0 - t)) / t < dL + ε := by
      filter_upwards [self_mem_nhdsWithin, hev1, hev2] with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨t, ht_pos, ht1, ht2⟩ := hcomb.exists
    have hmul : v (x 0) - v (x 0 - t) < (dL + ε) * t := (div_lt_iff₀ ht_pos).mp ht2
    dsimp [ε] at hmul ht1
    nlinarith

lemma frechetSubdiff_lift1D_bounds {v : ℝ → ℝ} {x q : E1} {dL dR : ℝ}
    (hL : HasDerivWithinAt v dL (Set.Iic (x 0)) (x 0))
    (hR : HasDerivWithinAt v dR (Set.Ici (x 0)) (x 0))
    (hq : q ∈ AnalysisBase.Convex.frechetSubdiff (lift1D v) x) :
    dL ≤ q 0 ∧ q 0 ≤ dR := by
  have hneg : -q ∈ AnalysisBase.Convex.frechetSuperdiff (lift1D (-v)) x := by
    rw [AnalysisBase.Convex.mem_frechetSuperdiff]
    rw [AnalysisBase.Convex.mem_frechetSubdiff] at hq
    intro ε hε
    filter_upwards [hq ε hε] with w hw
    simp only [lift1D, Pi.neg_apply, inner_neg_left] at hw ⊢
    linarith
  have h := frechetSuperdiff_lift1D_bounds hL.neg hR.neg hneg
  simp only [PiLp.neg_apply] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

end OneDim

open OneDim

/-! ### Item 1: Example 4.41 (`chapter-periodic.tex`, lines 2742–2761) -/

/-- **Example 4.41** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`ex: nonuniqueness cell 1`, `chapter-periodic.tex`, lines 2742–2761):
for `φ ∈ C¹(ℝⁿ)` that is `ℤⁿ`-periodic and `H(y, p) = ⟪p, p - ∇φ(y)⟫`, both every constant `C₁`
and every translate `φ + C₂` are `C¹`, `ℤⁿ`-periodic, classical solutions, and static viscosity
solutions of `H(y, Dv) = 0` on `ℝⁿ`. (Once uniqueness of the cell constant is established, this
shows `H̄(0) = 0` with non-unique correctors.) -/
theorem example_cell_nonuniqueness_quadratic {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ_per : AnalysisBase.Domains.IsPeriodic φ)
    (C₁ C₂ : ℝ) :
    let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y p => inner ℝ p (p - gradient φ y)
    let u₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ => C₁
    let u₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ y + C₂
    (ContDiff ℝ 1 u₁ ∧ AnalysisBase.Domains.IsPeriodic u₁ ∧
      (∀ y, H y (gradient u₁ y) = 0) ∧
      IsStaticViscositySolution Set.univ (fun y _ p => H y p) u₁) ∧
    (ContDiff ℝ 1 u₂ ∧ AnalysisBase.Domains.IsPeriodic u₂ ∧
      (∀ y, H y (gradient u₂ y) = 0) ∧
      IsStaticViscositySolution Set.univ (fun y _ p => H y p) u₂) := by
  dsimp only
  have hu₁_cd : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin n) => C₁) := contDiff_const
  have hu₁_per : IsPeriodic (fun _ : EuclideanSpace ℝ (Fin n) => C₁) := fun _ _ => rfl
  have hu₁_grad : ∀ y, gradient (fun _ : EuclideanSpace ℝ (Fin n) => C₁) y = 0 := fun y => by
    unfold gradient
    rw [(hasFDerivAt_const C₁ y).fderiv, map_zero]
  have hu₁_pde : ∀ y, inner ℝ (gradient (fun _ : EuclideanSpace ℝ (Fin n) => C₁) y)
      (gradient (fun _ : EuclideanSpace ℝ (Fin n) => C₁) y - gradient φ y) = 0 := fun y => by
    rw [hu₁_grad y, inner_zero_left]
  have hu₂_cd : ContDiff ℝ 1 (fun y => φ y + C₂) := hφ.add contDiff_const
  have hu₂_per : IsPeriodic (fun y => φ y + C₂) := fun k y => by simp [hφ_per k y]
  have hu₂_grad : ∀ y, gradient (fun y => φ y + C₂) y = gradient φ y := fun y => by
    unfold gradient
    have hfd : HasFDerivAt (fun y => φ y + C₂) (fderiv ℝ φ y) y := by
      simpa using (hφ.differentiable one_ne_zero y).hasFDerivAt.add_const C₂
    rw [hfd.fderiv]
  have hu₂_pde : ∀ y, inner ℝ (gradient (fun y => φ y + C₂) y)
      (gradient (fun y => φ y + C₂) y - gradient φ y) = 0 := fun y => by
    rw [hu₂_grad y, sub_self, inner_zero_right]
  exact ⟨⟨hu₁_cd, hu₁_per, hu₁_pde,
      isStaticViscositySolution_of_contDiffOn isOpen_univ hu₁_cd.contDiffOn fun y _ => hu₁_pde y⟩,
    ⟨hu₂_cd, hu₂_per, hu₂_pde,
      isStaticViscositySolution_of_contDiffOn isOpen_univ hu₂_cd.contDiffOn fun y _ => hu₂_pde y⟩⟩

end PDEBase.HamiltonJacobi
