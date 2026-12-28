/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.FiniteElements.NodalInterpolant
import AnalysisBase.Sobolev.TorusDensity

/-!
# Interpolation error and density of the finite element spaces

For a periodic simplicial mesh `T : Mesh d` and a `C²` integer-periodic `φ : ℝ^d → ℝ`, with
`M` a bound on the second derivative, `‖D²φ(z)‖ ≤ M` for all `z` (operator norm for the supremum
norm of `Fin d → ℝ`), the nodal interpolant `I φ` of `NodalInterpolant.lean` satisfies:

* `Mesh.abs_nodalInterp_sub_le`: `|I φ - φ| ≤ M h²` everywhere, `h = T.size`
  (a Taylor expansion at the point, and `∑ λ_a = 1`, `∑ λ_a v_a = x`);
* `Mesh.abs_fderiv_sub_nodalGrad_le`: if `T` is `δ`-shape regular, then for every `x` and `ξ`,
  `|Dφ(x) ξ - D(Iφ)(x) · ξ| ≤ 2 δ M h |ξ|`, with `|ξ|` the Euclidean norm. The proof is the plan's:
  Rolle's theorem on each edge gives `D(Iφ) · E_a = Dφ(z_a) · E_a` at some point `z_a` of the
  cell, so `|(Dφ(x) - D(Iφ)) E_a| ≤ M h²`; the inscribed ball writes each direction as
  `ξ = (|ξ|/ρ) ∑ (λ_a - μ_a) E_a` with nonnegative barycentric coordinates, `ρ = h/δ`, and
  `∑ |λ_a - μ_a| ≤ 2`. The constant `2 δ` does not depend on the dimension.

Density: for a sequence of `δ`-shape-regular meshes with `h_k → 0`, every element of `W^{1,p}` of
the torus, `1 ≤ p < ∞`, is the limit of elements of `V¹_k`
(`exists_mem_P1W1p_eventually_norm_sub_lt`, `Dense` form, and a sequence `υ_j ∈ V¹_j → υ`),
through the density of smooth periodic functions (`TorusDensity.denseRange_ofSmooth`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open AnalysisBase.Domains
open AnalysisBase.Sobolev.Torus (W1p value gradient ofSmooth)
open scoped ENNReal NNReal ContDiff

namespace NumericsBase.FiniteElements

noncomputable section

variable {d : ℕ}

/-! ### Euclidean norm facts -/

theorem euclideanNorm_nonneg' (p : Fin d → ℝ) : 0 ≤ euclideanNorm p := Real.sqrt_nonneg _

/-- The supremum norm is at most the Euclidean norm. -/
theorem norm_le_euclideanNorm (p : Fin d → ℝ) : ‖p‖ ≤ euclideanNorm p := by
  refine (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg' p)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  have := Finset.single_le_sum (f := fun k => p k * p k) (fun k _ => mul_self_nonneg _)
    (Finset.mem_univ j)
  simpa [dotProduct, sq] using this

theorem euclideanNorm_smul (r : ℝ) (p : Fin d → ℝ) :
    euclideanNorm (r • p) = |r| * euclideanNorm p := by
  unfold euclideanNorm
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg r), Real.sqrt_mul_self_eq_abs]

theorem euclideanNorm_pos' {p : Fin d → ℝ} (hp : p ≠ 0) : 0 < euclideanNorm p := by
  unfold euclideanNorm
  refine Real.sqrt_pos.2 (lt_of_le_of_ne ?_ ?_)
  · exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  · exact fun h => hp (dotProduct_self_eq_zero.1 h.symm)

theorem euclideanNorm_zero' : euclideanNorm (0 : Fin d → ℝ) = 0 := by
  simp [euclideanNorm]

/-- Two points of a cell are at supremum distance at most the cell diameter. -/
theorem Mesh.norm_sub_le_diam (T : Mesh d) (i : Fin T.card) {x y : Fin d → ℝ}
    (hx : x ∈ T.cell i) (hy : y ∈ T.cell i) : ‖x - y‖ ≤ T.diam i :=
  (norm_le_euclideanNorm _).trans (T.euclideanNorm_sub_le_diam i hx hy)

theorem Mesh.diam_nonneg (T : Mesh d) (i : Fin T.card) : 0 ≤ T.diam i := by
  have h := T.euclideanNorm_sub_le_diam i (x := T.vertex i 0) (y := T.vertex i 0)
    (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨0, rfl⟩)
  rwa [sub_self, euclideanNorm_zero'] at h

/-- In dimension `d ≥ 1` every cell has positive diameter. -/
theorem Mesh.diam_pos (T : Mesh d) (hd : 1 ≤ d) (i : Fin T.card) : 0 < T.diam i := by
  let a₀ : Fin (d + 1) := ⟨0, by omega⟩
  let a₁ : Fin (d + 1) := ⟨1, by omega⟩
  have hne_idx : a₀ ≠ a₁ := by
    intro h
    have hv : a₀.val = a₁.val := congrArg Fin.val h
    dsimp [a₀, a₁] at hv
    omega
  have hne_pt : T.vertex i a₀ ≠ T.vertex i a₁ := fun h =>
    hne_idx ((T.affineIndependent i).injective h)
  exact lt_of_lt_of_le (euclideanNorm_pos' (sub_ne_zero.mpr hne_pt))
    (T.euclideanNorm_sub_le_diam i (subset_convexHull ℝ _ ⟨a₀, rfl⟩)
      (subset_convexHull ℝ _ ⟨a₁, rfl⟩))

/-! ### Taylor bound -/

/-- Second-order Taylor bound with a bound `M` on the second derivative. -/
theorem taylor_bound {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M) (x y : Fin d → ℝ) :
    |φ y - φ x - fderiv ℝ φ x (y - x)| ≤ M * ‖y - x‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hdiff : Differentiable ℝ (fderiv ℝ φ) := h1.differentiable (by norm_num)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hlip : ∀ a b, ‖fderiv ℝ φ b - fderiv ℝ φ a‖ ≤ M * ‖b - a‖ := fun a b =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z) (fun z _ => hM z)
      (mem_univ a) (mem_univ b)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le'
    (f := φ) (φ := fderiv ℝ φ x) (C := M * ‖y - x‖) (x := x) (y := y)
    (fun z _ => hφd z)
    (fun z hz => by
      have hz' : ‖z - x‖ ≤ ‖y - x‖ := by simpa [dist_eq_norm] using hz
      exact (hlip x z).trans (mul_le_mul_of_nonneg_left hz' hM0))
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
  rw [Real.norm_eq_abs] at this
  calc _ ≤ M * ‖y - x‖ * ‖y - x‖ := this
    _ = _ := by ring

/-! ### The error of one affine interpolant -/

/-- On a cell, the affine interpolant is within `M h²` of `φ`, `h` the cell diameter. -/
theorem Mesh.abs_cellInterp_sub_le (T : Mesh d) (i : Fin T.card) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M)
    {x : Fin d → ℝ} (hx : x ∈ T.cell i) :
    |T.cellInterp i φ x - φ x| ≤ M * T.diam i ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hv : ∀ a, T.vertex i a ∈ T.cell i := fun a => subset_convexHull ℝ _ ⟨a, rfl⟩
  set L := fderiv ℝ φ x with hL
  let b := T.affineBasis i
  have hsum : ∑ a, b.coord a x = 1 := T.sum_coord i x
  have hcomb : ∑ a, b.coord a x • T.vertex i a = x := b.linear_combination_coord_eq_self x
  have hkey : T.cellInterp i φ x - φ x =
      ∑ a, b.coord a x * (φ (T.vertex i a) - φ x - L (T.vertex i a - x)) := by
    have h0 : ∑ a, b.coord a x * L (T.vertex i a - x) = 0 := by
      have : L (∑ a, b.coord a x • (T.vertex i a - x)) = 0 := by
        have : ∑ a, b.coord a x • (T.vertex i a - x) = 0 := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, hcomb,
            sub_self]
        rw [this, map_zero]
      simpa [map_sum, map_smul] using this
    simp only [mul_sub, Finset.sum_sub_distrib, h0, ← Finset.sum_mul, hsum, one_mul, sub_zero]
    rw [Mesh.cellInterp_apply]
  rw [hkey]
  calc |∑ a, b.coord a x * (φ (T.vertex i a) - φ x - L (T.vertex i a - x))|
      ≤ ∑ a, |b.coord a x * (φ (T.vertex i a) - φ x - L (T.vertex i a - x))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, b.coord a x * (M * T.diam i ^ 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hc := T.coord_nonneg_of_mem_cell hx a
        rw [abs_mul, abs_of_nonneg hc]
        refine mul_le_mul_of_nonneg_left ?_ hc
        refine (taylor_bound hφ hM x _).trans ?_
        have : ‖T.vertex i a - x‖ ≤ T.diam i := T.norm_sub_le_diam i (hv a) hx
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) this 2) hM0
    _ = M * T.diam i ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **Interpolation error in the supremum norm.** For `φ` of class `C²`, periodic, with second
derivative bounded by `M`: `|I φ - φ| ≤ M h²`, `h` the mesh size. -/
theorem Mesh.abs_nodalInterp_sub_le (T : Mesh d) {φ : (Fin d → ℝ) → ℝ}
    (hper : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x)
    (hφ : ContDiff ℝ 2 φ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M)
    (x : Fin d → ℝ) : |T.nodalInterp φ x - φ x| ≤ M * T.size ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨i, k, hx⟩ := T.exists_mem_tcell x
  have hx' : x - (fun l => (k l : ℝ)) ∈ T.cell i := hx
  rw [T.nodalInterp_eq_of_mem_tcell hper hx]
  have hφx : φ x = φ (x - fun l => (k l : ℝ)) := by
    have := hper k (x - fun l => (k l : ℝ))
    rw [sub_add_cancel] at this
    exact this
  rw [hφx]
  refine (T.abs_cellInterp_sub_le i hφ hM hx').trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (T.diam_nonneg i) (T.diam_le_size i) 2) hM0

/-! ### The error of the gradient -/

/-- The derivative of a function with second derivative bounded by `M` is `M`-Lipschitz. -/
theorem norm_fderiv_sub_le {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M) (a b : Fin d → ℝ) :
    ‖fderiv ℝ φ b - fderiv ℝ φ a‖ ≤ M * ‖b - a‖ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hdiff : Differentiable ℝ (fderiv ℝ φ) := h1.differentiable (by norm_num)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z)
    (fun z _ => hM z) (mem_univ a) (mem_univ b)

/-- **Rolle on an edge.** Along the edge from vertex `0` to vertex `a` of cell `i`, the slope of the
interpolant equals the derivative of `φ` at some point `z` of the cell. -/
theorem Mesh.exists_fderiv_eq_slope (T : Mesh d) (i : Fin T.card) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (a : Fin (d + 1)) :
    ∃ z ∈ T.cell i, fderiv ℝ φ z (T.vertex i a - T.vertex i 0) =
      dotProduct (T.cellSlope i φ) (T.vertex i a - T.vertex i 0) := by
  set v0 := T.vertex i 0 with hv0
  set E := T.vertex i a - v0 with hE
  set s := T.cellSlope i φ with hs
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  let g : ℝ → ℝ := fun t => φ (v0 + t • E) - T.cellInterp i φ (v0 + t • E)
  let g' : ℝ → ℝ := fun t => fderiv ℝ φ (v0 + t • E) E - dotProduct s E
  have hg : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have hline : HasDerivAt (fun t : ℝ => v0 + t • E) E t := by
      simpa using ((hasDerivAt_id t).smul_const E).const_add v0
    have h1 : HasDerivAt (fun t : ℝ => φ (v0 + t • E)) (fderiv ℝ φ (v0 + t • E) E) t :=
      (hφd (v0 + t • E)).hasFDerivAt.comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun t : ℝ => T.cellInterp i φ (v0 + t • E)) (dotProduct s E) t := by
      have : (fun t : ℝ => T.cellInterp i φ (v0 + t • E)) =
          fun t => (dotProduct s v0 + T.cellInterp i φ 0) + t * dotProduct s E := by
        funext t
        rw [T.cellInterp_eq_dotProduct]
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      rw [this]
      simpa using ((hasDerivAt_id t).mul_const (dotProduct s E)).const_add
        (dotProduct s v0 + T.cellInterp i φ 0)
    exact h1.sub h2
  have hg0 : g 0 = 0 := by
    simp only [g, zero_smul, add_zero]
    rw [hv0, Mesh.cellInterp_vertex, sub_self]
  have hg1 : g 1 = 0 := by
    simp only [g, one_smul, hE, add_sub_cancel]
    rw [Mesh.cellInterp_vertex, sub_self]
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (zero_lt_one' ℝ)
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (hg0.trans hg1.symm)
    (fun t _ => hg t)
  refine ⟨v0 + c • E, ?_, sub_eq_zero.mp hc0⟩
  exact (T.convex_cell i).add_smul_sub_mem (subset_convexHull ℝ _ ⟨0, rfl⟩)
    (subset_convexHull ℝ _ ⟨a, rfl⟩) ⟨hc.1.le, hc.2.le⟩

/-- On every edge from vertex `0`, the derivative of `φ` at any point of the cell differs from the
slope of the interpolant by at most `M h²`. -/
theorem Mesh.abs_edge_le (T : Mesh d) (i : Fin T.card) {φ : (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M)
    {x : Fin d → ℝ} (hx : x ∈ T.cell i) (a : Fin (d + 1)) :
    |fderiv ℝ φ x (T.vertex i a - T.vertex i 0) -
        dotProduct (T.cellSlope i φ) (T.vertex i a - T.vertex i 0)| ≤ M * T.diam i ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨z, hz, hzE⟩ := T.exists_fderiv_eq_slope i hφ a
  have hv : ∀ a, T.vertex i a ∈ T.cell i := fun a => subset_convexHull ℝ _ ⟨a, rfl⟩
  rw [← hzE, ← ContinuousLinearMap.sub_apply, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h1 : ‖fderiv ℝ φ x - fderiv ℝ φ z‖ ≤ M * T.diam i :=
    (norm_fderiv_sub_le hφ hM z x).trans
      (mul_le_mul_of_nonneg_left (T.norm_sub_le_diam i hx hz) hM0)
  have h2 : ‖T.vertex i a - T.vertex i 0‖ ≤ T.diam i := T.norm_sub_le_diam i (hv a) (hv 0)
  calc _ ≤ (M * T.diam i) * T.diam i :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hM0 (T.diam_nonneg i))
    _ = _ := by ring

/-- **Gradient error on a cell.** If `T` is `δ`-shape regular and `x` lies in cell `i`, then
`|Dφ(x) ξ - (slope of the interpolant) · ξ| ≤ 2 δ M h_K |ξ|` for every direction `ξ`, `|ξ|` the
Euclidean norm. -/
theorem Mesh.abs_fderiv_sub_cellSlope_le (T : Mesh d) {δ : ℝ} (hδ : 0 < δ)
    (hreg : T.IsShapeRegular δ) (i : Fin T.card) {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M) {x : Fin d → ℝ} (hx : x ∈ T.cell i)
    (ξ : Fin d → ℝ) :
    |fderiv ℝ φ x ξ - dotProduct (T.cellSlope i φ) ξ| ≤
      2 * δ * M * T.diam i * euclideanNorm ξ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  by_cases hξ : ξ = 0
  · subst hξ
    simp [euclideanNorm_zero']
  have hd : 1 ≤ d := by
    rcases d with _ | d
    · exact absurd (Subsingleton.elim ξ 0) hξ
    · omega
  set h := T.diam i with hh
  have hh0 : 0 < h := T.diam_pos hd i
  set n := euclideanNorm ξ with hn
  have hn0 : 0 < n := euclideanNorm_pos' hξ
  set ρ := h / δ with hρ
  have hρ0 : 0 < ρ := div_pos hh0 hδ
  obtain ⟨c, hc⟩ := hreg.2 i
  have hcc : c ∈ T.cell i := hc c (by rw [sub_self, euclideanNorm_zero']; exact hρ0.le)
  set y := c + (ρ / n) • ξ with hy
  have hyc : y - c = (ρ / n) • ξ := by rw [hy, add_sub_cancel_left]
  have hyi : y ∈ T.cell i := by
    refine hc y ?_
    rw [hyc, euclideanNorm_smul, abs_of_pos (div_pos hρ0 hn0), div_mul_cancel₀ _ hn0.ne']
  -- the functional `L v = Dφ(x) v - s · v`
  set s := T.cellSlope i φ with hs
  let L : (Fin d → ℝ) →L[ℝ] ℝ := fderiv ℝ φ x - gradCLM s
  have hL : ∀ v, L v = fderiv ℝ φ x v - dotProduct s v := fun v => by
    simp [L, gradCLM_apply]
  let b := T.affineBasis i
  have hdecomp : ∀ z, ∑ a, b.coord a z • T.vertex i a = z := fun z =>
    b.linear_combination_coord_eq_self z
  have hdiff : y - c = ∑ a, (b.coord a y - b.coord a c) • (T.vertex i a - T.vertex i 0) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, hdecomp]
    rw [T.sum_coord, T.sum_coord]
    simp
  have hbound : |L (y - c)| ≤ 2 * (M * h ^ 2) := by
    rw [hdiff, map_sum]
    calc |∑ a, L ((b.coord a y - b.coord a c) • (T.vertex i a - T.vertex i 0))|
        ≤ ∑ a, |L ((b.coord a y - b.coord a c) • (T.vertex i a - T.vertex i 0))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, ((b.coord a y + b.coord a c) * (M * h ^ 2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [map_smul, smul_eq_mul, abs_mul, hL]
          have hy0 := T.coord_nonneg_of_mem_cell hyi a
          have hc0 := T.coord_nonneg_of_mem_cell hcc a
          refine mul_le_mul ?_ (T.abs_edge_le i hφ hM hx a) (abs_nonneg _) (by linarith)
          exact abs_le.2 ⟨by linarith, by linarith⟩
      _ = 2 * (M * h ^ 2) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, T.sum_coord, T.sum_coord]
          norm_num
  have hLy : L (y - c) = (ρ / n) * L ξ := by rw [hyc, map_smul, smul_eq_mul]
  rw [hLy, abs_mul, abs_of_pos (div_pos hρ0 hn0)] at hbound
  rw [← hL]
  have : |L ξ| ≤ 2 * (M * h ^ 2) / (ρ / n) := (le_div_iff₀ (div_pos hρ0 hn0)).2 (by linarith)
  refine this.trans (le_of_eq ?_)
  rw [hρ]
  field_simp

theorem Mesh.size_nonneg (T : Mesh d) : 0 ≤ T.size :=
  (T.diam_nonneg ⟨0, T.one_le_card⟩).trans (T.diam_le_size _)

/-- The derivative of an integer-periodic function is integer-periodic. -/
theorem fderiv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin d → ℝ) → E}
    (hf : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), f (x + fun l => (k l : ℝ)) = f x)
    (k : Fin d → ℤ) (x : Fin d → ℝ) :
    fderiv ℝ f (x + fun l => (k l : ℝ)) = fderiv ℝ f x := by
  have hfun : (fun y => f (y + fun l => (k l : ℝ))) = f := funext (hf k)
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (fun l => (k l : ℝ))
  rw [hfun] at h
  exact h.symm

theorem sub_floor_mem_Icc (z : Fin d → ℝ) :
    z - (fun j => ((⌊z j⌋ : ℤ) : ℝ)) ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  constructor
  · intro j
    exact sub_nonneg.2 (Int.floor_le _)
  · intro j
    have := Int.fract_lt_one (z j)
    rw [Int.fract] at this
    exact this.le

/-- A `C²` periodic function has a bounded second derivative. -/
theorem exists_bound_fderiv_fderiv {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x) :
    ∃ M : ℝ, ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hc : Continuous (fderiv ℝ (fderiv ℝ φ)) := h1.continuous_fderiv (by norm_num)
  have hp1 : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ),
      fderiv ℝ φ (x + fun l => (k l : ℝ)) = fderiv ℝ φ x := fun k x => fderiv_periodic hper k x
  have hp2 := fun (k : Fin d → ℤ) (x : Fin d → ℝ) => fderiv_periodic hp1 k x
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨C, fun z => ?_⟩
  have := hp2 (fun j => ⌊z j⌋) (z - fun j => ((⌊z j⌋ : ℤ) : ℝ))
  rw [sub_add_cancel] at this
  rw [this]
  exact hC _ (sub_floor_mem_Icc z)

/-- **Gradient error of the nodal interpolant.** For a `δ`-shape-regular mesh and `φ` of class `C²`,
periodic, with `‖D²φ‖ ≤ M`: `|Dφ(x) ξ - D(Iφ)(x) · ξ| ≤ 2 δ M h |ξ|` for all `x` and `ξ`, `h` the
mesh size and `|ξ|` the Euclidean norm. -/
theorem Mesh.abs_fderiv_sub_nodalGrad_le (T : Mesh d) {δ : ℝ} (hδ : 0 < δ)
    (hreg : T.IsShapeRegular δ) {φ : (Fin d → ℝ) → ℝ}
    (hper : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x)
    (hφ : ContDiff ℝ 2 φ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M)
    (x ξ : Fin d → ℝ) :
    |fderiv ℝ φ x ξ - dotProduct (T.nodalGrad φ x) ξ| ≤
      2 * δ * M * T.size * euclideanNorm ξ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hc := T.mem_tcell_chart x
  set i := (T.chart x).1
  set k := (T.chart x).2
  have hx' : x - (fun l => (k l : ℝ)) ∈ T.cell i := hc
  have hder : fderiv ℝ φ x = fderiv ℝ φ (x - fun l => (k l : ℝ)) := by
    have := fderiv_periodic hper k (x - fun l => (k l : ℝ))
    rw [sub_add_cancel] at this
    exact this
  have hgrad : T.nodalGrad φ x = T.cellSlope i φ := rfl
  rw [hder, hgrad]
  refine (T.abs_fderiv_sub_cellSlope_le hδ hreg i hφ hM hx' ξ).trans ?_
  have hn := euclideanNorm_nonneg' ξ
  have : 0 ≤ 2 * δ * M * euclideanNorm ξ := by positivity
  calc 2 * δ * M * T.diam i * euclideanNorm ξ = (2 * δ * M * euclideanNorm ξ) * T.diam i := by
        ring
    _ ≤ (2 * δ * M * euclideanNorm ξ) * T.size :=
        mul_le_mul_of_nonneg_left (T.diam_le_size i) this
    _ = _ := by ring

/-- Componentwise form: `|∂_j φ(x) - D(Iφ)(x)_j| ≤ 2 δ M h`. -/
theorem Mesh.abs_fderiv_basis_sub_nodalGrad_le (T : Mesh d) {δ : ℝ} (hδ : 0 < δ)
    (hreg : T.IsShapeRegular δ) {φ : (Fin d → ℝ) → ℝ}
    (hper : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x)
    (hφ : ContDiff ℝ 2 φ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M)
    (x : Fin d → ℝ) (j : Fin d) :
    |fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) j) - T.nodalGrad φ x j| ≤ 2 * δ * M * T.size := by
  have h := T.abs_fderiv_sub_nodalGrad_le hδ hreg hper hφ hM x (Pi.single j 1)
  have h1 : euclideanNorm (Pi.single j (1 : ℝ) : Fin d → ℝ) = 1 := by
    simp [euclideanNorm, dotProduct_single]
  rw [h1, mul_one, dotProduct_single, mul_one] at h
  simpa using h

/-! ### Density -/

/-- A Sobolev element represented by functions that are uniformly bounded by `C` has norm at most
`C`. -/
theorem norm_le_of_sup_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (U : W1p d p)
    {f : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hf : value U =ᵐ[torusMeasure d] cubeToTorus f)
    (hg : ∀ j, gradient j U =ᵐ[torusMeasure d] cubeToTorus (g j)) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ x, |f x| ≤ C) (hgC : ∀ j x, |g j x| ≤ C) : ‖U‖ ≤ C := by
  have key : ∀ (V : Lp ℝ p (torusMeasure d)) (h : (Fin d → ℝ) → ℝ),
      V =ᵐ[torusMeasure d] cubeToTorus h → (∀ x, |h x| ≤ C) → ‖V‖ ≤ C := by
    intro V h hV hh
    have := Lp.norm_le_of_ae_bound (f := V) hC (by
      filter_upwards [hV] with x hx
      rw [hx, Real.norm_eq_abs]
      exact hh _)
    simpa [measureUnivNNReal] using this
  rw [AnalysisBase.Sobolev.Torus.norm_eq]
  refine max_le (key _ f hf hfC) ?_
  refine (pi_norm_le_iff_of_nonneg hC).2 fun j => ?_
  exact key _ (g j) (hg j) (hgC j)

/-- For a smooth periodic test `ψ`, the nodal interpolant of `ψ` on a `δ`-shape-regular mesh is
within `M h² + 2 δ M h` of `ψ` in the graph norm of `W^{1,p}`, where `M` bounds the second
derivative of `ψ` and `h` is the mesh size. The bound `M` depends only on `ψ`. -/
theorem exists_mem_P1W1p_norm_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (ψ : SmoothPeriodic d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (T : Mesh d) {δ : ℝ}, 0 < δ → T.IsShapeRegular δ →
      ∃ U ∈ T.P1W1p p, ‖U - ofSmooth p ψ‖ ≤ M * T.size ^ 2 + 2 * δ * M * T.size := by
  set φ : (Fin d → ℝ) → ℝ := fun x => ψ (WithLp.toLp 2 x) with hφdef
  have hφ2 : ContDiff ℝ 2 φ := ψ.cube_smooth.of_le (by simp)
  have hper : ∀ (k : Fin d → ℤ) (x : Fin d → ℝ), φ (x + fun l => (k l : ℝ)) = φ x :=
    ψ.cube_periodic
  obtain ⟨M, hM⟩ := exists_bound_fderiv_fderiv hφ2 hper
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, hM0, fun T δ hδ hreg => ?_⟩
  obtain ⟨U, hU, hUv, hUg⟩ := T.nodalInterp_exists_mem_P1W1p hper p
  refine ⟨U, hU, ?_⟩
  have hh := T.size_nonneg
  have hC : 0 ≤ M * T.size ^ 2 + 2 * δ * M * T.size := by positivity
  refine norm_le_of_sup_bound (U - ofSmooth p ψ)
    (f := fun x => T.nodalInterp φ x - φ x)
    (g := fun j x => T.nodalGrad φ x j - fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) j)) ?_ ?_ hC
    (fun x => ?_) (fun j x => ?_)
  · rw [map_sub]
    filter_upwards [Lp.coeFn_sub (value U) (value (ofSmooth p ψ)), hUv,
      AnalysisBase.Sobolev.Torus.value_ofSmooth p ψ] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    rfl
  · intro j
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (gradient j U) (gradient j (ofSmooth p ψ)), hUg j,
      AnalysisBase.Sobolev.Torus.gradient_ofSmooth p ψ j] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    have := ψ.cube_partialDeriv j (WithLp.ofLp (torusSection d x))
    simp only [WithLp.toLp_ofLp] at this
    simp only [cubeToTorus, SmoothPeriodic.derivToTorus]
    rw [this]
  · refine (T.abs_nodalInterp_sub_le hper hφ2 hM x).trans ?_
    have : 0 ≤ 2 * δ * M * T.size := by positivity
    linarith
  · rw [abs_sub_comm]
    have := T.abs_fderiv_basis_sub_nodalGrad_le hδ hreg hper hφ2 hM x j
    have h2 : 0 ≤ M * T.size ^ 2 := by positivity
    linarith

/-- **Density of the finite element spaces.** If `T k` is a sequence of `δ`-shape-regular meshes
with mesh size tending to `0`, then every `u ∈ W^{1,p}` of the torus (`1 ≤ p < ∞`) is, for all
large `k`, within `ε` of an element of `V¹_k`. -/
theorem exists_mem_P1W1p_eventually_norm_sub_lt (T : ℕ → Mesh d) {δ : ℝ} (hδ : 0 < δ)
    (hreg : ∀ k, (T k).IsShapeRegular δ) (hsize : Tendsto (fun k => (T k).size) atTop (𝓝 0))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : W1p d p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ U ∈ (T k).P1W1p p, ‖U - u‖ < ε := by
  obtain ⟨ψ, hψ⟩ := AnalysisBase.Sobolev.TorusDensity.exists_smooth_norm_sub_lt hp u (half_pos hε)
  obtain ⟨M, hM0, hMT⟩ := exists_mem_P1W1p_norm_sub_le (p := p) ψ
  have hlim : Tendsto (fun k => M * (T k).size ^ 2 + 2 * δ * M * (T k).size) atTop (𝓝 0) := by
    have := ((hsize.pow 2).const_mul M).add (hsize.const_mul (2 * δ * M))
    simpa using this
  filter_upwards [hlim.eventually_lt_const (half_pos hε)] with k hk
  obtain ⟨U, hU, hUn⟩ := hMT (T k) hδ (hreg k)
  exact ⟨U, hU, lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub U (ofSmooth p ψ) u)
    (by linarith)⟩

/-- The union of the spaces `V¹_k` is dense in `W^{1,p}`, `1 ≤ p < ∞`. -/
theorem dense_iUnion_P1W1p (T : ℕ → Mesh d) {δ : ℝ} (hδ : 0 < δ)
    (hreg : ∀ k, (T k).IsShapeRegular δ) (hsize : Tendsto (fun k => (T k).size) atTop (𝓝 0))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Dense (⋃ k, ((T k).P1W1p p : Set (W1p d p))) := by
  rw [Metric.dense_iff]
  intro u r hr
  obtain ⟨k, U, hU, hUn⟩ := (exists_mem_P1W1p_eventually_norm_sub_lt T hδ hreg hsize hp u hr).exists
  exact ⟨U, by simpa [dist_eq_norm] using hUn, Set.mem_iUnion.2 ⟨k, hU⟩⟩

/-- **Approximating sequence.** Under the same hypotheses, every `u ∈ W^{1,p}` is the limit of a
sequence `υ_j ∈ V¹_j`. -/
theorem exists_tendsto_mem_P1W1p (T : ℕ → Mesh d) {δ : ℝ} (hδ : 0 < δ)
    (hreg : ∀ k, (T k).IsShapeRegular δ) (hsize : Tendsto (fun k => (T k).size) atTop (𝓝 0))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : W1p d p) :
    ∃ υ : ℕ → W1p d p, (∀ j, υ j ∈ (T j).P1W1p p) ∧ Tendsto υ atTop (𝓝 u) := by
  let D : ℕ → ℝ := fun j => Metric.infDist u ((T j).P1W1p p : Set (W1p d p))
  have hne : ∀ j, (((T j).P1W1p p : Set (W1p d p))).Nonempty := fun j =>
    ⟨0, ((T j).P1W1p p).zero_mem⟩
  have hD : Tendsto D atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [exists_mem_P1W1p_eventually_norm_sub_lt T hδ hreg hsize hp u hε] with j hj
    obtain ⟨U, hU, hUn⟩ := hj
    have h1 : D j ≤ dist u U := Metric.infDist_le_dist_of_mem hU
    have h0 : 0 ≤ D j := Metric.infDist_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    refine lt_of_le_of_lt h1 ?_
    rwa [dist_comm, dist_eq_norm]
  have hex : ∀ j, ∃ U ∈ ((T j).P1W1p p : Set (W1p d p)), dist u U < D j + 1 / ((j : ℝ) + 1) :=
    fun j => (Metric.infDist_lt_iff (hne j)).1 (by
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith)
  choose υ hυ hυd using hex
  refine ⟨υ, hυ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun j : ℕ => D j + 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using hD.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hlim
  rw [dist_comm]
  exact (hυd j).le

end

end NumericsBase.FiniteElements
