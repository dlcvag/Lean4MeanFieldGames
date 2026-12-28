/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.Spec.Schemes.MonotoneSchemes
import PDEBase.HamiltonJacobi.StaticViscosity
import PDEBase.HamiltonJacobi.FrechetTouching

/-!
# Convergence of Monotone, Local, and Consistent Approximation Schemes

This file formalizes Section 3.4 (`chapter3-HJ.tex`, lines 817–890) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*: generalized approximation schemes
`(X_k, M_k)` for the static first-order equation `F(x, u, Du) = 0` in an open set `U ⊆ ℝⁿ`,
the equivalence of the two formulations of the density condition, discrete stability of strict
extrema, and **Theorem 3.16** (`thm:monotone approximation`, lines 861–890).

## Main definitions

* `IsLocallyFiniteSet`: every compact set intersects `X` in a finite set.
* `IsDenseScheme`, `IsDenseSchemeByProj`: the density condition (3.27) and its projection form
  (3.31) (`chapter3-HJ.tex`, lines 824–827, 855–859).
* `IsLocalScheme`: the locality condition (3.28) (`chapter3-HJ.tex`, lines 829–835).
* `IsMonotoneScheme`: the monotonicity condition (3.29) (`chapter3-HJ.tex`, lines 837–843).
* `IsConsistentScheme`: the consistency condition (3.30) (`chapter3-HJ.tex`, lines 845–851).

## Main results

* `isDenseScheme_iff_isDenseSchemeByProj`: equivalence of the two density conditions.
* `exists_discrete_localMax_tendsto`: discrete counterpart of Lemma 1.12 (strict extrema stability).
* `monotoneScheme_limit_isStaticViscositySolution`: **Theorem 3.16** (`chapter3-HJ.tex`,
  lines 861–890).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NumericsBase.Schemes

/-! ### Generalized approximation scheme definitions (`chapter3-HJ.tex`, lines 818–859)

`IsLocallyFiniteSet`, `IsLocalScheme`, `IsMonotoneScheme` and `IsConsistentScheme` are in
`NumericsBase.Spec.Schemes.MonotoneSchemes`. -/

/-- **Density condition** (`chapter3-HJ.tex`, lines 824–827): there exists `δ_k → 0` such that
`X_k ∩ U` is nonempty (whenever `U` is nonempty) and `infDist x (X_k ∩ U) < δ_k` for all
`x ∈ U`. -/
def IsDenseScheme {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ k, (U.Nonempty → (X k ∩ U).Nonempty) ∧
      ∀ x ∈ U, Metric.infDist x (X k ∩ U) < δ k

/-- **Equivalent projection form of the density condition** (`chapter3-HJ.tex`, lines 855–859):
there exist `δ_k → 0` and maps `π_k : U → X_k ∩ U` fixing `X_k ∩ U` with `dist (π_k x) x < δ_k`
for all `x ∈ U`. -/
def IsDenseSchemeByProj {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∃ π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ k, ∀ x ∈ U, π k x ∈ X k ∩ U ∧ dist (π k x) x < δ k) ∧
      (∀ k, ∀ x ∈ X k ∩ U, π k x = x)

/-! ### Equivalence of the two density conditions -/

/-- **Equivalence of the density condition and its projection form**
(`chapter3-HJ.tex`, lines 824–827 and 855–859). -/
theorem isDenseScheme_iff_isDenseSchemeByProj {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    IsDenseScheme U X ↔ IsDenseSchemeByProj U X := by
  constructor
  · rintro ⟨δ, hδ, hdense⟩
    classical
    have hex : ∀ k, ∀ x ∈ U, ∃ y ∈ X k ∩ U, dist y x < δ k := by
      intro k x hx
      have hne : (X k ∩ U).Nonempty := (hdense k).1 ⟨x, hx⟩
      obtain ⟨y, hy, hdist⟩ := (Metric.infDist_lt_iff hne).mp ((hdense k).2 x hx)
      exact ⟨y, hy, by rwa [dist_comm]⟩
    let π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun k x =>
      if x ∈ X k ∩ U then x
      else if hx : x ∈ U then (hex k x hx).choose
      else x
    refine ⟨δ, hδ, π, ?_, ?_⟩
    · intro k x hx
      dsimp only [π]
      split_ifs with hmem
      · refine ⟨hmem, ?_⟩
        rw [dist_self]
        exact lt_of_le_of_lt Metric.infDist_nonneg ((hdense k).2 x hx)
      · exact (hex k x hx).choose_spec
    · intro k x hx
      simp only [π, hx, ↓reduceIte]
  · rintro ⟨δ, hδ, π, hπ, _⟩
    refine ⟨δ, hδ, fun k => ⟨?_, ?_⟩⟩
    · rintro ⟨x, hx⟩
      exact ⟨π k x, (hπ k x hx).1⟩
    · intro x hx
      have h1 := (hπ k x hx).1
      have h2 := (hπ k x hx).2
      rw [dist_comm] at h2
      exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem h1) h2

/-! ### Discrete stability of strict extrema (discrete counterpart of Lemma 1.12) -/

/-- **Grid values near a compact ball** (used in Theorem 3.16, `chapter3-HJ.tex`,
lines 874–878): if the projections `π_k` reach every point of `X_k ∩ U` and `u_k ∘ π_k → u`
locally uniformly in the open set `U`, then `u_k → u` uniformly on the grid points of a closed
ball inside `U`. For a grid point `z = π_k x`, `|x - z| < δ_k`, and `u` is uniformly continuous
on a compact neighbourhood of the ball. -/
theorem eventually_abs_sub_lt_on_grid {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hπ : ∀ k, ∀ x ∈ U, π k x ∈ X k ∩ U ∧ dist (π k x) x < δ k)
    (hπ_onto : ∀ k, ∀ z ∈ X k ∩ U, ∃ x ∈ U, π k x = z)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u U)
    (hloc_unif : ∀ K ⊆ U, IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |uSeq k (π k x) - u x| < ε)
    {y : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ}
    (hball : Metric.closedBall y r₀ ⊆ U) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ z ∈ X k ∩ Metric.closedBall y r₀, |uSeq k z - u z| < η := by
  obtain ⟨ρ, hρ, hρU⟩ := (isCompact_closedBall y r₀).exists_cthickening_subset_open hU hball
  have hKc : IsCompact (Metric.cthickening ρ (Metric.closedBall y r₀)) :=
    (isCompact_closedBall y r₀).cthickening
  have huc : UniformContinuousOn u (Metric.cthickening ρ (Metric.closedBall y r₀)) :=
    hKc.uniformContinuousOn_of_continuous (hu.mono hρU)
  obtain ⟨d, hd, hdu⟩ := Metric.uniformContinuousOn_iff.mp huc (η / 2) (half_pos hη)
  have hδ_ev : ∀ᶠ k in atTop, δ k < min ρ d := hδ.eventually (Iio_mem_nhds (lt_min hρ hd))
  filter_upwards [hδ_ev, hloc_unif _ hρU hKc (η / 2) (half_pos hη)] with k hk hunif
  intro z hz
  obtain ⟨x, hxU, hxz⟩ := hπ_onto k z ⟨hz.1, hball hz.2⟩
  have hdist : dist x z < min ρ d := by
    have h := (hπ k x hxU).2
    rw [hxz, dist_comm] at h
    exact h.trans hk
  have hxK : x ∈ Metric.cthickening ρ (Metric.closedBall y r₀) :=
    Metric.mem_cthickening_of_dist_le x z ρ _ hz.2 (hdist.le.trans (min_le_left _ _))
  have hzK : z ∈ Metric.cthickening ρ (Metric.closedBall y r₀) :=
    Metric.self_subset_cthickening _ hz.2
  have h1 : |uSeq k z - u x| < η / 2 := by
    have h := hunif x hxK
    rwa [hxz] at h
  have h2 : dist (u x) (u z) < η / 2 := hdu x hxK z hzK (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h2
  calc |uSeq k z - u z| ≤ |uSeq k z - u x| + |u x - u z| := abs_sub_le _ _ _
    _ < η / 2 + η / 2 := add_lt_add h1 h2
    _ = η := add_halves η

/-- **Discrete stability of strict local maxima** (discrete counterpart of Lemma 1.12, used in
Theorem 3.16, `chapter3-HJ.tex`, lines 874–878): if `u - φ` has a strict maximum on
`closedBall y r₀ ⊆ U` at `y`, `X_k` is locally finite, `π_k` satisfies the density projection
condition and reaches every point of `X_k ∩ U`, and `u_k ∘ π_k → u` locally uniformly in `U`, then
for all
sufficiently large `k`, `u_k - φ` attains a maximum over `X_k ∩ closedBall y r₀` at `x_k` with
`x_k → y` and `u_k x_k - φ x_k → u y - φ y`. -/
theorem exists_discrete_localMax_tendsto {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hfin : ∀ k, IsLocallyFiniteSet (X k))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hπ : ∀ k, ∀ x ∈ U, π k x ∈ X k ∩ U ∧ dist (π k x) x < δ k)
    (hπ_onto : ∀ k, ∀ z ∈ X k ∩ U, ∃ x ∈ U, π k x = z)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u U) (hφ : ContinuousOn φ U)
    (hloc_unif : ∀ K ⊆ U, IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |uSeq k (π k x) - u x| < ε)
    {y : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : Metric.closedBall y r₀ ⊆ U)
    (hstrict : ∀ x ∈ Metric.closedBall y r₀, x ≠ y → u x - φ x < u y - φ y) :
    ∃ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ᶠ k in atTop,
        xSeq k ∈ X k ∩ Metric.closedBall y r₀ ∧
        ∀ z ∈ X k ∩ Metric.closedBall y r₀, uSeq k z - φ z ≤ uSeq k (xSeq k) - φ (xSeq k)) ∧
      Tendsto xSeq atTop (𝓝 y) ∧
      Tendsto (fun k => uSeq k (xSeq k) - φ (xSeq k)) atTop (𝓝 (u y - φ y)) := by
  classical
  have hy_mem : y ∈ U := hball (mem_closedBall_self hr₀.le)
  have hK_compact : IsCompact (Metric.closedBall y r₀) := isCompact_closedBall y r₀
  -- For sufficiently large k, π k y ∈ X k ∩ closedBall y r₀, so the finite set is nonempty
  have hδ_ev : ∀ᶠ k in atTop, δ k < r₀ :=
    hδ.eventually (Iio_mem_nhds hr₀)
  have hπy_mem : ∀ᶠ k in atTop, π k y ∈ X k ∩ Metric.closedBall y r₀ := by
    filter_upwards [hδ_ev] with k hk
    have h1 := hπ k y hy_mem
    exact ⟨h1.1.1, (h1.2.trans hk).le⟩
  have hex_max : ∀ k, (X k ∩ Metric.closedBall y r₀).Nonempty →
      ∃ x ∈ X k ∩ Metric.closedBall y r₀,
        ∀ z ∈ X k ∩ Metric.closedBall y r₀, uSeq k z - φ z ≤ uSeq k x - φ x := by
    intro k hne
    have hF : (X k ∩ Metric.closedBall y r₀).Finite := hfin k (Metric.closedBall y r₀) hK_compact
    obtain ⟨x, hx_mem, hx_max⟩ :=
      hF.toFinset.exists_max_image (fun z => uSeq k z - φ z) (hF.toFinset_nonempty.mpr hne)
    exact ⟨x, hF.mem_toFinset.mp hx_mem, fun z hz => hx_max z (hF.mem_toFinset.mpr hz)⟩
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
    if hne : (X k ∩ Metric.closedBall y r₀).Nonempty then
      (hex_max k hne).choose
    else y
  have hxSeq_prop : ∀ᶠ k in atTop,
      xSeq k ∈ X k ∩ Metric.closedBall y r₀ ∧
      ∀ z ∈ X k ∩ Metric.closedBall y r₀, uSeq k z - φ z ≤ uSeq k (xSeq k) - φ (xSeq k) := by
    filter_upwards [hπy_mem] with k hk
    have hne : (X k ∩ Metric.closedBall y r₀).Nonempty := ⟨π k y, hk⟩
    simp only [xSeq, hne, ↓reduceDIte]
    exact (hex_max k hne).choose_spec
  -- Show xSeq k → y
  have hxSeq_tend : Tendsto xSeq atTop (𝓝 y) := by
    rw [Metric.tendsto_nhds]
    intro ρ hρ
    let ρ' : ℝ := min ρ r₀
    have hρ'_pos : 0 < ρ' := lt_min hρ hr₀
    -- On the compact annulus A := closedBall y r₀ \ ball y ρ', u - φ is strictly below u y - φ y
    let A : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall y r₀ \ Metric.ball y ρ'
    have hA_compact : IsCompact A := hK_compact.diff isOpen_ball
    by_cases hA_empty : A = ∅
    · filter_upwards [hxSeq_prop] with k hk
      by_contra hge
      push Not at hge
      have hmemA : xSeq k ∈ A := ⟨hk.1.2, by
        simp only [Metric.mem_ball, not_lt]
        exact le_trans (min_le_left ρ r₀) hge⟩
      rw [hA_empty] at hmemA
      exact hmemA
    · have hA_ne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hA_empty
      have hdiff_cont : ContinuousOn (fun x => u x - φ x) A :=
        (hu.mono (sdiff_subset.trans hball)).sub (hφ.mono (sdiff_subset.trans hball))
      obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hA_compact.exists_isMaxOn hA_ne hdiff_cont
      have hz₀_ne : z₀ ≠ y := by
        intro heq
        have : z₀ ∈ Metric.ball y ρ' := by rw [heq]; exact mem_ball_self hρ'_pos
        exact hz₀_mem.2 this
      have hgap_pos : 0 < (u y - φ y) - (u z₀ - φ z₀) :=
        sub_pos.mpr (hstrict z₀ hz₀_mem.1 hz₀_ne)
      let η : ℝ := ((u y - φ y) - (u z₀ - φ z₀)) / 3
      have hη_pos : 0 < η := by positivity
      -- By continuity of u - φ at y, pick r₁ > 0 so |(u x - φ x) - (u y - φ y)| < η on ball y r₁
      have hcont_at : ContinuousAt (fun x => u x - φ x) y :=
        ((hu.sub hφ).continuousAt (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr₀))
          (ball_subset_closedBall.trans hball)))
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hcont_at η hη_pos
      have hδ_r₁ : ∀ᶠ k in atTop, δ k < r₁ := hδ.eventually (Iio_mem_nhds hr₁_pos)
      have hgrid := eventually_abs_sub_lt_on_grid hU hδ hπ hπ_onto hu hloc_unif hball hη_pos
      filter_upwards [hxSeq_prop, hπy_mem, hδ_r₁, hgrid] with k hk hπy hδ1 hgrid_k
      by_contra hge
      push Not at hge
      have hx_in_A : xSeq k ∈ A := ⟨hk.1.2, by
        simp only [Metric.mem_ball, not_lt]
        exact le_trans (min_le_left ρ r₀) hge⟩
      -- Upper bound on uSeq k (xSeq k) - φ (xSeq k)
      have hx_close : |uSeq k (xSeq k) - u (xSeq k)| < η := hgrid_k (xSeq k) hk.1
      have hx_le_z0 : u (xSeq k) - φ (xSeq k) ≤ u z₀ - φ z₀ := hz₀_max hx_in_A
      -- Lower bound on uSeq k (π k y) - φ (π k y)
      have hπy_dist : dist (π k y) y < r₁ := lt_trans (hπ k y hy_mem).2 hδ1
      have hπy_cont : |(u (π k y) - φ (π k y)) - (u y - φ y)| < η := by
        have h := hr₁ hπy_dist
        rwa [Real.dist_eq] at h
      have hπy_unif : |uSeq k (π k y) - u (π k y)| < η := hgrid_k (π k y) hπy
      have hmax_le : uSeq k (π k y) - φ (π k y) ≤ uSeq k (xSeq k) - φ (xSeq k) :=
        hk.2 (π k y) hπy
      rw [abs_lt] at hx_close hπy_cont hπy_unif
      dsimp only [η] at hx_close hπy_cont hπy_unif
      linarith
  -- Show uSeq k (xSeq k) - φ (xSeq k) → u y - φ y
  have hval_tend : Tendsto (fun k => uSeq k (xSeq k) - φ (xSeq k)) atTop (𝓝 (u y - φ y)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont_at : ContinuousAt (fun x => u x - φ x) y :=
      (hu.sub hφ).continuousAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr₀))
          (ball_subset_closedBall.trans hball))
    have hcont_ev : ∀ᶠ k in atTop, |(u (xSeq k) - φ (xSeq k)) - (u y - φ y)| < ε / 2 := by
      have h := (Metric.tendsto_nhds.mp (hcont_at.tendsto.comp hxSeq_tend)) (ε / 2) (by linarith)
      filter_upwards [h] with k hk
      rwa [Real.dist_eq] at hk
    have hgrid := eventually_abs_sub_lt_on_grid hU hδ hπ hπ_onto hu hloc_unif hball
      (half_pos hε)
    filter_upwards [hxSeq_prop, hcont_ev, hgrid] with k hk hck huk
    have hu_close : |uSeq k (xSeq k) - u (xSeq k)| < ε / 2 := huk (xSeq k) hk.1
    rw [Real.dist_eq]
    have htri : (uSeq k (xSeq k) - φ (xSeq k)) - (u y - φ y) =
        (uSeq k (xSeq k) - u (xSeq k)) + ((u (xSeq k) - φ (xSeq k)) - (u y - φ y)) := by ring
    rw [htri]
    calc |(uSeq k (xSeq k) - u (xSeq k)) + ((u (xSeq k) - φ (xSeq k)) - (u y - φ y))|
        ≤ |uSeq k (xSeq k) - u (xSeq k)| + |(u (xSeq k) - φ (xSeq k)) - (u y - φ y)| :=
          abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hu_close hck
      _ = ε := by ring
  exact ⟨xSeq, hxSeq_prop, hxSeq_tend, hval_tend⟩

/-! ### Theorem 3.16: Convergence of monotone, local, consistent schemes -/

private lemma hasFDerivAt_norm_sub_sq_euclid {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ‖x - y‖ ^ 2)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y := by
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => x - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).sub_const y
  have hsq := hsub.norm_sq
  exact hsq.congr_fderiv (by ext v; simp)

/-- **Theorem 3.16** (`thm:monotone approximation`, Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter3-HJ.tex`, lines 861–890):

If `(X_k, M_k)` is a locally finite, dense, local, monotone, and consistent approximation scheme
for `F(x, u, Du) = 0` in an open set `U ⊆ ℝⁿ`, `u_k` solves `M_k u_k = 0` on `X_k ∩ U`, and
`u_k ∘ π_k` converges locally uniformly in `U` to a continuous function `u`, then `u` is a static
viscosity solution of `F(x, u, Du) = 0` in `U`. The maps `π_k` are also assumed to reach every
point of `X_k ∩ U` (`hπ_onto`), which the book's proof uses without stating it. -/
theorem monotoneScheme_limit_isStaticViscositySolution {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {M : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hfin : ∀ k, IsLocallyFiniteSet (X k))
    (hloc : IsLocalScheme U X M)
    (hmono : IsMonotoneScheme U X M)
    (hcons : IsConsistentScheme U F X M)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hπ : ∀ k, ∀ x ∈ U, π k x ∈ X k ∩ U ∧ dist (π k x) x < δ k)
    (hπ_onto : ∀ k, ∀ z ∈ X k ∩ U, ∃ x ∈ U, π k x = z)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : ∀ k, ∀ x ∈ X k ∩ U, M k (uSeq k) x = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    (hloc_unif : ∀ K ⊆ U, IsCompact K →
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |uSeq k (π k x) - u x| < ε) :
    PDEBase.HamiltonJacobi.IsStaticViscositySolution U F u := by
  classical
  obtain ⟨ε, hε_pos, hε_tend, hloc_eq⟩ := hloc
  rw [PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_of_isOpen hU]
  constructor
  · -- Viscosity subsolution
    intro y hy p hp
    obtain ⟨φ₀, hφ₀_c1, hφ₀_grad, hφ₀_max⟩ :=
      (PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax hU hu hy p).mp hp
    -- Perturb φ₀ by ‖x - y‖² so u - φ has a strict local maximum at y with φ y = u y
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => φ₀ x + (u y - φ₀ y) + ‖x - y‖ ^ 2
    have hφ_c1 : ContDiff ℝ 1 φ :=
      (hφ₀_c1.add contDiff_const).add
        (((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_id.sub contDiff_const))
    have hφ_y : φ y = u y := by simp [φ]
    have hφ_grad : gradient φ y = p := by
      have hfd₀ : HasFDerivAt φ₀ (innerSL ℝ p) y := by
        have hd := (hφ₀_c1.differentiable one_ne_zero y)
        rw [← hφ₀_grad]
        exact (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt)
      have hfd : HasFDerivAt φ (innerSL ℝ p) y := by
        have h := (hfd₀.add_const (u y - φ₀ y)).add (hasFDerivAt_norm_sub_sq_euclid y)
        exact h.congr_fderiv (add_zero _)
      exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
    -- Extract a closed ball closedBall y r₀ ⊆ U on which u - φ has a strict maximum at y
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU y hy
    obtain ⟨r₂, hr₂_pos, hr₂_max⟩ := Metric.eventually_nhds_iff.mp hφ₀_max
    let r₀ : ℝ := min (r₁ / 2) (r₂ / 2)
    have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
    have hr₀_lt1 : r₀ < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr₀_lt2 : r₀ < r₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hball_sub : Metric.closedBall y r₀ ⊆ U := fun x hx =>
      hr₁_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hr₀_lt1)
    have hstrict : ∀ x ∈ Metric.closedBall y r₀, x ≠ y → u x - φ x < u y - φ y := by
      intro x hx hxy
      have hdist : dist x y < r₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hr₀_lt2
      have hle := hr₂_max hdist
      have hsq_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
      dsimp only [φ]
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
      linarith
    obtain ⟨xSeq, hxSeq_max, hxSeq_tend, hval_tend⟩ :=
      exists_discrete_localMax_tendsto hU hfin hδ hπ hπ_onto hu hφ_c1.continuous.continuousOn
        hloc_unif hr₀_pos hball_sub hstrict
    -- Ensure a sequence in X k for all k (using π k y when k is small)
    let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
      if xSeq k ∈ X k then xSeq k else π k y
    have hx'_mem : ∀ k, x' k ∈ X k := by
      intro k; dsimp only [x']
      split_ifs with h
      · exact h
      · exact (hπ k y hy).1.1
    have hx'_eq : ∀ᶠ k in atTop, x' k = xSeq k := by
      filter_upwards [hxSeq_max] with k hk
      simp [x', hk.1.1]
    have hx'_tend : Tendsto x' atTop (𝓝 y) := hxSeq_tend.congr' (hx'_eq.mono fun _ h => h.symm)
    let s : ℕ → ℝ := fun k => uSeq k (xSeq k) - φ (xSeq k)
    have hs_tend : Tendsto s atTop (𝓝 0) := by
      simpa [s, hφ_y] using hval_tend
    -- For large k, apply locality and monotonicity on ball (xSeq k) (ε k)
    have hdist_ev : ∀ᶠ k in atTop, dist (xSeq k) y < r₀ / 2 :=
      (Metric.tendsto_nhds.mp hxSeq_tend) (r₀ / 2) (by linarith)
    have hε_ev : ∀ᶠ k in atTop, ε k < r₀ / 2 :=
      hε_tend.eventually (Iio_mem_nhds (by linarith))
    have hMk_le : ∀ᶠ k in atTop, M k (fun z => φ z + s k) (x' k) ≤ 0 := by
      filter_upwards [hxSeq_max, hx'_eq, hdist_ev, hε_ev] with k hk hx'k hdk hεk
      rw [hx'k]
      let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
        if z ∈ Metric.ball (xSeq k) (ε k) then φ z + s k
        else max (φ z + s k) (uSeq k z)
      have hx_in_XU : xSeq k ∈ X k ∩ U := ⟨hk.1.1, hball_sub hk.1.2⟩
      have hloc_w : M k (fun z => φ z + s k) (xSeq k) = M k w (xSeq k) := by
        refine hloc_eq k (fun z => φ z + s k) w (xSeq k) hx_in_XU fun z hz => ?_
        simp only [w, hz.2, ↓reduceIte]
      have hw_touch_eq : w (xSeq k) = uSeq k (xSeq k) := by
        simp only [w, mem_ball_self (hε_pos k), ↓reduceIte, s]
        ring
      have hw_ge : ∀ z ∈ X k, uSeq k z ≤ w z := by
        intro z hz
        dsimp only [w]
        split_ifs with hzb
        · have hz_ball : z ∈ Metric.closedBall y r₀ := by
            rw [Metric.mem_closedBall]
            have h1 : dist z (xSeq k) < ε k := Metric.mem_ball.mp hzb
            calc dist z y ≤ dist z (xSeq k) + dist (xSeq k) y := dist_triangle _ _ _
              _ ≤ r₀ / 2 + r₀ / 2 := by linarith
              _ = r₀ := by ring
          have hmax := hk.2 z ⟨hz, hz_ball⟩
          dsimp only [s]; linarith
        · exact le_max_right _ _
      have hmono_le : M k w (xSeq k) ≤ M k (uSeq k) (xSeq k) :=
        hmono k w (uSeq k) (xSeq k) hx_in_XU hw_touch_eq hw_ge
      rw [hloc_w, ← hsol k (xSeq k) hx_in_XU]
      exact hmono_le
    have hcons_tend := hcons.2 s hs_tend φ hφ_c1.contDiffOn y hy x' hx'_mem hx'_tend
    rw [hφ_y, hφ_grad] at hcons_tend
    exact le_of_tendsto hcons_tend hMk_le
  · -- Viscosity supersolution (symmetric argument)
    intro y hy p hp
    obtain ⟨φ₀, hφ₀_c1, hφ₀_grad, hφ₀_min⟩ :=
      (PDEBase.HamiltonJacobi.mem_frechetSubdiff_iff_exists_contDiff_isLocalMin hU hu hy p).mp hp
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => φ₀ x + (u y - φ₀ y) - ‖x - y‖ ^ 2
    have hφ_c1 : ContDiff ℝ 1 φ :=
      (hφ₀_c1.add contDiff_const).sub
        (((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_id.sub contDiff_const))
    have hφ_y : φ y = u y := by simp [φ]
    have hφ_grad : gradient φ y = p := by
      have hfd₀ : HasFDerivAt φ₀ (innerSL ℝ p) y := by
        have hd := (hφ₀_c1.differentiable one_ne_zero y)
        rw [← hφ₀_grad]
        exact (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt)
      have hfd : HasFDerivAt φ (innerSL ℝ p) y := by
        have h := (hfd₀.add_const (u y - φ₀ y)).sub (hasFDerivAt_norm_sub_sq_euclid y)
        exact h.congr_fderiv (sub_zero _)
      exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU y hy
    obtain ⟨r₂, hr₂_pos, hr₂_min⟩ := Metric.eventually_nhds_iff.mp hφ₀_min
    let r₀ : ℝ := min (r₁ / 2) (r₂ / 2)
    have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
    have hr₀_lt1 : r₀ < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr₀_lt2 : r₀ < r₂ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hball_sub : Metric.closedBall y r₀ ⊆ U := fun x hx =>
      hr₁_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hr₀_lt1)
    -- Apply exists_discrete_localMax_tendsto to (-u) - (-φ)
    have hstrict_neg : ∀ x ∈ Metric.closedBall y r₀, x ≠ y →
        (-u x) - (-φ x) < (-u y) - (-φ y) := by
      intro x hx hxy
      have hdist : dist x y < r₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hr₀_lt2
      have hge := hr₂_min hdist
      have hsq_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
      dsimp only [φ]
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero]
      linarith
    have hloc_unif_neg : ∀ K ⊆ U, IsCompact K →
        ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ K, |(-uSeq k (π k x)) - (-u x)| < ε := by
      intro K hK hKc ε₀ hε₀
      filter_upwards [hloc_unif K hK hKc ε₀ hε₀] with k hk x hx
      have h := hk x hx
      rw [show -uSeq k (π k x) - -u x = -(uSeq k (π k x) - u x) by ring, abs_neg]
      exact h
    obtain ⟨xSeq, hxSeq_min_neg, hxSeq_tend, hval_tend_neg⟩ :=
      exists_discrete_localMax_tendsto (uSeq := fun k x => -uSeq k x)
        (u := fun x => -u x) (φ := fun x => -φ x)
        hU hfin hδ hπ hπ_onto hu.neg hφ_c1.continuous.continuousOn.neg
        hloc_unif_neg hr₀_pos hball_sub hstrict_neg
    let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
      if xSeq k ∈ X k then xSeq k else π k y
    have hx'_mem : ∀ k, x' k ∈ X k := by
      intro k; dsimp only [x']
      split_ifs with h
      · exact h
      · exact (hπ k y hy).1.1
    have hx'_eq : ∀ᶠ k in atTop, x' k = xSeq k := by
      filter_upwards [hxSeq_min_neg] with k hk
      simp [x', hk.1.1]
    have hx'_tend : Tendsto x' atTop (𝓝 y) := hxSeq_tend.congr' (hx'_eq.mono fun _ h => h.symm)
    let s : ℕ → ℝ := fun k => uSeq k (xSeq k) - φ (xSeq k)
    have hs_tend : Tendsto s atTop (𝓝 0) := by
      have hneg := hval_tend_neg.neg
      have heq : (fun k => -(-uSeq k (xSeq k) - -φ (xSeq k))) = s := by
        ext k; dsimp [s]; ring
      rw [heq] at hneg
      simpa [hφ_y] using hneg
    have hdist_ev : ∀ᶠ k in atTop, dist (xSeq k) y < r₀ / 2 :=
      (Metric.tendsto_nhds.mp hxSeq_tend) (r₀ / 2) (by linarith)
    have hε_ev : ∀ᶠ k in atTop, ε k < r₀ / 2 :=
      hε_tend.eventually (Iio_mem_nhds (by linarith))
    have hMk_ge : ∀ᶠ k in atTop, 0 ≤ M k (fun z => φ z + s k) (x' k) := by
      filter_upwards [hxSeq_min_neg, hx'_eq, hdist_ev, hε_ev] with k hk hx'k hdk hεk
      rw [hx'k]
      let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
        if z ∈ Metric.ball (xSeq k) (ε k) then φ z + s k
        else min (φ z + s k) (uSeq k z)
      have hx_in_XU : xSeq k ∈ X k ∩ U := ⟨hk.1.1, hball_sub hk.1.2⟩
      have hloc_w : M k (fun z => φ z + s k) (xSeq k) = M k w (xSeq k) := by
        refine hloc_eq k (fun z => φ z + s k) w (xSeq k) hx_in_XU fun z hz => ?_
        simp only [w, hz.2, ↓reduceIte]
      have hw_touch_eq : uSeq k (xSeq k) = w (xSeq k) := by
        simp only [w, mem_ball_self (hε_pos k), ↓reduceIte, s]
        ring
      have hw_le : ∀ z ∈ X k, w z ≤ uSeq k z := by
        intro z hz
        dsimp only [w]
        split_ifs with hzb
        · have hz_ball : z ∈ Metric.closedBall y r₀ := by
            rw [Metric.mem_closedBall]
            have h1 : dist z (xSeq k) < ε k := Metric.mem_ball.mp hzb
            calc dist z y ≤ dist z (xSeq k) + dist (xSeq k) y := dist_triangle _ _ _
              _ ≤ r₀ / 2 + r₀ / 2 := by linarith
              _ = r₀ := by ring
          have hmin := hk.2 z ⟨hz, hz_ball⟩
          dsimp only [s]; linarith
        · exact min_le_right _ _
      have hmono_le : M k (uSeq k) (xSeq k) ≤ M k w (xSeq k) :=
        hmono k (uSeq k) w (xSeq k) hx_in_XU hw_touch_eq hw_le
      rw [hloc_w, ← hsol k (xSeq k) hx_in_XU]
      exact hmono_le
    have hcons_tend := hcons.2 s hs_tend φ hφ_c1.contDiffOn y hy x' hx'_mem hx'_tend
    rw [hφ_y, hφ_grad] at hcons_tend
    exact ge_of_tendsto hcons_tend hMk_ge

end NumericsBase.Schemes

end
