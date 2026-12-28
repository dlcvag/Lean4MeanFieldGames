/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity
import PDEBase.HamiltonJacobi.ViscosityOpen

/-!
# Supremum of Viscosity Subsolutions

This file formalizes the time-dependent counterpart of Lemma 1.29
(`inf of subsolution is subsolution`, `chapter1-HJ.tex`, lines 1458–1467; proof lines 1476–1499)
of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*: the pointwise supremum of
a nonempty family of continuous viscosity subsolutions on `I × ℝ^d` (`I` open), when finite
(pointwise bounded above) and continuous, is again a viscosity subsolution.

## Main declarations

* `PDEBase.HamiltonJacobi.isViscositySubsolution_iSup`: indexed-family version (Tran Lemma 1.29).
* `PDEBase.HamiltonJacobi.isViscositySubsolution_sSup`: set-family corollary for Perron's method.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Supremum of viscosity subsolutions** (time-dependent counterpart of Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, Lemma 1.29, label `inf of subsolution is subsolution`,
`chapter1-HJ.tex`, lines 1458–1467; proof lines 1476–1499):

Let `I ⊆ ℝ` be open, let `H(t, x, p)` be continuous on `I × ℝ^d × (ℝ^d →L[ℝ] ℝ)`, and let
`{f i}_{i ∈ ι}` (`ι` nonempty) be a family of continuous viscosity subsolutions of
`∂_t u + H(t, x, D_x u) = 0` on `I × ℝ^d`. If `u(z) = ⨆ i, f i z` is pointwise bounded above and
continuous on `I × ℝ^d`, then `u` is a viscosity subsolution on `I × ℝ^d`.

Follows Tran's proof step by step: perturb a `C¹` test function `φ` by
`(t - t₀)² + ‖x - x₀‖²`, choose `i_k` with `u(z₀) - f(i_k)(z₀) < 1 / (k + 1)`, maximize
`f(i_k) - ψ` over a compact ball `closedBall z₀ r`, obtain `dist z_k z₀ → 0`, apply the
subsolution test for `f(i_k)` at `z_k`, and let `k → ∞`. -/
theorem isViscositySubsolution_iSup {d : ℕ} {ι : Type*} [Nonempty ι]
    {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {f : ι → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (I ×ˢ Set.univ))
    (hf_sub : ∀ i, IsViscositySubsolution I H (f i))
    (hbdd : ∀ z ∈ I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      BddAbove (Set.range fun i => f i z))
    (_hu_cont : ContinuousOn (fun z => ⨆ i, f i z) (I ×ˢ Set.univ)) :
    IsViscositySubsolution I H (fun z => ⨆ i, f i z) := by
  intro φ hφ t₀ ht₀ x₀ hmax
  replace hmax := (isLocalMaxOn_prod_univ_iff hI ht₀ x₀).mp hmax
  let u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => ⨆ i, f i z
  let z₀ : ℝ × EuclideanSpace ℝ (Fin d) := (t₀, x₀)
  -- Choose r > 0 so K = closedBall z₀ r ⊆ I ×ˢ univ and u - φ ≤ u z₀ - φ z₀ on K
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hmax
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Metric.closedBall z₀ r
  have hK_comp : IsCompact K := isCompact_closedBall z₀ r
  have hK_sub_I : K ⊆ I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
    intro z hz
    refine ⟨hr₁_sub ?_, trivial⟩
    rw [Metric.mem_ball]
    have h1 : dist z.1 t₀ ≤ dist z z₀ := le_max_left _ _
    have h2 : r < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
    exact lt_of_le_of_lt (le_trans h1 (Metric.mem_closedBall.mp hz)) h2
  have hK_max : ∀ z ∈ K, u z - φ z ≤ u z₀ - φ z₀ := fun z hz =>
    hr₂ (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos)))
  -- Perturb φ to ψ(t, x) = φ(t, x) + (t - t₀)² + ‖x - x₀‖²
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => φ z + (z.1 - t₀) ^ 2 + ‖z.2 - x₀‖ ^ 2
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (hφ.add ((contDiff_fst.sub contDiff_const).pow 2)).add
      (((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_snd.sub contDiff_const))
  have hfd_ψ : fderiv ℝ ψ z₀ = fderiv ℝ φ z₀ := by
    have hfd_φ : HasFDerivAt φ (fderiv ℝ φ z₀) z₀ :=
      (hφ.differentiable one_ne_zero z₀).hasFDerivAt
    have hd1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1 - t₀) ^ 2)
        (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) z₀ := by
      have hsub1 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.1 - t₀)
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) z₀ :=
        hasFDerivAt_fst.sub_const t₀
      simpa [z₀, sub_self] using hsub1.pow 2
    have hd2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖z.2 - x₀‖ ^ 2)
        (0 : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) z₀ := by
      have hsub2 : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin d) => z.2 - x₀)
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) z₀ :=
        hasFDerivAt_snd.sub_const x₀
      simpa [z₀, sub_self] using hsub2.norm_sq
    simpa using ((hfd_φ.fun_add hd1).fun_add hd2).fderiv
  have hz₀_I : z₀ ∈ I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := ⟨ht₀, trivial⟩
  have hz₀_K : z₀ ∈ K := Metric.mem_closedBall_self hr_pos.le
  -- Choose i k with u z₀ - 1 / (k + 1) < f (i k) z₀
  have hseq : ∀ k : ℕ, ∃ i : ι, u z₀ - 1 / ((k : ℝ) + 1) < f i z₀ := fun k => by
    have hlt : u z₀ - 1 / ((k : ℝ) + 1) < u z₀ := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    exact exists_lt_of_lt_ciSup hlt
  choose idx hidx using hseq
  -- Maximize f (idx k) - ψ on K for each k
  have hmax_k : ∀ k : ℕ, ∃ z ∈ K, ∀ y ∈ K, f (idx k) y - ψ y ≤ f (idx k) z - ψ z := fun k =>
    hK_comp.exists_isMaxOn ⟨z₀, hz₀_K⟩
      (((hf_cont (idx k)).mono hK_sub_I).sub hψ_cd.continuous.continuousOn)
  choose z hz_K hz_max using hmax_k
  -- Bound (z k.1 - t₀)² + ‖z k.2 - x₀‖² ≤ 1 / (k + 1)
  have hquad_le : ∀ k : ℕ, ((z k).1 - t₀) ^ 2 + ‖(z k).2 - x₀‖ ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have h1 : f (idx k) z₀ - ψ z₀ ≤ f (idx k) (z k) - ψ (z k) := hz_max k z₀ hz₀_K
    have h2 : f (idx k) (z k) ≤ u (z k) := le_ciSup (hbdd (z k) (hK_sub_I (hz_K k))) (idx k)
    have h3 : u (z k) - φ (z k) ≤ u z₀ - φ z₀ := hK_max (z k) (hz_K k)
    have h4 : u z₀ - 1 / ((k : ℝ) + 1) < f (idx k) z₀ := hidx k
    have hψ₀ : ψ z₀ = φ z₀ := by simp [ψ, z₀]
    dsimp only [ψ] at h1
    linarith
  -- Deduce z k → z₀
  have hz_tend : Tendsto z atTop (𝓝 z₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sq_pos_of_pos hδ)
    refine ⟨N, fun k hk => ?_⟩
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hk 1
    have hq : ((z k).1 - t₀) ^ 2 + ‖(z k).2 - x₀‖ ^ 2 < δ ^ 2 :=
      lt_of_le_of_lt (le_trans (hquad_le k) hle) hN
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
    constructor
    · have h1 : ((z k).1 - t₀) ^ 2 < δ ^ 2 := by nlinarith [sq_nonneg ‖(z k).2 - x₀‖]
      nlinarith [abs_nonneg ((z k).1 - t₀), sq_abs ((z k).1 - t₀)]
    · have h2 : ‖(z k).2 - x₀‖ ^ 2 < δ ^ 2 := by nlinarith [sq_nonneg ((z k).1 - t₀)]
      nlinarith [norm_nonneg ((z k).2 - x₀)]
  -- For large k, z k ∈ ball z₀ r, so z k is an interior local max of f (idx k) - ψ
  have hz_ball : ∀ᶠ k in atTop, z k ∈ Metric.ball z₀ r :=
    hz_tend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
  let inrCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hineq : ∀ᶠ k in atTop,
      fderiv ℝ ψ (z k) (1, 0) + H (z k).1 (z k).2 ((fderiv ℝ ψ (z k)).comp inrCLM) ≤ 0 := by
    filter_upwards [hz_ball] with k hk
    have hloc : IsLocalMax (fun y => f (idx k) y - ψ y) (z k) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hk) fun y hy =>
        hz_max k y (Metric.ball_subset_closedBall hy)
    exact hf_sub (idx k) ψ hψ_cd (z k).1 (hK_sub_I (hz_K k)).1 (z k).2 (hloc.isLocalMaxOn _)
  -- Pass to the limit k → ∞
  have hfd_tend : Tendsto (fun k => fderiv ℝ ψ (z k)) atTop (𝓝 (fderiv ℝ ψ z₀)) :=
    (hψ_cd.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp hz_tend
  have htime_tend : Tendsto (fun k => fderiv ℝ ψ (z k) (1, 0)) atTop
      (𝓝 (fderiv ℝ ψ z₀ (1, 0))) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.tendsto _
      |>.comp hfd_tend
  have hspace_tend : Tendsto (fun k => (fderiv ℝ ψ (z k)).comp inrCLM) atTop
      (𝓝 ((fderiv ℝ ψ z₀).comp inrCLM)) := by
    have hcomp_cont : Continuous (fun L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ =>
        L.comp inrCLM) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip inrCLM |>.continuous
    exact hcomp_cont.continuousAt.tendsto.comp hfd_tend
  have hq_tend : Tendsto (fun k => ((z k).1, (z k).2, (fderiv ℝ ψ (z k)).comp inrCLM)) atTop
      (𝓝 (t₀, x₀, (fderiv ℝ ψ z₀).comp inrCLM)) :=
    (continuous_fst.continuousAt.tendsto.comp hz_tend).prodMk_nhds
      ((continuous_snd.continuousAt.tendsto.comp hz_tend).prodMk_nhds hspace_tend)
  have hH_at : ContinuousAt
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2) (t₀, x₀, (fderiv ℝ ψ z₀).comp inrCLM) :=
    hH_cont.continuousAt ((hI.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨ht₀, trivial, trivial⟩)
  have hsum_tend : Tendsto
      (fun k => fderiv ℝ ψ (z k) (1, 0) + H (z k).1 (z k).2 ((fderiv ℝ ψ (z k)).comp inrCLM))
      atTop (𝓝 (fderiv ℝ ψ z₀ (1, 0) + H t₀ x₀ ((fderiv ℝ ψ z₀).comp inrCLM))) :=
    htime_tend.add (hH_at.tendsto.comp hq_tend)
  have hlim := le_of_tendsto hsum_tend hineq
  simpa only [hfd_ψ, z₀, inrCLM] using hlim

/-- **Supremum of a set of viscosity subsolutions** (set-family form of
`isViscositySubsolution_iSup`, for Tran Lemma 1.29 and Theorem 1.34). -/
theorem isViscositySubsolution_sSup {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {F : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ)} (hF_ne : F.Nonempty)
    (hF_cont : ∀ v ∈ F, ContinuousOn v (I ×ˢ Set.univ))
    (hF_sub : ∀ v ∈ F, IsViscositySubsolution I H v)
    (hbdd : ∀ z ∈ I ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      BddAbove {r : ℝ | ∃ v ∈ F, v z = r})
    (hu_cont : ContinuousOn (fun z => sSup {r : ℝ | ∃ v ∈ F, v z = r}) (I ×ˢ Set.univ)) :
    IsViscositySubsolution I H (fun z => sSup {r : ℝ | ∃ v ∈ F, v z = r}) := by
  have : Nonempty F := hF_ne.to_subtype
  have hrange : ∀ z, Set.range (fun v : F => v.1 z) = {r : ℝ | ∃ v ∈ F, v z = r} := fun z => by
    ext r
    simp
  have heq : (fun z => ⨆ v : F, v.1 z) = fun z => sSup {r : ℝ | ∃ v ∈ F, v z = r} := by
    ext z
    rw [iSup, hrange z]
  rw [← heq] at hu_cont ⊢
  exact isViscositySubsolution_iSup hI hH_cont
    (fun v => hF_cont v.1 v.2)
    (fun v => hF_sub v.1 v.2)
    (fun z hz => by rw [hrange z]; exact hbdd z hz)
    hu_cont

end PDEBase.HamiltonJacobi
