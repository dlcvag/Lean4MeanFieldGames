/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.StaticViscosity
import PDEBase.HamiltonJacobi.StaticViscosityTest
import PDEBase.HamiltonJacobi.StaticSupremum
import PDEBase.HamiltonJacobi.PerronStatic

/-!
# The local Perron bump

The local step of the Perron method in Tran's proof of Proposition 7.33 (`chapter-weakkam.tex`,
lines 1531–1563): if `u` is a continuous viscosity subsolution of `H(x, Du) = c` on `ℝⁿ` and a
`C¹` function `φ` touches `u` strictly from below at `x₀` with `H(x₀, Dφ(x₀)) < c`, then
`u + g`, with `g ≥ 0` a continuous bump supported in a small ball around `x₀`, is again a
subsolution, equal to `φ + e` near `x₀` for some `e > 0`, and strict there.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **The local Perron bump** (Tran, proof of Proposition 7.33, `chapter-weakkam.tex`, lines
1531–1563). Let `u` be a continuous static viscosity subsolution of `H(x, Du) = c` on `ℝⁿ`,
`φ` a `C¹` function touching `u` strictly from below at `x₀`, and `H(x₀, Dφ(x₀)) < c`. For each
`r₀ > 0` there are `r ≤ r₀`, `e > 0`, `0 < ρ ≤ r`, `η > 0` and a continuous `g ≥ 0`, vanishing
outside `B(x₀, r)`, such that `u + g` is a subsolution, `u + g = φ + (u(x₀) - φ(x₀)) + e` on
`B(x₀, ρ)`, and `H(z, Dφ(z)) ≤ c - η` there. -/
theorem exists_perron_bump {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH_cont : Continuous (Function.uncurry H)) {c : ℝ} {u : Eu n → ℝ}
    (hu_cont : Continuous u)
    (hu_sub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) u)
    {x₀ : Eu n} {φ₀ : Eu n → ℝ} (hφ₀ : ContDiff ℝ 1 φ₀)
    (hlt : H x₀ (gradient φ₀ x₀) < c)
    (hstrict : ∀ᶠ z in 𝓝[≠] x₀, u x₀ - φ₀ x₀ < u z - φ₀ z) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (r e ρ η : ℝ) (g : Eu n → ℝ), 0 < r ∧ r ≤ r₀ ∧ 0 < e ∧ 0 < ρ ∧ ρ ≤ r ∧ 0 < η ∧
      Continuous g ∧ (∀ z, 0 ≤ g z) ∧ (∀ z, r ≤ dist z x₀ → g z = 0) ∧
      IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) (fun z => u z + g z) ∧
      (∀ z ∈ ball x₀ ρ, u z + g z = φ₀ z + (u x₀ - φ₀ x₀) + e) ∧
      (∀ z ∈ ball x₀ ρ, H z (gradient φ₀ z) ≤ c - η) := by
  classical
  -- Shift `φ₀` so that `φ x₀ = u x₀` and `φ < u` near `x₀`, away from `x₀`
  let φ : Eu n → ℝ := fun z => φ₀ z + (u x₀ - φ₀ x₀)
  have hφ_cd : ContDiff ℝ 1 φ := hφ₀.add contDiff_const
  have hφ_x₀ : φ x₀ = u x₀ := by simp [φ]
  have hφ_grad : ∀ z, gradient φ z = gradient φ₀ z := fun z => by
    have hfd : fderiv ℝ φ z = fderiv ℝ φ₀ z := by simp [φ]
    simp [gradient, hfd]
  have hφ_neg : H x₀ (gradient φ x₀) < c := by rw [hφ_grad x₀]; exact hlt
  have hφ_strict : ∀ᶠ z in 𝓝[≠] x₀, φ z < u z := by
    filter_upwards [hstrict] with z hz
    dsimp only [φ]
    linarith
  rw [eventually_nhdsWithin_iff] at hφ_strict
  obtain ⟨r₁', hr₁'_pos, hr₁'⟩ := Metric.eventually_nhds_iff.mp hφ_strict
  let η : ℝ := c - H x₀ (gradient φ x₀)
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hgrad_cont : Continuous (gradient φ) := by
    have hfd : Continuous (fderiv ℝ φ) := hφ_cd.continuous_fderiv one_ne_zero
    exact (InnerProductSpace.toDual ℝ (Eu n)).symm.continuous.comp hfd
  have hpde_cont : Continuous (fun z => H z (gradient φ z)) :=
    hH_cont.comp (continuous_id.prodMk hgrad_cont)
  have h_ev : ∀ᶠ z in 𝓝 x₀, H z (gradient φ z) < c - η / 2 :=
    hpde_cont.continuousAt.eventually (Iio_mem_nhds (by dsimp [η]; linarith))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp h_ev
  let r : ℝ := min (min (r₁' / 2) (r₁ / 2)) r₀
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hr₁'_pos) (half_pos hr₁_pos)) hr₀
  have hr_le : r ≤ r₀ := min_le_right _ _
  have hcb_lt_r₀ : ∀ z ∈ closedBall x₀ r, dist z x₀ < r₁' := fun z hz =>
    lt_of_le_of_lt (mem_closedBall.mp hz) (lt_of_le_of_lt ((min_le_left _ _).trans
      (min_le_left _ _)) (half_lt_self hr₁'_pos))
  have hcb_lt_r₁ : ∀ z ∈ closedBall x₀ r, dist z x₀ < r₁ := fun z hz =>
    lt_of_le_of_lt (mem_closedBall.mp hz) (lt_of_le_of_lt ((min_le_left _ _).trans
      (min_le_right _ _)) (half_lt_self hr₁_pos))
  -- Positive gap on the sphere (vacuous when `n = 0`)
  obtain ⟨δ_S, hδ_S_pos, hδ_S⟩ : ∃ δ_S > 0, ∀ z ∈ sphere x₀ r, φ z + δ_S < u z := by
    by_cases hs : (sphere x₀ r).Nonempty
    · have hcont_diff : ContinuousOn (fun z => u z - φ z) (sphere x₀ r) :=
        (hu_cont.sub hφ_cd.continuous).continuousOn
      obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := (isCompact_sphere x₀ r).exists_isMinOn hs hcont_diff
      have hy₁_ne : y₁ ≠ x₀ := by
        intro heq
        have : dist y₁ x₀ = r := mem_sphere.mp hy₁_mem
        rw [heq, dist_self] at this
        linarith
      have hy₁_pos : 0 < u y₁ - φ y₁ := by
        have := hr₁' (hcb_lt_r₀ y₁ (sphere_subset_closedBall hy₁_mem)) hy₁_ne
        linarith
      refine ⟨(u y₁ - φ y₁) / 2, half_pos hy₁_pos, fun z hz => ?_⟩
      have hle : u y₁ - φ y₁ ≤ u z - φ z := hy₁_min hz
      linarith
    · exact ⟨1, one_pos, fun z hz => False.elim (hs ⟨z, hz⟩)⟩
  let e : ℝ := δ_S / 2
  have he_pos : 0 < e := half_pos hδ_S_pos
  let ubar : Eu n → ℝ := fun z => if z ∈ ball x₀ r then max (u z) (φ z + e) else u z
  have hsphere_lt : ∀ z ∈ sphere x₀ r, φ z + e < u z := fun z hz => by
    have := hδ_S z hz
    dsimp only [e]
    linarith
  -- Local forms of `ubar`
  have hcases : ∀ z, (z ∈ ball x₀ r ∧ ubar =ᶠ[𝓝 z] fun w => max (u w) (φ w + e)) ∨
      ubar =ᶠ[𝓝 z] u := by
    intro z
    by_cases hzb : z ∈ ball x₀ r
    · left
      refine ⟨hzb, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
      simp only [ubar, hw, ↓reduceIte]
    · right
      by_cases hzcb : z ∈ closedBall x₀ r
      · have hzs : z ∈ sphere x₀ r := by
          rw [mem_sphere]
          have h1 : dist z x₀ ≤ r := mem_closedBall.mp hzcb
          have h2 : ¬ dist z x₀ < r := by simpa [mem_ball] using hzb
          linarith
        have hlt_z : φ z + e < u z := hsphere_lt z hzs
        have hcont_sub : Continuous (fun w => u w - (φ w + e)) :=
          hu_cont.sub (hφ_cd.continuous.add continuous_const)
        have hnhds : ∀ᶠ w in 𝓝 z, φ w + e < u w := by
          have := hcont_sub.continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr hlt_z))
          filter_upwards [this] with w hw
          linarith [hw]
        filter_upwards [hnhds] with w hw
        dsimp only [ubar]
        split_ifs
        · exact max_eq_left hw.le
        · rfl
      · have hopen : IsOpen (closedBall x₀ r)ᶜ := isClosed_closedBall.isOpen_compl
        filter_upwards [hopen.mem_nhds hzcb] with w hw
        have hwb : w ∉ ball x₀ r := fun h => hw (ball_subset_closedBall h)
        simp only [ubar, hwb, ↓reduceIte]
  have hubar_cont : Continuous ubar := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases hcases z with ⟨-, h⟩ | h
    · exact ContinuousAt.congr
        ((hu_cont.max (hφ_cd.continuous.add continuous_const)).continuousAt) h.symm
    · exact hu_cont.continuousAt.congr h.symm
  have hubar_sub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) ubar := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro z _ p hp
    rcases hcases z with ⟨hzb, heq⟩ | heq
    · rw [frechetSuperdiff_congr_eventuallyEq heq] at hp
      have hφ_sub : IsStaticViscositySubsolution (ball x₀ r) (fun x _ p => H x p - c)
          (fun w => φ w + e) := by
        refine isStaticViscositySubsolution_of_contDiffOn isOpen_ball
          (hφ_cd.add contDiff_const).contDiffOn fun w hw => ?_
        have hgrad_w : gradient (fun v => φ v + e) w = gradient φ w := by
          have hfd : fderiv ℝ (fun v => φ v + e) w = fderiv ℝ φ w :=
            ((hφ_cd.differentiable one_ne_zero w).hasFDerivAt.add_const e).fderiv
          simp [gradient, hfd]
        rw [hgrad_w]
        have := hr₁ (hcb_lt_r₁ w (ball_subset_closedBall hw))
        linarith
      have hu_sub_ball : IsStaticViscositySubsolution (ball x₀ r) (fun x _ p => H x p - c) u :=
        (isStaticViscositySubsolution_iff_of_isOpen isOpen_ball).2
          fun w _ q hq => (isStaticViscositySubsolution_iff_of_isOpen isOpen_univ).1 hu_sub
            w trivial q hq
      have hmax_sub := isStaticViscositySubsolution_max hu_sub_ball hφ_sub
      exact (isStaticViscositySubsolution_iff_of_isOpen isOpen_ball).1 hmax_sub z hzb p hp
    · rw [frechetSuperdiff_congr_eventuallyEq heq] at hp
      exact (isStaticViscositySubsolution_iff_of_isOpen isOpen_univ).1 hu_sub z trivial p hp
  -- The neighbourhood of `x₀` where `ubar = φ + e`
  have hnear : ∀ᶠ z in 𝓝 x₀, u z < φ z + e := by
    have hc : Continuous (fun z => φ z + e - u z) :=
      (hφ_cd.continuous.add continuous_const).sub hu_cont
    have := hc.continuousAt.eventually (Ioi_mem_nhds (a := (0 : ℝ)) (by
      change 0 < φ x₀ + e - u x₀
      linarith))
    filter_upwards [this] with z hz
    linarith [hz]
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.eventually_nhds_iff.mp hnear
  let ρ : ℝ := min ρ₁ r
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hr_pos
  refine ⟨r, e, ρ, η / 2, fun z => ubar z - u z, hr_pos, hr_le, he_pos, hρ_pos,
    min_le_right _ _, half_pos hη_pos, hubar_cont.sub hu_cont, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp only [ubar]
    split_ifs
    · linarith [le_max_left (u z) (φ z + e)]
    · linarith
  · intro z hz
    have hzb : z ∉ ball x₀ r := by simpa [mem_ball] using hz
    simp only [ubar, hzb, ↓reduceIte, sub_self]
  · simpa only [add_sub_cancel] using hubar_sub
  · intro z hz
    have hzr : z ∈ ball x₀ r := ball_subset_ball (min_le_right _ _) hz
    have hz1 : dist z x₀ < ρ₁ := lt_of_lt_of_le (mem_ball.mp hz) (min_le_left _ _)
    have := hρ₁ hz1
    simp only [ubar, hzr, ↓reduceIte, add_sub_cancel]
    rw [max_eq_right this.le]
  · intro z hz
    have hzr : z ∈ ball x₀ r := ball_subset_ball (min_le_right _ _) hz
    have := hr₁ (hcb_lt_r₁ z (ball_subset_closedBall hzr))
    rw [← hφ_grad z]
    linarith
end PDEBase.HamiltonJacobi

end
