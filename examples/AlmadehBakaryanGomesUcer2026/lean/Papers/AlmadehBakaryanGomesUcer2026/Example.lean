/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions

/-!
# Stationary smooth example for Ranking Mean-Field Planning Games

This module proves the stationary instance of Example 2.5 (`ex:smooth_construction`, lines 677–808
of `main.tex`) for Almadeh, Bakaryan, Gomes, and Üçer, *Ranking Mean-Field Planning Games*.

For `T = 1`, `H(x, p) = p^2 / 2 + (8 - 3 x) x / 5`, and `m₀(x) = m_T(x) = 8/5 - 6x/5`, we verify
Assumptions 1 and 2 (`HypothesisH` and `HypothesisData`) and show that `φ(t, x) = (8 - 3 x) x / 5`
is a classical solution of the associated problem (`IsClassicalPotential`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace RankingMFPChallenge

/-! ## Step 1: Assumption 1 (`assump:H`) for `exampleH` -/

/-- Assumption 1 (`assump:H`) holds for the quadratic Hamiltonian `exampleH x p = p^2 / 2 + W(x)`
with `DpH x p = p` (Example 2.5, `ex:smooth_construction`, lines 678–689 and 805–808). -/
theorem exampleH_hypothesisH : HypothesisH exampleH (fun _ p => p) where
  contDiffOn_H := by
    have h : ContDiff ℝ 1 (Function.uncurry exampleH) := by
      change ContDiff ℝ 1 (fun z : ℝ × ℝ => z.2 ^ 2 / 2 + (8 - 3 * z.1) * z.1 / 5)
      fun_prop
    exact h.contDiffOn
  hasDerivAt_p := by
    intro x _ p
    have h1 : HasDerivAt (fun q : ℝ => q ^ 2 / 2) ((2 * p ^ 1) / 2) p :=
      (hasDerivAt_pow 2 p).div_const 2
    have h2 : HasDerivAt (fun q : ℝ => q ^ 2 / 2 + (8 - 3 * x) * x / 5)
        ((2 * p ^ 1) / 2) p :=
      h1.add_const _
    unfold exampleH
    convert h2 using 1
    ring
  contDiffOn_DpH := by
    have h : ContDiff ℝ 1 (Function.uncurry (fun (_ : ℝ) (p : ℝ) => p)) := by
      change ContDiff ℝ 1 (fun z : ℝ × ℝ => z.2)
      exact contDiff_snd
    exact h.contDiffOn
  superlinear := by
    intro x _
    let W : ℝ := (8 - 3 * x) * x / 5
    have habs : Tendsto (fun p : ℝ => |p|) (cocompact ℝ) atTop :=
      (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun p => Real.norm_eq_abs p
    have hlow : ∀ᶠ p : ℝ in cocompact ℝ, |p| / 2 - |W| ≤ exampleH x p / |p| := by
      have h1 : ∀ᶠ p : ℝ in cocompact ℝ, (1 : ℝ) ≤ |p| :=
        habs.eventually (eventually_ge_atTop 1)
      filter_upwards [h1] with p hp
      have hp_pos : 0 < |p| := lt_of_lt_of_le zero_lt_one hp
      have hdiv : exampleH x p / |p| = |p| / 2 + W / |p| := by
        simp only [exampleH, W, add_div]
        have hsq : p ^ 2 / 2 / |p| = |p| / 2 := by
          rw [← sq_abs p]
          field_simp [hp_pos.ne']
        rw [hsq]
      rw [hdiv]
      have hW_bound : -|W| ≤ W / |p| := by
        have h1 : -|W| ≤ W := neg_abs_le W
        have h2 : |W| / |p| ≤ |W| := div_le_self (abs_nonneg W) hp
        have h3 : -(|W| / |p|) ≤ W / |p| := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right h1 hp_pos.le
        linarith
      linarith
    have hlim : Tendsto (fun p : ℝ => |p| / 2 - |W|) (cocompact ℝ) atTop := by
      have hhalf : Tendsto (fun p : ℝ => |p| / 2) (cocompact ℝ) atTop :=
        Filter.Tendsto.atTop_div_const (by norm_num) habs
      simpa [sub_eq_add_neg] using hhalf.atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono' _ hlow hlim
  DppH_pos := by
    intro _ _ p
    have h : deriv (fun q : ℝ => q) p = 1 := (hasDerivAt_id p).deriv
    rw [h]
    exact zero_lt_one

/-! ## Step 2: Assumption 2 (`assump:positivity`) for `exampleDensity` -/

/-- The integral of `exampleDensity y = 8/5 - 6/5 * y` from `0` to `x` is `(8 - 3 * x) * x / 5`
(Example 2.5, `ex:smooth_construction`, lines 791–798). -/
theorem exampleDensity_integral (x : ℝ) :
    ∫ y in (0 : ℝ)..x, exampleDensity y = (8 - 3 * x) * x / 5 := by
  let F : ℝ → ℝ := fun y => (8 - 3 * y) * y / 5
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) x, HasDerivAt F (exampleDensity y) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => (8 - 3 * t) * t / 5)
        (((0 - 3 * 1) * y + (8 - 3 * y) * 1) / 5) y :=
      (((hasDerivAt_const y (8 : ℝ)).sub ((hasDerivAt_id y).const_mul 3)).mul
        (hasDerivAt_id y)).div_const 5
    convert h1 using 1
    simp only [exampleDensity]
    ring
  have hint : IntervalIntegrable exampleDensity volume 0 x := by
    have hcont : Continuous exampleDensity := by
      unfold exampleDensity
      fun_prop
    exact hcont.intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

/-- Assumption 2 (`assump:positivity`) holds for `m₀ = m_T = exampleDensity`
(Example 2.5, `ex:smooth_construction`, lines 747–768 and 791–798). -/
theorem exampleDensity_hypothesisData :
    HypothesisData exampleDensity exampleDensity where
  contDiffOn_initial := by
    have h : ContDiff ℝ 1 exampleDensity := by
      unfold exampleDensity
      fun_prop
    exact h.contDiffOn
  contDiffOn_terminal := by
    have h : ContDiff ℝ 1 exampleDensity := by
      unfold exampleDensity
      fun_prop
    exact h.contDiffOn
  initial_pos := by
    intro x hx
    simp only [exampleDensity]
    linarith [hx.1, hx.2]
  terminal_pos := by
    intro x hx
    simp only [exampleDensity]
    linarith [hx.1, hx.2]
  initial_mass := by
    rw [exampleDensity_integral 1]
    norm_num
  terminal_mass := by
    rw [exampleDensity_integral 1]
    norm_num

/-! ## Step 3: Lagrangian and `D_v L` for `exampleH` -/

/-- Exact formula for the Lagrangian of `exampleH`:
`L(x, v) = v^2 / 2 - (8 - 3 * x) * x / 5`
(Example 2.5, `ex:smooth_construction`, lines 717–724). -/
theorem lagrangian_exampleH (x v : ℝ) :
    lagrangian exampleH x v = v ^ 2 / 2 - (8 - 3 * x) * x / 5 := by
  unfold lagrangian
  have hle : ∀ p : ℝ, -(v * p) - exampleH x p ≤ v ^ 2 / 2 - (8 - 3 * x) * x / 5 := by
    intro p
    simp only [exampleH]
    nlinarith [sq_nonneg (p + v)]
  have hbdd : BddAbove (Set.range fun p : ℝ => -(v * p) - exampleH x p) :=
    ⟨v ^ 2 / 2 - (8 - 3 * x) * x / 5, by rintro _ ⟨p, rfl⟩; exact hle p⟩
  refine le_antisymm (ciSup_le hle) ?_
  have hat : -(v * (-v)) - exampleH x (-v) = v ^ 2 / 2 - (8 - 3 * x) * x / 5 := by
    simp only [exampleH]
    ring
  rw [← hat]
  exact le_ciSup hbdd (-v)

/-- Exact formula for `D_v L` of `exampleH`: `DvL exampleH x v = v`
(Example 2.5, `ex:smooth_construction`, lines 725–729). -/
theorem DvL_exampleH (x v : ℝ) : DvL exampleH x v = v := by
  unfold DvL
  have hfun : (fun w => lagrangian exampleH x w) =
      fun w => w ^ 2 / 2 - (8 - 3 * x) * x / 5 :=
    funext fun w => lagrangian_exampleH x w
  rw [hfun]
  have hderiv : HasDerivAt (fun w : ℝ => w ^ 2 / 2 - (8 - 3 * x) * x / 5) v v := by
    have h1 : HasDerivAt (fun w : ℝ => w ^ 2 / 2) ((2 * v ^ 1) / 2) v :=
      (hasDerivAt_pow 2 v).div_const 2
    convert h1.sub (hasDerivAt_const v _) using 1
    ring
  exact hderiv.deriv

/-! ## Step 4: Partial derivatives of `φ(t, x) = (8 - 3 * x) * x / 5` on `Ω̄` -/

/-- The closed rectangle `[0, T] × [0, 1]` has unique derivatives when `0 < T`. -/
theorem uniqueDiffOn_closedRect {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ (closedRect T) :=
  (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc zero_lt_one)

/-- Total Fréchet derivative of `φ(t, x) = (8 - 3 * x) * x / 5`. -/
private theorem hasFDerivAt_examplePhi (z : SpaceTime) :
    HasFDerivAt (fun w : SpaceTime => (8 - 3 * w.2) * w.2 / 5)
      (((8 - 6 * z.2) / 5) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 : HasDerivAt (fun y : ℝ => (8 - 3 * y) * y / 5) ((8 - 6 * z.2) / 5) z.2 := by
    have h := (((hasDerivAt_const z.2 (8 : ℝ)).fun_sub
      ((hasDerivAt_id' z.2).const_mul 3)).fun_mul (hasDerivAt_id' z.2)).div_const 5
    convert h using 1
    ring
  exact h1.comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))

/-- Time derivative `φ_t = 0` on the closed rectangle `[0, 1] × [0, 1]`
(Example 2.5, `ex:smooth_construction`, lines 791–800). -/
theorem partialT_examplePhi {z : SpaceTime} (hz : z ∈ closedRect 1) :
    partialT 1 (fun w => (8 - 3 * w.2) * w.2 / 5) z = 0 := by
  unfold partialT
  rw [(hasFDerivAt_examplePhi z).hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_closedRect zero_lt_one z hz)]
  simp

/-- Space derivative `φ_x = (8 - 6 * x) / 5` on the closed rectangle `[0, 1] × [0, 1]`
(Example 2.5, `ex:smooth_construction`, lines 791–798). -/
theorem partialX_examplePhi {z : SpaceTime} (hz : z ∈ closedRect 1) :
    partialX 1 (fun w => (8 - 3 * w.2) * w.2 / 5) z = (8 - 6 * z.2) / 5 := by
  unfold partialX
  rw [(hasFDerivAt_examplePhi z).hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_closedRect zero_lt_one z hz)]
  simp

/-! ## Step 5: Fluxes `F_j` and `F_m` along `φ` and the associated equation -/

/-- `FjAlong 1 exampleH φ = 0` on `[0, 1] × [0, 1]`
(Example 2.5, `ex:smooth_construction`, lines 726–730 and 791–804). -/
theorem FjAlong_examplePhi {z : SpaceTime} (hz : z ∈ closedRect 1) :
    FjAlong 1 exampleH (fun w => (8 - 3 * w.2) * w.2 / 5) z = 0 := by
  unfold FjAlong Fj
  rw [partialT_examplePhi hz, neg_zero, zero_div, DvL_exampleH]

/-- `FmAlong 1 exampleH φ z = -((8 - 3 * z.2) * z.2 / 5)` on `[0, 1] × [0, 1]`
(Example 2.5, `ex:smooth_construction`, lines 726–730 and 791–804). -/
theorem FmAlong_examplePhi {z : SpaceTime} (hz : z ∈ closedRect 1) :
    FmAlong 1 exampleH (fun w => (8 - 3 * w.2) * w.2 / 5) z =
      -((8 - 3 * z.2) * z.2 / 5) := by
  unfold FmAlong Fm
  rw [partialT_examplePhi hz, neg_zero, zero_div, DvL_exampleH, lagrangian_exampleH]
  ring

/-! ## Step 6: Reference potential `φ⁰` and boundary condition -/

/-- The reference potential `phi0 1 exampleDensity exampleDensity` equals
`(8 - 3 * x) * x / 5` everywhere (Example 2.5, `ex:smooth_construction`, lines 747–770). -/
theorem phi0_exampleDensity (z : SpaceTime) :
    phi0 1 exampleDensity exampleDensity z = (8 - 3 * z.2) * z.2 / 5 := by
  unfold phi0
  rw [exampleDensity_integral z.2]
  ring

/-! ## Step 7: Classical potential verification and main theorem -/

/-- `φ(t, x) = (8 - 3 * x) * x / 5` is a classical solution of the associated problem
with `T = 1`, `exampleH`, and `m₀ = m_T = exampleDensity`
(Example 2.5, `ex:smooth_construction`, lines 731–808). -/
theorem examplePhi_isClassicalPotential :
    IsClassicalPotential 1 exampleH exampleDensity exampleDensity
      (fun z => (8 - 3 * z.2) * z.2 / 5) where
  contDiffOn := by
    have h : ContDiff ℝ 2 (fun z : SpaceTime => (8 - 3 * z.2) * z.2 / 5) := by
      fun_prop
    exact h.contDiffOn
  partialX_pos := by
    intro z hz
    rw [partialX_examplePhi hz]
    linarith [hz.2.1, hz.2.2]
  equation := by
    intro z hz
    have hz_cl : z ∈ closedRect 1 :=
      ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    refine ⟨0, -(8 - 6 * z.2) / 5, ?_, ?_, ?_⟩
    · have hcongr : (fun s : ℝ => FjAlong 1 exampleH (fun w => (8 - 3 * w.2) * w.2 / 5) (s, z.2))
          =ᶠ[𝓝 z.1] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz.1] with s hs
        exact FjAlong_examplePhi ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self hz.2⟩
      exact (hasDerivAt_const z.1 (0 : ℝ)).congr_of_eventuallyEq hcongr
    · have hcongr : (fun y : ℝ => FmAlong 1 exampleH (fun w => (8 - 3 * w.2) * w.2 / 5) (z.1, y))
          =ᶠ[𝓝 z.2] fun y => -((8 - 3 * y) * y / 5) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz.2] with y hy
        exact FmAlong_examplePhi ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hy⟩
      have hderiv : HasDerivAt (fun y : ℝ => -((8 - 3 * y) * y / 5))
          (-(8 - 6 * z.2) / 5) z.2 := by
        have h1 : HasDerivAt (fun y : ℝ => (8 - 3 * y) * y / 5) ((8 - 6 * z.2) / 5) z.2 := by
          have h := (((hasDerivAt_const z.2 (8 : ℝ)).fun_sub
            ((hasDerivAt_id' z.2).const_mul 3)).fun_mul (hasDerivAt_id' z.2)).div_const 5
          convert h using 1
          ring
        convert h1.neg using 1
        ring
      exact hderiv.congr_of_eventuallyEq hcongr
    · rw [partialX_examplePhi hz_cl]
      ring
  boundary := by
    intro z _
    exact (phi0_exampleDensity z).symm

/-- Paper Example 2.5 (`ex:smooth_construction`, lines 677–808), its stationary instance,
with `T = 1`: for `H(x, p) = p²/2 + (8 - 3x)x/5` and `m₀ = m_T = 8/5 - 6x/5`, Assumptions 1
and 2 hold and `φ(t, x) = (8 - 3x)x/5` is a classical solution of the associated problem. -/
theorem example_stationary :
    HypothesisH exampleH (fun _ p => p) ∧ HypothesisData exampleDensity exampleDensity ∧
      IsClassicalPotential 1 exampleH exampleDensity exampleDensity
        (fun z => (8 - 3 * z.2) * z.2 / 5) :=
  ⟨exampleH_hypothesisH, exampleDensity_hypothesisData, examplePhi_isClassicalPotential⟩

/-- Target alias matching `RankingMFPChallenge.Theorems.example_stationary` in `MainTheorems.lean`
(Example 2.5, `ex:smooth_construction`, lines 677–808). -/
theorem Theorems.example_stationary :
    HypothesisH exampleH (fun _ p => p) ∧ HypothesisData exampleDensity exampleDensity ∧
      IsClassicalPotential 1 exampleH exampleDensity exampleDensity
        (fun z => (8 - 3 * z.2) * z.2 / 5) :=
  RankingMFPChallenge.example_stationary

end RankingMFPChallenge
end
