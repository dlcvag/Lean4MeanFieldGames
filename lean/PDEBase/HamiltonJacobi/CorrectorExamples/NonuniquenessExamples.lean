/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Sobolev.IntervalWeakDerivative
import PDEBase.HamiltonJacobi.StaticViscosity
import PDEBase.HamiltonJacobi.CorrectorExamples.OneDimLift
import PDEBase.Spec.HamiltonJacobi.CorrectorExamples

/-!
# Examples 4.42 and 4.43

Second part of `PDEBase.HamiltonJacobi.CorrectorExamples`: the explicit non-uniqueness examples
4.42 (`V(y) = 1 - cos(4πy)`, `p = 0`) and 4.43 (`0 < p < 1`). The potential and the explicit
correctors are defined in `PDEBase.Spec.HamiltonJacobi.CorrectorExamples`.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Domains AnalysisBase.Sobolev
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi
open OneDim

/-! ### Item 2: Example 4.42 (`chapter-periodic.tex`, lines 2773–2822) -/

private lemma correctorPotentialCos_nonneg (y : ℝ) : 0 ≤ correctorPotentialCos y := by
  unfold correctorPotentialCos
  linarith [Real.cos_le_one (4 * Real.pi * y)]

private lemma correctorPotentialCos_periodic_half :
    Function.Periodic correctorPotentialCos (1 / 2) := fun y => by
  unfold correctorPotentialCos
  have h : 4 * Real.pi * (y + 1 / 2) = 4 * Real.pi * y + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi]

private lemma correctorPotentialCos_periodic_one :
    Function.Periodic correctorPotentialCos 1 := fun y => by
  have h := correctorPotentialCos_periodic_half (y + 1 / 2)
  have h2 := correctorPotentialCos_periodic_half y
  have heq : y + 1 / 2 + 1 / 2 = y + 1 := by ring
  rw [heq] at h
  exact h.trans h2

private lemma correctorPotentialCos_neg (y : ℝ) :
    correctorPotentialCos (-y) = correctorPotentialCos y := by
  unfold correctorPotentialCos
  have : 4 * Real.pi * (-y) = -(4 * Real.pi * y) := by ring
  rw [this, Real.cos_neg]

private lemma hasDerivAt_cosPrim (y : ℝ) :
    HasDerivAt cosPrim (correctorPotentialCos y) y := by
  unfold cosPrim correctorPotentialCos
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x => Real.sin (4 * Real.pi * x))
      (Real.cos (4 * Real.pi * y) * (4 * Real.pi)) y := by
    have hmul : HasDerivAt (fun x => 4 * Real.pi * x) (4 * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (4 * Real.pi)
    exact (Real.hasDerivAt_sin (4 * Real.pi * y)).comp y hmul
  have h2 : HasDerivAt (fun x => Real.sin (4 * Real.pi * x) / (4 * Real.pi))
      (Real.cos (4 * Real.pi * y)) y := by
    have hdiv := h1.div_const (4 * Real.pi)
    refine hdiv.congr_deriv ?_
    field_simp [h4pi]
  exact (hasDerivAt_id y).sub h2

private lemma hasDerivAt_cosPrim_sub (c y : ℝ) :
    HasDerivAt (fun z => cosPrim (z - c)) (correctorPotentialCos (y - c)) y := by
  have h := (hasDerivAt_cosPrim (y - c)).comp y ((hasDerivAt_id y).sub_const c)
  simpa [Function.comp_def] using h

private lemma integral_correctorPotentialCos (a b : ℝ) :
    ∫ x in a..b, correctorPotentialCos x = cosPrim b - cosPrim a := by
  have hcont : Continuous correctorPotentialCos :=
    continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_cosPrim x) (hcont.intervalIntegrable a b)

private lemma cosPrim_zero : cosPrim 0 = 0 := by simp [cosPrim]

private lemma cosPrim_half : cosPrim (1 / 2) = 1 / 2 := by
  unfold cosPrim
  have h : 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [h, Real.sin_two_pi, zero_div, sub_zero]

private lemma cosPrim_one : cosPrim 1 = 1 := by
  unfold cosPrim
  have h : 4 * Real.pi * (1 : ℝ) = 0 + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [h, Real.sin_add_int_mul_two_pi, Real.sin_zero, zero_div, sub_zero]

private lemma cosPrim_neg (y : ℝ) : cosPrim (-y) = -cosPrim y := by
  unfold cosPrim
  have h : 4 * Real.pi * (-y) = -(4 * Real.pi * y) := by ring
  rw [h, Real.sin_neg]
  ring

private lemma cosPrim_add_int (y : ℝ) (k : ℤ) : cosPrim (y + k) = cosPrim y + k := by
  unfold cosPrim
  have h : 4 * Real.pi * (y + k) = 4 * Real.pi * y + (2 * k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.sin_add_int_mul_two_pi]
  ring

private lemma correctorEx2V1_periodic : Function.Periodic correctorEx2V1 1 := fun y => by
  unfold correctorEx2V1
  have h : y + 1 + 1 / 2 = (y + 1 / 2) + 1 := by ring
  rw [h, Int.fract_add_one]

private lemma correctorEx2V1_eq_on_Icc (y : ℝ) (hy : y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    correctorEx2V1 y = cosPrim |y| := by
  unfold correctorEx2V1
  rcases hy.2.eq_or_lt with rfl | hlt
  · have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h1, Int.fract_one]
    norm_num
  · have h0 : 0 ≤ y + 1 / 2 := by linarith [hy.1]
    have h1 : y + 1 / 2 < 1 := by linarith
    rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
    ring_nf

private lemma hasDerivAt_correctorEx2V1 (y : ℝ) :
    HasDerivAt correctorEx2V1
      (if 0 ≤ Int.fract (y + 1 / 2) - 1 / 2 then correctorPotentialCos y
       else -correctorPotentialCos y) y := by
  let s := Int.fract (y + 1 / 2) - 1 / 2
  let k : ℤ := ⌊y + 1 / 2⌋
  have hy_eq : y = s + k := by
    dsimp [s, k]; rw [Int.fract]; ring
  have hs_lo : -1 / 2 ≤ s := by dsimp [s]; linarith [Int.fract_nonneg (y + 1 / 2)]
  have hs_hi : s < 1 / 2 := by dsimp [s]; linarith [Int.fract_lt_one (y + 1 / 2)]
  have hshift : ∀ z, correctorEx2V1 z = correctorEx2V1 (z - k) := fun z => by
    have hp := correctorEx2V1_periodic.int_mul k (z - k)
    have h1 : z - (k : ℝ) + (k : ℝ) * 1 = z := by ring
    rw [h1] at hp
    exact hp
  have hV_eq : correctorPotentialCos y = correctorPotentialCos s := by
    rw [hy_eq]
    have hp := correctorPotentialCos_periodic_one.int_mul k s
    simpa [mul_one] using hp
  have hsub_y : y - k = s := by linarith
  by_cases hs0 : 0 < s
  · have hnhds : ∀ᶠ z in 𝓝 y, correctorEx2V1 z = cosPrim (z - k) := by
      have hopen : IsOpen (Set.Ioo ((k : ℝ)) ((k : ℝ) + 1 / 2)) := isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with z hz
      rw [hshift z, correctorEx2V1_eq_on_Icc (z - k) ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        abs_of_pos (by linarith [hz.1])]
    have hd : HasDerivAt (fun z => cosPrim (z - k)) (correctorPotentialCos y) y := by
      have h := hasDerivAt_cosPrim_sub (k : ℝ) y
      rwa [hsub_y, ← hV_eq] at h
    have hd' := hd.congr_of_eventuallyEq hnhds
    have hcond : 0 ≤ Int.fract (y + 1 / 2) - 1 / 2 := hs0.le
    simpa only [hcond, ↓reduceIte] using hd'
  · by_cases hs_neg : s < 0
    · by_cases hs_mid : -1 / 2 < s
      · have hnhds : ∀ᶠ z in 𝓝 y, correctorEx2V1 z = -cosPrim (z - k) := by
          have hopen : IsOpen (Set.Ioo ((k : ℝ) - 1 / 2) (k : ℝ)) := isOpen_Ioo
          filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with z hz
          rw [hshift z, correctorEx2V1_eq_on_Icc (z - k) ⟨by linarith [hz.1], by linarith [hz.2]⟩,
            abs_of_neg (by linarith [hz.2]), cosPrim_neg]
        have hd : HasDerivAt (fun z => -cosPrim (z - k)) (-correctorPotentialCos y) y := by
          have h := (hasDerivAt_cosPrim_sub (k : ℝ) y).neg
          rwa [hsub_y, ← hV_eq] at h
        have hd' := hd.congr_of_eventuallyEq hnhds
        have hcond : ¬ (0 ≤ Int.fract (y + 1 / 2) - 1 / 2) := not_le.mpr hs_neg
        simpa only [hcond, ↓reduceIte] using hd'
      · -- s = -1/2: V(-1/2) = 0, both one-sided derivatives are 0
        have hs_eq : s = -1 / 2 := by linarith
        have hV0 : correctorPotentialCos y = 0 := by
          rw [hV_eq, hs_eq]
          unfold correctorPotentialCos
          have : 4 * Real.pi * (-1 / 2 : ℝ) = -(2 * Real.pi) := by ring
          rw [this, Real.cos_neg, Real.cos_two_pi, sub_self]
        have hcond : ¬ (0 ≤ Int.fract (y + 1 / 2) - 1 / 2) := not_le.mpr hs_neg
        simp only [hcond, ↓reduceIte, hV0, neg_zero]
        have hR : HasDerivWithinAt correctorEx2V1 0 (Set.Ici y) y := by
          have hnhds : ∀ᶠ z in 𝓝[≥] y, correctorEx2V1 z = -cosPrim (z - k) := by
            have hmem : Set.Ico y (k : ℝ) ∈ 𝓝[≥] y := Ico_mem_nhdsGE (by linarith)
            filter_upwards [hmem] with z hz
            rw [hshift z, correctorEx2V1_eq_on_Icc (z - k) ⟨by linarith [hz.1], by linarith [hz.2]⟩,
              abs_of_nonpos (by linarith [hz.2]), cosPrim_neg]
          have hd : HasDerivAt (fun z => -cosPrim (z - k)) 0 y := by
            have h := (hasDerivAt_cosPrim_sub (k : ℝ) y).neg
            rw [hsub_y, ← hV_eq, hV0, neg_zero] at h
            exact h
          exact hd.hasDerivWithinAt.congr_of_eventuallyEq hnhds
            (by rw [hshift y, correctorEx2V1_eq_on_Icc (y - k) ⟨by linarith, by linarith⟩,
              abs_of_nonpos (by linarith), cosPrim_neg])
        have hL : HasDerivWithinAt correctorEx2V1 0 (Set.Iic y) y := by
          have hnhds : ∀ᶠ z in 𝓝[≤] y, correctorEx2V1 z = cosPrim (z - (k - 1 : ℤ)) := by
            have hmem : Set.Ioc ((k : ℝ) - 1) y ∈ 𝓝[≤] y := Ioc_mem_nhdsLE (by linarith)
            filter_upwards [hmem] with z hz
            have hp := correctorEx2V1_periodic.int_mul (k - 1) (z - (k - 1 : ℤ))
            have h1 : z - ((k - 1 : ℤ) : ℝ) + ((k - 1 : ℤ) : ℝ) * 1 = z := by ring
            rw [h1] at hp
            rw [hp, correctorEx2V1_eq_on_Icc (z - (k - 1 : ℤ))
              ⟨by push_cast; linarith [hz.1], by push_cast; linarith [hz.2]⟩,
              abs_of_nonneg (by push_cast; linarith [hz.1])]
          have hd : HasDerivAt (fun z => cosPrim (z - (k - 1 : ℤ))) 0 y := by
            have h := hasDerivAt_cosPrim_sub ((k - 1 : ℤ) : ℝ) y
            have hsub : y - ((k - 1 : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
            rw [hsub] at h
            have hVhalf : correctorPotentialCos (1 / 2) = 0 := by
              unfold correctorPotentialCos
              have : 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi := by ring
              rw [this, Real.cos_two_pi, sub_self]
            rwa [hVhalf] at h
          exact hd.hasDerivWithinAt.congr_of_eventuallyEq hnhds
            (by
              have hp := correctorEx2V1_periodic.int_mul (k - 1) (y - (k - 1 : ℤ))
              have h1 : y - ((k - 1 : ℤ) : ℝ) + ((k - 1 : ℤ) : ℝ) * 1 = y := by ring
              rw [h1] at hp
              rw [hp, correctorEx2V1_eq_on_Icc (y - (k - 1 : ℤ))
                ⟨by push_cast; linarith, by push_cast; linarith⟩,
                abs_of_nonneg (by push_cast; linarith)])
        exact hasDerivAt_of_left_right hL hR
    · -- s = 0: V(0) = 0, both one-sided derivatives are 0
      have hs_eq : s = 0 := by linarith
      have hV0 : correctorPotentialCos y = 0 := by
        rw [hV_eq, hs_eq]; unfold correctorPotentialCos; simp
      have hcond : 0 ≤ Int.fract (y + 1 / 2) - 1 / 2 := hs_eq.ge
      simp only [hcond, ↓reduceIte, hV0]
      have hR : HasDerivWithinAt correctorEx2V1 0 (Set.Ici y) y := by
        have hnhds : ∀ᶠ z in 𝓝[≥] y, correctorEx2V1 z = cosPrim (z - k) := by
          have hmem : Set.Ico y ((k : ℝ) + 1 / 2) ∈ 𝓝[≥] y := Ico_mem_nhdsGE (by linarith)
          filter_upwards [hmem] with z hz
          rw [hshift z, correctorEx2V1_eq_on_Icc (z - k) ⟨by linarith [hz.1], by linarith [hz.2]⟩,
            abs_of_nonneg (by linarith [hz.1])]
        have hd : HasDerivAt (fun z => cosPrim (z - k)) 0 y := by
          have h := hasDerivAt_cosPrim_sub (k : ℝ) y
          rwa [hsub_y, ← hV_eq, hV0] at h
        exact hd.hasDerivWithinAt.congr_of_eventuallyEq hnhds
          (by rw [hshift y, correctorEx2V1_eq_on_Icc (y - k) ⟨by linarith, by linarith⟩,
            abs_of_nonneg (by linarith)])
      have hL : HasDerivWithinAt correctorEx2V1 0 (Set.Iic y) y := by
        have hnhds : ∀ᶠ z in 𝓝[≤] y, correctorEx2V1 z = -cosPrim (z - k) := by
          have hmem : Set.Ioc ((k : ℝ) - 1 / 2) y ∈ 𝓝[≤] y := Ioc_mem_nhdsLE (by linarith)
          filter_upwards [hmem] with z hz
          rw [hshift z, correctorEx2V1_eq_on_Icc (z - k) ⟨by linarith [hz.1], by linarith [hz.2]⟩,
            abs_of_nonpos (by linarith [hz.2]), cosPrim_neg]
        have hd : HasDerivAt (fun z => -cosPrim (z - k)) 0 y := by
          have h := (hasDerivAt_cosPrim_sub (k : ℝ) y).neg
          rw [hsub_y, ← hV_eq, hV0, neg_zero] at h
          exact h
        exact hd.hasDerivWithinAt.congr_of_eventuallyEq hnhds
          (by rw [hshift y, correctorEx2V1_eq_on_Icc (y - k) ⟨by linarith, by linarith⟩,
            abs_of_nonpos (by linarith), cosPrim_neg])
      exact hasDerivAt_of_left_right hL hR

private lemma contDiff_correctorEx2V1 : ContDiff ℝ 1 correctorEx2V1 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (hasDerivAt_correctorEx2V1 y).differentiableAt, ?_⟩
  have hderiv_eq : deriv correctorEx2V1 = fun y =>
      if 0 ≤ Int.fract (y + 1 / 2) - 1 / 2 then correctorPotentialCos y
      else -correctorPotentialCos y := funext fun y => (hasDerivAt_correctorEx2V1 y).deriv
  rw [hderiv_eq]
  rw [continuous_iff_continuousAt]
  intro y
  have hV_cont : Continuous correctorPotentialCos :=
    continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  let s := Int.fract (y + 1 / 2) - 1 / 2
  let k : ℤ := ⌊y + 1 / 2⌋
  have hy_eq : y = s + k := by dsimp [s, k]; rw [Int.fract]; ring
  have hs_lo : -1 / 2 ≤ s := by dsimp [s]; linarith [Int.fract_nonneg (y + 1 / 2)]
  have hs_hi : s < 1 / 2 := by dsimp [s]; linarith [Int.fract_lt_one (y + 1 / 2)]
  by_cases hs0 : 0 < s
  · refine (hV_cont.continuousAt).congr ?_
    have hopen : IsOpen (Set.Ioo (k : ℝ) ((k : ℝ) + 1 / 2)) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with z hz
    have hfl : ⌊z + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hfr : Int.fract (z + 1 / 2) - 1 / 2 = z - k := by
      unfold Int.fract; rw [hfl]; ring
    have hcond : 0 ≤ Int.fract (z + 1 / 2) - 1 / 2 := by linarith [hz.1]
    simp only [hcond, ↓reduceIte]
  · by_cases hs_neg : s < 0
    · by_cases hs_mid : -1 / 2 < s
      · refine (hV_cont.neg.continuousAt).congr ?_
        have hopen : IsOpen (Set.Ioo ((k : ℝ) - 1 / 2) (k : ℝ)) := isOpen_Ioo
        filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with z hz
        have hfl : ⌊z + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hfr : Int.fract (z + 1 / 2) - 1 / 2 = z - k := by
          unfold Int.fract; rw [hfl]; ring
        have hcond : ¬ (0 ≤ Int.fract (z + 1 / 2) - 1 / 2) := by linarith [hz.2]
        simp only [Pi.neg_apply, hcond, ↓reduceIte]
      · -- s = -1/2: V(y) = 0, so |f(z)| = V(z) → 0 = f(y)
        have hs_eq : s = -1 / 2 := by linarith
        have hV0 : correctorPotentialCos y = 0 := by
          have h1 : correctorPotentialCos y = correctorPotentialCos s := by
            rw [hy_eq]; simpa [mul_one] using correctorPotentialCos_periodic_one.int_mul k s
          rw [h1, hs_eq]
          unfold correctorPotentialCos
          have h2 : 4 * Real.pi * (-1 / 2 : ℝ) = -(2 * Real.pi) := by ring
          rw [h2, Real.cos_neg, Real.cos_two_pi, sub_self]
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousAt_iff.mp hV_cont.continuousAt ε hε
        refine ⟨δ, hδ, fun z hz => ?_⟩
        have hVz : |correctorPotentialCos z| < ε := by
          simpa [Real.dist_eq, hV0] using hVδ hz
        rw [Real.dist_eq]
        split_ifs <;> simp [hV0, hVz]
    · -- s = 0: V(y) = 0
      have hs_eq : s = 0 := by linarith
      have hV0 : correctorPotentialCos y = 0 := by
        have h1 : correctorPotentialCos y = correctorPotentialCos s := by
          rw [hy_eq]; simpa [mul_one] using correctorPotentialCos_periodic_one.int_mul k s
        rw [h1, hs_eq]; unfold correctorPotentialCos; simp
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousAt_iff.mp hV_cont.continuousAt ε hε
      refine ⟨δ, hδ, fun z hz => ?_⟩
      have hVz : |correctorPotentialCos z| < ε := by
        simpa [Real.dist_eq, hV0] using hVδ hz
      rw [Real.dist_eq]
      split_ifs <;> simp [hV0, hVz]

/-- **Example 4.42** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`ex: nonuniqueness cell 2`, `chapter-periodic.tex`, lines 2773–2822):
for `V(y) = 1 - cos(4πy)` in 1D, `v₁ = correctorEx2V1` and `v₂ = correctorEx2V2` are `C¹`,
`1`-periodic, classical solutions, and static viscosity solutions of `|v'| - V = 0`, and
`v₁ - v₂` is not constant. (Once uniqueness of the cell constant is established, this shows
`H̄(0) = 0` with non-unique `C¹` correctors.) -/
theorem example_cell_nonuniqueness_cos :
    (ContDiff ℝ 1 correctorEx2V1 ∧ Function.Periodic correctorEx2V1 1 ∧
      (∀ y : ℝ, |deriv correctorEx2V1 y| - correctorPotentialCos y = 0) ∧
      IsStaticViscositySolution Set.univ
        (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |q 0| - correctorPotentialCos (y 0))
        (fun y : EuclideanSpace ℝ (Fin 1) => correctorEx2V1 (y 0))) ∧
    (ContDiff ℝ 1 correctorEx2V2 ∧ Function.Periodic correctorEx2V2 1 ∧
      (∀ y : ℝ, |deriv correctorEx2V2 y| - correctorPotentialCos y = 0) ∧
      IsStaticViscositySolution Set.univ
        (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |q 0| - correctorPotentialCos (y 0))
        (fun y : EuclideanSpace ℝ (Fin 1) => correctorEx2V2 (y 0))) ∧
    ¬ ∃ c : ℝ, ∀ y : ℝ, correctorEx2V1 y - correctorEx2V2 y = c := by
  have hpde1 : ∀ y : ℝ, |deriv correctorEx2V1 y| - correctorPotentialCos y = 0 := fun y => by
    rw [(hasDerivAt_correctorEx2V1 y).deriv]
    split_ifs <;> simp [abs_of_nonneg (correctorPotentialCos_nonneg y)]
  have hcd2 : ContDiff ℝ 1 correctorEx2V2 :=
    contDiff_correctorEx2V1.comp (contDiff_id.add contDiff_const)
  have hper2 : Function.Periodic correctorEx2V2 1 := fun y => by
    unfold correctorEx2V2
    have h : y + 1 + 1 / 2 = (y + 1 / 2) + 1 := by ring
    rw [h, correctorEx2V1_periodic]
  have hpde2 : ∀ y : ℝ, |deriv correctorEx2V2 y| - correctorPotentialCos y = 0 := fun y => by
    have hd : HasDerivAt correctorEx2V2 (deriv correctorEx2V1 (y + 1 / 2)) y := by
      have h1 := (contDiff_correctorEx2V1.differentiable one_ne_zero (y + 1 / 2)).hasDerivAt
      change HasDerivAt (fun x => correctorEx2V1 (x + 1 / 2)) (deriv correctorEx2V1 (y + 1 / 2)) y
      simpa [Function.comp_def] using h1.comp y ((hasDerivAt_id y).add_const (1 / 2 : ℝ))
    rw [hd.deriv, ← correctorPotentialCos_periodic_half y]
    exact hpde1 (y + 1 / 2)
  have hnc : ¬ ∃ c : ℝ, ∀ y : ℝ, correctorEx2V1 y - correctorEx2V2 y = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have hhalf := hc (1 / 2)
    have hv1_0 : correctorEx2V1 0 = 0 := by
      rw [correctorEx2V1_eq_on_Icc 0 (by norm_num), abs_zero, cosPrim_zero]
    have hv1_half : correctorEx2V1 (1 / 2) = 1 / 2 := by
      rw [correctorEx2V1_eq_on_Icc (1 / 2) (by norm_num), abs_of_pos (by norm_num), cosPrim_half]
    have hv2_0 : correctorEx2V2 0 = 1 / 2 := by
      unfold correctorEx2V2; rw [zero_add, hv1_half]
    have hv2_half : correctorEx2V2 (1 / 2) = 0 := by
      unfold correctorEx2V2
      have h1 : (1 / 2 : ℝ) + 1 / 2 = 0 + 1 := by norm_num
      rw [h1, correctorEx2V1_periodic, hv1_0]
    linarith
  exact ⟨⟨contDiff_correctorEx2V1, correctorEx2V1_periodic, hpde1,
      isStaticViscositySolution_lift1D_of_contDiff
        (F := fun y _ q => |q| - correctorPotentialCos y) contDiff_correctorEx2V1 hpde1⟩,
    ⟨hcd2, hper2, hpde2,
      isStaticViscositySolution_lift1D_of_contDiff
        (F := fun y _ q => |q| - correctorPotentialCos y) hcd2 hpde2⟩,
    hnc⟩

/-! ### Item 3: Example 4.43 (`chapter-periodic.tex`, lines 2827–2863) -/

/-- **Existence and uniqueness of `ybar ∈ (1/2, 1)`** for Example 4.43
(Tran, `chapter-periodic.tex`, lines 2836–2839):
for `0 < p < 1`, there is a unique `ybar ∈ (1/2, 1)` such that
`p = (∫ x in 0..ybar, V x) - (∫ x in ybar..1, V x)`. -/
theorem existsUnique_ybar_ex3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃! ybar : ℝ, ybar ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      p = (∫ x in (0 : ℝ)..ybar, correctorPotentialCos x) -
        (∫ x in ybar..1, correctorPotentialCos x) := by
  let g : ℝ → ℝ := fun y => 2 * cosPrim y - 1
  have hg_eq : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..y, correctorPotentialCos x) -
        (∫ x in y..1, correctorPotentialCos x) = g y := fun y => by
    rw [integral_correctorPotentialCos 0 y, integral_correctorPotentialCos y 1,
      cosPrim_zero, cosPrim_one]
    dsimp [g]; ring
  have hg_cont : Continuous g := by
    unfold g cosPrim
    fun_prop
  have hg_half : g (1 / 2) = 0 := by dsimp [g]; rw [cosPrim_half]; norm_num
  have hg_one : g 1 = 1 := by dsimp [g]; rw [cosPrim_one]; norm_num
  have hp_mem : p ∈ Set.Ioo (g (1 / 2)) (g 1) := by rw [hg_half, hg_one]; exact ⟨hp0, hp1⟩
  obtain ⟨ybar, hybar_mem, hybar_eq⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hg_cont.continuousOn hp_mem
  have hg_strict : StrictMonoOn g (Set.Icc (1 / 2) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont.continuousOn ?_
    intro y hy
    rw [interior_Icc] at hy
    have hd : HasDerivAt g (2 * correctorPotentialCos y) y :=
      ((hasDerivAt_cosPrim y).const_mul 2).sub_const 1
    rw [hd.deriv]
    unfold correctorPotentialCos
    have hlt : Real.cos (4 * Real.pi * y) < 1 := by
      have h1 : 2 * Real.pi < 4 * Real.pi * y := by nlinarith [Real.pi_pos, hy.1]
      have h2 : 4 * Real.pi * y < 4 * Real.pi := by nlinarith [Real.pi_pos, hy.2]
      have hne : Real.cos (4 * Real.pi * y) ≠ 1 := by
        intro heq
        rw [Real.cos_eq_one_iff] at heq
        obtain ⟨k, hk⟩ := heq
        have hk1 : (1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
        have hk2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
        have : (1 : ℤ) < k := by exact_mod_cast hk1
        have : k < (2 : ℤ) := by exact_mod_cast hk2
        omega
      exact lt_of_le_of_ne (Real.cos_le_one _) hne
    linarith
  refine ⟨ybar, ⟨hybar_mem, by rw [hg_eq, hybar_eq]⟩, ?_⟩
  rintro y' ⟨hy'_mem, hy'_eq⟩
  rw [hg_eq] at hy'_eq
  have h1 : g y' = g ybar := by linarith
  exact hg_strict.injOn ⟨hy'_mem.1.le, hy'_mem.2.le⟩ ⟨hybar_mem.1.le, hybar_mem.2.le⟩ h1

private lemma correctorEx3V1_periodic (p ybar : ℝ) :
    Function.Periodic (correctorEx3V1 p ybar) 1 := fun y => by
  unfold correctorEx3V1
  have h : y + 1 - (ybar - 1) = (y - (ybar - 1)) + 1 := by ring
  rw [h, Int.fract_add_one]

private lemma correctorEx3V1_eq_on_Icc {p ybar : ℝ}
    (hybar : ybar ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hbal : p = (∫ x in (0 : ℝ)..ybar, correctorPotentialCos x) -
      (∫ x in ybar..1, correctorPotentialCos x))
    (y : ℝ) (hy : y ∈ Set.Icc (ybar - 1) ybar) :
    correctorEx3V1 p ybar y = if 0 ≤ y then cosPrim y - p * y else -cosPrim y - p * y := by
  unfold correctorEx3V1
  rcases hy.2.eq_or_lt with hy_eq | hlt
  · rw [hy_eq]
    have h1 : ybar - (ybar - 1) = 1 := by ring
    rw [h1, Int.fract_one, zero_add]
    have hneg : ¬ (0 ≤ ybar - 1) := by linarith [hybar.2]
    have hpos : 0 ≤ ybar := by linarith [hybar.1]
    simp only [hneg, hpos, ↓reduceIte]
    rw [integral_correctorPotentialCos 0 ybar, integral_correctorPotentialCos ybar 1,
      cosPrim_zero, cosPrim_one] at hbal
    have hcp : cosPrim (ybar - 1) = cosPrim ybar - 1 := by
      have := cosPrim_add_int ybar (-1)
      simpa [sub_eq_add_neg] using this
    rw [hcp]
    linarith
  · have h0 : 0 ≤ y - (ybar - 1) := by linarith [hy.1]
    have h1 : y - (ybar - 1) < 1 := by linarith
    rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
    ring_nf

private lemma correctorEx3V1_continuous {p ybar : ℝ}
    (hybar : ybar ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hbal : p = (∫ x in (0 : ℝ)..ybar, correctorPotentialCos x) -
      (∫ x in ybar..1, correctorPotentialCos x)) :
    Continuous (correctorEx3V1 p ybar) := by
  rw [continuous_iff_continuousAt]
  intro y
  let r := Int.fract (y - (ybar - 1)) + (ybar - 1)
  let k : ℤ := ⌊y - (ybar - 1)⌋
  have hy_eq : y = r + k := by dsimp [r, k]; rw [Int.fract]; ring
  have hr_lo : ybar - 1 ≤ r := by dsimp [r]; linarith [Int.fract_nonneg (y - (ybar - 1))]
  have hr_hi : r < ybar := by dsimp [r]; linarith [Int.fract_lt_one (y - (ybar - 1))]
  have hshift : ∀ z, correctorEx3V1 p ybar z = correctorEx3V1 p ybar (z - k) := fun z => by
    have hp := (correctorEx3V1_periodic p ybar).int_mul k (z - k)
    have h1 : z - (k : ℝ) + (k : ℝ) * 1 = z := by ring
    rw [h1] at hp
    exact hp
  have hcp_cont : Continuous cosPrim := by unfold cosPrim; fun_prop
  by_cases hr_eq : r = ybar - 1
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · have hnhds : ∀ᶠ z in 𝓝[≤] y,
          correctorEx3V1 p ybar z = cosPrim (z - (k - 1 : ℤ)) - p * (z - (k - 1 : ℤ)) := by
        have hmem : Set.Ioc ((k : ℝ) - 1) y ∈ 𝓝[≤] y := Ioc_mem_nhdsLE (by linarith [hybar.1])
        filter_upwards [hmem] with z hz
        have hp := (correctorEx3V1_periodic p ybar).int_mul (k - 1) (z - (k - 1 : ℤ))
        have h1 : z - ((k - 1 : ℤ) : ℝ) + ((k - 1 : ℤ) : ℝ) * 1 = z := by ring
        rw [h1] at hp
        rw [hp, correctorEx3V1_eq_on_Icc hybar hbal (z - (k - 1 : ℤ))
          ⟨by push_cast; linarith [hz.1, hybar.2], by push_cast; linarith [hz.2]⟩]
        have hcond : 0 ≤ z - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith [hz.1]
        simp only [hcond, ↓reduceIte]
      have hc : ContinuousAt
          (fun z => cosPrim (z - (k - 1 : ℤ)) - p * (z - (k - 1 : ℤ))) y := by
        fun_prop
      have h_at : correctorEx3V1 p ybar y = cosPrim (y - (k - 1 : ℤ)) - p * (y - (k - 1 : ℤ)) := by
        have hp := (correctorEx3V1_periodic p ybar).int_mul (k - 1) (y - (k - 1 : ℤ))
        have h1 : y - ((k - 1 : ℤ) : ℝ) + ((k - 1 : ℤ) : ℝ) * 1 = y := by ring
        rw [h1] at hp
        rw [hp, correctorEx3V1_eq_on_Icc hybar hbal (y - (k - 1 : ℤ))
          ⟨by push_cast; linarith [hybar.2], by push_cast; linarith⟩]
        have hcond : 0 ≤ y - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith [hybar.1]
        simp only [hcond, ↓reduceIte]
      exact hc.continuousWithinAt.congr_of_eventuallyEq hnhds h_at
    · have hnhds : ∀ᶠ z in 𝓝[≥] y,
          correctorEx3V1 p ybar z = -cosPrim (z - k) - p * (z - k) := by
        have hmem : Set.Ico y (k : ℝ) ∈ 𝓝[≥] y := Ico_mem_nhdsGE (by linarith [hybar.2])
        filter_upwards [hmem] with z hz
        rw [hshift z, correctorEx3V1_eq_on_Icc hybar hbal (z - k)
          ⟨by linarith [hz.1], by linarith [hz.2, hybar.1]⟩]
        have hcond : ¬ (0 ≤ z - (k : ℝ)) := by linarith [hz.2]
        simp only [hcond, ↓reduceIte]
      have hc : ContinuousAt (fun z => -cosPrim (z - k) - p * (z - k)) y := by fun_prop
      have h_at : correctorEx3V1 p ybar y = -cosPrim (y - k) - p * (y - k) := by
        rw [hshift y, correctorEx3V1_eq_on_Icc hybar hbal (y - k)
          ⟨by linarith, by linarith [hybar.1]⟩]
        have hcond : ¬ (0 ≤ y - (k : ℝ)) := by linarith [hybar.2]
        simp only [hcond, ↓reduceIte]
      exact hc.continuousWithinAt.congr_of_eventuallyEq hnhds h_at
  · have hr_gt : ybar - 1 < r := lt_of_le_of_ne hr_lo (Ne.symm hr_eq)
    have hnhds : ∀ᶠ z in 𝓝 y, correctorEx3V1 p ybar z =
        (if 0 ≤ z - k then cosPrim (z - k) - p * (z - k) else -cosPrim (z - k) - p * (z - k)) := by
      have hopen : IsOpen (Set.Ioo ((k : ℝ) + ybar - 1) ((k : ℝ) + ybar)) := isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with z hz
      rw [hshift z, correctorEx3V1_eq_on_Icc hybar hbal (z - k)
        ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    have hc : Continuous (fun z : ℝ =>
        if 0 ≤ z - k then cosPrim (z - k) - p * (z - k) else -cosPrim (z - k) - p * (z - k)) := by
      have hfun : (fun z : ℝ =>
          if 0 ≤ z - k then cosPrim (z - k) - p * (z - k) else -cosPrim (z - k) - p * (z - k)) =
          fun z => cosPrim |z - k| - p * (z - k) := by
        ext z
        split_ifs with h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg (not_le.mp h), cosPrim_neg]
      rw [hfun]
      exact (hcp_cont.comp (continuous_abs.comp (continuous_id.sub continuous_const))).sub
        (continuous_const.mul (continuous_id.sub continuous_const))
    exact hc.continuousAt.congr (by filter_upwards [hnhds] with z hz; exact hz.symm)

private lemma hasDerivAt_linear_sub (p c y : ℝ) :
    HasDerivAt (fun z => p * (z - c)) p y := by
  have h := ((hasDerivAt_id y).sub_const c).const_mul p
  simpa using h

private lemma correctorEx3V1_isSolution {p ybar : ℝ}
    (hybar : ybar ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hbal : p = (∫ x in (0 : ℝ)..ybar, correctorPotentialCos x) -
      (∫ x in ybar..1, correctorPotentialCos x)) :
    IsStaticViscositySolution Set.univ
      (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |p + q 0| - correctorPotentialCos (y 0))
      (fun y : EuclideanSpace ℝ (Fin 1) => correctorEx3V1 p ybar (y 0)) := by
  have hpoint : ∀ y : ℝ,
      (∃ d : ℝ, HasDerivAt (correctorEx3V1 p ybar) d y ∧ |p + d| - correctorPotentialCos y = 0) ∨
      (HasDerivWithinAt (correctorEx3V1 p ybar) (correctorPotentialCos y - p) (Set.Iic y) y ∧
        HasDerivWithinAt (correctorEx3V1 p ybar) (-correctorPotentialCos y - p) (Set.Ici y) y ∧
        0 < correctorPotentialCos y) := by
    intro y
    let r := Int.fract (y - (ybar - 1)) + (ybar - 1)
    let k : ℤ := ⌊y - (ybar - 1)⌋
    have hy_eq : y = r + k := by dsimp [r, k]; rw [Int.fract]; ring
    have hr_lo : ybar - 1 ≤ r := by dsimp [r]; linarith [Int.fract_nonneg (y - (ybar - 1))]
    have hr_hi : r < ybar := by dsimp [r]; linarith [Int.fract_lt_one (y - (ybar - 1))]
    have hshift : ∀ z, correctorEx3V1 p ybar z = correctorEx3V1 p ybar (z - k) := fun z => by
      have hp := (correctorEx3V1_periodic p ybar).int_mul k (z - k)
      have h1 : z - (k : ℝ) + (k : ℝ) * 1 = z := by ring
      rw [h1] at hp
      exact hp
    have hV_eq : correctorPotentialCos y = correctorPotentialCos r := by
      rw [hy_eq]; simpa [mul_one] using correctorPotentialCos_periodic_one.int_mul k r
    have hsub_y : y - k = r := by linarith
    by_cases hr_pos : 0 < r
    · left
      refine ⟨correctorPotentialCos y - p, ?_, ?_⟩
      · have hnhds : ∀ᶠ z in 𝓝 y,
            correctorEx3V1 p ybar z = cosPrim (z - k) - p * (z - k) := by
          have hopen : IsOpen (Set.Ioo (k : ℝ) ((k : ℝ) + ybar)) := isOpen_Ioo
          filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with z hz
          rw [hshift z, correctorEx3V1_eq_on_Icc hybar hbal (z - k)
            ⟨by linarith [hz.1, hybar.2], by linarith [hz.2]⟩]
          have hcond : 0 ≤ z - (k : ℝ) := by linarith [hz.1]
          simp only [hcond, ↓reduceIte]
        have hd : HasDerivAt (fun z => cosPrim (z - k) - p * (z - k))
            (correctorPotentialCos y - p) y := by
          have h1 := hasDerivAt_cosPrim_sub (k : ℝ) y
          rw [hsub_y, ← hV_eq] at h1
          exact h1.sub (hasDerivAt_linear_sub p (k : ℝ) y)
        exact hd.congr_of_eventuallyEq hnhds
      · rw [show p + (correctorPotentialCos y - p) = correctorPotentialCos y by ring,
          abs_of_nonneg (correctorPotentialCos_nonneg y), sub_self]
    · by_cases hr0 : r = 0
      · left
        have hV0 : correctorPotentialCos y = 0 := by
          rw [hV_eq, hr0]; unfold correctorPotentialCos; simp
        refine ⟨-p, ?_, ?_⟩
        · have hR : HasDerivWithinAt (correctorEx3V1 p ybar) (-p) (Set.Ici y) y := by
            have hnhds : ∀ᶠ z in 𝓝[≥] y,
                correctorEx3V1 p ybar z = cosPrim (z - k) - p * (z - k) := by
              have hmem : Set.Ico y ((k : ℝ) + ybar) ∈ 𝓝[≥] y :=
                Ico_mem_nhdsGE (by linarith [hybar.1])
              filter_upwards [hmem] with z hz
              rw [hshift z, correctorEx3V1_eq_on_Icc hybar hbal (z - k)
                ⟨by linarith [hz.1, hybar.2], by linarith [hz.2]⟩]
              have hcond : 0 ≤ z - (k : ℝ) := by linarith [hz.1]
              simp only [hcond, ↓reduceIte]
            have hd : HasDerivAt (fun z => cosPrim (z - k) - p * (z - k)) (-p) y := by
              have h1 := hasDerivAt_cosPrim_sub (k : ℝ) y
              rw [hsub_y, ← hV_eq, hV0] at h1
              exact (h1.sub (hasDerivAt_linear_sub p (k : ℝ) y)).congr_deriv (by ring)
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hnhds (by
              rw [hshift y, correctorEx3V1_eq_on_Icc hybar hbal (y - k)
                ⟨by linarith [hybar.2], by linarith [hybar.1]⟩]
              have hcond : 0 ≤ y - (k : ℝ) := by linarith
              simp only [hcond, ↓reduceIte])
          have hL : HasDerivWithinAt (correctorEx3V1 p ybar) (-p) (Set.Iic y) y := by
            have hnhds : ∀ᶠ z in 𝓝[≤] y,
                correctorEx3V1 p ybar z = -cosPrim (z - k) - p * (z - k) := by
              have hmem : Set.Ioc ((k : ℝ) + ybar - 1) y ∈ 𝓝[≤] y :=
                Ioc_mem_nhdsLE (by linarith [hybar.2])
              filter_upwards [hmem] with z hz
              rw [hshift z, correctorEx3V1_eq_on_Icc hybar hbal (z - k)
                ⟨by linarith [hz.1], by linarith [hz.2, hybar.1]⟩]
              rcases (show z - (k : ℝ) ≤ 0 by linarith [hz.2]).eq_or_lt with h0 | hlt
              · simp only [h0, le_refl, ↓reduceIte, cosPrim_zero, neg_zero]
              · have hcond : ¬ (0 ≤ z - (k : ℝ)) := not_le.mpr hlt
                simp only [hcond, ↓reduceIte]
            have hd : HasDerivAt (fun z => -cosPrim (z - k) - p * (z - k)) (-p) y := by
              have h1 := (hasDerivAt_cosPrim_sub (k : ℝ) y).neg
              rw [hsub_y, ← hV_eq, hV0, neg_zero] at h1
              exact (h1.sub (hasDerivAt_linear_sub p (k : ℝ) y)).congr_deriv (by ring)
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hnhds (by
              rw [hshift y, correctorEx3V1_eq_on_Icc hybar hbal (y - k)
                ⟨by linarith [hybar.2], by linarith [hybar.1]⟩]
              have h0 : y - (k : ℝ) = 0 := by linarith
              simp only [h0, le_refl, ↓reduceIte, cosPrim_zero, neg_zero])
          exact hasDerivAt_of_left_right hL hR
        · rw [hV0]; simp
      · by_cases hr_corner : r = ybar - 1
        · right
          have hV_pos : 0 < correctorPotentialCos y := by
            rw [hV_eq, hr_corner]
            have hper : correctorPotentialCos (ybar - 1) = correctorPotentialCos ybar := by
              have := correctorPotentialCos_periodic_one (ybar - 1)
              simpa [sub_add_cancel] using this.symm
            rw [hper]
            unfold correctorPotentialCos
            have hne : Real.cos (4 * Real.pi * ybar) ≠ 1 := by
              intro heq
              rw [Real.cos_eq_one_iff] at heq
              obtain ⟨m, hm⟩ := heq
              have hm1 : (1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos, hybar.1]
              have hm2 : (m : ℝ) < 2 := by nlinarith [Real.pi_pos, hybar.2]
              have : (1 : ℤ) < m := by exact_mod_cast hm1
              have : m < (2 : ℤ) := by exact_mod_cast hm2
              omega
            linarith [lt_of_le_of_ne (Real.cos_le_one (4 * Real.pi * ybar)) hne]
          refine ⟨?_, ?_, hV_pos⟩
          · have hnhds : ∀ᶠ z in 𝓝[≤] y,
                correctorEx3V1 p ybar z = cosPrim (z - (k - 1 : ℤ)) - p * (z - (k - 1 : ℤ)) := by
              have hmem : Set.Ioc ((k : ℝ) - 1) y ∈ 𝓝[≤] y := Ioc_mem_nhdsLE (by linarith [hybar.1])
              filter_upwards [hmem] with z hz
              have hp := (correctorEx3V1_periodic p ybar).int_mul (k - 1) (z - (k - 1 : ℤ))
              have h1 : z - ((k - 1 : ℤ) : ℝ) + ((k - 1 : ℤ) : ℝ) * 1 = z := by ring
              rw [h1] at hp
              rw [hp, correctorEx3V1_eq_on_Icc hybar hbal (z - (k - 1 : ℤ))
                ⟨by push_cast; linarith [hz.1, hybar.2], by push_cast; linarith [hz.2]⟩]
              have hcond : 0 ≤ z - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith [hz.1]
              simp only [hcond, ↓reduceIte]
            have hd : HasDerivAt (fun z => cosPrim (z - (k - 1 : ℤ)) - p * (z - (k - 1 : ℤ)))
                (correctorPotentialCos y - p) y := by
              have h1 := hasDerivAt_cosPrim_sub ((k - 1 : ℤ) : ℝ) y
              have hV_sh : correctorPotentialCos (y - (k - 1 : ℤ)) = correctorPotentialCos y := by
                have hp := correctorPotentialCos_periodic_one.int_mul (k - 1) (y - (k - 1 : ℤ))
                have h2 : y - ((k - 1 : ℤ) : ℝ) + ((k - 1 : ℤ) : ℝ) * 1 = y := by ring
                rw [h2] at hp
                exact hp.symm
              rw [hV_sh] at h1
              exact h1.sub (hasDerivAt_linear_sub p ((k - 1 : ℤ) : ℝ) y)
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hnhds (by
              have hp := (correctorEx3V1_periodic p ybar).int_mul (k - 1) (y - (k - 1 : ℤ))
              have h1 : y - ((k - 1 : ℤ) : ℝ) + ((k - 1 : ℤ) : ℝ) * 1 = y := by ring
              rw [h1] at hp
              rw [hp, correctorEx3V1_eq_on_Icc hybar hbal (y - (k - 1 : ℤ))
                ⟨by push_cast; linarith [hybar.2], by push_cast; linarith⟩]
              have hcond : 0 ≤ y - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith [hybar.1]
              simp only [hcond, ↓reduceIte])
          · have hnhds : ∀ᶠ z in 𝓝[≥] y,
                correctorEx3V1 p ybar z = -cosPrim (z - k) - p * (z - k) := by
              have hmem : Set.Ico y (k : ℝ) ∈ 𝓝[≥] y := Ico_mem_nhdsGE (by linarith [hybar.2])
              filter_upwards [hmem] with z hz
              rw [hshift z, correctorEx3V1_eq_on_Icc hybar hbal (z - k)
                ⟨by linarith [hz.1], by linarith [hz.2, hybar.1]⟩]
              have hcond : ¬ (0 ≤ z - (k : ℝ)) := by linarith [hz.2]
              simp only [hcond, ↓reduceIte]
            have hd : HasDerivAt (fun z => -cosPrim (z - k) - p * (z - k))
                (-correctorPotentialCos y - p) y := by
              have h1 := (hasDerivAt_cosPrim_sub (k : ℝ) y).neg
              rw [hsub_y, ← hV_eq] at h1
              exact h1.sub (hasDerivAt_linear_sub p (k : ℝ) y)
            exact hd.hasDerivWithinAt.congr_of_eventuallyEq hnhds (by
              rw [hshift y, correctorEx3V1_eq_on_Icc hybar hbal (y - k)
                ⟨by linarith, by linarith [hybar.1]⟩]
              have hcond : ¬ (0 ≤ y - (k : ℝ)) := by linarith [hybar.2]
              simp only [hcond, ↓reduceIte])
        · left
          have hr_gt : ybar - 1 < r := lt_of_le_of_ne hr_lo (Ne.symm hr_corner)
          have hr_lt : r < 0 := lt_of_le_of_ne (not_lt.mp hr_pos) hr0
          refine ⟨-correctorPotentialCos y - p, ?_, ?_⟩
          · have hnhds : ∀ᶠ z in 𝓝 y,
                correctorEx3V1 p ybar z = -cosPrim (z - k) - p * (z - k) := by
              have hopen : IsOpen (Set.Ioo ((k : ℝ) + ybar - 1) (k : ℝ)) := isOpen_Ioo
              filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with z hz
              rw [hshift z, correctorEx3V1_eq_on_Icc hybar hbal (z - k)
                ⟨by linarith [hz.1], by linarith [hz.2, hybar.1]⟩]
              have hcond : ¬ (0 ≤ z - (k : ℝ)) := by linarith [hz.2]
              simp only [hcond, ↓reduceIte]
            have hd : HasDerivAt (fun z => -cosPrim (z - k) - p * (z - k))
                (-correctorPotentialCos y - p) y := by
              have h1 := (hasDerivAt_cosPrim_sub (k : ℝ) y).neg
              rw [hsub_y, ← hV_eq] at h1
              exact h1.sub (hasDerivAt_linear_sub p (k : ℝ) y)
            exact hd.congr_of_eventuallyEq hnhds
          · rw [show p + (-correctorPotentialCos y - p) = -correctorPotentialCos y by ring,
              abs_neg, abs_of_nonneg (correctorPotentialCos_nonneg y), sub_self]
  rw [isStaticViscositySolution_iff_of_isOpen isOpen_univ]
  constructor
  · intro x _ q hq
    rcases hpoint (x 0) with ⟨d, hd, hpde⟩ | ⟨hL, hR, _⟩
    · have ⟨hdiff, hgrad⟩ := hasDerivAt_lift1D hd
      have hsing := (AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient
        hdiff).1
      rw [hsing, Set.mem_singleton_iff] at hq
      subst hq
      dsimp only [lift1D] at hgrad ⊢
      rw [hgrad]
      exact hpde.le
    · have ⟨hb1, hb2⟩ := frechetSuperdiff_lift1D_bounds hL hR hq
      have habs : |p + q 0| ≤ correctorPotentialCos (x 0) := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  · intro x _ q hq
    rcases hpoint (x 0) with ⟨d, hd, hpde⟩ | ⟨hL, hR, hV_pos⟩
    · have ⟨hdiff, hgrad⟩ := hasDerivAt_lift1D hd
      have hsing := (AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient
        hdiff).2
      rw [hsing, Set.mem_singleton_iff] at hq
      subst hq
      dsimp only [lift1D] at hgrad ⊢
      rw [hgrad]
      exact hpde.ge
    · have ⟨hb1, hb2⟩ := frechetSubdiff_lift1D_bounds hL hR hq
      linarith

/-- **Example 4.43** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`ex: nonuniqueness cell 3`, `chapter-periodic.tex`, lines 2827–2863):
for `V(y) = 1 - cos(4πy)`, `0 < p < 1`, and the unique `ybar ∈ (1/2, 1)` balancing the integrals
of `V`, both `v₁ = correctorEx3V1 p ybar` and `v₂ = correctorEx3V2 p ybar` are continuous,
`1`-periodic static viscosity solutions of `|p + v'| - V = 0`, and `v₁ - v₂` is not constant. -/
theorem example_cell_nonuniqueness_cos_nonzero {p ybar : ℝ}
    (_hp0 : 0 < p) (_hp1 : p < 1)
    (hybar : ybar ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hbal : p = (∫ x in (0 : ℝ)..ybar, correctorPotentialCos x) -
      (∫ x in ybar..1, correctorPotentialCos x)) :
    (Continuous (correctorEx3V1 p ybar) ∧ Function.Periodic (correctorEx3V1 p ybar) 1 ∧
      IsStaticViscositySolution Set.univ
        (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |p + q 0| - correctorPotentialCos (y 0))
        (fun y : EuclideanSpace ℝ (Fin 1) => correctorEx3V1 p ybar (y 0))) ∧
    (Continuous (correctorEx3V2 p ybar) ∧ Function.Periodic (correctorEx3V2 p ybar) 1 ∧
      IsStaticViscositySolution Set.univ
        (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |p + q 0| - correctorPotentialCos (y 0))
        (fun y : EuclideanSpace ℝ (Fin 1) => correctorEx3V2 p ybar (y 0))) ∧
    ¬ ∃ c : ℝ, ∀ y : ℝ, correctorEx3V1 p ybar y - correctorEx3V2 p ybar y = c := by
  have hcont1 := correctorEx3V1_continuous hybar hbal
  have hper1 := correctorEx3V1_periodic p ybar
  have hsol1 := correctorEx3V1_isSolution hybar hbal
  have hcont2 : Continuous (correctorEx3V2 p ybar) :=
    hcont1.comp (continuous_id.add continuous_const)
  have hper2 : Function.Periodic (correctorEx3V2 p ybar) 1 := fun y => by
    unfold correctorEx3V2
    have h : y + 1 + 1 / 2 = (y + 1 / 2) + 1 := by ring
    rw [h, hper1]
  have hsol2 : IsStaticViscositySolution Set.univ
      (fun (y : EuclideanSpace ℝ (Fin 1)) _ q => |p + q 0| - correctorPotentialCos (y 0))
      (fun y : EuclideanSpace ℝ (Fin 1) => correctorEx3V2 p ybar (y 0)) := by
    let shift : E1 := (1 / 2 : ℝ) • e0
    have hsh_0 : ∀ x : E1, (x + shift) 0 = x 0 + 1 / 2 := fun x => by simp [shift, e0]
    have hsup_tr : ∀ x q, q ∈ AnalysisBase.Convex.frechetSuperdiff
          (fun y : E1 => correctorEx3V2 p ybar (y 0)) x →
        q ∈ AnalysisBase.Convex.frechetSuperdiff
          (fun y : E1 => correctorEx3V1 p ybar (y 0)) (x + shift) := by
      intro x q hq
      rw [AnalysisBase.Convex.mem_frechetSuperdiff] at hq ⊢
      intro ε hε
      filter_upwards [hq ε hε] with w hw
      have h1 : (x + shift + w) 0 = (x + w) 0 + 1 / 2 := by simp [shift, e0]; ring
      simpa [correctorEx3V2, h1, hsh_0] using hw
    have hsub_tr : ∀ x q, q ∈ AnalysisBase.Convex.frechetSubdiff
          (fun y : E1 => correctorEx3V2 p ybar (y 0)) x →
        q ∈ AnalysisBase.Convex.frechetSubdiff
          (fun y : E1 => correctorEx3V1 p ybar (y 0)) (x + shift) := by
      intro x q hq
      rw [AnalysisBase.Convex.mem_frechetSubdiff] at hq ⊢
      intro ε hε
      filter_upwards [hq ε hε] with w hw
      have h1 : (x + shift + w) 0 = (x + w) 0 + 1 / 2 := by simp [shift, e0]; ring
      simpa [correctorEx3V2, h1, hsh_0] using hw
    rw [isStaticViscositySolution_iff_of_isOpen isOpen_univ]
    refine ⟨fun x _ q hq => ?_, fun x _ q hq => ?_⟩
    · have h := hsol1.1.le_zero trivial (hsup_tr x q hq)
      dsimp only at h ⊢
      rwa [hsh_0, correctorPotentialCos_periodic_half] at h
    · have h := hsol1.2.nonneg trivial (hsub_tr x q hq)
      dsimp only at h ⊢
      rwa [hsh_0, correctorPotentialCos_periodic_half] at h
  have hnc : ¬ ∃ c : ℝ, ∀ y : ℝ, correctorEx3V1 p ybar y - correctorEx3V2 p ybar y = c := by
    rintro ⟨c, hc⟩
    have hv2_diff : DifferentiableAt ℝ (correctorEx3V2 p ybar) ybar := by
      have hnhds : ∀ᶠ z in 𝓝 ybar,
          correctorEx3V2 p ybar z = cosPrim (z - 1 / 2) - p * (z - 1 / 2) := by
        have hopen : IsOpen (Set.Ioo (1 / 2 : ℝ) (1 / 2 + ybar)) := isOpen_Ioo
        filter_upwards [hopen.mem_nhds ⟨hybar.1, by linarith [hybar.1, hybar.2]⟩] with z hz
        unfold correctorEx3V2
        have hp := correctorEx3V1_periodic p ybar (z - 1 / 2)
        have heq : z - 1 / 2 + 1 = z + 1 / 2 := by ring
        rw [heq] at hp
        rw [hp, correctorEx3V1_eq_on_Icc hybar hbal (z - 1 / 2)
          ⟨by linarith [hz.1, hybar.2], by linarith [hz.2]⟩]
        have hcond : 0 ≤ z - 1 / 2 := by linarith [hz.1]
        simp only [hcond, ↓reduceIte]
      have hd : DifferentiableAt ℝ (fun z => cosPrim (z - 1 / 2) - p * (z - 1 / 2)) ybar :=
        ((hasDerivAt_cosPrim_sub (1 / 2) ybar).sub
          (hasDerivAt_linear_sub p (1 / 2) ybar)).differentiableAt
      exact hd.congr_of_eventuallyEq hnhds
    have hv1_diff : DifferentiableAt ℝ (correctorEx3V1 p ybar) ybar := by
      have heq : correctorEx3V1 p ybar = fun y => correctorEx3V2 p ybar y + c :=
        funext fun y => by linarith [hc y]
      rw [heq]
      exact hv2_diff.add_const c
    have hL : HasDerivWithinAt (correctorEx3V1 p ybar) (correctorPotentialCos ybar - p)
        (Set.Iic ybar) ybar := by
      have hnhds : ∀ᶠ z in 𝓝[≤] ybar, correctorEx3V1 p ybar z = cosPrim z - p * z := by
        have hmem : Set.Ioc (0 : ℝ) ybar ∈ 𝓝[≤] ybar := Ioc_mem_nhdsLE (by linarith [hybar.1])
        filter_upwards [hmem] with z hz
        rw [correctorEx3V1_eq_on_Icc hybar hbal z ⟨by linarith [hz.1, hybar.2], hz.2⟩]
        simp only [hz.1.le, ↓reduceIte]
      have hd : HasDerivAt (fun z => cosPrim z - p * z) (correctorPotentialCos ybar - p) ybar := by
        have h := (hasDerivAt_cosPrim ybar).sub ((hasDerivAt_id ybar).const_mul p)
        exact h.congr_deriv (by ring)
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hnhds (by
        rw [correctorEx3V1_eq_on_Icc hybar hbal ybar ⟨by linarith [hybar.2], le_rfl⟩]
        have hcond : 0 ≤ ybar := by linarith [hybar.1]
        simp only [hcond, ↓reduceIte])
    have hR : HasDerivWithinAt (correctorEx3V1 p ybar) (-correctorPotentialCos ybar - p)
        (Set.Ici ybar) ybar := by
      have hnhds : ∀ᶠ z in 𝓝[≥] ybar,
          correctorEx3V1 p ybar z = -cosPrim (z - 1) - p * (z - 1) := by
        have hmem : Set.Ico ybar 1 ∈ 𝓝[≥] ybar := Ico_mem_nhdsGE hybar.2
        filter_upwards [hmem] with z hz
        have hp := correctorEx3V1_periodic p ybar (z - 1)
        rw [sub_add_cancel] at hp
        rw [hp, correctorEx3V1_eq_on_Icc hybar hbal (z - 1)
          ⟨by linarith [hz.1], by linarith [hz.2, hybar.1]⟩]
        have hcond : ¬ (0 ≤ z - 1) := by linarith [hz.2]
        simp only [hcond, ↓reduceIte]
      have hd : HasDerivAt (fun z => -cosPrim (z - 1) - p * (z - 1))
          (-correctorPotentialCos ybar - p) ybar := by
        have h1 := (hasDerivAt_cosPrim_sub 1 ybar).neg
        have hV_sh : correctorPotentialCos (ybar - 1) = correctorPotentialCos ybar := by
          have := correctorPotentialCos_periodic_one (ybar - 1)
          simpa [sub_add_cancel] using this.symm
        rw [hV_sh] at h1
        exact h1.sub (hasDerivAt_linear_sub p 1 ybar)
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hnhds (by
        have hp := correctorEx3V1_periodic p ybar (ybar - 1)
        rw [sub_add_cancel] at hp
        rw [hp, correctorEx3V1_eq_on_Icc hybar hbal (ybar - 1)
          ⟨le_rfl, by linarith [hybar.1]⟩]
        have hcond : ¬ (0 ≤ ybar - 1) := by linarith [hybar.2]
        simp only [hcond, ↓reduceIte])
    have hLd : correctorPotentialCos ybar - p = deriv (correctorEx3V1 p ybar) ybar := by
      have h1 := hL.derivWithin (uniqueDiffWithinAt_Iic ybar)
      have h2 := hv1_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic ybar)
      linarith
    have hRd : -correctorPotentialCos ybar - p = deriv (correctorEx3V1 p ybar) ybar := by
      have h1 := hR.derivWithin (uniqueDiffWithinAt_Ici ybar)
      have h2 := hv1_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici ybar)
      linarith
    have hV0 : correctorPotentialCos ybar = 0 := by linarith
    unfold correctorPotentialCos at hV0
    have hcos1 : Real.cos (4 * Real.pi * ybar) = 1 := by linarith
    rw [Real.cos_eq_one_iff] at hcos1
    obtain ⟨m, hm⟩ := hcos1
    have hm1 : (1 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos, hybar.1]
    have hm2 : (m : ℝ) < 2 := by nlinarith [Real.pi_pos, hybar.2]
    have : (1 : ℤ) < m := by exact_mod_cast hm1
    have : m < (2 : ℤ) := by exact_mod_cast hm2
    omega
  exact ⟨⟨hcont1, hper1, hsol1⟩, ⟨hcont2, hper2, hsol2⟩, hnc⟩

end PDEBase.HamiltonJacobi
