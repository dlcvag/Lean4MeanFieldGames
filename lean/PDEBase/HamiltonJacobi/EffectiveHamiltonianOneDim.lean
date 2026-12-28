/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.CellProblemExistence
import PDEBase.HamiltonJacobi.CorrectorExamples

/-!
# Explicit effective Hamiltonians in one dimension

This file computes the effective Hamiltonian `H̄` in dimension one for two Hamiltonians of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`):

* **Example 4.17** (lines 1058–1074, proof lines 1095–1137): for `H(y, p) = |p|² - V(y)`,
  `H̄(p) = 0` when `|p| ≤ ⟨√V⟩`, and `H̄(p) = λ` when `|p| ≥ ⟨√V⟩`, where `λ ≥ 0` is the unique
  solution of `|p| = ⟨√(λ + V)⟩`.
* **Proposition 4.44, the formula** (lines 2875–2891; an exercise in the book): for
  `H(y, p) = |p| - V(y)`, `H̄(p) = max (0, |p| - ⟨V⟩)`.

Here `V` is continuous, `1`-periodic and `min V = 0`, and `⟨f⟩ = ∫₀¹ f`. Each value of `H̄` is
found by exhibiting a periodic viscosity solution of the cell problem, whose constant is `H̄(p)`
by `effectiveHamiltonian_eq_of_isCellConstant`. For `|p|` below the threshold the solution has
derivative `-p ± s` (`s = √V` or `V`) and one concave corner, built in `exists_corner_function`;
above it, it is `C¹` with derivative `-p + sgn(p) √(λ + V)` (or, for `|p| - V`, the library's
`cell_1d_primitive_isSolution_of_ge_mean`).

## Main declarations

* `PDEBase.HamiltonJacobi.existsUnique_lambda_sqrt`
* `PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic`
* `PDEBase.HamiltonJacobi.effectiveHamiltonian_norm`

The Hamiltonians `quadraticPotentialHamiltonian` and `normPotentialHamiltonian` are defined in
`PDEBase.Spec.HamiltonJacobi.CellProblem`.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Domains
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open OneDim

/-! ### Viscosity solutions from one-sided derivatives -/

/-- A continuous function on `ℝ` with one-sided derivatives `dR ≤ dL` at every point is a
viscosity solution of `G(y, v') = 0` (lifted to `ℝ¹`) as soon as `G ≤ 0` on `[dR, dL]` and, at
points where the two derivatives agree, `G = 0` there. At a corner from above (`dR < dL`) no test
function touches from below, and the superdifferential lies in `[dR, dL]`. -/
private lemma isStaticViscositySolution_lift1D_of_oneSided {G : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (h : ∀ x : ℝ, ∃ dL dR : ℝ, HasDerivWithinAt v dL (Set.Iic x) x ∧
      HasDerivWithinAt v dR (Set.Ici x) x ∧ dR ≤ dL ∧ (∀ q ∈ Set.Icc dR dL, G x q ≤ 0) ∧
      (dR = dL → 0 ≤ G x dL)) :
    IsStaticViscositySolution Set.univ (fun (y : E1) _ q => G (y 0) (q 0)) (lift1D v) := by
  rw [isStaticViscositySolution_iff_of_isOpen isOpen_univ]
  constructor
  · intro x _ q hq
    obtain ⟨dL, dR, hL, hR, hle, hneg, -⟩ := h (x 0)
    have := frechetSuperdiff_lift1D_bounds hL hR hq
    exact hneg (q 0) ⟨this.1, this.2⟩
  · intro x _ q hq
    obtain ⟨dL, dR, hL, hR, hle, -, hpos⟩ := h (x 0)
    have := frechetSubdiff_lift1D_bounds hL hR hq
    have heq : dR = dL := le_antisymm hle (this.1.trans this.2)
    have hq0 : q 0 = dL := by linarith [this.1, this.2]
    simpa [hq0] using hpos heq

private lemma norm_E1 (q : E1) : ‖q‖ = |q 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-! ### The corner construction

For a continuous `1`-periodic `s ≥ 0` vanishing at `y₀`, with mean `m` and `|p| ≤ m`, put
`S(y) = ∫_{y₀}^y s`, `a = (p + m)/2 ∈ [0, m]` and
`piece(y) = -p (y - y₀) + a - |S(y) - a|` on one period. This is the function with derivative
`-p + s` up to the point `y₁` where `S(y₁) = a` and `-p - s` after it, and its values at `y₀` and
`y₀ + 1` agree. Its periodic extension is the solution built in the book. -/

private def cornerPiece (s : ℝ → ℝ) (y0 p a : ℝ) (y : ℝ) : ℝ :=
  -p * (y - y0) + a - |(∫ t in y0..y, s t) - a|

private def cornerFun (s : ℝ → ℝ) (y0 p a : ℝ) (y : ℝ) : ℝ :=
  cornerPiece s y0 p a (y - ⌊y - y0⌋)

private lemma hasDerivAt_prim {s : ℝ → ℝ} (hs : Continuous s) (y0 a z : ℝ) :
    HasDerivAt (fun y => (∫ t in y0..y, s t) - a) (s z) z := by
  have h := intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable y0 z)
    (hs.stronglyMeasurableAtFilter volume (𝓝 z)) hs.continuousAt
  exact h.sub_const a

private lemma monotone_prim {s : ℝ → ℝ} (hs : Continuous s) (hnn : ∀ y, 0 ≤ s y) (y0 a : ℝ) :
    Monotone (fun y => (∫ t in y0..y, s t) - a) := by
  refine monotone_of_deriv_nonneg ?_ ?_
  · exact fun y => (hasDerivAt_prim hs y0 a y).differentiableAt
  · intro y
    rw [(hasDerivAt_prim hs y0 a y).deriv]
    exact hnn y

/-- One-sided derivatives of the corner piece: at every point they are `-p + e s(z)` with
`e = ±1`, the right sign not exceeding the left one. -/
private lemma cornerPiece_oneSided {s : ℝ → ℝ} (hs : Continuous s) (hnn : ∀ y, 0 ≤ s y)
    (y0 p a z : ℝ) :
    ∃ eL eR : ℝ, (eL = 1 ∨ eL = -1) ∧ (eR = 1 ∨ eR = -1) ∧ eR ≤ eL ∧
      HasDerivWithinAt (cornerPiece s y0 p a) (-p + eL * s z) (Set.Iic z) z ∧
      HasDerivWithinAt (cornerPiece s y0 p a) (-p + eR * s z) (Set.Ici z) z := by
  set D : ℝ → ℝ := fun y => (∫ t in y0..y, s t) - a with hDdef
  have hD : ∀ y, HasDerivAt D (s y) y := hasDerivAt_prim hs y0 a
  have hmono : Monotone D := monotone_prim hs hnn y0 a
  have hlin : HasDerivAt (fun y : ℝ => -p * (y - y0) + a) (-p) z := by
    have := ((hasDerivAt_id z).sub_const y0).const_mul (-p) |>.add_const a
    simpa using this
  have hpiece : cornerPiece s y0 p a = fun y => (-p * (y - y0) + a) - |D y| := rfl
  rcases lt_trichotomy (D z) 0 with h | h | h
  · -- `D < 0` near `z`: `|D| = -D`
    have hev : ∀ᶠ y in 𝓝 z, |D y| = -D y := by
      filter_upwards [(hD z).continuousAt.eventually (Iio_mem_nhds h)] with y hy
      exact abs_of_neg hy
    have habs : HasDerivAt (fun y => |D y|) (-s z) z :=
      (hD z).neg.congr_of_eventuallyEq hev
    have := hlin.sub habs
    refine ⟨1, 1, Or.inl rfl, Or.inl rfl, le_rfl, ?_, ?_⟩
    · rw [hpiece]; convert this.hasDerivWithinAt using 1; ring
    · rw [hpiece]; convert this.hasDerivWithinAt using 1; ring
  · -- `D z = 0`: `|D| = D` on the right and `|D| = -D` on the left
    have hR : HasDerivWithinAt (fun y => |D y|) (s z) (Set.Ici z) z := by
      refine (hD z).hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · exact abs_of_nonneg
          (by have := hmono (Set.mem_Ici.mp hy); simp only [h] at this; exact this)
      · simp [h]
    have hL : HasDerivWithinAt (fun y => |D y|) (-s z) (Set.Iic z) z := by
      refine (hD z).neg.hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · exact abs_of_nonpos
          (by have := hmono (Set.mem_Iic.mp hy); simp only [h] at this; exact this)
      · simp [h]
    refine ⟨1, -1, Or.inl rfl, Or.inr rfl, by norm_num, ?_, ?_⟩
    · rw [hpiece]; convert (hlin.hasDerivWithinAt (s := Set.Iic z)).sub hL using 1; ring
    · rw [hpiece]; convert (hlin.hasDerivWithinAt (s := Set.Ici z)).sub hR using 1; ring
  · have hev : ∀ᶠ y in 𝓝 z, |D y| = D y := by
      filter_upwards [(hD z).continuousAt.eventually (Ioi_mem_nhds h)] with y hy
      exact abs_of_pos hy
    have habs : HasDerivAt (fun y => |D y|) (s z) z := (hD z).congr_of_eventuallyEq hev
    have := hlin.sub habs
    refine ⟨-1, -1, Or.inr rfl, Or.inr rfl, le_rfl, ?_, ?_⟩
    · rw [hpiece]; convert this.hasDerivWithinAt using 1; ring
    · rw [hpiece]; convert this.hasDerivWithinAt using 1; ring

private lemma hasDerivWithinAt_shift {f : ℝ → ℝ} {d : ℝ} {t T : Set ℝ} {x c : ℝ}
    (h : HasDerivWithinAt f d t (x - c)) (ht : ∀ y ∈ T, y - c ∈ t) :
    HasDerivWithinAt (fun y => f (y - c)) d T x := by
  have h2 : HasDerivWithinAt (fun y : ℝ => y - c) 1 T x := (hasDerivWithinAt_id x T).sub_const c
  have h3 : HasDerivWithinAt (f ∘ fun y : ℝ => y - c) (d * 1) T x := HasDerivWithinAt.comp x h h2 ht
  rw [mul_one] at h3
  exact h3

private lemma cornerFun_eq {s : ℝ → ℝ} {y0 p a y : ℝ} {k : ℤ} (hk : ⌊y - y0⌋ = k) :
    cornerFun s y0 p a y = cornerPiece s y0 p a (y - k) := by
  simp [cornerFun, hk]

/-- **The corner solution.** For `s ≥ 0` continuous, `1`-periodic and vanishing at some point,
with `|p| ≤ ∫₀¹ s`, there is a continuous `1`-periodic `v` with one-sided derivatives
`dR ≤ dL` at every point, each of the form `-p ± s(x)`. -/
private lemma exists_corner_function {s : ℝ → ℝ} (hs : Continuous s)
    (hper : Function.Periodic s 1) (hnn : ∀ y, 0 ≤ s y) {y0 : ℝ} (hy0 : s y0 = 0) {p : ℝ}
    (hp : |p| ≤ ∫ t in (0 : ℝ)..1, s t) :
    ∃ v : ℝ → ℝ, Continuous v ∧ Function.Periodic v 1 ∧ ∀ x : ℝ, ∃ dL dR : ℝ,
      HasDerivWithinAt v dL (Set.Iic x) x ∧ HasDerivWithinAt v dR (Set.Ici x) x ∧ dR ≤ dL ∧
        |p + dL| = s x ∧ |p + dR| = s x := by
  set m : ℝ := ∫ t in (0 : ℝ)..1, s t with hm
  have hmy : ∫ t in y0..y0 + 1, s t = m := by
    have := hper.intervalIntegral_add_eq y0 0
    simpa [hm] using this
  set a : ℝ := (p + m) / 2 with ha
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ham : a ≤ m := by rw [ha]; linarith
  have hP0 : cornerPiece s y0 p a y0 = 0 := by
    simp [cornerPiece, abs_of_nonneg ha0]
  have hP1 : cornerPiece s y0 p a (y0 + 1) = 0 := by
    simp only [cornerPiece, hmy]
    rw [abs_of_nonneg (by linarith : 0 ≤ m - a)]
    rw [ha]; ring
  have hsy1 : s (y0 + 1) = 0 := by rw [hper y0, hy0]
  have hsk : ∀ (k : ℤ), s (y0 + k) = 0 := fun k => by
    have := (hper.int_mul k) y0
    simpa [hy0] using this
  have hv_per : Function.Periodic (cornerFun s y0 p a) 1 := fun y => by
    have : ⌊y + 1 - y0⌋ = ⌊y - y0⌋ + 1 := by
      rw [show y + 1 - y0 = (y - y0) + 1 by ring, Int.floor_add_one]
    simp only [cornerFun, this, Int.cast_add, Int.cast_one]
    congr 1; ring
  have hdata : ∀ x : ℝ, ∃ dL dR : ℝ,
      HasDerivWithinAt (cornerFun s y0 p a) dL (Set.Iic x) x ∧
      HasDerivWithinAt (cornerFun s y0 p a) dR (Set.Ici x) x ∧ dR ≤ dL ∧
        |p + dL| = s x ∧ |p + dR| = s x := by
    intro x
    set k : ℤ := ⌊x - y0⌋ with hk
    have hk1 : (k : ℝ) ≤ x - y0 := Int.floor_le _
    have hk2 : x - y0 < k + 1 := Int.lt_floor_add_one _
    have hfl' : ∀ (j : ℤ) (y : ℝ), y0 + j ≤ y → y < y0 + j + 1 → ⌊y - y0⌋ = j :=
      fun j y h1 h2 => Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfl : ∀ y, y0 + k ≤ y → y < y0 + k + 1 → ⌊y - y0⌋ = k := fun y h1 h2 => hfl' k y h1 h2
    rcases hk1.lt_or_eq with hlt | heq
    · -- interior of a period
      obtain ⟨eL, eR, hL1, hR1, hLR, hL, hR⟩ :=
        cornerPiece_oneSided hs hnn y0 p a (x - k)
      have hsx : s (x - k) = s x := by
        have := hper.sub_int_mul_eq (x := x) k
        simpa using this
      have hnhds : Set.Ioo (y0 + k) (y0 + k + 1) ∈ 𝓝 x :=
        Ioo_mem_nhds (by linarith) (by linarith)
      have hev : cornerFun s y0 p a =ᶠ[𝓝 x] fun y => cornerPiece s y0 p a (y - k) := by
        filter_upwards [hnhds] with y hy
        exact cornerFun_eq (hfl y hy.1.le hy.2)
      have hxeq : cornerFun s y0 p a x = cornerPiece s y0 p a (x - k) :=
        cornerFun_eq (hfl x (by linarith) (by linarith))
      refine ⟨-p + eL * s x, -p + eR * s x, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsx.symm]
        exact (hasDerivWithinAt_shift hL
          (fun y hy => by simp only [Set.mem_Iic] at hy ⊢; linarith)).congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds) hxeq
      · rw [hsx.symm]
        exact (hasDerivWithinAt_shift hR
          (fun y hy => by simp only [Set.mem_Ici] at hy ⊢; linarith)).congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds) hxeq
      · have := hnn x
        nlinarith
      · rcases hL1 with h | h <;> simp [h, abs_of_nonneg (hnn x)]
      · rcases hR1 with h | h <;> simp [h, abs_of_nonneg (hnn x)]
    · -- the point `x = y₀ + k`
      have hxk : x = y0 + k := by linarith
      have hsx : s x = 0 := by rw [hxk]; exact hsk k
      obtain ⟨eL', eR', -, -, -, -, hR⟩ := cornerPiece_oneSided hs hnn y0 p a y0
      obtain ⟨eL, eR'', -, -, -, hL, -⟩ := cornerPiece_oneSided hs hnn y0 p a (y0 + 1)
      rw [hy0, mul_zero, add_zero] at hR
      rw [hsy1, mul_zero, add_zero] at hL
      refine ⟨-p, -p, ?_, ?_, le_rfl, by simp [hsx], by simp [hsx]⟩
      · -- left of `x`: the piece of the previous period
        have hx1 : x - ((k - 1 : ℤ) : ℝ) = y0 + 1 := by push_cast; linarith
        have hx0 : x - (k : ℝ) = y0 := by linarith
        have hxval : cornerFun s y0 p a x = cornerPiece s y0 p a (x - ((k - 1 : ℤ) : ℝ)) := by
          rw [cornerFun_eq (hfl x (by linarith) (by linarith)), hx0, hx1, hP0, hP1]
        have hLs := hasDerivWithinAt_shift (c := ((k - 1 : ℤ) : ℝ)) (x := x)
          (t := Set.Iic (y0 + 1)) (T := Set.Iic x) (by rw [hx1]; exact hL)
          (fun y hy => by simp only [Set.mem_Iic] at hy ⊢; linarith)
        refine hLs.congr_of_eventuallyEq ?_ hxval
        have hmem : Set.Ioc (y0 + k - 1) x ∈ 𝓝[≤] x := Ioc_mem_nhdsLE (by linarith)
        filter_upwards [hmem] with y hy
        rcases hy.2.lt_or_eq with hlt | hyx
        · exact cornerFun_eq
            (hfl' (k - 1) y (by push_cast; linarith [hy.1]) (by push_cast; linarith))
        · rw [hyx]; exact hxval
      · have hx0 : x - (k : ℝ) = y0 := by linarith
        have hRs := hasDerivWithinAt_shift (c := (k : ℝ)) (x := x) (t := Set.Ici y0)
          (T := Set.Ici x) (by rw [hx0]; exact hR)
          (fun y hy => by simp only [Set.mem_Ici] at hy ⊢; linarith)
        refine hRs.congr_of_eventuallyEq ?_ ?_
        · have hmem : Set.Ico x (y0 + k + 1) ∈ 𝓝[≥] x := Ico_mem_nhdsGE (by linarith)
          filter_upwards [hmem] with y hy
          exact cornerFun_eq (hfl y (by linarith [hy.1]) hy.2)
        · exact cornerFun_eq (hfl x (by linarith) (by linarith))
  refine ⟨cornerFun s y0 p a, ?_, hv_per, hdata⟩
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨dL, dR, hL, hR, -⟩ := hdata x
  exact continuousAt_iff_continuous_left_right.mpr ⟨hL.continuousWithinAt, hR.continuousWithinAt⟩

/-! ### The two Hamiltonians -/

private lemma exists_bound_of_periodic {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) : ∃ M : ℝ, ∀ y, V y ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hV_cont.continuousOn
  refine ⟨M, fun y => ?_⟩
  obtain ⟨z, hz, hyz⟩ := hV_per.exists_mem_Ico₀ one_pos y
  rw [hyz]
  exact hM ⟨z, ⟨hz.1, hz.2.le⟩, rfl⟩

private lemma lift_periodic_shift {V : ℝ → ℝ} (hV_per : Function.Periodic V 1)
    (k : Fin 1 → ℤ) (y : EuclideanSpace ℝ (Fin 1)) :
    V ((y + WithLp.toLp 2 (fun i => (k i : ℝ))) 0) = V (y 0) := by
  have := (hV_per.int_mul (k 0)) (y 0)
  simpa using this

private lemma continuous_potential {V : ℝ → ℝ} (hV_cont : Continuous V) (f : ℝ → ℝ)
    (hf : Continuous f) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      f ‖x.2‖ - V (x.1 0)) :=
  (hf.comp (continuous_norm.comp continuous_snd)).sub
    (hV_cont.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_fst))

/-- `H(y, p) = |p|² - V(y)` is a continuous, `ℤ`-periodic, coercive Hamiltonian when `V` is
continuous and `1`-periodic (the standing assumptions of Chapter 4 for Example 4.17). -/
theorem isPeriodicCoerciveHamiltonian_quadratic {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) :
    IsPeriodicCoerciveHamiltonian (quadraticPotentialHamiltonian V) := by
  obtain ⟨B, hB⟩ := exists_bound_of_periodic hV_cont hV_per
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_potential hV_cont (fun r => r ^ 2) (continuous_pow 2)
  · intro k y p
    simp only [quadraticPotentialHamiltonian]
    rw [lift_periodic_shift hV_per k y]
  · intro M
    refine ⟨max 1 (M + B), fun y p hp => ?_⟩
    simp only [quadraticPotentialHamiltonian]
    have h1 : 1 ≤ ‖p‖ := (le_max_left _ _).trans hp
    have h2 : M + B ≤ ‖p‖ := (le_max_right _ _).trans hp
    nlinarith [hB (y 0)]

/-- `H(y, p) = |p| - V(y)` is a continuous, `ℤ`-periodic, coercive Hamiltonian when `V` is
continuous and `1`-periodic (the standing assumptions of Chapter 4 for Proposition 4.44). -/
theorem isPeriodicCoerciveHamiltonian_norm {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) :
    IsPeriodicCoerciveHamiltonian (normPotentialHamiltonian V) := by
  obtain ⟨B, hB⟩ := exists_bound_of_periodic hV_cont hV_per
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_potential hV_cont id continuous_id
  · intro k y p
    simp only [normPotentialHamiltonian]
    rw [lift_periodic_shift hV_per k y]
  · intro M
    refine ⟨M + B, fun y p hp => ?_⟩
    simp only [normPotentialHamiltonian]
    linarith [hB (y 0)]

/-! ### Cell constants from explicit solutions -/

private lemma isPeriodic_lift1D {v : ℝ → ℝ} (hv : Function.Periodic v 1) :
    IsPeriodic (lift1D v) := fun k x => by
  simp only [lift1D]
  have := (hv.int_mul (k 0)) (x 0)
  simpa using this

/-- A continuous `1`-periodic `v` with one-sided derivatives `dR ≤ dL` at every point solves the
cell problem with constant `c` for `H(y, q) = ψ(|q|) - V(y)` as soon as the corner inequalities
hold: `ψ(|p + ·|) - V - c ≤ 0` on `[dR, dL]`, and `= 0` where `dR = dL`. -/
private lemma isCellConstant_of_oneSided {H : E1 → E1 → ℝ} {ψ V : ℝ → ℝ}
    (hHdef : ∀ y q, H y q = ψ |q 0| - V (y 0)) {p : E1} {c : ℝ} {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_per : Function.Periodic v 1)
    (h : ∀ x : ℝ, ∃ dL dR : ℝ, HasDerivWithinAt v dL (Set.Iic x) x ∧
      HasDerivWithinAt v dR (Set.Ici x) x ∧ dR ≤ dL ∧
      (∀ q ∈ Set.Icc dR dL, ψ |p 0 + q| - V x - c ≤ 0) ∧
      (dR = dL → 0 ≤ ψ |p 0 + dL| - V x - c)) :
    IsCellConstant H p c := by
  refine ⟨lift1D v, hv_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous,
    isPeriodic_lift1D hv_per, ?_⟩
  have hfun : (fun (y : E1) (_ : ℝ) q => H y (p + q) - c) =
      fun (y : E1) (_ : ℝ) q => (fun (x r : ℝ) => ψ |p 0 + r| - V x - c) (y 0) (q 0) := by
    funext y _ q
    simp only [hHdef]
    simp [sub_sub]
  unfold IsCellSolution
  rw [hfun]
  exact isStaticViscositySolution_lift1D_of_oneSided h

/-- The corner solution gives the cell constant `0` for `H(y, q) = ψ(|q|) - V(y)` when
`ψ` is nondecreasing on `[0, ∞)` and `ψ(s) = V` for a periodic `s ≥ 0` vanishing somewhere,
provided `|p| ≤ ∫₀¹ s`. -/
private lemma isCellConstant_zero_of_le_mean {H : E1 → E1 → ℝ} {ψ V s : ℝ → ℝ}
    (hHdef : ∀ y q, H y q = ψ |q 0| - V (y 0)) (hψ : MonotoneOn ψ (Set.Ici 0))
    (hψs : ∀ y, ψ (s y) = V y) (hs : Continuous s) (hper : Function.Periodic s 1)
    (hnn : ∀ y, 0 ≤ s y) {y0 : ℝ} (hy0 : s y0 = 0) {p : E1}
    (hp : |p 0| ≤ ∫ t in (0 : ℝ)..1, s t) : IsCellConstant H p 0 := by
  obtain ⟨v, hv_cont, hv_per, hdata⟩ := exists_corner_function hs hper hnn hy0 hp
  refine isCellConstant_of_oneSided hHdef hv_cont hv_per fun x => ?_
  obtain ⟨dL, dR, hL, hR, hle, hdL, hdR⟩ := hdata x
  refine ⟨dL, dR, hL, hR, hle, fun q hq => ?_, fun _ => ?_⟩
  · have h1 := (abs_eq (hnn x)).mp hdR
    have h2 := (abs_eq (hnn x)).mp hdL
    have hq1 : -s x ≤ p 0 + q := by
      rcases h1 with h | h <;> linarith [hq.1, hnn x]
    have hq2 : p 0 + q ≤ s x := by
      rcases h2 with h | h <;> linarith [hq.2, hnn x]
    have habs : |p 0 + q| ≤ s x := abs_le.mpr ⟨hq1, hq2⟩
    have := hψ (Set.mem_Ici.mpr (abs_nonneg _)) (Set.mem_Ici.mpr (hnn x)) habs
    rw [hψs x] at this
    linarith
  · rw [hdL, hψs x]; linarith

/-- A continuous periodic `g` of mean zero with `ψ(|p + g|) - V = c` everywhere is the derivative
of a periodic classical solution of the cell problem. -/
private lemma isCellConstant_of_classical {H : E1 → E1 → ℝ} {ψ V : ℝ → ℝ}
    (hHdef : ∀ y q, H y q = ψ |q 0| - V (y 0)) {p : E1} {c : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hg_per : Function.Periodic g 1) (hg0 : ∫ t in (0 : ℝ)..1, g t = 0)
    (hpde : ∀ x, ψ |p 0 + g x| - V x - c = 0) : IsCellConstant H p c := by
  set v : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, g t with hv
  have hvd : ∀ y, HasDerivAt v (g y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 y)
      (hg.stronglyMeasurableAtFilter volume (𝓝 y)) hg.continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun y => (hvd y).continuousAt
  have hv_per : Function.Periodic v 1 := fun y => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) 0 1) (hg.intervalIntegrable (μ := volume) 1 (y + 1))
    have htr : ∫ x in (1 : ℝ)..(y + 1), g x = ∫ x in (0 : ℝ)..y, g x := by
      have h1 := intervalIntegral.integral_comp_add_right g (1 : ℝ) (a := (0 : ℝ)) (b := y)
      have h2 : (fun x => g (x + 1)) = g := funext hg_per
      rw [h2] at h1
      simpa using h1.symm
    simp only [hv]
    rw [← hadd, hg0, zero_add, htr]
  refine isCellConstant_of_oneSided hHdef hv_cont hv_per fun x => ?_
  refine ⟨g x, g x, (hvd x).hasDerivWithinAt, (hvd x).hasDerivWithinAt, le_rfl, ?_, fun _ => ?_⟩
  · intro q hq
    rw [Set.Icc_self, Set.mem_singleton_iff] at hq
    rw [hq]; exact (hpde x).le
  · exact (hpde x).ge

/-! ### The parameter `λ` of Example 4.17 -/

private lemma continuous_sqrt_integral {V : ℝ → ℝ} (hV_cont : Continuous V) :
    Continuous fun lam : ℝ => ∫ t in (0 : ℝ)..1, Real.sqrt (lam + V t) := by
  have : Continuous (Function.uncurry fun (lam t : ℝ) => Real.sqrt (lam + V t)) := by
    refine Real.continuous_sqrt.comp ?_
    exact (continuous_fst).add (hV_cont.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1

private lemma sqrt_integral_strictMonoOn {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_nn : ∀ y, 0 ≤ V y) :
    StrictMonoOn (fun lam : ℝ => ∫ t in (0 : ℝ)..1, Real.sqrt (lam + V t)) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a := ha
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos
    (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) (fun x _ => ?_) ⟨0, ?_, ?_⟩
  · exact Real.continuous_sqrt.comp (continuous_const.add hV_cont)
  · exact Real.continuous_sqrt.comp (continuous_const.add hV_cont)
  · exact Real.sqrt_le_sqrt (by linarith)
  · exact ⟨le_rfl, zero_le_one⟩
  · exact Real.sqrt_lt_sqrt (by linarith [hV_nn 0]) (by linarith)

/-- **The parameter `λ` of Example 4.17** (Tran, `chapter-periodic.tex`, lines 1058–1074 and
1095–1137): for `V ≥ 0` continuous and `⟨√V⟩ ≤ P` there is exactly one `λ ≥ 0` with
`⟨√(λ + V)⟩ = P`. -/
theorem existsUnique_lambda_sqrt {V : ℝ → ℝ} (hV_cont : Continuous V) (hV_nn : ∀ y, 0 ≤ V y)
    {P : ℝ} (hP : (∫ t in (0 : ℝ)..1, Real.sqrt (V t)) ≤ P) :
    ∃! lam : ℝ, 0 ≤ lam ∧ ∫ t in (0 : ℝ)..1, Real.sqrt (lam + V t) = P := by
  have hm0 : 0 ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (V t) :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => Real.sqrt_nonneg _)
  have hP0 : 0 ≤ P := hm0.trans hP
  have hcont := (continuous_sqrt_integral hV_cont).continuousOn (s := Set.Icc 0 (P ^ 2))
  have hlow : (∫ t in (0 : ℝ)..1, Real.sqrt (0 + V t)) ≤ P := by simpa using hP
  have hup : P ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (P ^ 2 + V t) := by
    have : ∫ t in (0 : ℝ)..1, Real.sqrt (P ^ 2) ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (P ^ 2 + V t) :=
      intervalIntegral.integral_mono_on zero_le_one (by simp)
        ((Real.continuous_sqrt.comp (continuous_const.add hV_cont)).intervalIntegrable 0 1)
        (fun t _ => Real.sqrt_le_sqrt (by linarith [hV_nn t]))
    simpa [Real.sqrt_sq hP0] using this
  obtain ⟨lam, hlam, hval⟩ := intermediate_value_Icc (sq_nonneg P) hcont ⟨hlow, hup⟩
  refine ⟨lam, ⟨hlam.1, hval⟩, fun l hl => ?_⟩
  exact (sqrt_integral_strictMonoOn hV_cont hV_nn).injOn (Set.mem_Ici.mpr hl.1)
    (Set.mem_Ici.mpr hlam.1) (hl.2.trans hval.symm)

/-! ### Example 4.17 -/

private lemma quadratic_hHdef (V : ℝ → ℝ) (y q : E1) :
    quadraticPotentialHamiltonian V y q = (fun r : ℝ => r ^ 2) |q 0| - V (y 0) := by
  simp [quadraticPotentialHamiltonian, norm_E1]

private lemma norm_hHdef (V : ℝ → ℝ) (y q : E1) :
    normPotentialHamiltonian V y q = (fun r : ℝ => r) |q 0| - V (y 0) := by
  simp [normPotentialHamiltonian, norm_E1]

/-- **Example 4.17, the flat part** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-periodic.tex`, statement lines 1058–1074, proof lines 1095–1137): in dimension one, for
`H(y, p) = |p|² - V(y)` with `V` continuous, `1`-periodic and `min V = 0`,
`H̄(p) = 0` whenever `|p| ≤ ⟨√V⟩`. -/
theorem effectiveHamiltonian_quadratic_of_le_mean {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y) (hV_zero : ∃ y, V y = 0)
    (p : EuclideanSpace ℝ (Fin 1))
    (hp : |p 0| ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (V t)) :
    effectiveHamiltonian (isPeriodicCoerciveHamiltonian_quadratic hV_cont hV_per) p = 0 := by
  obtain ⟨y0, hy0⟩ := hV_zero
  have hs : Continuous fun t => Real.sqrt (V t) := Real.continuous_sqrt.comp hV_cont
  have hper : Function.Periodic (fun t => Real.sqrt (V t)) 1 := fun y => by simp [hV_per y]
  have hc := isCellConstant_zero_of_le_mean (H := quadraticPotentialHamiltonian V)
    (ψ := fun r : ℝ => r ^ 2) (V := V) (s := fun t => Real.sqrt (V t))
    (quadratic_hHdef V) (fun a ha b _ hab => pow_le_pow_left₀ ha hab 2)
    (fun y => by simp [Real.sq_sqrt (hV_nn y)]) hs hper (fun y => Real.sqrt_nonneg _)
    (y0 := y0) (by simp [hy0]) hp
  exact effectiveHamiltonian_eq_of_isCellConstant _ p hc

/-- **Example 4.17, the sloping part** (Tran, `chapter-periodic.tex`, lines 1058–1074 and
1095–1137): in the same setting, if `λ ≥ 0` and `⟨√(λ + V)⟩ = |p|`, then `H̄(p) = λ`. Together
with `existsUnique_lambda_sqrt`, which gives the existence and uniqueness of `λ` when
`|p| ≥ ⟨√V⟩`, this is the second line of the book's formula. -/
theorem effectiveHamiltonian_quadratic_of_integral_eq {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y)
    (p : EuclideanSpace ℝ (Fin 1)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hint : ∫ t in (0 : ℝ)..1, Real.sqrt (lam + V t) = |p 0|) :
    effectiveHamiltonian (isPeriodicCoerciveHamiltonian_quadratic hV_cont hV_per) p = lam := by
  set sg : ℝ := if 0 ≤ p 0 then 1 else -1 with hsg
  have hsg1 : |sg| = 1 := by rw [hsg]; split_ifs <;> simp
  have hsgp : sg * |p 0| = p 0 := by
    rw [hsg]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hf : Continuous fun t => Real.sqrt (lam + V t) :=
    Real.continuous_sqrt.comp (continuous_const.add hV_cont)
  set g : ℝ → ℝ := fun t => -p 0 + sg * Real.sqrt (lam + V t) with hg
  have hg_cont : Continuous g := continuous_const.add (continuous_const.mul hf)
  have hg_per : Function.Periodic g 1 := fun y => by simp [hg, hV_per y]
  have hg0 : ∫ t in (0 : ℝ)..1, g t = 0 := by
    have h1 : ∫ t in (0 : ℝ)..1, g t =
        (∫ t in (0 : ℝ)..1, (-p 0)) + ∫ t in (0 : ℝ)..1, sg * Real.sqrt (lam + V t) :=
      intervalIntegral.integral_add (f := fun _ => -p 0)
        (g := fun t => sg * Real.sqrt (lam + V t)) intervalIntegrable_const
        ((continuous_const.mul hf).intervalIntegrable 0 1)
    rw [h1, intervalIntegral.integral_const_mul, hint, hsgp]
    simp
  have hc := isCellConstant_of_classical (H := quadraticPotentialHamiltonian V)
    (ψ := fun r : ℝ => r ^ 2) (V := V) (quadratic_hHdef V) (p := p) (c := lam) hg_cont hg_per hg0
    (fun x => by
      have h1 : p 0 + g x = sg * Real.sqrt (lam + V x) := by simp [hg]
      have h2 : |p 0 + g x| = Real.sqrt (lam + V x) := by
        rw [h1, abs_mul, hsg1, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      simp only [h2]
      rw [Real.sq_sqrt (by linarith [hV_nn x])]
      ring)
  exact effectiveHamiltonian_eq_of_isCellConstant _ p hc

/-- **Example 4.17** (Tran, `chapter-periodic.tex`, lines 1058–1074, 1095–1137), all together:
for `V` continuous, `1`-periodic with `min V = 0`, `H(y, p) = |p|² - V(y)`, the effective
Hamiltonian is `0` where `|p| ≤ ⟨√V⟩`, and where `|p| ≥ ⟨√V⟩` there is exactly one `λ ≥ 0`
with `|p| = ⟨√(λ + V)⟩`, and `H̄(p)` is that `λ`. -/
theorem effectiveHamiltonian_quadratic {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y) (hV_zero : ∃ y, V y = 0)
    (p : EuclideanSpace ℝ (Fin 1)) :
    (|p 0| ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (V t) →
      effectiveHamiltonian (isPeriodicCoerciveHamiltonian_quadratic hV_cont hV_per) p = 0) ∧
    ((∫ t in (0 : ℝ)..1, Real.sqrt (V t)) ≤ |p 0| →
      ∃! lam : ℝ, (0 ≤ lam ∧ ∫ t in (0 : ℝ)..1, Real.sqrt (lam + V t) = |p 0|) ∧
        effectiveHamiltonian (isPeriodicCoerciveHamiltonian_quadratic hV_cont hV_per) p = lam) := by
  refine ⟨effectiveHamiltonian_quadratic_of_le_mean hV_cont hV_per hV_nn hV_zero p, fun hp => ?_⟩
  obtain ⟨lam, hlam, huniq⟩ := existsUnique_lambda_sqrt hV_cont hV_nn hp
  refine ⟨lam, ⟨hlam, effectiveHamiltonian_quadratic_of_integral_eq hV_cont hV_per hV_nn p
    hlam.1 hlam.2⟩, fun l hl => huniq l hl.1⟩

/-! ### Proposition 4.44, the formula -/

/-- **Proposition 4.44, the formula** (Tran, `chapter-periodic.tex`, statement lines 2875–2891;
the book leaves the proof of this part as an exercise, line 2925): in dimension one, for
`H(y, p) = |p| - V(y)` with `V` continuous, `1`-periodic and `min V = 0`,
`H̄(p) = max (0, |p| - ⟨V⟩)`. -/
theorem effectiveHamiltonian_norm {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y) (hV_zero : ∃ y, V y = 0)
    (p : EuclideanSpace ℝ (Fin 1)) :
    effectiveHamiltonian (isPeriodicCoerciveHamiltonian_norm hV_cont hV_per) p =
      max 0 (|p 0| - ∫ t in (0 : ℝ)..1, V t) := by
  obtain ⟨y0, hy0⟩ := hV_zero
  by_cases hp : |p 0| ≤ ∫ t in (0 : ℝ)..1, V t
  · have hc := isCellConstant_zero_of_le_mean (H := normPotentialHamiltonian V)
      (ψ := fun r : ℝ => r) (V := V) (s := V) (norm_hHdef V)
      (fun a _ b _ hab => hab) (fun y => rfl) hV_cont hV_per hV_nn hy0 hp
    rw [effectiveHamiltonian_eq_of_isCellConstant _ p hc]
    exact (max_eq_left (by linarith)).symm
  · have hp' : (∫ t in (0 : ℝ)..1, V t) ≤ |p 0| := (not_le.mp hp).le
    obtain ⟨hcd, hper, -, hsol⟩ :=
      cell_1d_primitive_isSolution_of_ge_mean hV_cont hV_per hV_nn (p := p 0) hp'
    have hc : IsCellConstant (normPotentialHamiltonian V) p
        (|p 0| - ∫ t in (0 : ℝ)..1, V t) := by
      refine ⟨_, hcd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous,
        isPeriodic_lift1D hper, ?_⟩
      have hfun : (fun (y : E1) (_ : ℝ) q => normPotentialHamiltonian V y (p + q) -
          (|p 0| - ∫ t in (0 : ℝ)..1, V t)) =
          fun (y : E1) (_ : ℝ) q => |p 0 + q 0| - V (y 0) - (|p 0| - ∫ t in (0 : ℝ)..1, V t) := by
        funext y _ q
        simp [normPotentialHamiltonian, norm_E1]
      unfold IsCellSolution
      rw [hfun]
      exact hsol
    rw [effectiveHamiltonian_eq_of_isCellConstant _ p hc]
    exact (max_eq_right (by linarith)).symm

end PDEBase.HamiltonJacobi

end
