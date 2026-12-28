/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Spec.Convex.QuadraticSupConvolution
import AnalysisBase.Convex.SemiconcaveSupergradients

/-!
# Quadratic Sup- and Inf-Convolutions

This file formalizes Definition F.1 (`appendix-sup-convolution.tex`, lines 22–35), the duality
remark (`appendix-sup-convolution.tex`, lines 39–43), and parts (i) and (ii) of Proposition F.2
(`appendix-sup-convolution.tex`, lines 46–55; proof at lines 66–79) from Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*.

## Main definitions

* `AnalysisBase.Convex.quadraticSupConvolution`:
  `u^ε(x) = ⨆ y, (u y - ‖y - x‖² / (2 * ε))` on `EuclideanSpace ℝ (Fin n)`.
* `AnalysisBase.Convex.quadraticInfConvolution`:
  `u_ε(x) = ⨅ y, (u y + ‖y - x‖² / (2 * ε))` on `EuclideanSpace ℝ (Fin n)`.

## Main results

* `quadraticInfConvolution_eq_neg_quadraticSupConvolution`: `u_ε(x) = -(-u)^ε(x)`.
* `coe_quadraticInfConvolution_eq_infConvolution`: agreement of `quadraticInfConvolution` with
  the extended-real `AnalysisBase.Convex.infConvolution` for bounded `u` and `ε > 0`.
* `quadraticSupConvolution_bounds`, `quadraticInfConvolution_bounds`: Proposition F.2(i) and its
  inf-convolution dual.
* `convexOn_quadraticSupConvolution_add_sq`, `isSemiconcaveWith_neg_quadraticSupConvolution`:
  Proposition F.2(ii) (convexity of `x ↦ u^ε(x) + ‖x‖² / (2 * ε)` and semiconcavity of `-u^ε`).
* `concaveOn_quadraticInfConvolution_sub_sq`, `isSemiconcaveWith_quadraticInfConvolution`:
  inf-convolution duals of Proposition F.2(ii).
-/

open Set
open scoped RealInnerProductSpace

namespace AnalysisBase.Convex

/-- **Remark after Definition F.1** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, lines 39–43):
The quadratic inf-convolution of `u` is minus the quadratic sup-convolution of `-u`. -/
theorem quadraticInfConvolution_eq_neg_quadraticSupConvolution {n : ℕ} (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticInfConvolution ε u x = -quadraticSupConvolution ε (-u) x := by
  unfold quadraticInfConvolution quadraticSupConvolution
  rw [iInf, Real.sInf_def, iSup]
  congr 1
  congr 1
  ext r
  simp only [Set.mem_neg, Set.mem_range, Pi.neg_apply]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    linarith
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    linarith

private lemma bddAbove_supConv_family {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ y, |u y| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin n) => u y - ‖y - x‖ ^ 2 / (2 * ε)) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 : u y ≤ M := (abs_le.mp (hbound y)).2
  have h2 : 0 ≤ ‖y - x‖ ^ 2 / (2 * ε) := by positivity
  linarith

private lemma bddBelow_infConv_family {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ y, |u y| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow (Set.range fun y : EuclideanSpace ℝ (Fin n) => u y + ‖y - x‖ ^ 2 / (2 * ε)) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 : -M ≤ u y := (abs_le.mp (hbound y)).1
  have h2 : 0 ≤ ‖y - x‖ ^ 2 / (2 * ε) := by positivity
  linarith

/-- For `ε > 0` and bounded `u`, the real quadratic inf-convolution coerced to `EReal` coincides
with the extended-real infimal convolution `AnalysisBase.Convex.infConvolution` of `u` with
`z ↦ ‖z‖² / (2 * ε)`. -/
theorem coe_quadraticInfConvolution_eq_infConvolution {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ y, |u y| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    (quadraticInfConvolution ε u x : EReal) =
      infConvolution (fun y => (u y : EReal)) (fun z => ((‖z‖ ^ 2 / (2 * ε) : ℝ) : EReal)) x := by
  unfold quadraticInfConvolution infConvolution
  have hne : ∀ y : EuclideanSpace ℝ (Fin n),
      (u y : EReal) ≠ ⊤ ∧ ((‖x - y‖ ^ 2 / (2 * ε) : ℝ) : EReal) ≠ ⊤ := fun y =>
    ⟨EReal.coe_ne_top _, EReal.coe_ne_top _⟩
  have hrhs : (⨅ y : EuclideanSpace ℝ (Fin n),
      if (u y : EReal) = ⊤ ∨ ((‖x - y‖ ^ 2 / (2 * ε) : ℝ) : EReal) = ⊤ then ⊤
      else (u y : EReal) + ((‖x - y‖ ^ 2 / (2 * ε) : ℝ) : EReal)) =
      ⨅ y : EuclideanSpace ℝ (Fin n), ((u y + ‖y - x‖ ^ 2 / (2 * ε) : ℝ) : EReal) := by
    refine iInf_congr fun y => ?_
    simp only [hne, or_self, ↓reduceIte, ← EReal.coe_add, norm_sub_rev]
  rw [hrhs]
  apply le_antisymm
  · refine le_iInf fun y => ?_
    exact EReal.coe_le_coe_iff.mpr (ciInf_le (bddBelow_infConv_family hε hbound x) y)
  · set I : EReal := ⨅ y : EuclideanSpace ℝ (Fin n), ((u y + ‖y - x‖ ^ 2 / (2 * ε) : ℝ) : EReal)
    have hI_ne_top : I ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (iInf_le _ x) (EReal.coe_lt_top _))
    have hI_ne_bot : I ≠ ⊥ := by
      have hge : ((-M : ℝ) : EReal) ≤ I := by
        refine le_iInf fun y => EReal.coe_le_coe_iff.mpr ?_
        have h1 : -M ≤ u y := (abs_le.mp (hbound y)).1
        have h2 : 0 ≤ ‖y - x‖ ^ 2 / (2 * ε) := by positivity
        linarith
      exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hge)
    rw [← EReal.coe_toReal hI_ne_top hI_ne_bot]
    refine EReal.coe_le_coe_iff.mpr (le_ciInf fun y => ?_)
    have hy : I ≤ ((u y + ‖y - x‖ ^ 2 / (2 * ε) : ℝ) : EReal) := iInf_le _ y
    rw [← EReal.coe_toReal hI_ne_top hI_ne_bot] at hy
    exact EReal.coe_le_coe_iff.mp hy

/-- **Proposition F.2(i)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, lines 46–54; proof at lines 67–74):
If `ε > 0` and `|u y| ≤ M` for all `y`, then `-M ≤ u x ≤ u^ε(x) ≤ M` for every `x`. -/
theorem quadraticSupConvolution_bounds {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ y, |u y| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    -M ≤ u x ∧ u x ≤ quadraticSupConvolution ε u x ∧ quadraticSupConvolution ε u x ≤ M := by
  refine ⟨(abs_le.mp (hbound x)).1, ?_, ?_⟩
  · have hle := le_ciSup (bddAbove_supConv_family hε hbound x) x
    simpa [quadraticSupConvolution] using hle
  · refine ciSup_le fun y => ?_
    have h1 : u y ≤ M := (abs_le.mp (hbound y)).2
    have h2 : 0 ≤ ‖y - x‖ ^ 2 / (2 * ε) := by positivity
    linarith

/-- Inf-convolution dual of Proposition F.2(i) (`appendix-sup-convolution.tex`, lines 39–54):
If `ε > 0` and `|u y| ≤ M` for all `y`, then `-M ≤ u_ε(x) ≤ u x ≤ M` for every `x`. -/
theorem quadraticInfConvolution_bounds {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ y, |u y| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    -M ≤ quadraticInfConvolution ε u x ∧ quadraticInfConvolution ε u x ≤ u x ∧ u x ≤ M := by
  have hneg : ∀ y, |(-u) y| ≤ M := fun y => by simpa using hbound y
  have h := quadraticSupConvolution_bounds hε hneg x
  rw [quadraticInfConvolution_eq_neg_quadraticSupConvolution]
  simp only [Pi.neg_apply] at h
  exact ⟨by linarith [h.2.2], by linarith [h.2.1], by linarith [h.1]⟩

/-- **Proposition F.2(ii)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-sup-convolution.tex`, line 55; proof at lines 75–79):
If `ε > 0` and `|u y| ≤ M` for all `y`, then `x ↦ u^ε(x) + ‖x‖² / (2 * ε)` is convex on `ℝⁿ`. -/
theorem convexOn_quadraticSupConvolution_add_sq {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ y, |u y| ≤ M) :
    ConvexOn ℝ Set.univ (fun x => quadraticSupConvolution ε u x + ‖x‖ ^ 2 / (2 * ε)) := by
  -- Rewrite u^ε(x) + ‖x‖² / (2ε) as ⨆ y, (u y - ‖y‖² / (2ε) + ⟪y, x⟫ / ε)
  have hrew : ∀ x : EuclideanSpace ℝ (Fin n),
      quadraticSupConvolution ε u x + ‖x‖ ^ 2 / (2 * ε) =
        ⨆ y : EuclideanSpace ℝ (Fin n), (u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x⟫ / ε) := by
    intro x
    have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
        u y - ‖y - x‖ ^ 2 / (2 * ε) + ‖x‖ ^ 2 / (2 * ε) =
          u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x⟫ / ε := by
      intro y
      rw [norm_sub_sq_real]
      have hε0 : ε ≠ 0 := hε.ne'
      field_simp [hε0]
      ring
    have hbdd_r : BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin n) =>
        u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x⟫ / ε) := by
      refine ⟨M + ‖x‖ ^ 2 / (2 * ε), ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only
      rw [← hpt y]
      have hu : u y ≤ M := (abs_le.mp (hbound y)).2
      have hsq : 0 ≤ ‖y - x‖ ^ 2 / (2 * ε) := by positivity
      linarith
    unfold quadraticSupConvolution
    apply le_antisymm
    · have h1 : (⨆ y : EuclideanSpace ℝ (Fin n), (u y - ‖y - x‖ ^ 2 / (2 * ε))) ≤
          (⨆ y : EuclideanSpace ℝ (Fin n), (u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x⟫ / ε)) -
            ‖x‖ ^ 2 / (2 * ε) := by
        refine ciSup_le fun y => ?_
        have := le_ciSup hbdd_r y
        rw [← hpt y] at this
        linarith
      linarith
    · refine ciSup_le fun y => ?_
      rw [← hpt y]
      have := le_ciSup (bddAbove_supConv_family hε hbound x) y
      linarith
  have hbdd : ∀ x : EuclideanSpace ℝ (Fin n),
      BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin n) =>
        u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x⟫ / ε) := by
    intro x
    refine ⟨M + ‖x‖ ^ 2 / (2 * ε), ?_⟩
    rintro _ ⟨y, rfl⟩
    have h1 : u y - ‖y - x‖ ^ 2 / (2 * ε) ≤ M := by
      have hu : u y ≤ M := (abs_le.mp (hbound y)).2
      have hsq : 0 ≤ ‖y - x‖ ^ 2 / (2 * ε) := by positivity
      linarith
    have heq : u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x⟫ / ε =
        u y - ‖y - x‖ ^ 2 / (2 * ε) + ‖x‖ ^ 2 / (2 * ε) := by
      rw [norm_sub_sq_real]
      have hε0 : ε ≠ 0 := hε.ne'
      field_simp [hε0]
      ring
    linarith
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab => ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  rw [hrew (a • x + b • z), hrew x, hrew z]
  refine ciSup_le fun y => ?_
  have hle_x : u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x⟫ / ε ≤
      ⨆ w : EuclideanSpace ℝ (Fin n), (u w - ‖w‖ ^ 2 / (2 * ε) + ⟪w, x⟫ / ε) :=
    le_ciSup (hbdd x) y
  have hle_z : u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, z⟫ / ε ≤
      ⨆ w : EuclideanSpace ℝ (Fin n), (u w - ‖w‖ ^ 2 / (2 * ε) + ⟪w, z⟫ / ε) :=
    le_ciSup (hbdd z) y
  have haff : u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, a • x + b • z⟫ / ε =
      a * (u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x⟫ / ε) +
        b * (u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, z⟫ / ε) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hε0 : ε ≠ 0 := hε.ne'
    have hsum : a * (u y - ‖y‖ ^ 2 / (2 * ε)) + b * (u y - ‖y‖ ^ 2 / (2 * ε)) =
        u y - ‖y‖ ^ 2 / (2 * ε) := by
      rw [← add_mul, hab, one_mul]
    calc u y - ‖y‖ ^ 2 / (2 * ε) + (a * ⟪y, x⟫ + b * ⟪y, z⟫) / ε
        = (a * (u y - ‖y‖ ^ 2 / (2 * ε)) + b * (u y - ‖y‖ ^ 2 / (2 * ε))) +
            (a * (⟪y, x⟫ / ε) + b * (⟪y, z⟫ / ε)) := by
          rw [hsum]; field_simp [hε0]
      _ = a * (u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, x⟫ / ε) +
            b * (u y - ‖y‖ ^ 2 / (2 * ε) + ⟪y, z⟫ / ε) := by ring
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left hle_x ha) (mul_le_mul_of_nonneg_left hle_z hb)

/-- Semiconvexity form of Proposition F.2(ii) (`appendix-sup-convolution.tex`, line 55):
`-u^ε` is semiconcave with constant `1 / ε` in the sense of `IsSemiconcaveWith`. -/
theorem isSemiconcaveWith_neg_quadraticSupConvolution {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ y, |u y| ≤ M) :
    IsSemiconcaveWith (1 / ε) (-quadraticSupConvolution ε u) := by
  have hconv := convexOn_quadraticSupConvolution_add_sq hε hbound
  intro x h
  have hmid := hconv.2 (Set.mem_univ (x + h)) (Set.mem_univ (x - h))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (x + h) + (1 / 2 : ℝ) • (x - h) = x := by
    ext i; simp; ring
  rw [hcomb] at hmid
  simp only [smul_eq_mul] at hmid
  have hpar : ‖x + h‖ ^ 2 + ‖x - h‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖h‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  simp only [Pi.neg_apply]
  have hε0 : ε ≠ 0 := hε.ne'
  have hdiff : (‖x + h‖ ^ 2 / (2 * ε) + ‖x - h‖ ^ 2 / (2 * ε)) - 2 * (‖x‖ ^ 2 / (2 * ε)) =
      1 / ε * ‖h‖ ^ 2 := by
    have : ‖x + h‖ ^ 2 / (2 * ε) + ‖x - h‖ ^ 2 / (2 * ε) - 2 * (‖x‖ ^ 2 / (2 * ε)) =
        (‖x + h‖ ^ 2 + ‖x - h‖ ^ 2 - 2 * ‖x‖ ^ 2) / (2 * ε) := by ring
    rw [this, hpar]
    field_simp [hε0]
    ring
  linarith

/-- Inf-convolution dual of Proposition F.2(ii) (`appendix-sup-convolution.tex`, lines 39–55):
If `ε > 0` and `|u y| ≤ M` for all `y`, then `x ↦ u_ε(x) - ‖x‖² / (2 * ε)` is concave on `ℝⁿ`. -/
theorem concaveOn_quadraticInfConvolution_sub_sq {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ y, |u y| ≤ M) :
    ConcaveOn ℝ Set.univ (fun x => quadraticInfConvolution ε u x - ‖x‖ ^ 2 / (2 * ε)) := by
  have hneg : ∀ y, |(-u) y| ≤ M := fun y => by simpa using hbound y
  have hconv := (convexOn_quadraticSupConvolution_add_sq hε hneg).neg
  convert hconv using 1
  ext x
  rw [Pi.neg_apply, quadraticInfConvolution_eq_neg_quadraticSupConvolution]
  ring

/-- Semiconcavity of the quadratic inf-convolution (`appendix-sup-convolution.tex`, lines 39–55):
`u_ε` is semiconcave with constant `1 / ε` in the sense of `IsSemiconcaveWith`. -/
theorem isSemiconcaveWith_quadraticInfConvolution {n : ℕ} {ε M : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hbound : ∀ y, |u y| ≤ M) :
    IsSemiconcaveWith (1 / ε) (quadraticInfConvolution ε u) := by
  have hneg : ∀ y, |(-u) y| ≤ M := fun y => by simpa using hbound y
  have hsemi := isSemiconcaveWith_neg_quadraticSupConvolution hε hneg
  intro x h
  have := hsemi x h
  simp only [Pi.neg_apply, quadraticInfConvolution_eq_neg_quadraticSupConvolution] at this ⊢
  exact this

end AnalysisBase.Convex
