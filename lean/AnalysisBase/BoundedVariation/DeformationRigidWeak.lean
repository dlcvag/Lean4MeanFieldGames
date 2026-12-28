/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.BoundedVariation.DeformationBasic
import AnalysisBase.BoundedVariation.DeformationTensor

/-!
# The weak form of zero deformation

If `|ε(u)|(Ω) = 0`, then `∫_Ω (uₐ ∂ᵦψ + uᵦ ∂ₐψ) = 0` for every smooth `ψ` with compact support
in `Ω` and every pair of indices `a, b`: the tensor field with entries `ψ` at `(a, b)` and `(b, a)`
(and `2ψ` at `(a, a)` when `a = b`), scaled to have Frobenius norm at most one, is a competitor
in the supremum, and so is its negative.

* `bdKer_sym_pairing_eq_zero`: the identity.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- The indicator weights of the entries `(a, b)` and `(b, a)`. -/
noncomputable def bdKerWeight (a b i j : Fin d) : ℝ :=
  (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)

theorem bdKerWeight_symm (a b i j : Fin d) : bdKerWeight a b i j = bdKerWeight a b j i := by
  unfold bdKerWeight
  rw [add_comm]
  simp only [and_comm]

theorem bdKerWeight_sq_le (a b : Fin d) : ∑ i, ∑ j, bdKerWeight a b i j ^ 2 ≤ 4 := by
  unfold bdKerWeight
  by_cases hab : a = b
  · subst hab
    simp [← two_mul, ite_and]
    norm_num
  · have h1 : ∀ i j : Fin d, ((if i = a ∧ j = b then (1 : ℝ) else 0) +
        (if i = b ∧ j = a then 1 else 0)) ^ 2 =
        (if i = a ∧ j = b then (1 : ℝ) else 0) + (if i = b ∧ j = a then 1 else 0) := by
      intro i j
      by_cases h1 : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h1
        simp [hab, Ne.symm hab]
      · by_cases h2 : i = b ∧ j = a
        · obtain ⟨rfl, rfl⟩ := h2
          simp [hab, Ne.symm hab]
        · simp [h1, h2]
    simp_rw [h1, Finset.sum_add_distrib]
    simp [ite_and]
    norm_num

theorem bdKer_sum_ite (p q : Fin d) (F : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, (if i = p ∧ j = q then F i j else 0) = F p q := by
  rw [Finset.sum_eq_single p]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The pairing is nonpositive, the one-sided form of the identity. -/
theorem bdKer_sym_pairing_le_zero {Ω : Set (E d)} {u : E d → E d}
    (h0 : deformationVariation Ω u = 0)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω)
    (a b : Fin d) :
    ∫ x in Ω, (u x a * coordDeriv ψ b x + u x b * coordDeriv ψ a x) ≤ 0 := by
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set t : ℝ := 1 / (2 * (M + 1)) with ht
  have htpos : 0 < t := by positivity
  have hψb : ∀ x, |ψ x| ≤ M := fun x => by simpa using hM x
  let Φ : SymUnitTensorField d Ω :=
    { val := fun i j x => t * bdKerWeight a b i j * ψ x
      smooth := fun i j => contDiff_const.mul hψ
      compact := fun i j => hc.mul_left
      inside := fun i j => (tsupport_mul_subset_right).trans hs
      symm := fun i j => by funext x; rw [bdKerWeight_symm]
      bound := fun x => by
        have h1 : ∀ i j, (t * bdKerWeight a b i j * ψ x) ^ 2 =
            (t * ψ x) ^ 2 * bdKerWeight a b i j ^ 2 := fun i j => by ring
        simp_rw [h1, ← Finset.mul_sum]
        have h2 : (t * ψ x) ^ 2 ≤ 1 / 4 := by
          have h3 : |t * ψ x| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_pos htpos]
            calc t * |ψ x| ≤ t * M := mul_le_mul_of_nonneg_left (hψb x) htpos.le
              _ ≤ 1 / 2 := by
                rw [ht, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                nlinarith
          have := sq_abs (t * ψ x)
          nlinarith [abs_nonneg (t * ψ x)]
        have := bdKerWeight_sq_le a b
        calc (t * ψ x) ^ 2 * ∑ i, ∑ j, bdKerWeight a b i j ^ 2 ≤ 1 / 4 * 4 :=
              mul_le_mul h2 this (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
                sq_nonneg _) (by norm_num)
          _ = 1 := by norm_num }
  have hP : ∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x =
      t * ∫ x in Ω, (u x a * coordDeriv ψ b x + u x b * coordDeriv ψ a x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hd : DifferentiableAt ℝ ψ x := hψ.differentiable (by simp) x
    have : ∀ i j : Fin d, coordDeriv (Φ.val i j) j x = t * bdKerWeight a b i j * coordDeriv ψ j x :=
      fun i j => coordDeriv_const_mul _ hd j
    have e : ∀ i j : Fin d, (u x) i * coordDeriv (Φ.val i j) j x =
        (if i = a ∧ j = b then (u x) i * t * coordDeriv ψ j x else 0) +
        (if i = b ∧ j = a then (u x) i * t * coordDeriv ψ j x else 0) := by
      intro i j
      rw [this]
      unfold bdKerWeight
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, bdKer_sum_ite]
    ring
  have hle : ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x) ≤
      deformationVariation Ω u :=
    le_iSup (fun Φ : SymUnitTensorField d Ω =>
      ENNReal.ofReal (∫ x in Ω, ∑ i, ∑ j, u x i * coordDeriv (Φ.val i j) j x)) Φ
  rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, hP] at hle
  by_contra hcon
  push Not at hcon
  nlinarith

/-- **The weak form of zero deformation.** -/
theorem bdKer_sym_pairing_eq_zero {Ω : Set (E d)} {u : E d → E d}
    (h0 : deformationVariation Ω u = 0)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω)
    (a b : Fin d) :
    ∫ x in Ω, (u x a * coordDeriv ψ b x + u x b * coordDeriv ψ a x) = 0 := by
  refine le_antisymm (bdKer_sym_pairing_le_zero h0 hψ hc hs a b) ?_
  have h := bdKer_sym_pairing_le_zero h0 (ψ := fun x => -ψ x) hψ.neg hc.neg
    (by change tsupport (-ψ) ⊆ Ω; rwa [tsupport_neg]) a b
  have e : ∀ x, u x a * coordDeriv (fun x => -ψ x) b x + u x b * coordDeriv (fun x => -ψ x) a x =
      -(u x a * coordDeriv ψ b x + u x b * coordDeriv ψ a x) := fun x => by
    simp only [coordDeriv_neg]; ring
  simp_rw [e, integral_neg] at h
  linarith

end AnalysisBase.BoundedVariation
