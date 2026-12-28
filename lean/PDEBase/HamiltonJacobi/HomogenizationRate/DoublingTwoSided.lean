/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HomogenizationRate.DoublingUpper

/-!
# The two-sided doubling estimate

The book proves `u^ε - u ≤ C ε^{1/3}` and gets the other inequality "by a symmetric argument"
(Tran, `chapter-periodic.tex`, line 2572). Here the symmetry is the reflection
`(H, c, w, u^ε, u) ↦ (-H(·, -p), -c(-p), -w(·, -p), -u^ε, -u)` of the data, which swaps the roles of
sub- and supersolution and keeps all constants. The estimate `Valid.upper_bound` applied to the
reflected data bounds `u - u^ε`.

## Main declarations

* `PDEBase.HamiltonJacobi.RateData.neg`
* `PDEBase.HamiltonJacobi.RateData.Valid.abs_bound`
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

namespace RateData

variable {n : ℕ}

/-- The reflected data. -/
def neg (D : RateData n) : RateData n where
  H := fun y p => -D.H y (-p)
  c := fun p => -D.c (-p)
  w := fun ξ p => -D.w ξ (-p)
  uE := fun z => -D.uE z
  uu := fun z => -D.uu z
  ε := D.ε
  ρ := D.ρ
  δ := D.δ
  Lξ := D.Lξ
  M := D.M
  B := D.B
  R := D.R
  LH := D.LH
  Lc := D.Lc
  L := D.L
  C := D.C
  M0 := D.M0

/-- The reflected data are valid when `u^ε` is also a supersolution and `u` a subsolution. -/
lemma Valid.neg {D : RateData n} (hD : D.Valid)
    (hsup' : IsViscositySupersolution (Ioi (0 : ℝ))
      (fun _ x ℓ
          => D.H (D.ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
      D.uE)
    (hsub' : IsViscositySubsolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => D.c ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
      D.uu) :
    D.neg.Valid where
  hε := hD.hε
  hε1 := hD.hε1
  hρ := hD.hρ
  hρ1 := hD.hρ1
  hδ := hD.hδ
  hLξ := hD.hLξ
  hM := hD.hM
  hB := hD.hB
  hLH := hD.hLH
  hLc := hD.hLc
  hL := hD.hL
  hC := hD.hC
  hM0 := hD.hM0
  hRR1 := hD.hRR1
  hsmall := hD.hsmall
  hLξsmall := hD.hLξsmall
  hw := hD.hw.neg
  hHL := by
    intro y y' A A' hA hA'
    have h := hD.hHL y y' (-A) (-A') (by rw [norm_neg]; exact hA) (by rw [norm_neg]; exact hA')
    have e : -D.H y (-A) - -D.H y' (-A') = -(D.H y (-A) - D.H y' (-A')) := by ring
    have e2 : ‖-A - -A'‖ = ‖A - A'‖ := by rw [neg_sub_neg, norm_sub_rev]
    show |-D.H y (-A) - -D.H y' (-A')| ≤ D.LH * (‖y - y'‖ + ‖A - A'‖)
    rw [e, abs_neg]
    rwa [e2] at h
  hcL := by
    intro A A' hA hA'
    have h := hD.hcL (-A) (-A') (by rw [norm_neg]; exact hA) (by rw [norm_neg]; exact hA')
    have e : -D.c (-A) - -D.c (-A') = -(D.c (-A) - D.c (-A')) := by ring
    have e2 : ‖-A - -A'‖ = ‖A - A'‖ := by rw [neg_sub_neg, norm_sub_rev]
    show |-D.c (-A) - -D.c (-A')| ≤ D.Lc * ‖A - A'‖
    rw [e, abs_neg]
    rwa [e2] at h
  hsub := by
    have h := (isViscositySupersolution_iff_neg _ _ _).mp hsup'
    have e : (fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin n)) ℓ =>
        D.neg.H (D.neg.ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
        = fun _ x p => -D.H (D.ε⁻¹ • x)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (-p)) := by
      funext t x ℓ
      show -D.H (D.ε⁻¹ • x) (-((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) = _
      rw [map_neg]
    rw [e]
    exact h
  hsup := by
    have h := isViscositySupersolution_neg_of_sub hsub'
    have e : (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin n)) ℓ =>
        D.neg.c ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
        = fun _ _ p =>
          -D.c ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (-p)) := by
      funext t x ℓ
      show -D.c (-((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) = _
      rw [map_neg]
    rw [e]
    exact h
  hlipE := by
    intro t ht s hs x y
    have h := hD.hlipE t ht s hs x y
    show |-D.uE (t, x) - -D.uE (s, y)| ≤ _
    rwa [neg_sub_neg, abs_sub_comm]
  hlipU := by
    intro t ht s hs x y
    have h := hD.hlipU t ht s hs x y
    show |-D.uu (t, x) - -D.uu (s, y)| ≤ _
    rwa [neg_sub_neg, abs_sub_comm]
  hbd := by
    intro x
    show |-D.uE (0, x)| ≤ _
    rw [abs_neg]; exact hD.hbd x
  hinit := by
    intro x
    show -D.uu (0, x) = -D.uE (0, x)
    rw [hD.hinit x]

/-- **The two-sided doubling estimate**: for `t₁ ≥ 0` and every `x₁`,
`|u^ε(t₁, x₁) - u(t₁, x₁)| ≤ (L + C) ρ R₁ + 2 ε B + 2 K t₁`. -/
theorem Valid.abs_bound {D : RateData n} (hD : D.Valid)
    (hsup' : IsViscositySupersolution (Ioi (0 : ℝ))
      (fun _ x ℓ
          => D.H (D.ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
      D.uE)
    (hsub' : IsViscositySubsolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => D.c ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
      D.uu)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (x₁ : EuclideanSpace ℝ (Fin n)) :
    |D.uE (t₁, x₁) - D.uu (t₁, x₁)| ≤
      (D.L + D.C) * (D.ρ * D.R1) + 2 * D.ε * D.B + 2 * D.K * t₁ := by
  have h1 := hD.upper_bound ht₁ x₁
  have h3 : -D.uE (t₁, x₁) - -D.uu (t₁, x₁) ≤
      (D.L + D.C) * (D.ρ * D.R1) + 2 * D.ε * D.B + 2 * D.K * t₁ :=
    (hD.neg hsup' hsub').upper_bound ht₁ x₁
  rw [abs_le]
  constructor <;> linarith

end RateData

end PDEBase.HamiltonJacobi

end
