/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Normalization
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# Densities of `TD²ψ`: uniqueness, linearity and `energyA`

Preparation for Proposition 5.7 of `main_lipschitz_final.tex` (lines 1786–1941). The density of
`TD²ψ ∈ L¹(Ω; ℝ²)` is unique a.e. (the fundamental lemma of the calculus of variations on the open
set `Ω`), so `energyA`, which reads a density through `Classical.choose`, is `π⁻¹ ∫ |g|` for
*every* density `g`. Densities add, subtract and scale with the functions they belong to.
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter

variable {Ω : Set (ℝ × ℝ)}

/-! ### Linearity of the pairing and of densities -/

theorem TD2Pairing_sub {ψ ψ' Φ₁ Φ₂ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω)
    (hψ' : IntegrableOn ψ' Ω) (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) :
    TD2Pairing Ω (fun p => ψ p - ψ' p) Φ₁ Φ₂ =
      TD2Pairing Ω ψ Φ₁ Φ₂ - TD2Pairing Ω ψ' Φ₁ Φ₂ := by
  have t1 := isTestFn_dx (isTestFn_dy h1)
  have t2 := (isTestFn_dx (isTestFn_dx h2)).sub (isTestFn_dy (isTestFn_dy h2))
  rw [TD2Pairing_eq (ψ := fun p => ψ p - ψ' p) (hψ.sub hψ') h1 h2, TD2Pairing_eq hψ h1 h2,
    TD2Pairing_eq hψ' h1 h2]
  simp only [sub_mul]
  rw [integral_sub (t1.integrableOn_mul hψ) (t1.integrableOn_mul hψ'),
    integral_sub (t2.integrableOn_mul hψ) (t2.integrableOn_mul hψ')]
  ring

theorem TD2Pairing_add {ψ ψ' Φ₁ Φ₂ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω)
    (hψ' : IntegrableOn ψ' Ω) (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) :
    TD2Pairing Ω (fun p => ψ p + ψ' p) Φ₁ Φ₂ =
      TD2Pairing Ω ψ Φ₁ Φ₂ + TD2Pairing Ω ψ' Φ₁ Φ₂ := by
  have t1 := isTestFn_dx (isTestFn_dy h1)
  have t2 := (isTestFn_dx (isTestFn_dx h2)).sub (isTestFn_dy (isTestFn_dy h2))
  rw [TD2Pairing_eq (ψ := fun p => ψ p + ψ' p) (hψ.add hψ') h1 h2, TD2Pairing_eq hψ h1 h2,
    TD2Pairing_eq hψ' h1 h2]
  simp only [add_mul]
  rw [integral_add (t1.integrableOn_mul hψ) (t1.integrableOn_mul hψ'),
    integral_add (t2.integrableOn_mul hψ) (t2.integrableOn_mul hψ')]
  ring

theorem TD2Pairing_smul {ψ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (c : ℝ) :
    TD2Pairing Ω (fun p => c * ψ p) Φ₁ Φ₂ = c * TD2Pairing Ω ψ Φ₁ Φ₂ := by
  unfold TD2Pairing
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

theorem HasTD2Density.sub {ψ ψ' a b a' b' : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω)
    (hψ' : IntegrableOn ψ' Ω) (h : HasTD2Density Ω ψ a b) (h' : HasTD2Density Ω ψ' a' b') :
    HasTD2Density Ω (fun p => ψ p - ψ' p) (fun p => a p - a' p) (fun p => b p - b' p) := by
  refine ⟨h.1.sub h'.1, h.2.1.sub h'.2.1, fun Φ₁ Φ₂ h1 h2 => ?_⟩
  have ia : IntegrableOn (fun p => a p * Φ₁ p + b p * Φ₂ p) Ω :=
    (h1.integrableOn_mul h.1).add (h2.integrableOn_mul h.2.1)
  have ia' : IntegrableOn (fun p => a' p * Φ₁ p + b' p * Φ₂ p) Ω :=
    (h1.integrableOn_mul h'.1).add (h2.integrableOn_mul h'.2.1)
  rw [TD2Pairing_sub hψ hψ' h1 h2, h.2.2 Φ₁ Φ₂ h1 h2, h'.2.2 Φ₁ Φ₂ h1 h2,
    ← integral_sub ia ia']
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

theorem HasTD2Density.add {ψ ψ' a b a' b' : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω)
    (hψ' : IntegrableOn ψ' Ω) (h : HasTD2Density Ω ψ a b) (h' : HasTD2Density Ω ψ' a' b') :
    HasTD2Density Ω (fun p => ψ p + ψ' p) (fun p => a p + a' p) (fun p => b p + b' p) := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun Φ₁ Φ₂ h1 h2 => ?_⟩
  have ia : IntegrableOn (fun p => a p * Φ₁ p + b p * Φ₂ p) Ω :=
    (h1.integrableOn_mul h.1).add (h2.integrableOn_mul h.2.1)
  have ia' : IntegrableOn (fun p => a' p * Φ₁ p + b' p * Φ₂ p) Ω :=
    (h1.integrableOn_mul h'.1).add (h2.integrableOn_mul h'.2.1)
  rw [TD2Pairing_add hψ hψ' h1 h2, h.2.2 Φ₁ Φ₂ h1 h2, h'.2.2 Φ₁ Φ₂ h1 h2,
    ← integral_add ia ia']
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

theorem HasTD2Density.smul {ψ a b : ℝ × ℝ → ℝ} (c : ℝ) (h : HasTD2Density Ω ψ a b) :
    HasTD2Density Ω (fun p => c * ψ p) (fun p => c * a p) (fun p => c * b p) := by
  refine ⟨h.1.const_mul c, h.2.1.const_mul c, fun Φ₁ Φ₂ h1 h2 => ?_⟩
  rw [TD2Pairing_smul, h.2.2 Φ₁ Φ₂ h1 h2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

theorem hasTD2Density_zero : HasTD2Density Ω (fun _ => (0 : ℝ)) (fun _ => 0) (fun _ => 0) := by
  refine ⟨integrableOn_zero, integrableOn_zero, fun Φ₁ Φ₂ _ _ => ?_⟩
  simp [TD2Pairing]

/-! ### Uniqueness of the density and `energyA` -/

theorem HasTD2Density.ae_eq (hΩ : IsOpen Ω) {ψ a b a' b' : ℝ × ℝ → ℝ}
    (h : HasTD2Density Ω ψ a b) (h' : HasTD2Density Ω ψ a' b') :
    a =ᵐ[volume.restrict Ω] a' ∧ b =ᵐ[volume.restrict Ω] b' := by
  constructor
  · have := ae_eq_zero_of_test hΩ (G := fun p => a p - a' p) (h.1.sub h'.1) fun Φ hΦ => by
      have e := (h.2.2 Φ (fun _ => 0) hΦ isTestFn_zero).symm.trans
        (h'.2.2 Φ (fun _ => 0) hΦ isTestFn_zero)
      simp only [mul_zero, add_zero] at e
      simp only [sub_mul]
      rw [integral_sub (hΦ.integrableOn_mul h.1) (hΦ.integrableOn_mul h'.1), e, sub_self]
    filter_upwards [this] with p hp using sub_eq_zero.1 hp
  · have := ae_eq_zero_of_test hΩ (G := fun p => b p - b' p) (h.2.1.sub h'.2.1) fun Φ hΦ => by
      have e := (h.2.2 (fun _ => 0) Φ isTestFn_zero hΦ).symm.trans
        (h'.2.2 (fun _ => 0) Φ isTestFn_zero hΦ)
      simp only [mul_zero, zero_add] at e
      simp only [sub_mul]
      rw [integral_sub (hΦ.integrableOn_mul h.2.1) (hΦ.integrableOn_mul h'.2.1), e, sub_self]
    filter_upwards [this] with p hp using sub_eq_zero.1 hp

/-- `energyA` is `π⁻¹ ∫_Ω |g|` for every density `g` of `TD²ψ` (the density is unique a.e.). -/
theorem energyA_eq (hΩ : IsOpen Ω) {ψ a b : ℝ × ℝ → ℝ} (h : HasTD2Density Ω ψ a b) :
    energyA Ω ψ = π⁻¹ * ∫ p in Ω, √(a p ^ 2 + b p ^ 2) := by
  have hex : ∃ g : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ), HasTD2Density Ω ψ g.1 g.2 := ⟨(a, b), h⟩
  unfold energyA
  simp only [hex, ↓reduceDIte]
  congr 1
  have hc : HasTD2Density Ω ψ (Classical.choose hex).1 (Classical.choose hex).2 :=
    Classical.choose_spec hex
  obtain ⟨e1, e2⟩ := hc.ae_eq hΩ h
  refine integral_congr_ae ?_
  filter_upwards [e1, e2] with p h1 h2
  rw [h1, h2]

end CrowdCollision
