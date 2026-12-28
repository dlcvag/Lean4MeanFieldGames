/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.ZeroEnergy
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# Equation (4.12): the BD norm of `D^⊥ψ`

For `ψ ∈ W^{1,1}(Ω)` with weak gradient `(g₁, g₂)`, the symmetric gradient pairing of
`D^⊥ψ = (g₂, -g₁)` with a symmetric test field `Σ` equals the pairing `⟨TD²ψ, Φ⟩` with
`Φ₁ = (σ₁₁ - σ₂₂)/2`, `Φ₂ = -σ₁₂`, and `|Σ| ≤ 1` iff `|Φ| ≤ 1/√2` (up to the choice of `Σ`).
-/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter

variable {Ω : Set (ℝ × ℝ)}

theorem dx_lin {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (a b : ℝ) :
    dx (fun p => a * f p + b * g p) = fun p => a * dx f p + b * dx g p := by
  funext p
  have h1 := dx_const_mul (hf p) a
  have h2 := dx_const_mul (hg p) b
  unfold dx at *
  rw [fderiv_fun_add ((hf p).const_mul a) ((hg p).const_mul b)]
  simp only [ContinuousLinearMap.add_apply]
  rw [h1, h2]

theorem dy_lin {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (a b : ℝ) :
    dy (fun p => a * f p + b * g p) = fun p => a * dy f p + b * dy g p := by
  funext p
  have h1 := dy_const_mul (hf p) a
  have h2 := dy_const_mul (hg p) b
  unfold dy at *
  rw [fderiv_fun_add ((hf p).const_mul a) ((hg p).const_mul b)]
  simp only [ContinuousLinearMap.add_apply]
  rw [h1, h2]

theorem IsTestFn.lin {f g : ℝ × ℝ → ℝ} (hf : IsTestFn Ω f) (hg : IsTestFn Ω g) (a b : ℝ) :
    IsTestFn Ω (fun p => a * f p + b * g p) := by
  have h := (hf.const_mul a).sub ((hg.const_mul (-b)))
  convert h using 2 with p
  ring

theorem integral4 {f1 f2 f3 f4 : ℝ × ℝ → ℝ} (h1 : IntegrableOn f1 Ω) (h2 : IntegrableOn f2 Ω)
    (h3 : IntegrableOn f3 Ω) (h4 : IntegrableOn f4 Ω) :
    ∫ p in Ω, (f1 p + f2 p - f3 p - f4 p) =
      (∫ p in Ω, f1 p) + (∫ p in Ω, f2 p) - (∫ p in Ω, f3 p) - ∫ p in Ω, f4 p := by
  have h12 : IntegrableOn (fun p => f1 p + f2 p) Ω := h1.add h2
  have h123 : IntegrableOn (fun p => f1 p + f2 p - f3 p) Ω := h12.sub h3
  rw [integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2]

theorem pair_eq {ψ g₁ g₂ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω) (hg₁ : IntegrableOn g₁ Ω)
    (hg₂ : IntegrableOn g₂ Ω) (hg : HasWeakGrad Ω ψ g₁ g₂) {s11 s12 s22 : ℝ × ℝ → ℝ}
    (h11 : IsTestFn Ω s11) (h12 : IsTestFn Ω s12) (h22 : IsTestFn Ω s22) :
    symGradPairing Ω g₂ (fun p => -g₁ p) s11 s12 s22 =
      TD2Pairing Ω ψ (fun p => 1 / 2 * s11 p + (-1 / 2) * s22 p) (fun p => -1 * s12 p) := by
  have d11 : Differentiable ℝ s11 := h11.1.differentiable (by simp)
  have d12 : Differentiable ℝ s12 := h12.1.differentiable (by simp)
  have d22 : Differentiable ℝ s22 := h22.1.differentiable (by simp)
  have dy11 : Differentiable ℝ (dy s11) := (contDiff_dy h11.1).differentiable (by simp)
  have dy22 : Differentiable ℝ (dy s22) := (contDiff_dy h22.1).differentiable (by simp)
  have dx12 : Differentiable ℝ (dx s12) := (contDiff_dx h12.1).differentiable (by simp)
  have dy12 : Differentiable ℝ (dy s12) := (contDiff_dy h12.1).differentiable (by simp)
  have e1 : dx (dy (fun p => 1 / 2 * s11 p + (-1 / 2) * s22 p)) =
      fun p => 1 / 2 * dx (dy s11) p + (-1 / 2) * dx (dy s22) p := by
    rw [dy_lin d11 d22, dx_lin dy11 dy22]
  have e2 : dx (dx (fun p => -1 * s12 p)) = fun p => -1 * dx (dx s12) p := by
    rw [dx_cmul d12, dx_cmul dx12]
  have e3 : dy (dy (fun p => -1 * s12 p)) = fun p => -1 * dy (dy s12) p := by
    rw [dy_cmul d12, dy_cmul dy12]
  have iψ : ∀ {φ}, IsTestFn Ω φ → IntegrableOn (fun p => ψ p * φ p) Ω :=
    fun h => h.integrableOn_mul hψ
  have t1 := iψ (isTestFn_dx (isTestFn_dy h11))
  have t2 := iψ (isTestFn_dy (isTestFn_dy h12))
  have t3 := iψ (isTestFn_dx (isTestFn_dx h12))
  have t4 := iψ (isTestFn_dx (isTestFn_dy h22))
  have a1 : ∫ p in Ω, g₂ p * dx s11 p = -∫ p in Ω, ψ p * dx (dy s11) p := by
    have := (hg _ (isTestFn_dx h11)).2
    have e : ∫ p in Ω, ψ p * dx (dy s11) p = ∫ p in Ω, ψ p * dy (dx s11) p := by
      simp_rw [dx_dy_comm h11.1]
    rw [e]; linarith
  have a2 : ∫ p in Ω, g₂ p * dy s12 p = -∫ p in Ω, ψ p * dy (dy s12) p := by
    have := (hg _ (isTestFn_dy h12)).2
    linarith
  have a3 : ∫ p in Ω, g₁ p * dx s12 p = -∫ p in Ω, ψ p * dx (dx s12) p := by
    have := (hg _ (isTestFn_dx h12)).1
    linarith
  have a4 : ∫ p in Ω, g₁ p * dy s22 p = -∫ p in Ω, ψ p * dx (dy s22) p := by
    have := (hg _ (isTestFn_dy h22)).1
    linarith
  have L : ∫ p in Ω, (g₂ p * (dx s11 p + dy s12 p) + -g₁ p * (dx s12 p + dy s22 p)) =
      ∫ p in Ω, (g₂ p * dx s11 p + g₂ p * dy s12 p - g₁ p * dx s12 p - g₁ p * dy s22 p) :=
    integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
  have R : ∫ p in Ω, ψ p * (2 * (1 / 2 * dx (dy s11) p + (-1 / 2) * dx (dy s22) p) +
        (-1 * dx (dx s12) p - -1 * dy (dy s12) p)) =
      ∫ p in Ω, (ψ p * dx (dy s11) p + ψ p * dy (dy s12) p - ψ p * dx (dx s12) p
        - ψ p * dx (dy s22) p) :=
    integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
  unfold symGradPairing TD2Pairing
  rw [e1, e2, e3]
  simp only
  rw [R, L, integral4 t1 t2 t3 t4,
    integral4 ((isTestFn_dx h11).integrableOn_mul hg₂) ((isTestFn_dy h12).integrableOn_mul hg₂)
      ((isTestFn_dx h12).integrableOn_mul hg₁) ((isTestFn_dy h22).integrableOn_mul hg₁),
    a1, a2, a3, a4]
  ring

/-- **Equation (4.12)** (`eq:dense_BD_norm`, line 919): for `ψ ∈ W^{1,1}(Ω)` with weak gradient
`(g₁, g₂)`, the field `D^⊥ψ = (g₂, -g₁)` has `|E(D^⊥ψ)|(Ω) = 2^{-1/2} |TD²ψ|(Ω)`, hence
`‖D^⊥ψ‖_{BD} = ‖Dψ‖_{L¹} + 2^{-1/2} |TD²ψ|(Ω)`; in particular `D^⊥ψ ∈ BD(Ω)` when
`TD²ψ ∈ 𝓜(Ω; ℝ²)`. -/
theorem bdNorm_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ g₁ g₂ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ Ω) (hg₁ : IntegrableOn g₁ Ω) (hg₂ : IntegrableOn g₂ Ω)
    (hg : HasWeakGrad Ω ψ g₁ g₂) :
    symGradVariation Ω g₂ (fun p => -g₁ p) = ENNReal.ofReal (1 / √2) * TD2Variation Ω ψ ∧
    bdNorm Ω g₂ (fun p => -g₁ p) =
      ENNReal.ofReal (∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2)) +
        ENNReal.ofReal (1 / √2) * TD2Variation Ω ψ := by
  have hs0 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (0 : ℝ) ≤ 1 / √2 := by positivity
  have hcs : 1 / √2 * √2 = 1 := by field_simp
  have hcsq : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, hsq]; simp
  have key : symGradVariation Ω g₂ (fun p => -g₁ p) =
      ENNReal.ofReal (1 / √2) * TD2Variation Ω ψ := by
    apply le_antisymm
    · refine iSup_le fun s11 => iSup_le fun s12 => iSup_le fun s22 => iSup_le fun h11 =>
        iSup_le fun h12 => iSup_le fun h22 => iSup_le fun hn => ?_
      rw [pair_eq hψ hg₁ hg₂ hg h11 h12 h22]
      have t1 : IsTestFn Ω (fun p => √2 * (1 / 2 * s11 p + (-1 / 2) * s22 p)) :=
        (h11.lin h22 _ _).const_mul _
      have t2 : IsTestFn Ω (fun p => √2 * (-1 * s12 p)) := (h12.const_mul (-1)).const_mul _
      have hb : ∀ p, (√2 * (1 / 2 * s11 p + (-1 / 2) * s22 p)) ^ 2 + (√2 * (-1 * s12 p)) ^ 2 ≤ 1 :=
        fun p => by
          have := hn p
          rw [mul_pow, mul_pow, hsq]
          nlinarith [sq_nonneg (s11 p + s22 p)]
      have eq : TD2Pairing Ω ψ (fun p => 1 / 2 * s11 p + (-1 / 2) * s22 p)
          (fun p => -1 * s12 p) = 1 / √2 * TD2Pairing Ω ψ (fun p => √2 * (1 / 2 * s11 p +
            (-1 / 2) * s22 p)) (fun p => √2 * (-1 * s12 p)) := by
        rw [← TD2Pairing_const_mul t1 t2]
        congr 1
        · funext p; rw [← mul_assoc, hcs, one_mul]
        · funext p; rw [← mul_assoc, hcs, one_mul]
      rw [eq, ENNReal.ofReal_mul hc, TD2Variation]
      refine mul_le_mul' le_rfl ?_
      exact le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le t1 (le_iSup_of_le t2
        (le_iSup_of_le hb le_rfl))))
    · rw [TD2Variation]
      simp only [ENNReal.mul_iSup]
      refine iSup_le fun Φ1 => iSup_le fun Φ2 => iSup_le fun h1 => iSup_le fun h2 =>
        iSup_le fun hn => ?_
      have u11 : IsTestFn Ω (fun p => 1 / √2 * Φ1 p) := h1.const_mul _
      have u12 : IsTestFn Ω (fun p => -(1 / √2) * Φ2 p) := h2.const_mul _
      have u22 : IsTestFn Ω (fun p => -(1 / √2) * Φ1 p) := h1.const_mul _
      have hb : ∀ p, (1 / √2 * Φ1 p) ^ 2 + 2 * (-(1 / √2) * Φ2 p) ^ 2 +
          (-(1 / √2) * Φ1 p) ^ 2 ≤ 1 := fun p => by
        have := hn p
        simp only [mul_pow, neg_sq, hcsq]
        nlinarith
      have eq : symGradPairing Ω g₂ (fun p => -g₁ p) (fun p => 1 / √2 * Φ1 p)
          (fun p => -(1 / √2) * Φ2 p) (fun p => -(1 / √2) * Φ1 p) =
          1 / √2 * TD2Pairing Ω ψ Φ1 Φ2 := by
        rw [pair_eq hψ hg₁ hg₂ hg u11 u12 u22, ← TD2Pairing_const_mul h1 h2]
        congr 1
        · funext p; ring
        · funext p; ring
      rw [← ENNReal.ofReal_mul hc, ← eq]
      exact le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le u11
        (le_iSup_of_le u12 (le_iSup_of_le u22 (le_iSup_of_le hb le_rfl))))))
  refine ⟨key, ?_⟩
  have hint : ∫ p in Ω, √(g₂ p ^ 2 + (fun p => -g₁ p) p ^ 2) = ∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun p => by simp only [neg_sq, add_comm])
  rw [bdNorm, key, hint]

end CrowdCollision
