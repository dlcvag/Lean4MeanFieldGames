/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.PlaneBridge
import Papers.AshrafyanGomes2026.RecoveryW11
import Papers.AshrafyanGomes2026.ZeroEnergy
import Papers.AshrafyanGomes2026.KernelDisk
import Papers.AshrafyanGomes2026.Normalization
import Papers.AshrafyanGomes2026.RelaxedClosedness

/-!
# The `W^{1,1}` norm, and `|TD²ψ|(Ω)` under sums and scalings

The norm `‖u‖_{W^{1,1}} = ‖u‖_{L¹} + ‖Du‖_{L¹}` of the challenge's Proposition 4.4, with the
Euclidean norm of `Du`, is `w11`. The `W^{1,1}` norm is independent of the weak gradient chosen,
it satisfies the triangle inequality, and it is continuous for the convergence `TendstoW11`.
Also: `|TD²(ψ - ψ')|(Ω) ≤ |TD²ψ|(Ω) + |TD²ψ'|(Ω)` and `|TD²(cψ)|(Ω) = c |TD²ψ|(Ω)`.
-/

noncomputable section

namespace CrowdCollision

namespace Coerc

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {Ω : Set (ℝ × ℝ)}

/-- The `W^{1,1}` norm of `u` with weak gradient `(g₁, g₂)`. -/
def w11 (Ω : Set (ℝ × ℝ)) (u g₁ g₂ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in Ω, (|u p| + √(g₁ p ^ 2 + g₂ p ^ 2))

theorem norm_toPlane (a b : ℝ) : ‖toPlane (a, b)‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, toPlane]

theorem abs_sqrt_sub_sqrt_le (a b c d : ℝ) :
    |√(a ^ 2 + b ^ 2) - √(c ^ 2 + d ^ 2)| ≤ |a - c| + |b - d| := by
  have h := abs_norm_sub_norm_le (toPlane (a, b)) (toPlane (c, d))
  have e : toPlane (a, b) - toPlane (c, d) = toPlane (a - c, b - d) := by
    ext i; fin_cases i <;> simp [toPlane]
  rw [e, norm_toPlane, norm_toPlane, norm_toPlane] at h
  exact h.trans (AnalysisBase.Lp.sqrt_sq_add_sq_le_abs_add_abs _ _)

theorem integrableOn_w11 {u g₁ g₂ : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω) (h₁ : IntegrableOn g₁ Ω)
    (h₂ : IntegrableOn g₂ Ω) :
    IntegrableOn (fun p => |u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) Ω :=
  hu.abs.add (integrableOn_sqrt h₁ h₂)

theorem w11_nonneg (u g₁ g₂ : ℝ × ℝ → ℝ) : 0 ≤ w11 Ω u g₁ g₂ :=
  integral_nonneg fun _ => add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem integral_sqrt_le_w11 {u g₁ g₂ : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω)
    (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω) :
    ∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2) ≤ w11 Ω u g₁ g₂ :=
  integral_mono (integrableOn_sqrt h₁ h₂) (integrableOn_w11 hu h₁ h₂) fun p => by
    simp only
    linarith [abs_nonneg (u p)]

/-- The norm does not depend on the weak gradient. -/
theorem w11_congr (hΩ : IsOpen Ω) {u g₁ g₂ k₁ k₂ : ℝ × ℝ → ℝ} (hg₁ : IntegrableOn g₁ Ω)
    (hg₂ : IntegrableOn g₂ Ω) (hk₁ : IntegrableOn k₁ Ω) (hk₂ : IntegrableOn k₂ Ω)
    (hg : HasWeakGrad Ω u g₁ g₂) (hk : HasWeakGrad Ω u k₁ k₂) :
    w11 Ω u g₁ g₂ = w11 Ω u k₁ k₂ := by
  obtain ⟨e1, e2⟩ := Relaxed.weakGrad_unique hΩ hg₁ hg₂ hk₁ hk₂ hg hk
  refine integral_congr_ae ?_
  filter_upwards [e1, e2] with p h1 h2
  simp only [h1, h2]

/-- The triangle inequality. -/
theorem w11_add_le {u v g₁ g₂ k₁ k₂ : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω)
    (hv : IntegrableOn v Ω) (hg₁ : IntegrableOn g₁ Ω) (hg₂ : IntegrableOn g₂ Ω)
    (hk₁ : IntegrableOn k₁ Ω) (hk₂ : IntegrableOn k₂ Ω) :
    w11 Ω (fun p => u p + v p) (fun p => g₁ p + k₁ p) (fun p => g₂ p + k₂ p) ≤
      w11 Ω u g₁ g₂ + w11 Ω v k₁ k₂ := by
  unfold w11
  rw [← integral_add (integrableOn_w11 hu hg₁ hg₂) (integrableOn_w11 hv hk₁ hk₂)]
  refine integral_mono (integrableOn_w11 (hu.add hv) (hg₁.add hk₁) (hg₂.add hk₂))
    ((integrableOn_w11 hu hg₁ hg₂).add (integrableOn_w11 hv hk₁ hk₂)) fun p => ?_
  simp only
  have := abs_add_le (u p) (v p)
  have := AnalysisBase.Lp.sqrt_add_le_add_sqrt (g₁ p) (g₂ p) (k₁ p) (k₂ p)
  linarith

/-- Scaling by `c ≥ 0`. -/
theorem w11_smul {c : ℝ} (hc : 0 ≤ c) (u g₁ g₂ : ℝ × ℝ → ℝ) :
    w11 Ω (fun p => c * u p) (fun p => c * g₁ p) (fun p => c * g₂ p) = c * w11 Ω u g₁ g₂ := by
  unfold w11
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  have : √((c * g₁ p) ^ 2 + (c * g₂ p) ^ 2) = c * √(g₁ p ^ 2 + g₂ p ^ 2) := by
    rw [show (c * g₁ p) ^ 2 + (c * g₂ p) ^ 2 = c ^ 2 * (g₁ p ^ 2 + g₂ p ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rw [this, abs_mul, abs_of_nonneg hc]
  ring

/-- Continuity: `|‖u‖ - ‖v‖| ≤ ∫ (|u - v| + |Du - Dv|)`. -/
theorem abs_w11_sub_le {u v g₁ g₂ k₁ k₂ : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω)
    (hv : IntegrableOn v Ω) (hg₁ : IntegrableOn g₁ Ω) (hg₂ : IntegrableOn g₂ Ω)
    (hk₁ : IntegrableOn k₁ Ω) (hk₂ : IntegrableOn k₂ Ω) :
    |w11 Ω u g₁ g₂ - w11 Ω v k₁ k₂| ≤
      ∫ p in Ω, (|u p - v p| + |g₁ p - k₁ p| + |g₂ p - k₂ p|) := by
  unfold w11
  rw [← integral_sub (integrableOn_w11 hu hg₁ hg₂) (integrableOn_w11 hv hk₁ hk₂)]
  refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ fun p => ?_)
  · exact ((integrableOn_w11 hu hg₁ hg₂).sub (integrableOn_w11 hv hk₁ hk₂)).abs
  · exact (((hu.sub hv).abs.add (hg₁.sub hk₁).abs).add (hg₂.sub hk₂).abs)
  · simp only
    have h1 := abs_abs_sub_abs_le_abs_sub (u p) (v p)
    have h2 := abs_sqrt_sub_sqrt_le (g₁ p) (g₂ p) (k₁ p) (k₂ p)
    calc |(|u p| + √(g₁ p ^ 2 + g₂ p ^ 2)) - (|v p| + √(k₁ p ^ 2 + k₂ p ^ 2))|
        = |(|u p| - |v p|) + (√(g₁ p ^ 2 + g₂ p ^ 2) - √(k₁ p ^ 2 + k₂ p ^ 2))| := by
          ring_nf
      _ ≤ |(|u p| - |v p|)| + |√(g₁ p ^ 2 + g₂ p ^ 2) - √(k₁ p ^ 2 + k₂ p ^ 2)| := abs_add_le _ _
      _ ≤ _ := by
          have := abs_abs_sub_abs_le_abs_sub (u p) (v p)
          linarith [abs_nonneg (u p - v p)]

/-! ### The variation under sums and scalings -/

theorem ofReal_pairing_le_variation {ψ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (h1 : IsTestFn Ω Φ₁)
    (h2 : IsTestFn Ω Φ₂) (hb : ∀ p, Φ₁ p ^ 2 + Φ₂ p ^ 2 ≤ 1) :
    ENNReal.ofReal (TD2Pairing Ω ψ Φ₁ Φ₂) ≤ TD2Variation Ω ψ :=
  le_iSup_of_le Φ₁ (le_iSup_of_le Φ₂ (le_iSup_of_le h1 (le_iSup_of_le h2
    (le_iSup_of_le hb le_rfl))))

theorem TD2Pairing_sub {ψ ψ' Φ₁ Φ₂ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω)
    (hψ' : IntegrableOn ψ' Ω) (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) :
    TD2Pairing Ω (fun p => ψ p - ψ' p) Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂ - TD2Pairing Ω ψ' Φ₁ Φ₂ := by
  have t1 := Relaxed.isTestFn_dx (Relaxed.isTestFn_dy h1)
  have t2 := (Relaxed.isTestFn_dx (Relaxed.isTestFn_dx h2)).sub
    (Relaxed.isTestFn_dy (Relaxed.isTestFn_dy h2))
  have i1 : IntegrableOn (fun p => ψ p * (2 * dx (dy Φ₁) p + (dx (dx Φ₂) p - dy (dy Φ₂) p))) Ω :=
    ((t1.const_mul 2).add t2).integrableOn_mul hψ
  have i2 : IntegrableOn (fun p => ψ' p * (2 * dx (dy Φ₁) p + (dx (dx Φ₂) p - dy (dy Φ₂) p))) Ω :=
    ((t1.const_mul 2).add t2).integrableOn_mul hψ'
  unfold TD2Pairing
  rw [← integral_sub i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

theorem TD2Variation_sub_le {ψ ψ' : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ Ω)
    (hψ' : IntegrableOn ψ' Ω) :
    TD2Variation Ω (fun p => ψ p - ψ' p) ≤ TD2Variation Ω ψ + TD2Variation Ω ψ' := by
  refine iSup_le fun Φ₁ => iSup_le fun Φ₂ => iSup_le fun h1 => iSup_le fun h2 =>
    iSup_le fun hb => ?_
  rw [TD2Pairing_sub hψ hψ' h1 h2]
  have hneg : ENNReal.ofReal (TD2Pairing Ω ψ' (fun p => -1 * Φ₁ p) (fun p => -1 * Φ₂ p)) ≤
      TD2Variation Ω ψ' :=
    ofReal_pairing_le_variation (h1.const_mul (-1)) (h2.const_mul (-1)) (fun p => by
      have := hb p
      nlinarith)
  have hle : ENNReal.ofReal (TD2Pairing Ω ψ Φ₁ Φ₂ - TD2Pairing Ω ψ' Φ₁ Φ₂) ≤
      ENNReal.ofReal (TD2Pairing Ω ψ Φ₁ Φ₂ +
        TD2Pairing Ω ψ' (fun p => -1 * Φ₁ p) (fun p => -1 * Φ₂ p)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [TD2Pairing_const_mul h1 h2]
    linarith
  exact hle.trans (ENNReal.ofReal_add_le.trans
    (add_le_add (ofReal_pairing_le_variation h1 h2 hb) hneg))

theorem TD2Pairing_mul {ψ Φ₁ Φ₂ : ℝ × ℝ → ℝ} (c : ℝ) :
    TD2Pairing Ω (fun p => c * ψ p) Φ₁ Φ₂ = c * TD2Pairing Ω ψ Φ₁ Φ₂ := by
  unfold TD2Pairing
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  ring

theorem TD2Variation_mul {c : ℝ} (hc : 0 < c) (ψ : ℝ × ℝ → ℝ) :
    TD2Variation Ω (fun p => c * ψ p) = ENNReal.ofReal c * TD2Variation Ω ψ := by
  unfold TD2Variation
  simp only [TD2Pairing_mul, ENNReal.mul_iSup]
  refine iSup_congr fun Φ₁ => iSup_congr fun Φ₂ => iSup_congr fun h1 => iSup_congr fun h2 =>
    iSup_congr fun hb => ?_
  rw [ENNReal.ofReal_mul hc.le]

end Coerc

end CrowdCollision
