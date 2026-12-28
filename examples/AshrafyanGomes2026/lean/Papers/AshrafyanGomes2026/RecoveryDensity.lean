/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedClosedness
import Papers.AshrafyanGomes2026.RelaxedRepresent
import Papers.AshrafyanGomes2026.RelaxedEnergy
import Papers.AshrafyanGomes2026.RecoveryAux
import Papers.AshrafyanGomes2026.RecoveryProduct

/-!
# Theorem 5.5: `TD²ψ_k ∈ L¹` with the bound of the energy

For a function `ψ'` that is locally (near every compact subset of `Ω`) a smooth function, and
whose distribution `TD²ψ'` has `⟨TD²ψ', Φ⟩ ≤ B` for test fields `|Φ| ≤ 1`, the classical
`TD²ψ'` is a density of the distribution, it is in `L¹(Ω)`, and `∫_Ω |TD²ψ'| ≤ B`
(the end of the proof, line 1580: "In particular, `TD²ψ_k ∈ L¹(Ω; ℝ²)`").

Route: the Riesz measure `μ'` of `TD²ψ'` (`representsTD2_iff`) has mass at most `B`; on each
open `U ⋐ Ω`, `μ'` restricted to `U` and `(TD²ψ')dx` restricted to `U` represent the same
distribution, so they coincide (`represents_unique`) and `∫_U |TD²ψ'| ≤ |μ'|(Ω)`; then `U ↑ Ω`.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

variable {Ω : Set (ℝ × ℝ)}

/-! ### Classical integration by parts -/

theorem pairing_smooth {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {Φ₁ Φ₂ : ℝ × ℝ → ℝ}
    (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) :
    TD2Pairing Ω F Φ₁ Φ₂ =
      ∫ p in Ω, ((2 * dx (dy F) p) * Φ₁ p + (dx (dx F) p - dy (dy F) p) * Φ₂ p) := by
  have iF : ∀ {T : ℝ × ℝ → ℝ}, IsTestFn Ω T → IntegrableOn (fun p => F p * T p) Ω :=
    fun hT => ((hF.continuous.mul hT.1.continuous).integrable_of_hasCompactSupport
      hT.2.1.mul_left).integrableOn
  have iT : ∀ (G : ℝ × ℝ → ℝ), ContDiff ℝ ∞ G → ∀ {T : ℝ × ℝ → ℝ}, IsTestFn Ω T →
      IntegrableOn (fun p => G p * T p) Ω := fun G hG _ hT =>
    ((hG.continuous.mul hT.1.continuous).integrable_of_hasCompactSupport
      hT.2.1.mul_left).integrableOn
  have hFx : ContDiff ℝ ∞ (dx F) := contDiff_dx hF
  have hFy : ContDiff ℝ ∞ (dy F) := contDiff_dy hF
  have e1 : ∫ p in Ω, F p * dx (dy Φ₁) p = ∫ p in Ω, dx (dy F) p * Φ₁ p := by
    have a := integral_ibp_smooth hF (isTestFn_dy h1) (1, 0)
    have b := integral_ibp_smooth hFx h1 (0, 1)
    change ∫ p in Ω, F p * dx (dy Φ₁) p = -∫ p in Ω, dx F p * dy Φ₁ p at a
    change ∫ p in Ω, dx F p * dy Φ₁ p = -∫ p in Ω, dy (dx F) p * Φ₁ p at b
    rw [a, b, neg_neg]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only; rw [dx_dy_comm' hF p])
  have e2 : ∫ p in Ω, F p * dx (dx Φ₂) p = ∫ p in Ω, dx (dx F) p * Φ₂ p := by
    have a := integral_ibp_smooth hF (isTestFn_dx h2) (1, 0)
    have b := integral_ibp_smooth hFx h2 (1, 0)
    change ∫ p in Ω, F p * dx (dx Φ₂) p = -∫ p in Ω, dx F p * dx Φ₂ p at a
    change ∫ p in Ω, dx F p * dx Φ₂ p = -∫ p in Ω, dx (dx F) p * Φ₂ p at b
    rw [a, b, neg_neg]
  have e3 : ∫ p in Ω, F p * dy (dy Φ₂) p = ∫ p in Ω, dy (dy F) p * Φ₂ p := by
    have a := integral_ibp_smooth hF (isTestFn_dy h2) (0, 1)
    have b := integral_ibp_smooth hFy h2 (0, 1)
    change ∫ p in Ω, F p * dy (dy Φ₂) p = -∫ p in Ω, dy F p * dy Φ₂ p at a
    change ∫ p in Ω, dy F p * dy Φ₂ p = -∫ p in Ω, dy (dy F) p * Φ₂ p at b
    rw [a, b, neg_neg]
  have t1 := isTestFn_dx (isTestFn_dy h1)
  have t2 := isTestFn_dx (isTestFn_dx h2)
  have t3 := isTestFn_dy (isTestFn_dy h2)
  have c1 : ContDiff ℝ ∞ (dx (dy F)) := contDiff_dx hFy
  have c2 : ContDiff ℝ ∞ (dx (dx F)) := contDiff_dx hFx
  have c3 : ContDiff ℝ ∞ (dy (dy F)) := contDiff_dy hFy
  rw [TD2Pairing_eq_kern]
  simp only [kern, mul_add, mul_sub]
  have s1 : IntegrableOn (fun p => F p * (2 * dx (dy Φ₁) p)) Ω :=
    (iF t1).const_mul 2 |>.congr (ae_of_all _ fun p => by simp only; ring)
  have s23 : IntegrableOn (fun p => F p * dx (dx Φ₂) p - F p * dy (dy Φ₂) p) Ω :=
    (iF t2).sub (iF t3)
  rw [integral_add s1 s23, integral_sub (iF t2) (iF t3)]
  have f1 : ∫ p in Ω, F p * (2 * dx (dy Φ₁) p) = 2 * ∫ p in Ω, F p * dx (dy Φ₁) p := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
  rw [f1, e1, e2, e3]
  have g1 : ∫ p in Ω, 2 * dx (dy F) p * Φ₁ p = 2 * ∫ p in Ω, dx (dy F) p * Φ₁ p := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
  have g2 : ∫ p in Ω, (2 * dx (dy F) p * Φ₁ p + (dx (dx F) p - dy (dy F) p) * Φ₂ p) =
      (∫ p in Ω, 2 * dx (dy F) p * Φ₁ p) + ∫ p in Ω, (dx (dx F) p - dy (dy F) p) * Φ₂ p := by
    refine integral_add ?_ ?_
    · exact ((iT _ c1 h1).const_mul 2).congr (ae_of_all _ fun p => by simp only; ring)
    · exact ((iT _ c2 h2).sub (iT _ c3 h2)).congr (ae_of_all _ fun p => by
        simp only [Pi.sub_apply]; ring)
  rw [g2, g1]
  have g3 : ∫ p in Ω, (dx (dx F) p - dy (dy F) p) * Φ₂ p =
      (∫ p in Ω, dx (dx F) p * Φ₂ p) - ∫ p in Ω, dy (dy F) p * Φ₂ p := by
    rw [← integral_sub (iT _ c2 h2) (iT _ c3 h2)]
    exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
  rw [g3]

/-! ### Derivatives of locally equal functions -/

theorem dx_dy_congr_on {f F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (h : ∀ x ∈ W, f x = F x) :
    ∀ x ∈ W, dx f x = dx F x ∧ dy f x = dy F x ∧ dx (dy f) x = dx (dy F) x ∧
      dx (dx f) x = dx (dx F) x ∧ dy (dy f) x = dy (dy F) x := by
  have h1 : ∀ x ∈ W, dx f x = dx F x ∧ dy f x = dy F x := fun x hx => by
    have : f =ᶠ[nhds x] F := Filter.mem_of_superset (hW.mem_nhds hx) h
    simp only [dx, dy, this.fderiv_eq, and_self]
  intro x hx
  refine ⟨(h1 x hx).1, (h1 x hx).2, ?_, ?_, ?_⟩
  · exact (dx_dy_congr_aux hW (fun y hy => (h1 y hy).2) x hx).1
  · exact (dx_dy_congr_aux hW (fun y hy => (h1 y hy).1) x hx).1
  · exact (dx_dy_congr_aux hW (fun y hy => (h1 y hy).2) x hx).2
where
  dx_dy_congr_aux {f F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
      (h : ∀ x ∈ W, f x = F x) : ∀ x ∈ W, dx f x = dx F x ∧ dy f x = dy F x := fun x hx => by
    have : f =ᶠ[nhds x] F := Filter.mem_of_superset (hW.mem_nhds hx) h
    simp only [dx, dy, this.fderiv_eq, and_self]

end Relaxed

end CrowdCollision
