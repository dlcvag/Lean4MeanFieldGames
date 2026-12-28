/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.KernelMollify
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedClosedness
import Papers.AshrafyanGomes2026.RecoveryProduct
import Papers.AshrafyanGomes2026.RecoveryConvolution
import Papers.AshrafyanGomes2026.RecoveryMollify
import Papers.AshrafyanGomes2026.RecoveryAux
import Papers.AshrafyanGomes2026.RecoveryEnergy

/-!
# Theorem 5.5: the choice of `δ_{k,i}`

The paper's three choices (lines 1456–1466), for one test function `φ` and a tolerance `ε`: for
all large mollification indices `n`,
* the `1/(n+1)`-neighbourhood of `supp φ` lies in `Ω` (so that `TD²ψₙ = ρₙ * TD²ψ` there),
* `ρ̌ₙ ⋆ φ ≤ φ + ε` (choice 3),
* `‖ℛ_φ[ψₙ - ψ]‖_{L¹(Ω)} ≤ ε` (choice 2),
* `‖φ (ψₙ - ψ)‖_{W^{1,1}(Ω)} ≤ ε` (choice 1).
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

variable {Ω : Set (ℝ × ℝ)}

theorem integrable_comb {c₀ c₁ c₂ q q₀ q₁ : ℝ × ℝ → ℝ} (t₀ : IsTestFn Ω c₀) (t₁ : IsTestFn Ω c₁)
    (t₂ : IsTestFn Ω c₂) (hq : IntegrableOn q Ω) (hq₀ : IntegrableOn q₀ Ω)
    (hq₁ : IntegrableOn q₁ Ω) :
    IntegrableOn (fun p => c₀ p * q p + c₁ p * q₀ p + c₂ p * q₁ p) Ω := by
  have a : IntegrableOn (fun p => c₀ p * q p) Ω :=
    (tf_integrableOn_mul t₀ hq).congr (ae_of_all _ fun p => by simp only; ring)
  have b : IntegrableOn (fun p => c₁ p * q₀ p) Ω :=
    (tf_integrableOn_mul t₁ hq₀).congr (ae_of_all _ fun p => by simp only; ring)
  have c : IntegrableOn (fun p => c₂ p * q₁ p) Ω :=
    (tf_integrableOn_mul t₂ hq₁).congr (ae_of_all _ fun p => by simp only; ring)
  exact (a.add b).add c

theorem exists_index (hΩ : IsOpen Ω) {u g₁ g₂ φ : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω)
    (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω) (hg : HasWeakGrad Ω u g₁ g₂)
    (hφ : IsTestFn Ω φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ x ∈ tsupport φ, closedBall x (1 / ((n : ℝ) + 1)) ⊆ Ω) ∧
      (∀ t, convG n φ t ≤ φ t + ε) ∧
      (∫ p in Ω, (|remR₁ φ (fun p => molU Ω u n p - u p) (fun p => dx (molU Ω u n) p - g₁ p)
          (fun p => dy (molU Ω u n) p - g₂ p) p| +
        |remR₂ φ (fun p => molU Ω u n p - u p) (fun p => dx (molU Ω u n) p - g₁ p)
          (fun p => dy (molU Ω u n) p - g₂ p) p|) ≤ ε) ∧
      (∫ p in Ω, (|φ p * (molU Ω u n p - u p)| +
        |dx φ p * (molU Ω u n p - u p) + φ p * (dx (molU Ω u n) p - g₁ p)| +
        |dy φ p * (molU Ω u n p - u p) + φ p * (dy (molU Ω u n) p - g₂ p)|) ≤ ε) := by
  obtain ⟨N₁, hN₁⟩ := exists_good hΩ hφ.2.1.isCompact hφ.2.2
  obtain ⟨N₂, hN₂⟩ := convG_sub_le hφ.1.continuous hφ.2.1 hε
  -- the constants
  obtain ⟨Cφ, hCφ⟩ := tf_bounded hφ
  obtain ⟨Cx, hCx⟩ := tf_bounded (isTestFn_dx hφ)
  obtain ⟨Cy, hCy⟩ := tf_bounded (isTestFn_dy hφ)
  obtain ⟨Cxy, hCxy⟩ := tf_bounded (isTestFn_dx (isTestFn_dy hφ))
  obtain ⟨Cxx, hCxx⟩ := tf_bounded (isTestFn_sub (isTestFn_dx (isTestFn_dx hφ))
    (isTestFn_dy (isTestFn_dy hφ)))
  set M : ℝ := 2 * (|Cφ| + |Cx| + |Cy| + |Cxy| + |Cxx|) + 1 with hM
  have hM1 : 1 ≤ M := by
    have := abs_nonneg Cφ; have := abs_nonneg Cx; have := abs_nonneg Cy
    have := abs_nonneg Cxy; have := abs_nonneg Cxx
    rw [hM]; linarith
  have bφ : ∀ p, |φ p| ≤ M := fun p => by
    have := (hCφ p).trans (le_abs_self Cφ)
    have := abs_nonneg Cx; have := abs_nonneg Cy; have := abs_nonneg Cxy; have := abs_nonneg Cxx
    have := abs_nonneg Cφ
    rw [hM]; linarith
  have bx : ∀ p, |2 * dx φ p| ≤ M := fun p => by
    have := (hCx p).trans (le_abs_self Cx)
    rw [abs_mul, abs_two]
    have := abs_nonneg Cφ; have := abs_nonneg Cy; have := abs_nonneg Cxy; have := abs_nonneg Cxx
    have := abs_nonneg Cx
    rw [hM]; linarith
  have bx' : ∀ p, |dx φ p| ≤ M := fun p => by
    have := (hCx p).trans (le_abs_self Cx)
    have := abs_nonneg Cφ; have := abs_nonneg Cy; have := abs_nonneg Cxy; have := abs_nonneg Cxx
    have := abs_nonneg Cx
    rw [hM]; linarith
  have by_ : ∀ p, |2 * dy φ p| ≤ M := fun p => by
    have := (hCy p).trans (le_abs_self Cy)
    rw [abs_mul, abs_two]
    have := abs_nonneg Cφ; have := abs_nonneg Cx; have := abs_nonneg Cxy; have := abs_nonneg Cxx
    have := abs_nonneg Cy
    rw [hM]; linarith
  have by' : ∀ p, |dy φ p| ≤ M := fun p => by
    have := (hCy p).trans (le_abs_self Cy)
    have := abs_nonneg Cφ; have := abs_nonneg Cx; have := abs_nonneg Cxy; have := abs_nonneg Cxx
    have := abs_nonneg Cy
    rw [hM]; linarith
  have bxy : ∀ p, |2 * dx (dy φ) p| ≤ M := fun p => by
    have := (hCxy p).trans (le_abs_self Cxy)
    rw [abs_mul, abs_two]
    have := abs_nonneg Cφ; have := abs_nonneg Cx; have := abs_nonneg Cy; have := abs_nonneg Cxx
    have := abs_nonneg Cxy
    rw [hM]; linarith
  have bxx : ∀ p, |dx (dx φ) p - dy (dy φ) p| ≤ M := fun p => by
    have := (hCxx p).trans (le_abs_self Cxx)
    have := abs_nonneg Cφ; have := abs_nonneg Cx; have := abs_nonneg Cy; have := abs_nonneg Cxy
    have := abs_nonneg Cxx
    rw [hM]; linarith
  have bm : ∀ p, |-2 * dy φ p| ≤ M := fun p => by
    have := by_ p
    rwa [show -2 * dy φ p = -(2 * dy φ p) by ring, abs_neg]
  have b0 : ∀ p : ℝ × ℝ, |(0 : ℝ)| ≤ M := fun p => by simp; linarith
  -- vanishing off the support
  have vφ : ∀ p, p ∉ tsupport φ → φ p = 0 := fun p h => image_eq_zero_of_notMem_tsupport h
  have vx : ∀ p, p ∉ tsupport φ → dx φ p = 0 := fun p h => dx_eq_zero_of_notMem h
  have vy : ∀ p, p ∉ tsupport φ → dy φ p = 0 := fun p h => dy_eq_zero_of_notMem h
  have vxy : ∀ p, p ∉ tsupport φ → dx (dy φ) p = 0 := fun p h =>
    dx_eq_zero_of_notMem (notMem_tsupport_dy h)
  have vxx : ∀ p, p ∉ tsupport φ → dx (dx φ) p = 0 := fun p h =>
    dx_eq_zero_of_notMem (notMem_tsupport_dx h)
  have vyy : ∀ p, p ∉ tsupport φ → dy (dy φ) p = 0 := fun p h =>
    dy_eq_zero_of_notMem (notMem_tsupport_dy h)
  -- the errors tend to zero
  have hE : Tendsto (fun n => mollErr Ω u n + mollErr Ω g₁ n + mollErr Ω g₂ n) atTop (𝓝 0) := by
    simpa using ((tendsto_mollErr hΩ hu).add (tendsto_mollErr hΩ h₁)).add
      (tendsto_mollErr hΩ h₂)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (hE.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (3 * M) by positivity)))
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have hn₁ : n ≥ N₁ := le_trans (le_max_left _ _) hn
  have hn₂ : n ≥ N₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₃ : n ≥ N₃ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hgood := hN₁ n hn₁
  refine ⟨hgood, fun t => ?_, ?_⟩
  · have := hN₂ n hn₂ t
    linarith [(abs_le.mp this).2]
  have hEt : 3 * M * (mollErr Ω u n + mollErr Ω g₁ n + mollErr Ω g₂ n) ≤ ε := by
    have := hN₃ n hn₃
    have h3M : 0 < 3 * M := by positivity
    rw [lt_div_iff₀ h3M] at this
    nlinarith
  have hEnn : 0 ≤ mollErr Ω u n + mollErr Ω g₁ n + mollErr Ω g₂ n := by
    unfold mollErr
    have h0 : ∀ f : ℝ × ℝ → ℝ, 0 ≤ ∫ x, |f x| := fun f => integral_nonneg fun x => abs_nonneg _
    have := h0 (fun x => molU Ω u n x - Ω.indicator u x)
    have := h0 (fun x => molU Ω g₁ n x - Ω.indicator g₁ x)
    have := h0 (fun x => molU Ω g₂ n x - Ω.indicator g₂ x)
    linarith
  -- integrability of the three differences
  have iq : IntegrableOn (fun p => molU Ω u n p - u p) Ω :=
    (integrable_molU hΩ hu n).integrableOn.sub hu
  obtain ⟨ix, iy⟩ := integrable_dx_molU hΩ hu n
  have iq₁ : IntegrableOn (fun p => dx (molU Ω u n) p - g₁ p) Ω := ix.integrableOn.sub h₁
  have iq₂ : IntegrableOn (fun p => dy (molU Ω u n) p - g₂ p) Ω := iy.integrableOn.sub h₂
  have key := fun {c₀ c₁ c₂ : ℝ × ℝ → ℝ} (hc₀ : ∀ p, |c₀ p| ≤ M) (hc₁ : ∀ p, |c₁ p| ≤ M)
      (hc₂ : ∀ p, |c₂ p| ≤ M) (hv₀ : ∀ p, p ∉ tsupport φ → c₀ p = 0)
      (hv₁ : ∀ p, p ∉ tsupport φ → c₁ p = 0) (hv₂ : ∀ p, p ∉ tsupport φ → c₂ p = 0) =>
    coeff_bound hΩ hu h₁ h₂ hg hφ hc₀ hc₁ hc₂ hv₀ hv₁ hv₂ hgood
  constructor
  · -- choice (2)
    have r1 : ∀ p, remR₁ φ (fun p => molU Ω u n p - u p) (fun p => dx (molU Ω u n) p - g₁ p)
        (fun p => dy (molU Ω u n) p - g₂ p) p =
        2 * dx (dy φ) p * (molU Ω u n p - u p) + 2 * dy φ p * (dx (molU Ω u n) p - g₁ p) +
          2 * dx φ p * (dy (molU Ω u n) p - g₂ p) := fun p => by simp only [remR₁]; ring
    have r2 : ∀ p, remR₂ φ (fun p => molU Ω u n p - u p) (fun p => dx (molU Ω u n) p - g₁ p)
        (fun p => dy (molU Ω u n) p - g₂ p) p =
        (dx (dx φ) p - dy (dy φ) p) * (molU Ω u n p - u p) +
          2 * dx φ p * (dx (molU Ω u n) p - g₁ p) +
          (-2 * dy φ p) * (dy (molU Ω u n) p - g₂ p) := fun p => by simp only [remR₂]; ring
    have k1 := key (c₀ := fun p => 2 * dx (dy φ) p) (c₁ := fun p => 2 * dy φ p)
      (c₂ := fun p => 2 * dx φ p) bxy by_ bx
      (fun p h => by simp [vxy p h]) (fun p h => by simp [vy p h]) (fun p h => by simp [vx p h])
    have k2 := key (c₀ := fun p => dx (dx φ) p - dy (dy φ) p) (c₁ := fun p => 2 * dx φ p)
      (c₂ := fun p => -2 * dy φ p) bxx bx bm
      (fun p h => by simp [vxx p h, vyy p h]) (fun p h => by simp [vx p h])
      (fun p h => by simp [vy p h])
    have t1 := isTestFn_const_mul (isTestFn_dx (isTestFn_dy hφ)) 2
    have t2 := isTestFn_const_mul (isTestFn_dy hφ) 2
    have t3 := isTestFn_const_mul (isTestFn_dx hφ) 2
    have t4 := isTestFn_sub (isTestFn_dx (isTestFn_dx hφ)) (isTestFn_dy (isTestFn_dy hφ))
    have t5 := isTestFn_const_mul (isTestFn_dy hφ) (-2)
    have j1 := (integrable_comb t1 t2 t3 iq iq₁ iq₂).abs
    have j2 := (integrable_comb t4 t3 t5 iq iq₁ iq₂).abs
    simp only [r1, r2]
    rw [integral_add j1 j2]
    nlinarith [k1, k2]
  · -- choice (1)
    have k0 := key (c₀ := fun p => φ p) (c₁ := fun _ => 0) (c₂ := fun _ => 0) bφ b0 b0
      vφ (fun p _ => rfl) (fun p _ => rfl)
    have k1 := key (c₀ := fun p => dx φ p) (c₁ := fun p => φ p) (c₂ := fun _ => 0) bx' bφ b0
      vx vφ (fun p _ => rfl)
    have k2 := key (c₀ := fun p => dy φ p) (c₁ := fun _ => 0) (c₂ := fun p => φ p) by' b0 bφ
      vy (fun p _ => rfl) vφ
    have z := isTestFn_zero (Ω := Ω)
    have j0 := (integrable_comb hφ z z iq iq₁ iq₂).abs
    have j1 := (integrable_comb (isTestFn_dx hφ) hφ z iq iq₁ iq₂).abs
    have j2 := (integrable_comb (isTestFn_dy hφ) z hφ iq iq₁ iq₂).abs
    have e0 : ∀ p, |φ p * (molU Ω u n p - u p)| =
        |φ p * (molU Ω u n p - u p) + 0 * (dx (molU Ω u n) p - g₁ p) +
          0 * (dy (molU Ω u n) p - g₂ p)| := fun p => by simp
    have e1 : ∀ p, |dx φ p * (molU Ω u n p - u p) + φ p * (dx (molU Ω u n) p - g₁ p)| =
        |dx φ p * (molU Ω u n p - u p) + φ p * (dx (molU Ω u n) p - g₁ p) +
          0 * (dy (molU Ω u n) p - g₂ p)| := fun p => by simp
    have e2 : ∀ p, |dy φ p * (molU Ω u n p - u p) + φ p * (dy (molU Ω u n) p - g₂ p)| =
        |dy φ p * (molU Ω u n p - u p) + 0 * (dx (molU Ω u n) p - g₁ p) +
          φ p * (dy (molU Ω u n) p - g₂ p)| := fun p => by simp
    simp only [e0, e1, e2]
    have j01 : Integrable (fun p => |φ p * (molU Ω u n p - u p) + 0 * (dx (molU Ω u n) p - g₁ p) +
        0 * (dy (molU Ω u n) p - g₂ p)| + |dx φ p * (molU Ω u n p - u p) +
        φ p * (dx (molU Ω u n) p - g₁ p) + 0 * (dy (molU Ω u n) p - g₂ p)|) (volume.restrict Ω) :=
      j0.add j1
    rw [integral_add j01 j2, integral_add j0 j1]
    nlinarith [k0, k1, k2]

end Relaxed

end CrowdCollision
