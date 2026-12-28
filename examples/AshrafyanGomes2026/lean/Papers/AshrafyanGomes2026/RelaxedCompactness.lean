/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Coercivity
import Papers.AshrafyanGomes2026.RelaxedClosedness

/-!
# Proposition 5.2: compactness after normalization

Lines 1248–1308 of `main_lipschitz_final.tex`, and the proof of the paper. The normalization
`ψ̂ₙ = ψₙ - P₀ψₙ` preserves the class `ℬ`, `TD²` and `𝒥` (equation (4.16)); Proposition 4.4 bounds
`ψ̂ₙ` in `W^{1,1}`, so by equation (4.12) `D^⊥ψ̂ₙ` is bounded in `BD(Ω)`; the compact embedding and
Poincaré's inequality give `ψ̂ₙ → ψ` in `W^{1,1}` along a subsequence (`compactness_W11`), and
Lemma 5.1 gives `ψ ∈ ℬ` and the weak-* convergence.
-/

noncomputable section

namespace CrowdCollision

namespace Coerc

open Real MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {Ω : Set (ℝ × ℝ)}

theorem representsTD2_congr {ψ ψ' : ℝ × ℝ → ℝ} {μ : VectorMeasure (ℝ × ℝ) Plane}
    (h : ∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
      TD2Pairing Ω ψ' Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂) (hr : RepresentsTD2 Ω ψ μ) :
    RepresentsTD2 Ω ψ' μ :=
  ⟨hr.1, hr.2.1, fun Φ₁ Φ₂ h1 h2 => (h Φ₁ Φ₂ h1 h2).trans (hr.2.2 Φ₁ Φ₂ h1 h2)⟩

/-- The normalization `ψ̂ = ψ - P₀ψ` stays in `ℬ`, with the same `TD²` and the same energy. -/
theorem normalization_classB {ψb ψ : ℝ × ℝ → ℝ} (hψ : ψ ∈ classB Ω ψb) :
    (fun p => ψ p - kernelProj Ω ψ p) ∈ classB Ω ψb ∧
      (∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
        TD2Pairing Ω (fun p => ψ p - kernelProj Ω ψ p) Φ₁ Φ₂ = TD2Pairing Ω ψ Φ₁ Φ₂) ∧
      energyB Ω (fun p => ψ p - kernelProj Ω ψ p) = energyB Ω ψ := by
  have hpair := pairing_sub_kernelProj (Ω := Ω) hψ.1.1
  have hvar : TD2Variation Ω (fun p => ψ p - kernelProj Ω ψ p) = TD2Variation Ω ψ :=
    TD2Variation_congr_pairing hpair
  refine ⟨⟨memW11_sub_kernelProj hψ.1, hvar ▸ hψ.2.1, memW110_sub_kernelProj_lift hψ.2.2⟩,
    hpair, ?_⟩
  unfold energyB
  rw [hvar]

end Coerc

open Real MeasureTheory in
/-- **Proposition 5.2** (`prop:relaxed_dense_compactness`, line 1248). Under A2–A3, let
`ψₙ ∈ ℬ` with `sup |TD²ψₙ|(Ω) < ∞` and `ψ̂ₙ = ψₙ - P₀ψₙ`. Then for every `n`, `ψ̂ₙ ∈ ℬ`,
`TD²ψ̂ₙ = TD²ψₙ` and `𝒥[ψ̂ₙ] = 𝒥[ψₙ]`, equation `eq:relaxed_normalization_invariance`; and along
a subsequence `ψ̂ₙ → ψ` in `W^{1,1}(Ω)` and `TD²ψₙ ⇀* TD²ψ`, for some `ψ ∈ ℬ` with `P₀ψ = 0`.
(Off disks `ψ̂ₙ = ψₙ` by definition of `kernelProj`.) -/
theorem relaxed_compactness {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ} (hA : DenseAssumptions Ω ψb)
    {ψs : ℕ → ℝ × ℝ → ℝ} (hψs : ∀ n, ψs n ∈ classB Ω ψb)
    (hbd : ∃ M : ENNReal, M < ⊤ ∧ ∀ n, TD2Variation Ω (ψs n) ≤ M) :
    (∀ n, (fun p => ψs n p - kernelProj Ω (ψs n) p) ∈ classB Ω ψb ∧
      (∀ Φ₁ Φ₂, IsTestFn Ω Φ₁ → IsTestFn Ω Φ₂ →
        TD2Pairing Ω (fun p => ψs n p - kernelProj Ω (ψs n) p) Φ₁ Φ₂ =
          TD2Pairing Ω (ψs n) Φ₁ Φ₂) ∧
      energyB Ω (fun p => ψs n p - kernelProj Ω (ψs n) p) = energyB Ω (ψs n)) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ψ ∈ classB Ω ψb, kernelProj Ω ψ = 0 ∧
      TendstoW11 Ω (fun n p => ψs (φ n) p - kernelProj Ω (ψs (φ n)) p) ψ ∧
      TD2WeakStar Ω (fun n => ψs (φ n)) ψ := by
  obtain ⟨hΩ, hb, hc, -, hL, hlift⟩ := hA
  have hnorm := fun n => Coerc.normalization_classB (hψs n)
  refine ⟨hnorm, ?_⟩
  obtain ⟨M, hM, hT⟩ := hbd
  -- the normalized sequence
  set ψh : ℕ → ℝ × ℝ → ℝ := fun n p => ψs n p - kernelProj Ω (ψs n) p with hψh
  have hψhB : ∀ n, ψh n ∈ classB Ω ψb := fun n => (hnorm n).1
  have hψhi : ∀ n, IntegrableOn (ψh n) Ω := fun n => (hψhB n).1.1
  have hψhT : ∀ n, TD2Variation Ω (ψh n) ≤ M := fun n => by
    have := TD2Variation_congr_pairing (Ω := Ω) (Coerc.pairing_sub_kernelProj (hψs n).1.1)
    exact this ▸ hT n
  -- the bound of Proposition 4.4
  obtain ⟨C₀, hC₀, hcoer⟩ := (coercivity hΩ hb hc hL).1
  obtain ⟨C, hC, hcoer'⟩ := (coercivity hΩ hb hc hL).2 ψb hlift.1 hlift.2.1
  have hgrad : ∀ n, ∃ g₁ g₂, IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧
      HasWeakGrad Ω (ψh n) g₁ g₂ ∧ ∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2) ≤ C * (1 + M.toReal) := by
    intro n
    obtain ⟨hi, g₁, g₂, i₁, i₂, hg⟩ := (hψhB n).1
    have h1 := hcoer' (ψs n) (hψs n).1 (hψs n).2.1 (hψs n).2.2 g₁ g₂ i₁ i₂ hg
    refine ⟨g₁, g₂, i₁, i₂, hg, ?_⟩
    have h2 := Coerc.integral_sqrt_le_w11 hi i₁ i₂
    have h3 : (TD2Variation Ω (ψs n)).toReal ≤ M.toReal :=
      ENNReal.toReal_mono hM.ne (hT n)
    have : ∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2) ≤
        ∫ p in Ω, (|ψs n p - kernelProj Ω (ψs n) p| + √(g₁ p ^ 2 + g₂ p ^ 2)) := h2
    nlinarith [mul_le_mul_of_nonneg_left h3 hC.le]
  obtain ⟨φ, hφ, ψ₀, hconv⟩ := Coerc.compactness_W11 hΩ hb hL (ψs := ψh)
    (fun n m => by
      have := (Coerc.memW110_sub_kernelProj_lift (hψs n).2.2).sub
        (Coerc.memW110_sub_kernelProj_lift (hψs m).2.2)
      refine this.congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [hψh]
      ring)
    hψhi hM hψhT (C := C * (1 + M.toReal)) hgrad
  obtain ⟨hψ₀i, hzli, hl1⟩ := Relaxed.tendstoW11_l1 hconv
  obtain ⟨hψ₀B, hws, -⟩ := relaxed_closedness hΩ (ψb := ψb) (ψs := fun k => ψh (φ k))
    (fun k => hψhB (φ k)) hconv ⟨ENNReal.ofReal π⁻¹ * M,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM, fun k => by
        unfold energyB
        exact mul_le_mul' le_rfl (hψhT (φ k))⟩
  have hP₀ : kernelProj Ω ψ₀ = fun _ => 0 :=
    Coerc.kernelProj_eq_zero_of_tendsto (z := fun k => ψh (φ k)) hzli hψ₀i hl1
      (fun k => Coerc.kernelProj_sub_idem (hψs (φ k)).1.1)
  refine ⟨φ, hφ, ψ₀, hψ₀B, hP₀, hconv, ?_⟩
  obtain ⟨μs, μ, hμs, hμ, hμb, hcv⟩ := hws
  exact ⟨μs, μ, fun n => Coerc.representsTD2_congr
    (fun Φ₁ Φ₂ h1 h2 => (Coerc.pairing_sub_kernelProj (hψs (φ n)).1.1 Φ₁ Φ₂ h1 h2).symm)
    (hμs n), hμ, hμb, hcv⟩

end CrowdCollision
