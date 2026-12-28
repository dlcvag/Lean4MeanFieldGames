/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.RelaxedCompactness

/-!
# Corollary 5.3: compactness of the relaxed energy sublevels

Lines 1310–1354 of `main_lipschitz_final.tex`. The normalized sublevel `ℬ̂_M` is sequentially
compact in `W^{1,1}(Ω)` by Proposition 5.2 (a sequence with `P₀ψₙ = 0` has `ψ̂ₙ = ψₙ`) and the
lower semicontinuity of Lemma 5.1. On a disk, `ψ + t q₀ ∈ ℬ_M` for every `t`, because `q₀` has
zero trace and `TD²q₀ = 0`, and `‖ψ + t q₀‖_{L¹} → ∞`.
-/

noncomputable section

namespace CrowdCollision

namespace Coerc

open Real MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {Ω : Set (ℝ × ℝ)}

theorem TD2Variation_le_of_energyB_le {ψ : ℝ × ℝ → ℝ} {M : ENNReal} (h : energyB Ω ψ ≤ M) :
    TD2Variation Ω ψ ≤ ENNReal.ofReal π * M := by
  have hπ : ENNReal.ofReal π * ENNReal.ofReal π⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one]
  calc TD2Variation Ω ψ = ENNReal.ofReal π * (ENNReal.ofReal π⁻¹ * TD2Variation Ω ψ) := by
        rw [← mul_assoc, hπ, one_mul]
    _ ≤ ENNReal.ofReal π * M := mul_le_mul' le_rfl h

end Coerc

open Real MeasureTheory in
/-- **Corollary 5.3** (`cor:relaxed_sublevels`, line 1310). Under A2–A3, for finite `M ≥ 0`, the
normalized sublevel `ℬ̂_M = {ψ ∈ ℬ : 𝒥[ψ] ≤ M, P₀ψ = 0}` is sequentially compact in `W^{1,1}(Ω)`;
and if `Ω` is a disk, every nonempty sublevel `ℬ_M = {ψ ∈ ℬ : 𝒥[ψ] ≤ M}` is unbounded in
`L¹(Ω)`, hence in `W^{1,1}(Ω)`. (Off disks `ℬ̂_M = ℬ_M`, since `P₀ = 0` there by definition.) -/
theorem relaxed_sublevels {Ω : Set (ℝ × ℝ)} {ψb : ℝ × ℝ → ℝ} (hA : DenseAssumptions Ω ψb)
    (M : ENNReal) (hM : M < ⊤) :
    (∀ ψs : ℕ → ℝ × ℝ → ℝ,
      (∀ n, ψs n ∈ classB Ω ψb ∧ energyB Ω (ψs n) ≤ M ∧ kernelProj Ω (ψs n) = 0) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ψ ∈ classB Ω ψb, energyB Ω ψ ≤ M ∧
          kernelProj Ω ψ = 0 ∧ TendstoW11 Ω (fun n => ψs (φ n)) ψ) ∧
    ((∃ c R, 0 < R ∧ Ω = euclDisk c R) → ∀ ψ ∈ classB Ω ψb, energyB Ω ψ ≤ M →
      ∀ C : ℝ, ∃ χ ∈ classB Ω ψb, energyB Ω χ ≤ M ∧ C < ∫ p in Ω, |χ p|) := by
  constructor
  · intro ψs hψs
    obtain ⟨-, φ, hφ, ψ, hψB, hP, hconv, -⟩ := relaxed_compactness hA (fun n => (hψs n).1)
      ⟨ENNReal.ofReal π * M, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM, fun n =>
        Coerc.TD2Variation_le_of_energyB_le (hψs n).2.1⟩
    have hfun : (fun n p => ψs (φ n) p - kernelProj Ω (ψs (φ n)) p) = fun n => ψs (φ n) := by
      funext n p
      simp [(hψs (φ n)).2.2]
    rw [hfun] at hconv
    obtain ⟨-, -, hle⟩ := relaxed_closedness hA.isOpen (ψb := ψb) (ψs := fun n => ψs (φ n))
      (fun n => (hψs (φ n)).1) hconv ⟨M, hM, fun n => (hψs (φ n)).2.1⟩
    refine ⟨φ, hφ, ψ, hψB, hle.trans ?_, hP, hconv⟩
    exact Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall
      fun n => (hψs (φ n)).2.1).frequently
  · rintro ⟨c, R, hR, rfl⟩ ψ hψ hψM C
    have hq : MemW110 (euclDisk c R) (diskGenerator c R) := memW110_diskGenerator hR
    have hqi : IntegrableOn (diskGenerator c R) (euclDisk c R) := integrableOn_diskGenerator hR
    set a := ∫ x in euclDisk c R, |diskGenerator c R x| with ha
    set b := ∫ x in euclDisk c R, |ψ x| with hb
    have ha0 : 0 < a := integral_abs_diskGenerator_pos hR
    have hb0 : 0 ≤ b := integral_nonneg fun _ => abs_nonneg _
    set t := (|C| + b + 1) / a with ht
    have ht0 : 0 < t := by positivity
    refine ⟨fun p => ψ p + t * diskGenerator c R p, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact hψ.1.add ((hq.const_mul t).memW11 (isOpen_euclDisk c R))
    · have hpair : ∀ Φ₁ Φ₂, IsTestFn (euclDisk c R) Φ₁ → IsTestFn (euclDisk c R) Φ₂ →
          TD2Pairing (euclDisk c R) (fun p => ψ p + t * diskGenerator c R p) Φ₁ Φ₂ =
            TD2Pairing (euclDisk c R) ψ Φ₁ Φ₂ := fun Φ₁ Φ₂ h1 h2 =>
        TD2Pairing_add_of_vanishes hψ.1.1 (hqi.const_mul t)
          (TD2VanishesOn_smul_diskGenerator c R t _) h1 h2
      rw [TD2Variation_congr_pairing hpair]
      exact hψ.2.1
    · have := hψ.2.2.add (hq.const_mul t)
      refine this.congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only
      ring
    · have hpair : ∀ Φ₁ Φ₂, IsTestFn (euclDisk c R) Φ₁ → IsTestFn (euclDisk c R) Φ₂ →
          TD2Pairing (euclDisk c R) (fun p => ψ p + t * diskGenerator c R p) Φ₁ Φ₂ =
            TD2Pairing (euclDisk c R) ψ Φ₁ Φ₂ := fun Φ₁ Φ₂ h1 h2 =>
        TD2Pairing_add_of_vanishes hψ.1.1 (hqi.const_mul t)
          (TD2VanishesOn_smul_diskGenerator c R t _) h1 h2
      unfold energyB
      rw [TD2Variation_congr_pairing hpair]
      exact hψM
    · have hχi : IntegrableOn (fun p => ψ p + t * diskGenerator c R p) (euclDisk c R) :=
        hψ.1.1.add (hqi.const_mul t)
      have h1 : ∫ x in euclDisk c R, |t * diskGenerator c R x| ≤
          ∫ x in euclDisk c R, (|ψ x + t * diskGenerator c R x| + |ψ x|) := by
        refine integral_mono (hqi.const_mul t).abs (hχi.abs.add hψ.1.1.abs) fun p => ?_
        calc |t * diskGenerator c R p| = |(ψ p + t * diskGenerator c R p) - ψ p| := by ring_nf
          _ ≤ _ := abs_sub _ _
      rw [integral_add hχi.abs hψ.1.1.abs] at h1
      have h2 : ∫ x in euclDisk c R, |t * diskGenerator c R x| = t * a := by
        simp only [abs_mul, abs_of_pos ht0]
        rw [integral_const_mul]
      rw [h2] at h1
      have h3 : t * a = |C| + b + 1 := by
        rw [ht]; field_simp
      have h4 := le_abs_self C
      linarith

end CrowdCollision
