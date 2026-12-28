/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.SectorMin
import Papers.AshrafyanGomes2026.DualityDensity
import Papers.AshrafyanGomes2026.NormLemmas
import Papers.AshrafyanGomes2026.ZeroEnergy
import Papers.AshrafyanGomes2026.KernelDisk
import Papers.AshrafyanGomes2026.Coercivity
import Papers.AshrafyanGomes2026.RelaxedIdentity

/-! # Proposition 6.1 for either sign of `κ`, and `𝒜 ⊂ ℬ`

After Proposition 6.1, `main_lipschitz_final.tex` says (lines 2284–2290) that for `κ < 0` the
same conclusion holds, with minimum `(2|κ|α/π) log(R/ρ)`, since negating the stream function
reverses the prescribed flux and leaves `J` and `𝒥` unchanged. This file proves that symmetry:
`ψ ↦ -ψ` maps `𝒜` and `ℬ` with lifting `ψ_b` onto those with lifting `-ψ_b` and keeps `J` and
`𝒥` (`classA_neg`, `classB_neg`, `energyA_neg`, `energyB_neg`), and then
`sectorStream_isMin_of_ne` from `sectorStream_isMin`.

It also states `𝒜 ⊂ ℬ` (line 1137) as a theorem of its own, `classA_subset_classB`. -/

noncomputable section

namespace CrowdCollision

open Real Set MeasureTheory Filter Coerc Examples

namespace SectorSign

variable {Ω : Set (ℝ × ℝ)}

theorem neg_neg_fun (f : ℝ × ℝ → ℝ) : (fun p => -1 * (-1 * f p)) = f := by
  funext p; ring

theorem memW11_neg {u : ℝ × ℝ → ℝ} (h : MemW11 Ω u) : MemW11 Ω (fun p => -1 * u p) := by
  obtain ⟨hi, g₁, g₂, h1, h2, hg⟩ := h
  exact ⟨hi.const_mul _, _, _, h1.const_mul (-1), h2.const_mul (-1), hasWeakGrad_smul (-1) hg⟩

theorem memW110_neg_sub {ψ ψb : ℝ × ℝ → ℝ} (h : MemW110 Ω (fun p => ψ p - ψb p)) :
    MemW110 Ω (fun p => -1 * ψ p - -1 * ψb p) := by
  have e : (fun p => -1 * ψ p - -1 * ψb p) = fun x => -1 * (ψ x - ψb x) := by
    funext p; ring
  rw [e]
  exact h.const_mul (-1)

/-- Negation does not increase `|TD²ψ|(Ω)`: test against `-Φ`. -/
theorem TD2Variation_neg_le (ψ : ℝ × ℝ → ℝ) :
    TD2Variation Ω (fun p => -1 * ψ p) ≤ TD2Variation Ω ψ := by
  unfold TD2Variation
  refine iSup_le fun Φ₁ => iSup_le fun Φ₂ => iSup_le fun h1 => iSup_le fun h2 =>
    iSup_le fun hb => ?_
  have e : TD2Pairing Ω (fun p => -1 * ψ p) Φ₁ Φ₂ =
      TD2Pairing Ω ψ (fun p => -1 * Φ₁ p) (fun p => -1 * Φ₂ p) := by
    rw [TD2Pairing_mul, TD2Pairing_const_mul h1 h2]
  rw [e]
  refine le_iSup_of_le (fun p => -1 * Φ₁ p) (le_iSup_of_le (fun p => -1 * Φ₂ p)
    (le_iSup_of_le (h1.const_mul _) (le_iSup_of_le (h2.const_mul _)
      (le_iSup_of_le (fun p => ?_) le_rfl))))
  have := hb p
  nlinarith

/-- `|TD²(-ψ)|(Ω) = |TD²ψ|(Ω)`. -/
theorem TD2Variation_neg (ψ : ℝ × ℝ → ℝ) :
    TD2Variation Ω (fun p => -1 * ψ p) = TD2Variation Ω ψ := by
  refine le_antisymm (TD2Variation_neg_le ψ) ?_
  have h := TD2Variation_neg_le (Ω := Ω) (fun p => -1 * ψ p)
  rwa [neg_neg_fun] at h

theorem energyB_neg (ψ : ℝ × ℝ → ℝ) : energyB Ω (fun p => -1 * ψ p) = energyB Ω ψ := by
  unfold energyB
  rw [TD2Variation_neg]

theorem classA_neg {ψ ψb : ℝ × ℝ → ℝ} (h : ψ ∈ classA Ω ψb) :
    (fun p => -1 * ψ p) ∈ classA Ω (fun p => -1 * ψb p) := by
  obtain ⟨hW, ⟨g₁, g₂, hd⟩, htr⟩ := h
  exact ⟨memW11_neg hW, ⟨_, _, hd.smul (-1)⟩, memW110_neg_sub htr⟩

theorem classB_neg {ψ ψb : ℝ × ℝ → ℝ} (h : ψ ∈ classB Ω ψb) :
    (fun p => -1 * ψ p) ∈ classB Ω (fun p => -1 * ψb p) := by
  obtain ⟨hW, hv, htr⟩ := h
  exact ⟨memW11_neg hW, by rwa [TD2Variation_neg], memW110_neg_sub htr⟩

theorem energyA_neg (hΩ : IsOpen Ω) {ψ ψb : ℝ × ℝ → ℝ} (h : ψ ∈ classA Ω ψb) :
    energyA Ω (fun p => -1 * ψ p) = energyA Ω ψ := by
  obtain ⟨-, ⟨g₁, g₂, hd⟩, -⟩ := h
  rw [energyA_eq hΩ (hd.smul (-1)), energyA_eq hΩ hd]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change √((-1 * g₁ p) ^ 2 + (-1 * g₂ p) ^ 2) = √(g₁ p ^ 2 + g₂ p ^ 2)
  ring_nf

/-- `-ψ` is in a class with lifting `ψ_b` exactly when `ψ` is in it with lifting `-ψ_b`. -/
theorem mem_classA_neg_iff {χ ψb : ℝ × ℝ → ℝ} :
    χ ∈ classA Ω (fun p => -1 * ψb p) ↔ (fun p => -1 * χ p) ∈ classA Ω ψb := by
  constructor
  · intro h; have := classA_neg h; rwa [neg_neg_fun] at this
  · intro h; have := classA_neg h; rwa [neg_neg_fun] at this

theorem mem_classB_neg_iff {χ ψb : ℝ × ℝ → ℝ} :
    χ ∈ classB Ω (fun p => -1 * ψb p) ↔ (fun p => -1 * χ p) ∈ classB Ω ψb := by
  constructor
  · intro h; have := classB_neg h; rwa [neg_neg_fun] at this
  · intro h; have := classB_neg h; rwa [neg_neg_fun] at this

end SectorSign

open SectorSign

/-- **Section 5.1**, line 1137: `𝒜 ⊂ ℬ`. -/
theorem classA_subset_classB {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ψb : ℝ × ℝ → ℝ) :
    classA Ω ψb ⊆ classB Ω ψb :=
  fun _ h => Relaxed.classA_subset_classB hΩ h

/-- **Proposition 6.1** for either sign of `κ` (lines 2284–2290): for `κ ≠ 0` the radial stream
function `ψ_*` lies in `𝒜` and in `ℬ`, minimizes `J` on `𝒜` and `𝒥` on `ℬ`, and both minima are
`(2|κ|α/π) log(R/ρ)`; for `κ < 0` the flow is inward. -/
theorem sectorStream_isMin_of_ne {ρ R α κ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α)
    (hα' : α < 2 * π) (hκ : κ ≠ 0) :
    sectorStream κ α ∈ classA (annularSector ρ R α) (sectorStream κ α) ∧
    sectorStream κ α ∈ classB (annularSector ρ R α) (sectorStream κ α) ∧
    (∀ χ ∈ classA (annularSector ρ R α) (sectorStream κ α),
      energyA (annularSector ρ R α) (sectorStream κ α) ≤ energyA (annularSector ρ R α) χ) ∧
    (∀ χ ∈ classB (annularSector ρ R α) (sectorStream κ α),
      energyB (annularSector ρ R α) (sectorStream κ α) ≤ energyB (annularSector ρ R α) χ) ∧
    energyA (annularSector ρ R α) (sectorStream κ α) = 2 * |κ| * α / π * log (R / ρ) ∧
    energyB (annularSector ρ R α) (sectorStream κ α) =
      ENNReal.ofReal (2 * |κ| * α / π * log (R / ρ)) := by
  rcases hκ.lt_or_gt with hneg | hpos
  · have hΩ := isOpen_annularSector (R := R) hρ hα'
    set Ω := annularSector ρ R α
    set ψ' := sectorStream (-κ) α
    obtain ⟨hA, hB, hmA, hmB, hEA, hEB⟩ :=
      sectorStream_isMin hρ hρR hα hα' (neg_pos.2 hneg)
    have e : sectorStream κ α = fun p => -1 * ψ' p := by
      funext p; simp only [ψ', sectorStream]; ring
    rw [abs_of_neg hneg, e]
    have hA' : (fun p => -1 * ψ' p) ∈ classA Ω (fun p => -1 * ψ' p) := classA_neg hA
    refine ⟨hA', classB_neg hB, fun χ hχ => ?_, fun χ hχ => ?_, ?_, ?_⟩
    · have hχ' := mem_classA_neg_iff.1 hχ
      rw [energyA_neg hΩ hA]
      exact (hmA _ hχ').trans (energyA_neg hΩ hχ).le
    · have hχ' := mem_classB_neg_iff.1 hχ
      rw [energyB_neg]
      exact (hmB _ hχ').trans (energyB_neg χ).le
    · rw [energyA_neg hΩ hA, hEA]
    · rw [energyB_neg, hEB]
  · rw [abs_of_pos hpos]
    exact sectorStream_isMin hρ hρR hα hα' hpos

end CrowdCollision
