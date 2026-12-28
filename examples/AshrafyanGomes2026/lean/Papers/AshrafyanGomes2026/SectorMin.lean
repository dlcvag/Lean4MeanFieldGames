/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.SectorCharts
import Papers.AshrafyanGomes2026.SmoothClasses
import Papers.AshrafyanGomes2026.RecoveryW11

/-! # Proposition 6.1: the radial flow minimizes on the annular sector

The minimality claim of Proposition 6.1 of `main_lipschitz_final.tex` (lines 2180–2290): for the
lifting `ψ_b = κθ`, the radial stream function `ψ_* = κθ` lies in `𝒜` and `ℬ` and minimizes `J`
on `𝒜` and `𝒥` on `ℬ`, with value `(2κα/π) log(R/ρ)`. As in the paper, this is Proposition 5.8
with the field `Z = (-cos 2θ, sin 2θ)`: `|Z| = 1`, `Z` is smooth near the closed sector and
satisfies the interior equation (`sectorField_interior`), `TD²ψ_* = (2κ/r²) Z` so
`Z · TD²ψ_* = |TD²ψ_*|`, and the natural boundary condition holds on the arcs and the rays
(lines 2271–2275), that is at arclength-almost every boundary point, the corners being
finitely many (`ae_bc_sector`). -/

noncomputable section

namespace CrowdCollision

namespace Examples

open Real Set MeasureTheory Filter Topology Metric Coerc
open scoped ENNReal NNReal ContDiff

variable {ρ R α : ℝ}

/-- The four corners of the annular sector. -/
def sectorCorners (ρ R α : ℝ) : Set (ℝ × ℝ) :=
  {polarPt ρ 0, polarPt R 0, polarPt ρ α, polarPt R α}

/-- A good chart at every boundary point of the sector but the corners. -/
theorem side_chart (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α) (hα' : α < 2 * π) {x : ℝ × ℝ}
    (hx : x ∈ frontier (annularSector ρ R α)) (hxc : x ∉ sectorCorners ρ R α) :
    GoodChart (annularSector ρ R α) x := by
  obtain ⟨r, t, rfl, hr1, hr2, ht1, ht2, hcase⟩ := frontier_annularSector hρ hα' hx
  have hne : ∀ a b, polarPt r t = polarPt a b → polarPt a b ∈ sectorCorners ρ R α → False :=
    fun a b h hab => hxc (h ▸ hab)
  rcases eq_or_lt_of_le ht1 with h0 | h0
  · subst h0
    have h1 : r ≠ ρ := fun h => hne ρ 0 (by rw [h]) (by simp [sectorCorners])
    have h2 : r ≠ R := fun h => hne R 0 (by rw [h]) (by simp [sectorCorners])
    exact goodChart_ray0 hρ hα hα' (lt_of_le_of_ne hr1 (Ne.symm h1)) (lt_of_le_of_ne hr2 h2)
  rcases eq_or_lt_of_le ht2 with h3 | h3
  · subst h3
    have h1 : r ≠ ρ := fun h => hne ρ t (by rw [h]) (by simp [sectorCorners])
    have h2 : r ≠ R := fun h => hne R t (by rw [h]) (by simp [sectorCorners])
    exact goodChart_rayα hρ hα hα' (lt_of_le_of_ne hr1 (Ne.symm h1)) (lt_of_le_of_ne hr2 h2)
  rcases hcase with h | h | h | h
  · subst h; exact goodChart_inner hρ hρR hα' h0 h3
  · subst h; exact goodChart_outer hρ hρR hα' h0 h3
  · exact absurd h h0.ne'
  · exact absurd h h3.ne

/-- The annular sector has Lipschitz boundary. -/
theorem hasLipschitzBoundary_annularSector (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α)
    (hα' : α < 2 * π) : HasLipschitzBoundary (annularSector ρ R α) := by
  intro x hx
  by_cases hxc : x ∈ sectorCorners ρ R α
  · simp only [sectorCorners, mem_insert_iff, mem_singleton_iff] at hxc
    rcases hxc with rfl | rfl | rfl | rfl
    · exact corner_ρ0 hρ hρR hα hα'
    · exact corner_R0 hρ hρR hα hα'
    · exact corner_ρα hρ hρR hα hα'
    · exact corner_Rα hρ hρR hα hα'
  · obtain ⟨e, φ, L, δ, hL, hδ, hfit, -⟩ := side_chart hρ hρR hα hα' hx hxc
    exact ⟨e, φ, L, δ, hL, hδ, hfit⟩

theorem frontier_toPlane_annularSector (ρ R α : ℝ) :
    frontier (toPlane '' annularSector ρ R α) = toPlane '' frontier (annularSector ρ R α) := by
  have hΩ' : toPlane '' annularSector ρ R α = toPlaneCE.toHomeomorph '' annularSector ρ R α :=
    rfl
  rw [hΩ', ← toPlaneCE.toHomeomorph.image_frontier]
  rfl

/-- **The natural boundary condition** (lines 2271–2275): for an outward normal `ν` of the
sector, `2Z₁ν₁ν₂ + Z₂(ν₁² - ν₂²) = 0` at arclength-almost every boundary point. -/
theorem ae_bc_sector (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α) (hα' : α < 2 * π)
    {ν : Plane → Plane} (hν : IsOutwardNormal (annularSector ρ R α) ν) :
    ∀ᵐ y ∂(arclength.restrict (frontier (toPlane '' annularSector ρ R α))),
      2 * (sectorField α (y 0, y 1)).1 * ν y 0 * ν y 1 +
        (sectorField α (y 0, y 1)).2 * (ν y 0 ^ 2 - ν y 1 ^ 2) = 0 := by
  have hS : MeasurableSet (frontier (toPlane '' annularSector ρ R α)) :=
    isClosed_frontier.measurableSet
  have hfin : (sectorCorners ρ R α).Finite := by simp [sectorCorners]
  refine ae_of_local hS (hfin.image toPlane) fun y hy hyN => ?_
  rw [frontier_toPlane_annularSector] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hxc : x ∉ sectorCorners ρ R α := fun h => hyN ⟨x, h, rfl⟩
  obtain ⟨e, φ, L, δ, hL, hδ, hfit, hbc⟩ := side_chart hρ hρR hα hα' hx hxc
  refine ⟨ball (toPlane x) δ, ball_mem_nhds _ hδ, ?_⟩
  filter_upwards [hν.2 e φ L δ x hL hδ hfit, ae_restrict_mem hS] with z hz hzS hzb
  have hz0 : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := by
    have hzS' := hzS
    rw [frontier_toPlane_annularSector] at hzS'
    obtain ⟨w, hw, rfl⟩ := hzS'
    obtain ⟨r, t, rfl, hr1, -, -, -, -⟩ := frontier_annularSector hρ hα' hw
    simp only [toPlane_apply_zero, toPlane_apply_one, polarPt_fst, polarPt_snd,
      sq_add_sq_polarPt]
    exact (pow_pos (lt_of_lt_of_le hρ hr1) 2).ne'
  rw [hz hzb]
  exact sectorField_bc_of α hz0 (hbc z hzb hzS)

theorem closure_annularSector_subset_branchSet (hρ : 0 < ρ) (hα' : α < 2 * π) :
    closure (annularSector ρ R α) ⊆ branchSet α := by
  refine (closure_annularSector_subset R α).trans ?_
  rintro _ ⟨⟨r, t⟩, ⟨⟨hr, -⟩, ⟨ht0, htα⟩⟩, rfl⟩
  exact polar_mem_branchSet (lt_of_lt_of_le hρ hr)
    (by rw [abs_lt]; constructor <;> linarith)

theorem contDiffOn_sectorField (α : ℝ) :
    ContDiffOn ℝ 2 (fun p => (sectorField α p).1) (branchSet α) ∧
      ContDiffOn ℝ 2 (fun p => (sectorField α p).2) (branchSet α) := by
  constructor
  · intro p hp
    have hθ := (contDiffAt_sectorAngle hp).of_le (m := 2) (WithTop.coe_le_coe.mpr le_top)
    exact ((contDiff_cos.contDiffAt.comp p (contDiffAt_const.mul hθ)).neg).contDiffWithinAt
  · intro p hp
    have hθ := (contDiffAt_sectorAngle hp).of_le (m := 2) (WithTop.coe_le_coe.mpr le_top)
    exact (contDiff_sin.contDiffAt.comp p (contDiffAt_const.mul hθ)).contDiffWithinAt

end Examples

open Examples Real Set MeasureTheory Filter Topology Metric Coerc
open scoped ContDiff ENNReal

/-- **Proposition 6.1, minimality** (lines 2180–2290). On the annular sector, for the lifting
`ψ_b = κθ`, the radial stream function `ψ_*` lies in `𝒜` and in `ℬ`, it minimizes `J` on `𝒜` and
`𝒥` on `ℬ`, and both minima are `(2κα/π) log(R/ρ)`: Proposition 5.8 with
`Z = (-cos 2θ, sin 2θ)`. -/
theorem sectorStream_isMin {ρ R α κ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α)
    (hα' : α < 2 * π) (hκ : 0 < κ) :
    sectorStream κ α ∈ classA (annularSector ρ R α) (sectorStream κ α) ∧
    sectorStream κ α ∈ classB (annularSector ρ R α) (sectorStream κ α) ∧
    (∀ χ ∈ classA (annularSector ρ R α) (sectorStream κ α),
      energyA (annularSector ρ R α) (sectorStream κ α) ≤ energyA (annularSector ρ R α) χ) ∧
    (∀ χ ∈ classB (annularSector ρ R α) (sectorStream κ α),
      energyB (annularSector ρ R α) (sectorStream κ α) ≤ energyB (annularSector ρ R α) χ) ∧
    energyA (annularSector ρ R α) (sectorStream κ α) = 2 * κ * α / π * log (R / ρ) ∧
    energyB (annularSector ρ R α) (sectorStream κ α) =
      ENNReal.ofReal (2 * κ * α / π * log (R / ρ)) := by
  have hΩ : IsOpen (annularSector ρ R α) := isOpen_annularSector hρ hα'
  have hb : Bornology.IsBounded (annularSector ρ R α) := isBounded_annularSector hρ
  have hΩU := closure_annularSector_subset_branchSet (R := R) hρ hα'
  have hψU : ContDiffOn ℝ ∞ (sectorStream κ α) (branchSet α) := fun p hp =>
    (contDiffAt_const.mul (contDiffAt_sectorAngle hp)).contDiffWithinAt
  obtain ⟨hW, hd, hE⟩ := smooth_mem hΩ hb (isOpen_branchSet α) hΩU hψU
  have htr : MemW110 (annularSector ρ R α) (fun p => sectorStream κ α p - sectorStream κ α p) := by
    simp only [sub_self]; exact Relaxed.memW110_zero
  have hA : sectorStream κ α ∈ classA (annularSector ρ R α) (sectorStream κ α) :=
    ⟨hW, ⟨_, _, hd⟩, htr⟩
  have hEv : energyA (annularSector ρ R α) (sectorStream κ α) = 2 * κ * α / π * log (R / ρ) := by
    rw [hE, (denseEnergy_sectorStream hρ hρR hα hα' hκ).2]
  obtain ⟨ν, hν⟩ := exists_isOutwardNormal hΩ hb (hasLipschitzBoundary_annularSector hρ hρR hα hα')
  have hcal : ∀ p ∈ annularSector ρ R α,
      (sectorField α p).1 * (TD2 (sectorStream κ α) p).1 +
        (sectorField α p).2 * (TD2 (sectorStream κ α) p).2 =
      √((TD2 (sectorStream κ α) p).1 ^ 2 + (TD2 (sectorStream κ α) p).2 ^ 2) := by
    intro p hp
    obtain ⟨h1, h2⟩ := TD2_sectorStream (κ := κ) hρ hα hα' hp
    have hN : 0 < p.1 ^ 2 + p.2 ^ 2 :=
      lt_of_le_of_ne (by positivity) (mem_annularSector_ne_zero hρ hp).symm
    have hk : 0 < 2 * κ / (p.1 ^ 2 + p.2 ^ 2) := by positivity
    have hZ : (sectorField α p).1 ^ 2 + (sectorField α p).2 ^ 2 = 1 := by
      unfold euclNorm at h1
      rwa [Real.sqrt_eq_one] at h1
    rw [h2]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    set k := 2 * κ / (p.1 ^ 2 + p.2 ^ 2)
    rw [show (k * (sectorField α p).1) ^ 2 + (k * (sectorField α p).2) ^ 2 =
      k ^ 2 * ((sectorField α p).1 ^ 2 + (sectorField α p).2 ^ 2) by ring, hZ, mul_one,
      Real.sqrt_sq hk.le]
    linear_combination k * hZ
  obtain ⟨h1, h2⟩ := calibration_isMin (Z₁ := fun p => (sectorField α p).1)
    (Z₂ := fun p => (sectorField α p).2) hΩ hb
    (hasLipschitzBoundary_annularSector hρ hρR hα hα') (isOpen_branchSet α) hΩU
    (contDiffOn_sectorField α).1 (contDiffOn_sectorField α).2
    (fun p _ => by
      simp only [sectorField, neg_sq]
      exact le_of_eq (cos_sq_add_sin_sq _))
    (fun p hp => sectorField_interior hρ hp) hν (ae_bc_sector hρ hρR hα hα' hν) hA hd hcal
  refine ⟨hA, Relaxed.classA_subset_classB hΩ hA, h1, h2, hEv, ?_⟩
  rw [energyB_eq_energyA hΩ hA, hEv]

end CrowdCollision
