/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Sector

/-!
# Section 6.1: the radial flow, its dual field and its energy

The proof of Proposition 6.1 of `main_lipschitz_final.tex`, lines 2187–2290, except the
minimality claim, which uses Proposition 5.8:

* `TD²ψ_* = (2κ/r²) Z` with `|Z| = 1` (line 2261);
* the interior equation of `Z` (line 2268) and its natural boundary condition (lines 2271–2275);
* `𝒞_* = 2κ/(πr²)` and `J[ψ_*] = (2κα/π) log(R/ρ)`;
* `ψ_*` is smooth on a neighbourhood of the closed sector, with trace `κθ`.

The paper computes in polar coordinates. Here the derivatives are computed in Cartesian
coordinates, from `∂_x θ = -y/r²` and `∂_y θ = x/r²`, which is the same computation; the energy
uses the polar change of variables, as the paper does.
-/

noncomputable section

namespace CrowdCollision

open Real MeasureTheory
open scoped ContDiff

/-! ### Rational functions of `(x, y)` with denominator a power of `x² + y²` -/

/-- `x / r²`, which is `∂_y θ`. -/
def ratA (q : ℝ × ℝ) : ℝ := q.1 / (q.1 * q.1 + q.2 * q.2)
/-- `y / r²`, which is `-∂_x θ`. -/
def ratB (q : ℝ × ℝ) : ℝ := q.2 / (q.1 * q.1 + q.2 * q.2)
/-- `Z₁ = (y² - x²) / r²`. -/
def ratZ1 (q : ℝ × ℝ) : ℝ := (q.2 * q.2 - q.1 * q.1) / (q.1 * q.1 + q.2 * q.2)
/-- `Z₂ = 2xy / r²`. -/
def ratZ2 (q : ℝ × ℝ) : ℝ := 2 * q.1 * q.2 / (q.1 * q.1 + q.2 * q.2)
/-- `∂_y Z₁ = 4x²y / r⁴`. -/
def ratY1 (q : ℝ × ℝ) : ℝ :=
  4 * q.1 * q.1 * q.2 / ((q.1 * q.1 + q.2 * q.2) * (q.1 * q.1 + q.2 * q.2))
/-- `∂_x Z₂ = 2y(y² - x²) / r⁴`. -/
def ratX2 (q : ℝ × ℝ) : ℝ :=
  2 * q.2 * (q.2 * q.2 - q.1 * q.1) / ((q.1 * q.1 + q.2 * q.2) * (q.1 * q.1 + q.2 * q.2))
/-- `∂_y Z₂ = 2x(x² - y²) / r⁴`. -/
def ratY2 (q : ℝ × ℝ) : ℝ :=
  2 * q.1 * (q.1 * q.1 - q.2 * q.2) / ((q.1 * q.1 + q.2 * q.2) * (q.1 * q.1 + q.2 * q.2))

section Rational

variable {p : ℝ × ℝ}

theorem differentiableAt_ratA (hN : p.1 * p.1 + p.2 * p.2 ≠ 0) : DifferentiableAt ℝ ratA p := by
  unfold ratA; fun_prop (disch := assumption)

theorem differentiableAt_ratB (hN : p.1 * p.1 + p.2 * p.2 ≠ 0) : DifferentiableAt ℝ ratB p := by
  unfold ratB; fun_prop (disch := assumption)

theorem dx_ratA (hN : p.1 * p.1 + p.2 * p.2 ≠ 0) :
    dx ratA p = (p.2 * p.2 - p.1 * p.1) / (p.1 * p.1 + p.2 * p.2) ^ 2 := by
  refine dx_eq (differentiableAt_ratA hN) ?_
  have i := hasDerivAt_id p.1
  have hD := (i.mul i).add_const (p.2 * p.2)
  exact (i.div hD hN).congr_deriv (by
    first
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp; ring)
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp))

theorem dy_ratA (hN : p.1 * p.1 + p.2 * p.2 ≠ 0) :
    dy ratA p = -(2 * p.1 * p.2) / (p.1 * p.1 + p.2 * p.2) ^ 2 := by
  refine dy_eq (differentiableAt_ratA hN) ?_
  have j := hasDerivAt_id p.2
  have hD := (hasDerivAt_const p.2 (p.1 * p.1)).add (j.mul j)
  exact ((hasDerivAt_const p.2 p.1).div hD hN).congr_deriv (by
    first
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp; ring)
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp))

theorem dx_ratB (hN : p.1 * p.1 + p.2 * p.2 ≠ 0) :
    dx ratB p = -(2 * p.1 * p.2) / (p.1 * p.1 + p.2 * p.2) ^ 2 := by
  refine dx_eq (differentiableAt_ratB hN) ?_
  have i := hasDerivAt_id p.1
  have hD := (i.mul i).add_const (p.2 * p.2)
  exact ((hasDerivAt_const p.1 p.2).div hD hN).congr_deriv (by
    first
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp; ring)
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp))

theorem dy_ratZ1 (hN : p.1 * p.1 + p.2 * p.2 ≠ 0) : dy ratZ1 p = ratY1 p := by
  have hd : DifferentiableAt ℝ ratZ1 p := by
    unfold ratZ1; fun_prop (disch := assumption)
  refine dy_eq hd ?_
  have j := hasDerivAt_id p.2
  have hD := (hasDerivAt_const p.2 (p.1 * p.1)).add (j.mul j)
  exact (((j.mul j).sub_const (p.1 * p.1)).div hD hN).congr_deriv (by
    first
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, ratY1]; field_simp; ring)
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, ratY1]; field_simp))

theorem dx_ratZ2 (hN : p.1 * p.1 + p.2 * p.2 ≠ 0) : dx ratZ2 p = ratX2 p := by
  have hd : DifferentiableAt ℝ ratZ2 p := by
    unfold ratZ2; fun_prop (disch := assumption)
  refine dx_eq hd ?_
  have i := hasDerivAt_id p.1
  have hD := (i.mul i).add_const (p.2 * p.2)
  exact (((i.const_mul 2).mul_const p.2).div hD hN).congr_deriv (by
    first
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, ratX2]; field_simp; ring)
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, ratX2]; field_simp))

theorem dy_ratZ2 (hN : p.1 * p.1 + p.2 * p.2 ≠ 0) : dy ratZ2 p = ratY2 p := by
  have hd : DifferentiableAt ℝ ratZ2 p := by
    unfold ratZ2; fun_prop (disch := assumption)
  refine dy_eq hd ?_
  have j := hasDerivAt_id p.2
  have hD := (hasDerivAt_const p.2 (p.1 * p.1)).add (j.mul j)
  exact ((j.const_mul (2 * p.1)).div hD hN).congr_deriv (by
    first
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, ratY2]; field_simp; ring)
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, ratY2]; field_simp))

theorem dx_ratY1 (hN : p.1 * p.1 + p.2 * p.2 ≠ 0) :
    dx ratY1 p = 8 * p.1 * p.2 * (p.2 * p.2 - p.1 * p.1) / (p.1 * p.1 + p.2 * p.2) ^ 3 := by
  have hNN := mul_ne_zero hN hN
  have hd : DifferentiableAt ℝ ratY1 p := by
    unfold ratY1; fun_prop (disch := assumption)
  refine dx_eq hd ?_
  have i := hasDerivAt_id p.1
  have hD := (i.mul i).add_const (p.2 * p.2)
  exact ((((i.const_mul 4).mul i).mul_const p.2).div (hD.mul hD) hNN).congr_deriv (by
    first
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp; ring)
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp))

theorem dx_ratX2 (hN : p.1 * p.1 + p.2 * p.2 ≠ 0) :
    dx ratX2 p =
      -(4 * p.1 * p.2 * (3 * (p.2 * p.2) - p.1 * p.1)) / (p.1 * p.1 + p.2 * p.2) ^ 3 := by
  have hNN := mul_ne_zero hN hN
  have hd : DifferentiableAt ℝ ratX2 p := by
    unfold ratX2; fun_prop (disch := assumption)
  refine dx_eq hd ?_
  have i := hasDerivAt_id p.1
  have hD := (i.mul i).add_const (p.2 * p.2)
  have hn := ((hasDerivAt_const p.1 (p.2 * p.2)).sub (i.mul i)).const_mul (2 * p.2)
  exact (hn.div (hD.mul hD) hNN).congr_deriv (by
    first
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp; ring)
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp))

theorem dy_ratY2 (hN : p.1 * p.1 + p.2 * p.2 ≠ 0) :
    dy ratY2 p =
      -(4 * p.1 * p.2 * (3 * (p.1 * p.1) - p.2 * p.2)) / (p.1 * p.1 + p.2 * p.2) ^ 3 := by
  have hNN := mul_ne_zero hN hN
  have hd : DifferentiableAt ℝ ratY2 p := by
    unfold ratY2; fun_prop (disch := assumption)
  refine dy_eq hd ?_
  have j := hasDerivAt_id p.2
  have hD := (hasDerivAt_const p.2 (p.1 * p.1)).add (j.mul j)
  have hn := ((hasDerivAt_const p.2 (p.1 * p.1)).sub (j.mul j)).const_mul (2 * p.1)
  exact (hn.div (hD.mul hD) hNN).congr_deriv (by
    first
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp; ring)
      | (simp only [id_eq, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; field_simp))

end Rational

/-- The complement of the origin, written with products. -/
def puncturedPlane : Set (ℝ × ℝ) := {q | q.1 * q.1 + q.2 * q.2 ≠ 0}

theorem isOpen_puncturedPlane : IsOpen puncturedPlane :=
  isOpen_ne_fun (by fun_prop) continuous_const

theorem sq_add_sq_eq_mul (q : ℝ × ℝ) : q.1 ^ 2 + q.2 ^ 2 = q.1 * q.1 + q.2 * q.2 := by ring

/-! ### The first derivatives of `ψ_* = κθ` -/

theorem dx_sectorStream {κ α : ℝ} {q : ℝ × ℝ} (hq : q ∈ branchSet α) :
    dx (sectorStream κ α) q = -κ * ratB q := by
  have h := (dx_dy_sectorAngle hq).1
  rw [show sectorStream κ α = fun q => κ * sectorAngle α q from rfl,
    dx_const_mul (differentiableAt_sectorAngle hq), h, sq_add_sq_eq_mul, ratB]
  ring

theorem dy_sectorStream {κ α : ℝ} {q : ℝ × ℝ} (hq : q ∈ branchSet α) :
    dy (sectorStream κ α) q = κ * ratA q := by
  have h := (dx_dy_sectorAngle hq).2
  rw [show sectorStream κ α = fun q => κ * sectorAngle α q from rfl,
    dy_const_mul (differentiableAt_sectorAngle hq), h, sq_add_sq_eq_mul, ratA]

theorem mem_annularSector_ne_zero {ρ R α : ℝ} (hρ : 0 < ρ) {p : ℝ × ℝ}
    (hp : p ∈ annularSector ρ R α) : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
  obtain ⟨⟨r, θ⟩, ⟨⟨hr, -⟩, -⟩, rfl⟩ := hp
  have h := sin_sq_add_cos_sq θ
  have e : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * h
  dsimp only
  rw [e]
  exact (pow_pos (lt_trans hρ hr) 2).ne'

/-- Line 2261: `|Z| = 1`, and `TD²ψ_* = (2κ/r²) Z` in the sector. -/
theorem TD2_sectorStream {ρ R α κ : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hα' : α < 2 * π)
    {p : ℝ × ℝ} (hp : p ∈ annularSector ρ R α) :
    euclNorm (sectorField α p) = 1 ∧
    TD2 (sectorStream κ α) p = (2 * κ / (p.1 ^ 2 + p.2 ^ 2)) • sectorField α p := by
  have hb := sector_subset_branchSet hρ hα' hp
  have hN2 := branchSet_ne_zero hb
  have hN : p.1 * p.1 + p.2 * p.2 ≠ 0 := by rw [← sq_add_sq_eq_mul]; exact hN2
  constructor
  · simp only [euclNorm, sectorField]
    rw [neg_sq, cos_sq_add_sin_sq, Real.sqrt_one]
  · have hU := isOpen_branchSet α
    have Ey : Set.EqOn (dy (sectorStream κ α)) (fun q => κ * ratA q) (branchSet α) :=
      fun q hq => dy_sectorStream hq
    have Ex : Set.EqOn (dx (sectorStream κ α)) (fun q => -κ * ratB q) (branchSet α) :=
      fun q hq => dx_sectorStream hq
    have hxy : dx (dy (sectorStream κ α)) p = κ * dx ratA p := by
      rw [eqOn_dx hU Ey hb, dx_const_mul (differentiableAt_ratA hN)]
    have hxx : dx (dx (sectorStream κ α)) p = -κ * dx ratB p := by
      rw [eqOn_dx hU Ex hb, dx_const_mul (differentiableAt_ratB hN)]
    have hyy : dy (dy (sectorStream κ α)) p = κ * dy ratA p := by
      rw [eqOn_dy hU Ey hb, dy_const_mul (differentiableAt_ratA hN)]
    rw [sectorField_eq α hN2]
    simp only [TD2, hxy, hxx, hyy, dx_ratA hN, dx_ratB hN, dy_ratA hN, Prod.smul_mk,
      smul_eq_mul, Prod.mk.injEq, sq_add_sq_eq_mul]
    constructor
    · first | (field_simp; ring) | field_simp
    · first | (field_simp; ring) | field_simp

/-- Line 2268: the interior equation `2∂_{xy}Z₁ + (∂_{xx} - ∂_{yy})Z₂ = 0` in the sector. -/
theorem sectorField_interior {ρ R α : ℝ} (hρ : 0 < ρ)
    {p : ℝ × ℝ} (hp : p ∈ annularSector ρ R α) :
    2 * dx (dy (fun q => (sectorField α q).1)) p +
      (dx (dx (fun q => (sectorField α q).2)) p -
        dy (dy (fun q => (sectorField α q).2)) p) = 0 := by
  have hN2 := mem_annularSector_ne_zero hρ hp
  have hN : p.1 * p.1 + p.2 * p.2 ≠ 0 := by rw [← sq_add_sq_eq_mul]; exact hN2
  have hU := isOpen_puncturedPlane
  have hp0 : p ∈ puncturedPlane := hN
  have E1 : Set.EqOn (fun q => (sectorField α q).1) ratZ1 puncturedPlane := by
    intro q hq
    have hq2 : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := by rw [sq_add_sq_eq_mul]; exact hq
    dsimp only
    rw [sectorField_eq α hq2, ratZ1, sq_add_sq_eq_mul]
    ring
  have E2 : Set.EqOn (fun q => (sectorField α q).2) ratZ2 puncturedPlane := by
    intro q hq
    have hq2 : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := by rw [sq_add_sq_eq_mul]; exact hq
    dsimp only
    rw [sectorField_eq α hq2, ratZ2, sq_add_sq_eq_mul]
  have Ey1 : Set.EqOn (dy fun q => (sectorField α q).1) ratY1 puncturedPlane :=
    fun q hq => (eqOn_dy hU E1 hq).trans (dy_ratZ1 hq)
  have Ex2 : Set.EqOn (dx fun q => (sectorField α q).2) ratX2 puncturedPlane :=
    fun q hq => (eqOn_dx hU E2 hq).trans (dx_ratZ2 hq)
  have Ey2 : Set.EqOn (dy fun q => (sectorField α q).2) ratY2 puncturedPlane :=
    fun q hq => (eqOn_dy hU E2 hq).trans (dy_ratZ2 hq)
  rw [eqOn_dx hU Ey1 hp0, eqOn_dx hU Ex2 hp0, eqOn_dy hU Ey2 hp0, dx_ratY1 hN, dx_ratX2 hN,
    dy_ratY2 hN]
  first | (field_simp; ring) | field_simp | ring

/-- Lines 2271–2275: the natural boundary condition `2Z₁ν₁ν₂ + Z₂(ν₁² - ν₂²) = 0` holds for the
normals of the circular arcs, `ν = ±e(θ)`, and of the radial sides, `ν = ±(-sin θ, cos θ)`, at
the point `r e(θ)`, `r > 0`. It holds at every such point, since `Z` depends on `2θ` only. -/
theorem sectorField_natural_bc {α r θ : ℝ} (hr : 0 < r) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let Z := sectorField α (r * cos θ, r * sin θ)
    (2 * Z.1 * (s * cos θ) * (s * sin θ) + Z.2 * ((s * cos θ) ^ 2 - (s * sin θ) ^ 2) = 0) ∧
    (2 * Z.1 * (-(s * sin θ)) * (s * cos θ) + Z.2 * ((s * sin θ) ^ 2 - (s * cos θ) ^ 2) = 0) := by
  intro Z
  have h := sin_sq_add_cos_sq θ
  have hN : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * h
  have hr2 : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
  have hZ : Z = (((r * sin θ) ^ 2 - (r * cos θ) ^ 2) / r ^ 2,
      2 * (r * cos θ) * (r * sin θ) / r ^ 2) := by
    show sectorField α (r * cos θ, r * sin θ) = _
    rw [sectorField_eq α (p := (r * cos θ, r * sin θ)) (by dsimp only; rw [hN]; exact hr2)]
    dsimp only
    rw [hN]
  rw [hZ]
  dsimp only
  constructor
  · first | (field_simp; ring) | field_simp | ring
  · first | (field_simp; ring) | field_simp | ring

theorem euclNorm_smul (c : ℝ) (v : ℝ × ℝ) : euclNorm (c • v) = |c| * euclNorm v := by
  simp only [euclNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
  congr 1; ring

/-- The polar map `(r, θ) ↦ r e(θ)`. -/
theorem hasFDerivAt_polar (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1 * cos q.2, q.1 * sin q.2)) (fderivPolarCoordSymm q) q :=
  hasFDerivAt_polarCoord_symm q

/-- Proposition 6.1, the energy: `J[ψ_*] = (2κα/π) log(R/ρ)`, and `𝒞_* = 2κ/(πr²)`. -/
theorem denseEnergy_sectorStream {ρ R α κ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hα : 0 < α)
    (hα' : α < 2 * π) (hκ : 0 < κ) :
    (∀ p ∈ annularSector ρ R α,
      intensity (sectorStream κ α) p = 2 * κ / (π * (p.1 ^ 2 + p.2 ^ 2))) ∧
    denseEnergy (annularSector ρ R α) (sectorStream κ α) = 2 * κ * α / π * log (R / ρ) := by
  have hI : ∀ p ∈ annularSector ρ R α,
      intensity (sectorStream κ α) p = 2 * κ / (π * (p.1 ^ 2 + p.2 ^ 2)) := by
    intro p hp
    obtain ⟨hZ, hT⟩ := TD2_sectorStream (κ := κ) hρ hα hα' hp
    have hN2 := mem_annularSector_ne_zero hρ hp
    have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hN2)
    rw [intensity, hT, euclNorm_smul, hZ, abs_of_pos (div_pos (by linarith) hpos), mul_one]
    first | (field_simp; ring) | field_simp
  refine ⟨hI, ?_⟩
  set f : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * cos q.2, q.1 * sin q.2) with hf
  set rect : Set (ℝ × ℝ) := Set.Ioo ρ R ×ˢ Set.Ioo 0 α with hrect
  have hms : MeasurableSet rect := measurableSet_Ioo.prod measurableSet_Ioo
  have hf' : ∀ q ∈ rect, HasFDerivWithinAt f (fderivPolarCoordSymm q) rect q :=
    fun q _ => (hasFDerivAt_polar q).hasFDerivWithinAt
  have hinj : Set.InjOn f rect := by
    rintro ⟨r₁, θ₁⟩ ⟨⟨hr₁, -⟩, ⟨h₁, h₁'⟩⟩ ⟨r₂, θ₂⟩ ⟨⟨hr₂, -⟩, ⟨h₂, h₂'⟩⟩ h
    have e : (r₁ * cos θ₁, r₁ * sin θ₁) = (r₂ * cos θ₂, r₂ * sin θ₂) := h
    have hθ : θ₁ = θ₂ := by
      have a1 := sectorAngle_polar (α := α) (θ := θ₁) (lt_trans hρ hr₁)
        ⟨by linarith, by linarith⟩
      have a2 := sectorAngle_polar (α := α) (θ := θ₂) (lt_trans hρ hr₂)
        ⟨by linarith, by linarith⟩
      rw [← a1, ← a2, e]
    subst hθ
    have c1 := congrArg Prod.fst e
    have c2 := congrArg Prod.snd e
    dsimp only at c1 c2
    have hs := sin_sq_add_cos_sq θ₁
    have hsq : r₁ ^ 2 = r₂ ^ 2 := by
      linear_combination (r₁ * cos θ₁ + r₂ * cos θ₁) * c1 + (r₁ * sin θ₁ + r₂ * sin θ₁) * c2 -
        (r₁ ^ 2 - r₂ ^ 2) * hs
    have hr : r₁ = r₂ := by nlinarith [lt_trans hρ hr₁, lt_trans hρ hr₂]
    rw [hr]
  rw [denseEnergy, show annularSector ρ R α = f '' rect from rfl,
    integral_image_eq_integral_abs_det_fderiv_smul volume hms hf' hinj]
  have hcongr : Set.EqOn
      (fun q => |(fderivPolarCoordSymm q).det| • intensity (sectorStream κ α) (f q))
      (fun q => 2 * κ / π * q.1⁻¹) rect := by
    rintro ⟨r, θ⟩ hq
    have hr : 0 < r := lt_trans hρ hq.1.1
    have hmem : f (r, θ) ∈ annularSector ρ R α := ⟨(r, θ), hq, rfl⟩
    dsimp only
    rw [det_fderivPolarCoordSymm, hI _ hmem, smul_eq_mul, abs_of_pos hr]
    have h := sin_sq_add_cos_sq θ
    have e : (f (r, θ)).1 ^ 2 + (f (r, θ)).2 ^ 2 = r ^ 2 := by
      simp only [hf]; linear_combination r ^ 2 * h
    rw [e]
    field_simp
  rw [setIntegral_congr_fun hms hcongr, hrect, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [show (fun q : ℝ × ℝ => 2 * κ / π * q.1⁻¹) =
      fun q => (2 * κ / π * q.1⁻¹) * (fun _ : ℝ => (1 : ℝ)) q.2 from by funext q; simp]
  rw [integral_prod_mul (f := fun r => 2 * κ / π * r⁻¹) (g := fun _ : ℝ => (1 : ℝ))]
  have h1 : ∫ r in Set.Ioo ρ R, 2 * κ / π * r⁻¹ = 2 * κ / π * log (R / ρ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρR.le,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hρ (hρ.trans hρR)]
  have h2 : ∫ _ in Set.Ioo (0 : ℝ) α, (1 : ℝ) = α := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα.le]
    simp
  rw [h1, h2]
  ring

/-- Line 2187 and the proof of Proposition 6.1: `ψ_*` is smooth on a neighbourhood of the
closed sector, and its trace on the boundary is `κθ`. -/
theorem sectorStream_smooth {ρ R α κ : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hα' : α < 2 * π) :
    (∃ U, IsOpen U ∧ closure (annularSector ρ R α) ⊆ U ∧
      ContDiffOn ℝ ∞ (sectorStream κ α) U) ∧
    ∀ r θ, 0 < r → θ ∈ Set.Icc 0 α → sectorStream κ α (r * cos θ, r * sin θ) = κ * θ := by
  refine ⟨⟨branchSet α, isOpen_branchSet α, ?_, ?_⟩, ?_⟩
  · have hcont : Continuous fun q : ℝ × ℝ => (q.1 * cos q.2, q.1 * sin q.2) := by fun_prop
    have hK : IsClosed ((fun q : ℝ × ℝ => (q.1 * cos q.2, q.1 * sin q.2)) ''
        (Set.Icc ρ R ×ˢ Set.Icc 0 α)) :=
      ((isCompact_Icc.prod isCompact_Icc).image hcont).isClosed
    refine (closure_minimal (Set.image_mono (Set.prod_mono Set.Ioo_subset_Icc_self
      Set.Ioo_subset_Icc_self)) hK).trans ?_
    rintro _ ⟨⟨r, θ⟩, ⟨⟨hr, -⟩, ⟨hθ0, hθα⟩⟩, rfl⟩
    exact polar_mem_branchSet (lt_of_lt_of_le hρ hr)
      (by rw [abs_lt]; constructor <;> linarith)
  · intro q hq
    exact (contDiffAt_const.mul (contDiffAt_sectorAngle hq)).contDiffWithinAt
  · intro r θ hr hθ
    show κ * sectorAngle α (r * cos θ, r * sin θ) = κ * θ
    rw [sectorAngle_polar hr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]

end CrowdCollision
