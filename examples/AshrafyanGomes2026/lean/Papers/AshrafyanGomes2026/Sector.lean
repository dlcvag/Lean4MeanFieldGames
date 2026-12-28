/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Partials

/-!
# Section 6.1: radial flow in an annular sector

The computations in the proof of Proposition 6.1 of `main_lipschitz_final.tex`: the angle
branch, `TD²ψ_* = (2κ/r²) Z`, the interior equation and natural boundary condition of `Z`, and
the energy `(2κα/π) log(R/ρ)`.
-/

noncomputable section

namespace CrowdCollision

open Real MeasureTheory
open scoped ContDiff

/-- The rotated point `(x + iy) e^{-iα/2}` whose argument gives `sectorAngle`. -/
def rot (α : ℝ) (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩ * Complex.exp (-(α / 2 : ℝ) * Complex.I)

theorem sectorAngle_eq (α : ℝ) (p : ℝ × ℝ) : sectorAngle α p = α / 2 + Complex.arg (rot α p) :=
  rfl

theorem rot_re (α : ℝ) (p : ℝ × ℝ) :
    (rot α p).re = p.1 * cos (α / 2) + p.2 * sin (α / 2) := by
  simp [rot, Complex.mul_re, Complex.exp_re, Complex.exp_im]

theorem rot_im (α : ℝ) (p : ℝ × ℝ) :
    (rot α p).im = p.2 * cos (α / 2) - p.1 * sin (α / 2) := by
  simp [rot, Complex.mul_im, Complex.exp_re, Complex.exp_im]; ring

theorem norm_rot (α : ℝ) (p : ℝ × ℝ) : ‖rot α p‖ = √(p.1 ^ 2 + p.2 ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, rot_re, rot_im]
  congr 1
  have := sin_sq_add_cos_sq (α / 2)
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * this

theorem rot_ne_zero {α : ℝ} {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≠ 0) : rot α p ≠ 0 := by
  intro h
  have := norm_rot α p
  rw [h, norm_zero] at this
  exact hp (by rw [eq_comm, Real.sqrt_eq_zero (by positivity)] at this; exact this)

/-- `cos θ = x/r` and `sin θ = y/r` for the angle branch. -/
theorem cos_sin_sectorAngle (α : ℝ) {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≠ 0) :
    cos (sectorAngle α p) = p.1 / √(p.1 ^ 2 + p.2 ^ 2) ∧
    sin (sectorAngle α p) = p.2 / √(p.1 ^ 2 + p.2 ^ 2) := by
  have h0 := rot_ne_zero (α := α) hp
  have hc := Complex.cos_arg h0
  have hs := Complex.sin_arg (rot α p)
  rw [norm_rot, rot_re] at hc
  rw [norm_rot, rot_im] at hs
  have h1 := sin_sq_add_cos_sq (α / 2)
  rw [sectorAngle_eq, cos_add, sin_add, hc, hs]
  constructor
  · calc _ = p.1 * (sin (α / 2) ^ 2 + cos (α / 2) ^ 2) / √(p.1 ^ 2 + p.2 ^ 2) := by ring
      _ = _ := by rw [h1, mul_one]
  · calc _ = p.2 * (sin (α / 2) ^ 2 + cos (α / 2) ^ 2) / √(p.1 ^ 2 + p.2 ^ 2) := by ring
      _ = _ := by rw [h1, mul_one]

/-- `Z = ((y² - x²)/r², 2xy/r²)` away from the origin. -/
theorem sectorField_eq (α : ℝ) {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≠ 0) :
    sectorField α p = ((p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2),
      2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)) := by
  obtain ⟨hc, hs⟩ := cos_sin_sectorAngle α hp
  have hsq : √(p.1 ^ 2 + p.2 ^ 2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hr : √(p.1 ^ 2 + p.2 ^ 2) ≠ 0 := by
    rw [Ne, Real.sqrt_eq_zero (by positivity)]; exact hp
  simp only [sectorField, cos_two_mul, sin_two_mul, hc, hs, Prod.mk.injEq]
  constructor
  · rw [div_pow, hsq]; field_simp; ring
  · rw [mul_assoc, div_mul_div_comm, ← sq, hsq]; ring

/-- The angle branch at `r e(θ)`, `r > 0`, `θ ∈ (α/2 - π, α/2 + π]`, is `θ`. -/
theorem sectorAngle_polar {α r θ : ℝ} (hr : 0 < r) (hθ : θ - α / 2 ∈ Set.Ioc (-π) π) :
    sectorAngle α (r * cos θ, r * sin θ) = θ := by
  have hrot : rot α (r * cos θ, r * sin θ) =
      (r : ℂ) * (Complex.cos ((θ - α / 2 : ℝ)) + Complex.sin ((θ - α / 2 : ℝ)) * Complex.I) := by
    apply Complex.ext
    · rw [rot_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [cos_sub]; ring
    · rw [rot_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [sin_sub]; ring
  rw [sectorAngle_eq, hrot, Complex.arg_mul_cos_add_sin_mul_I hr hθ]; ring

/-- The open set where the branch is smooth. -/
def branchSet (α : ℝ) : Set (ℝ × ℝ) := {p | rot α p ∈ Complex.slitPlane}

theorem continuous_rot (α : ℝ) : Continuous (rot α) := by
  unfold rot
  have : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop) |>.congr (fun _ => rfl)
  fun_prop

theorem isOpen_branchSet (α : ℝ) : IsOpen (branchSet α) :=
  Complex.isOpen_slitPlane.preimage (continuous_rot α)

theorem polar_mem_branchSet {α r θ : ℝ} (hr : 0 < r) (hθ : |θ - α / 2| < π) :
    (r * cos θ, r * sin θ) ∈ branchSet α := by
  have hθ' : θ - α / 2 ∈ Set.Ioc (-π) π := by
    rw [abs_lt] at hθ; exact ⟨hθ.1, hθ.2.le⟩
  have harg : Complex.arg (rot α (r * cos θ, r * sin θ)) = θ - α / 2 := by
    have := sectorAngle_polar hr hθ' (α := α); rw [sectorAngle_eq] at this; linarith
  rw [branchSet, Set.mem_ofPred_eq, Complex.mem_slitPlane_iff_arg]
  refine ⟨by rw [harg]; exact (abs_lt.mp hθ).2.ne, rot_ne_zero ?_⟩
  have h := sin_sq_add_cos_sq θ
  have : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by nlinarith
  rw [this]; positivity

theorem branchSet_ne_zero {α : ℝ} {p : ℝ × ℝ} (hp : p ∈ branchSet α) :
    p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
  intro h
  have : rot α p = 0 := by
    rw [← norm_eq_zero, norm_rot, h, Real.sqrt_zero]
  exact Complex.slitPlane_ne_zero hp this

theorem sector_subset_branchSet {ρ R α : ℝ} (hρ : 0 < ρ) (hα' : α < 2 * π) :
    annularSector ρ R α ⊆ branchSet α := by
  rintro _ ⟨⟨r, θ⟩, ⟨⟨hr, -⟩, ⟨hθ0, hθα⟩⟩, rfl⟩
  exact polar_mem_branchSet (by linarith) (by rw [abs_lt]; constructor <;> linarith)

/-- The angle branch is `log`'s imaginary part, smooth on `branchSet`. -/
theorem sectorAngle_eq_log (α : ℝ) (p : ℝ × ℝ) :
    sectorAngle α p = α / 2 + (Complex.log (rot α p)).im := by
  rw [sectorAngle_eq, Complex.log_im]

theorem contDiffAt_sectorAngle {α : ℝ} {p : ℝ × ℝ} (hp : p ∈ branchSet α) :
    ContDiffAt ℝ ∞ (sectorAngle α) p := by
  have hrot : ContDiff ℝ ∞ (rot α) := by
    have hl : rot α = fun q : ℝ × ℝ => (Complex.equivRealProdCLM.symm q) *
        Complex.exp (-(α / 2 : ℝ) * Complex.I) := by
      funext q; rfl
    rw [hl]; exact Complex.equivRealProdCLM.symm.contDiff.mul contDiff_const
  have hlog : ContDiffAt ℝ ∞ Complex.log (rot α p) :=
    (Complex.contDiffAt_log hp).restrict_scalars ℝ
  have := (Complex.imCLM.contDiff.contDiffAt).comp p (hlog.comp p hrot.contDiffAt)
  have heq : sectorAngle α = fun q => α / 2 + Complex.imCLM (Complex.log (rot α q)) := by
    funext q; rw [sectorAngle_eq_log]; rfl
  rw [heq]; exact contDiffAt_const.add this

theorem differentiableAt_sectorAngle {α : ℝ} {p : ℝ × ℝ} (hp : p ∈ branchSet α) :
    DifferentiableAt ℝ (sectorAngle α) p :=
  (contDiffAt_sectorAngle hp).differentiableAt (by simp)

/-- `∂_x θ = -y/r²` and `∂_y θ = x/r²` on the branch set. -/
theorem dx_dy_sectorAngle {α : ℝ} {p : ℝ × ℝ} (hp : p ∈ branchSet α) :
    dx (sectorAngle α) p = -p.2 / (p.1 ^ 2 + p.2 ^ 2) ∧
    dy (sectorAngle α) p = p.1 / (p.1 ^ 2 + p.2 ^ 2) := by
  set c := Complex.exp (-(α / 2 : ℝ) * Complex.I)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have hne := branchSet_ne_zero hp
  have hz : (⟨p.1, p.2⟩ : ℂ) ≠ 0 := by
    intro h; apply hne; simp [Complex.ext_iff] at h; rw [h.1, h.2]; ring
  have hnormSq : Complex.normSq ⟨p.1, p.2⟩ = p.1 ^ 2 + p.2 ^ 2 := by
    rw [Complex.normSq_apply]; ring
  constructor
  · refine dx_eq (differentiableAt_sectorAngle hp) ?_
    have hf : HasDerivAt (fun s : ℝ => rot α (s, p.2)) c p.1 := by
      have : (fun s : ℝ => rot α (s, p.2)) = fun s : ℝ => ((s : ℂ) + p.2 * Complex.I) * c := by
        funext s; simp only [rot, Complex.mk_eq_add_mul_I]; rfl
      rw [this]
      simpa using ((hasDerivAt_id p.1).ofReal_comp.add_const (p.2 * Complex.I)).mul_const c
    have hl := hf.clog_real hp
    have hi := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt p.1 hl
    have h2 := hi.const_add (α / 2)
    convert h2 using 1
    · funext s; simp [sectorAngle_eq_log]
    · simp only [Complex.imCLM_apply]
      rw [show rot α p = ⟨p.1, p.2⟩ * c from rfl, div_mul_eq_div_div_swap, div_self hc,
        one_div, Complex.inv_im, hnormSq]
  · refine dy_eq (differentiableAt_sectorAngle hp) ?_
    have hf : HasDerivAt (fun s : ℝ => rot α (p.1, s)) (Complex.I * c) p.2 := by
      have : (fun s : ℝ => rot α (p.1, s)) = fun s : ℝ => ((p.1 : ℂ) + s * Complex.I) * c := by
        funext s; simp only [rot, Complex.mk_eq_add_mul_I]; rfl
      rw [this]
      have := (((hasDerivAt_id p.2).ofReal_comp.mul_const Complex.I).const_add
        (p.1 : ℂ)).mul_const c
      simpa using this
    have hl := hf.clog_real hp
    have hi := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt p.2 hl
    have h2 := hi.const_add (α / 2)
    convert h2 using 1
    · funext s; simp [sectorAngle_eq_log]
    · simp only [Complex.imCLM_apply]
      rw [show rot α p = ⟨p.1, p.2⟩ * c from rfl, mul_div_mul_right _ _ hc, Complex.div_im,
        hnormSq]
      simp <;> ring

end CrowdCollision
