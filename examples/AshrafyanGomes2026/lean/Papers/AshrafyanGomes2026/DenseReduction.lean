/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.CollisionIntegral

/-!
# The reduction of the total collision functional to the dense energy

Section 4.2 of `main_lipschitz_final.tex`, lines 486–503, 641–687 and 713: for `ψ ∈ C²(Ω)` and
the dense velocity `v = D^⊥ψ = (ψ_y, -ψ_x)`, the symmetric part of `Dv` is `A[ψ]`, the angular
integral of `(e(θ)ᵀ Dv e(θ))⁻` is `|TD²ψ|`, the total collision functional with `m ≡ 1` is
`J[ψ]`, and `J[ψ] = (√2/π) ∫_Ω |E(D^⊥ψ)|`, the last two finite for `Ω` bounded and
`ψ ∈ C²(Ω̄)`. All three reduce to pointwise identities between the second derivatives of `ψ`,
through the symmetry of the Hessian (Schwarz).
-/

noncomputable section

namespace CrowdCollision

open Real MeasureTheory
open scoped ContDiff NNReal

namespace DenseReduction

open Matrix

variable {ψ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

/-- A point of the plane in the basis `(1, 0)`, `(0, 1)`. -/
theorem pair_eq_smul_add (c s : ℝ) : ((c, s) : ℝ × ℝ) = c • (1, 0) + s • (0, 1) := by
  ext <;> simp

/-- The derivative of `p ↦ Dψ(p) u` in the direction `w` is `D²ψ(x) w u`. -/
theorem fderiv_fderiv_apply_of_contDiffAt (h : ContDiffAt ℝ 2 ψ x) (u w : ℝ × ℝ) :
    fderiv ℝ (fun p => fderiv ℝ ψ p u) x w = fderiv ℝ (fderiv ℝ ψ) x w u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const u)]
  simp

/-- `p ↦ Dψ(p) u` is differentiable at `x`. -/
theorem differentiableAt_fderiv_apply (h : ContDiffAt ℝ 2 ψ x) (u : ℝ × ℝ) :
    DifferentiableAt ℝ (fun p => fderiv ℝ ψ p u) x :=
  ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const u)

/-- The derivative of `p ↦ Dψ(p) u` along `(c, s)`, by linearity in the direction. -/
theorem fderiv_fderiv_apply_pair (h : ContDiffAt ℝ 2 ψ x) (u : ℝ × ℝ) (c s : ℝ) :
    fderiv ℝ (fun p => fderiv ℝ ψ p u) x (c, s) =
      c * fderiv ℝ (fderiv ℝ ψ) x (1, 0) u + s * fderiv ℝ (fderiv ℝ ψ) x (0, 1) u := by
  rw [fderiv_fderiv_apply_of_contDiffAt h, pair_eq_smul_add c s]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul]

/-- Schwarz: `∂_y ∂_x ψ = ∂_x ∂_y ψ` where `ψ` is `C²`. -/
theorem dy_dx_eq (h : ContDiffAt ℝ 2 ψ x) : dy (dx ψ) x = dx (dy ψ) x := by
  have hs := h.isSymmSndFDerivAt (by simp)
  unfold dx dy
  rw [fderiv_fderiv_apply_of_contDiffAt h, fderiv_fderiv_apply_of_contDiffAt h, hs]

/-- The symmetric part of the Jacobian of `D^⊥ψ = (ψ_y, -ψ_x)` is `A[ψ]`. -/
theorem symPart_eq (h : ContDiffAt ℝ 2 ψ x) :
    (1 / 2 : ℝ) • (!![dx (dy ψ) x, dy (dy ψ) x; dx (fun p => -dx ψ p) x,
        dy (fun p => -dx ψ p) x] + (!![dx (dy ψ) x, dy (dy ψ) x; dx (fun p => -dx ψ p) x,
        dy (fun p => -dx ψ p) x]).transpose) =
      symVelGrad (dx (dx ψ) x) (dx (dy ψ) x) (dy (dy ψ) x) := by
  have hn : ∀ g : ℝ × ℝ → ℝ, ∀ w, fderiv ℝ (fun p => -g p) x w = -fderiv ℝ g x w := by
    intro g w; rw [show (fun p => -g p) = -g from rfl, fderiv_neg]; rfl
  have hdx : dx (fun p => -dx ψ p) x = -dx (dx ψ) x := hn _ _
  have hdy : dy (fun p => -dx ψ p) x = -dy (dx ψ) x := hn _ _
  rw [hdx, hdy, dy_dx_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symVelGrad] <;> ring

/-- The integrand of `influxDensity` for `v = D^⊥ψ` is that of `I(A[ψ])`. -/
theorem integrand_eq (h : ContDiffAt ℝ 2 ψ x) (θ : ℝ) :
    max (-dotPlane (fderiv ℝ (fun p => (dy ψ p, -dx ψ p)) x (ePlane θ)) (ePlane θ)) 0 =
      max (-(unitVec θ ⬝ᵥ
        (symVelGrad (dx (dx ψ) x) (dx (dy ψ) x) (dy (dy ψ) x) *ᵥ unitVec θ))) 0 := by
  have h1 : HasFDerivAt (dy ψ) (fderiv ℝ (dy ψ) x) x :=
    (differentiableAt_fderiv_apply h (0, 1)).hasFDerivAt
  have h2 : HasFDerivAt (dx ψ) (fderiv ℝ (dx ψ) x) x :=
    (differentiableAt_fderiv_apply h (1, 0)).hasFDerivAt
  have h3 : HasFDerivAt (fun p => -dx ψ p) (-fderiv ℝ (dx ψ) x) x := h2.neg
  rw [(h1.prodMk h3).fderiv]
  have hsym := dy_dx_eq h
  unfold dx dy at hsym ⊢
  rw [fderiv_fderiv_apply_of_contDiffAt h, fderiv_fderiv_apply_of_contDiffAt h] at hsym
  simp only [ePlane, dotPlane, ContinuousLinearMap.prod_apply, _root_.neg_apply]
  rw [fderiv_fderiv_apply_pair h, fderiv_fderiv_apply_pair h]
  simp only [fderiv_fderiv_apply_of_contDiffAt h, unitVec, symVelGrad, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  congr 1
  linear_combination (sin θ ^ 2) * hsym

/-- Pointwise: `∫₀^{2π} (e(θ)ᵀ D(D^⊥ψ)(x) e(θ))⁻ dθ = |TD²ψ(x)|`. -/
theorem influxDensity_eq (h : ContDiffAt ℝ 2 ψ x) :
    influxDensity (fun p => (dy ψ p, -dx ψ p)) x = euclNorm (TD2 ψ x) := by
  have : influxDensity (fun p => (dy ψ p, -dx ψ p)) x =
      collisionIntegral (symVelGrad (dx (dx ψ) x) (dx (dy ψ) x) (dy (dy ψ) x)) := by
    unfold influxDensity collisionIntegral
    congr 1
    funext θ
    exact integrand_eq h θ
  rw [this, collisionIntegral_symVelGrad]
  unfold euclNorm TD2
  congr 1
  ring

/-- A second partial derivative `∂_w ∂_v ψ` of a `C²` function on an open set is continuous
there. -/
theorem continuousOn_fderiv_fderiv_apply {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 2 ψ U) (v w : ℝ × ℝ) :
    ContinuousOn (fun p => fderiv ℝ (fun q => fderiv ℝ ψ q v) p w) U := by
  have h1 : ContDiffOn ℝ 1 (fun p => fderiv ℝ ψ p v) U :=
    (hψ.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  exact (h1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const

/-- If `Ω` is bounded and `ψ` is `C²` on an open neighbourhood of `Ω̄`, the local collision
intensity `π⁻¹|TD²ψ|` is integrable on `Ω`: it is continuous on the compact set `Ω̄`. -/
theorem integrableOn_intensity {Ω U : Set (ℝ × ℝ)} (hb : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) (hψ : ContDiffOn ℝ 2 ψ U) : IntegrableOn (intensity ψ) Ω := by
  have a := continuousOn_fderiv_fderiv_apply hU hψ (0, 1) (1, 0)
  have b := continuousOn_fderiv_fderiv_apply hU hψ (1, 0) (1, 0)
  have c := continuousOn_fderiv_fderiv_apply hU hψ (0, 1) (0, 1)
  have hc : ContinuousOn (intensity ψ) U := by
    unfold intensity euclNorm TD2 dx dy
    exact continuousOn_const.mul
      (((continuousOn_const.mul a).pow 2).add ((b.sub c).pow 2)).sqrt
  exact ((hc.mono hΩU).integrableOn_compact hb.isCompact_closure).mono_set subset_closure

end DenseReduction

open DenseReduction

section
open Matrix Polynomial

/-- Lines 486–503 and 641–681, the reduction of the total collision functional: for `ψ ∈ C²(Ω)`
and the dense velocity `v = D^⊥ψ = (ψ_y, -ψ_x)`, the symmetric part `½(Dv + Dvᵀ)` of the
Jacobian of `v` is `A[ψ]`, and `∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ = |TD²ψ(x)|`. -/
theorem influxDensity_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ Ω) {x : ℝ × ℝ} (hx : x ∈ Ω) :
    (let v : ℝ × ℝ → ℝ × ℝ := fun p => (dy ψ p, -dx ψ p)
      let Dv : Matrix (Fin 2) (Fin 2) ℝ :=
        !![dx (fun p => (v p).1) x, dy (fun p => (v p).1) x;
          dx (fun p => (v p).2) x, dy (fun p => (v p).2) x]
      (1 / 2 : ℝ) • (Dv + Dvᵀ) = symVelGrad (dx (dx ψ) x) (dx (dy ψ) x) (dy (dy ψ) x)) ∧
    influxDensity (fun p => (dy ψ p, -dx ψ p)) x = euclNorm (TD2 ψ x) := by
  have h : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt (hΩ.mem_nhds hx)
  exact ⟨symPart_eq h, influxDensity_eq h⟩

/-- Equations `eq:total_collision` (line 501) and `eq:dense_energy_original` (line 687): in the
dense regime `m ≡ 1`, `v = D^⊥ψ`, the total collision functional
`𝒞_Ω = ∫_Ω m(x) (m(x)/π) ∫₀^{2π} (e(θ)ᵀ Dv(x) e(θ))⁻ dθ dx` is finite and equal to `J[ψ]`, for
`Ω` bounded and `ψ ∈ C²(Ω̄)` (line 641), read as `C²` on an open neighbourhood of `Ω̄`. -/
theorem totalCollision_perpGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ψ : ℝ × ℝ → ℝ} (hψ : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ψ U)
    {m : ℝ × ℝ → ℝ} (hm : ∀ x ∈ Ω, m x = 1) :
    IntegrableOn
        (fun x => m x * (m x / π * influxDensity (fun p => (dy ψ p, -dx ψ p)) x)) Ω ∧
      ∫ x in Ω, m x * (m x / π * influxDensity (fun p => (dy ψ p, -dx ψ p)) x) =
        denseEnergy Ω ψ := by
  obtain ⟨U, hU, hΩU, hψU⟩ := hψ
  have hψΩ : ContDiffOn ℝ 2 ψ Ω := hψU.mono (subset_closure.trans hΩU)
  have heq : Set.EqOn (intensity ψ)
      (fun x => m x * (m x / π * influxDensity (fun p => (dy ψ p, -dx ψ p)) x)) Ω := by
    intro x hx
    have h : ContDiffAt ℝ 2 ψ x := hψΩ.contDiffAt (hΩ.mem_nhds hx)
    simp only
    rw [hm x hx, influxDensity_eq h, intensity]
    ring
  refine ⟨(integrableOn_intensity hb hU hΩU hψU).congr_fun heq hΩ.measurableSet, ?_⟩
  unfold denseEnergy
  exact (setIntegral_congr_fun hΩ.measurableSet heq).symm

/-- Line 713: `J[ψ] = (√2/π) ∫_Ω |E(D^⊥ψ)|`, both finite, for `Ω` bounded and `ψ ∈ C²(Ω̄)`
(line 641), read as `C²` on an open neighbourhood of `Ω̄`, where `E(D^⊥ψ)` is the symmetric part
of the Jacobian of `D^⊥ψ = (ψ_y, -ψ_x)` and `|·|` is the Frobenius norm. -/
theorem denseEnergy_eq_symGrad {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ψ : ℝ × ℝ → ℝ} (hψ : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 2 ψ U) :
    let Dv : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
      !![dx (dy ψ) x, dy (dy ψ) x; dx (fun p => -dx ψ p) x, dy (fun p => -dx ψ p) x]
    IntegrableOn (intensity ψ) Ω ∧
      denseEnergy Ω ψ =
        ∫ x in Ω, √2 / π * √(∑ i, ∑ j, ((1 / 2 : ℝ) • (Dv x + (Dv x)ᵀ)) i j ^ 2) := by
  intro Dv
  obtain ⟨U, hU, hΩU, hψU⟩ := hψ
  have hψΩ : ContDiffOn ℝ 2 ψ Ω := hψU.mono (subset_closure.trans hΩU)
  refine ⟨integrableOn_intensity hb hU hΩU hψU, ?_⟩
  unfold denseEnergy
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  have h : ContDiffAt ℝ 2 ψ x := hψΩ.contDiffAt (hΩ.mem_nhds hx)
  have hE : (1 / 2 : ℝ) • (Dv x + (Dv x)ᵀ) =
      symVelGrad (dx (dx ψ) x) (dx (dy ψ) x) (dy (dy ψ) x) := symPart_eq h
  simp only [hE, sum_sq_symVelGrad, intensity, euclNorm, TD2]
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : (0 : ℝ) < √2 := by positivity
  field_simp
  congr 1
  ring

end

end CrowdCollision
