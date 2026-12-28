/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateHopfLax

/-!
# Differentiability points of the Hopf–Lax function

Let `u` be the solution of `u_t + H̄(Du) = 0` given by the Hopf–Lax formula with initial datum
`u₀`, and `H̄` of class `C¹`. At a point `(t, x)`, `t > 0`, where `u (t, ·)` is differentiable
with gradient `p`, the minimizer `y` in the Hopf–Lax formula is `y = x - t DH̄(p)` and
`u (t, x) = u₀ y + t (p · DH̄(p) - H̄(p))`. This is the fact used in Tran's Lemma 6.20.

## Main declarations

* `PDEBase.HamiltonJacobi.hopfLax_touching`: the bound `‖p‖ ≤ K` and the identity above.
-/

set_option autoImplicit false

open Set Filter Topology Metric

open scoped NNReal RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **The minimizer of the Hopf–Lax formula at a point of differentiability.** Let `H̄` be convex,
continuous, superlinear and `C¹`, `u₀` bounded and `K`-Lipschitz, and `u` the solution of
`u_t + H̄(Du) = 0` bounded and Lipschitz on strips with `u(0, ·) = u₀`. If `t > 0` and
`u (t, ·)` is differentiable at `x` with gradient `p`, then `‖p‖ ≤ K` and
`u₀ (x - t DH̄(p)) + t (p · DH̄(p) - H̄(p)) = u (t, x)`. -/
theorem hopfLax_touching {n : ℕ} {Hb : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ Hb) (hcont : Continuous Hb) (hC1 : ContDiff ℝ 1 Hb)
    (hsup : ∀ K : ℝ, ∃ R : ℝ, ∀ p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → K * ‖p‖ ≤ Hb p)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀))
    {K : ℝ≥0} (hu₀L : LipschitzWith K u₀)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => Hb ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (hu_strip : IsBoundedLipschitzOnStrips u)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)}
    (hdiff : DifferentiableAt ℝ (fun y => u (t, y)) x) :
    ‖gradient (fun y => u (t, y)) x‖ ≤ K ∧
      u₀ (x - t • gradient Hb (gradient (fun y => u (t, y)) x)) +
        t * (inner ℝ (gradient (fun y => u (t, y)) x) (gradient Hb (gradient (fun y => u (t, y)) x))
          - Hb (gradient (fun y => u (t, y)) x)) = u (t, x) := by
  have hs : Superlinear Hb :=
    superlinear_of_uniform (H := fun _ => Hb) (fun K' => (hsup K').imp fun R h _ p hp => h p hp) 0
  have hL_conv : ConvexOn ℝ Set.univ (lagrangianOfHamiltonian (fun _ => Hb) 0) :=
    convexOn_lagrangianOfHamiltonian (H := fun _ => Hb) (x := 0) hconv hs
  have hL_sup : Superlinear (lagrangianOfHamiltonian (fun _ => Hb) 0) :=
    superlinear_lagrangianOfHamiltonian (H := fun _ => Hb) (x := 0) hconv hs
  have hform := hopfLax_formula_of_strips hconv hcont hsup hu₀b hu₀L hu hu_init hu_strip t ht
  have hLip := lipschitzWith_of_strips hconv hcont hsup hu₀b hu₀L hu hu_init hu_strip ht
  set Lb : EuclideanSpace ℝ (Fin n) → ℝ := lagrangianOfHamiltonian (fun _ => Hb) 0 with hLb
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun y => u (t, y) with hf
  set p : EuclideanSpace ℝ (Fin n) := gradient f x with hp
  have ht0 : t ≠ 0 := ht.ne'
  -- the bound on the gradient
  have hpK : ‖p‖ ≤ K := by
    have h1 := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hLip
    rw [hp, gradient, LinearIsometryEquiv.norm_map]
    exact h1
  refine ⟨hpK, ?_⟩
  obtain ⟨⟨y₀, hy₀⟩, -⟩ := hform x
  have hy₀' : u (t, x) = t * Lb (t⁻¹ • (x - y₀)) + u₀ y₀ := hy₀.symm
  have hup : ∀ y, u (t, y) ≤ t * Lb (t⁻¹ • (y - y₀)) + u₀ y₀ := fun y =>
    (hform y).2 ⟨y₀, rfl⟩
  set v₀ : EuclideanSpace ℝ (Fin n) := t⁻¹ • (x - y₀) with hv₀
  have hfd : HasFDerivAt f (fderiv ℝ f x) x := hdiff.hasFDerivAt
  have hpinner : ∀ h : EuclideanSpace ℝ (Fin n), inner ℝ p h = fderiv ℝ f x h := fun h => by
    rw [hp, gradient, InnerProductSpace.toDual_symm_apply]
  -- `p` is a subgradient of the Lagrangian at `v₀`
  have hsub : ∀ w : EuclideanSpace ℝ (Fin n), inner ℝ p w ≤ Lb (v₀ + w) - Lb v₀ := by
    intro w
    have hline : HasDerivAt (fun s : ℝ => x + s • (t • w)) (t • w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (t • w)).const_add x
    have hg : HasDerivAt (fun s : ℝ => f (x + s • (t • w))) (fderiv ℝ f x (t • w)) 0 := by
      have : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (t • w)) := by simpa using hfd
      exact this.comp_hasDerivAt (0 : ℝ) hline
    have hlim := hg.tendsto_slope_zero_right
    have hbound : ∀ᶠ s : ℝ in 𝓝[>] 0,
        s⁻¹ • (f (x + (0 + s) • (t • w)) - f (x + (0 : ℝ) • (t • w))) ≤
          t * (Lb (v₀ + w) - Lb v₀) := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
      obtain ⟨hs0, hs1⟩ := hs
      have e1 : t⁻¹ • (x + s • (t • w) - y₀) = v₀ + s • w := by
        rw [hv₀]; match_scalars <;> field_simp
      have e2 : (1 - s) • v₀ + s • (v₀ + w) = v₀ + s • w := by module
      have h1 := hup (x + s • (t • w))
      rw [e1] at h1
      have hconvex := hL_conv.2 (mem_univ v₀) (mem_univ (v₀ + w)) (by linarith : 0 ≤ 1 - s)
        hs0.le (by ring : (1 - s) + s = 1)
      rw [e2] at hconvex
      simp only [smul_eq_mul] at hconvex
      have h2 : f (x + (0 + s) • (t • w)) - f (x + (0 : ℝ) • (t • w)) ≤
          t * s * (Lb (v₀ + w) - Lb v₀) := by
        simp only [hf, zero_add, zero_smul, add_zero]
        have := mul_le_mul_of_nonneg_left hconvex ht.le
        nlinarith
      simp only [smul_eq_mul]
      rw [inv_mul_le_iff₀ hs0]
      linarith
    have hle := le_of_tendsto hlim hbound
    have hlin : fderiv ℝ f x (t • w) = t * inner ℝ p w := by
      rw [map_smul, hpinner, smul_eq_mul]
    rw [hlin] at hle
    have := (mul_le_mul_iff_of_pos_left ht).1 hle
    exact this
  -- Fenchel equality
  have hfench : Hb p = inner ℝ p v₀ - Lb v₀ := by
    apply le_antisymm
    · have hb := lagrangianOfHamiltonian_biconjugate (H := fun _ => Hb) (x := 0) hconv hs p
      have hsupr := lagrangianOfHamiltonian_eq_iSup
        (H := lagrangianOfHamiltonian (fun _ : EuclideanSpace ℝ (Fin n) => Hb)) (x := 0)
        hL_conv hL_sup p
      have hb' : Hb p = ⨆ w : EuclideanSpace ℝ (Fin n), (inner ℝ w p - Lb w) := by
        rw [← hsupr] at *
        exact hb.symm
      rw [hb']
      refine ciSup_le fun w => ?_
      have := hsub (w - v₀)
      rw [add_sub_cancel, inner_sub_right] at this
      rw [real_inner_comm]
      linarith
    · exact fenchel_ineq_hamiltonian (H := fun _ => Hb) (x := 0) hconv hs p v₀
  -- `DH̄(p) = v₀`
  have hgrad : gradient Hb p = v₀ := by
    have hmin : IsLocalMin (fun q : EuclideanSpace ℝ (Fin n) => Hb q - inner ℝ v₀ q) p := by
      refine IsMinOn.isLocalMin (f := fun q : EuclideanSpace ℝ (Fin n) => Hb q - inner ℝ v₀ q)
        (s := univ) ?_ Filter.univ_mem
      intro q _
      have := fenchel_ineq_hamiltonian (H := fun _ => Hb) (x := 0) hconv hs q v₀
      simp only [Set.mem_ofPred_eq]
      rw [real_inner_comm] at this
      linarith [this, hfench, real_inner_comm p v₀]
    have hHd : HasFDerivAt Hb (fderiv ℝ Hb p) p :=
      ((hC1.differentiable one_ne_zero) p).hasFDerivAt
    have hd := hHd.sub (innerSL ℝ v₀).hasFDerivAt
    have h0 := hmin.hasFDerivAt_eq_zero hd
    have h1 : fderiv ℝ Hb p = innerSL ℝ v₀ := sub_eq_zero.mp h0
    rw [gradient, h1]
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext q
    simp
  have hy : x - t • v₀ = y₀ := by
    rw [hv₀, smul_smul, mul_inv_cancel₀ ht0, one_smul]; abel
  rw [hgrad, hy, hy₀', hfench]
  ring

end PDEBase.HamiltonJacobi
