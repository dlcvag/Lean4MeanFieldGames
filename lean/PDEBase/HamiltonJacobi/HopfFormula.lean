/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity
import PDEBase.HamiltonJacobi.HopfFormulaLegendre
import PDEBase.HamiltonJacobi.HopfFormulaValue
import PDEBase.HamiltonJacobi.HopfFormulaComparison
import PDEBase.HamiltonJacobi.HopfFormulaSupersolution

/-!
# Theorem 3.14, the Hopf formula

Proof of Theorem 3.14 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter3-HJ.tex`, lines 698–776) for `H` Lipschitz and `u₀` convex and Lipschitz.

The book proves it through the differential game of Theorem 3.13, which is stated for bounded data.
Here the data are Lipschitz and possibly unbounded, and the proof follows Bardi–Evans (1984)
instead: the dual planes `φ_z(t, x) = ⟪x, z⟫ - u₀*(z) - t H(z)` are classical solutions below `u₀`
at time `0`, hence below `u` by comparison (`PDEBase.HamiltonJacobi.lipschitz_comparison`); the
supremum `w` of the planes is a Lipschitz viscosity supersolution with `w(0, ·) = u₀`
(`PDEBase.HamiltonJacobi.hopfW_isViscositySupersolution`), hence above `u` by the same comparison.
The supremum is attained, so it is a maximum and gives the two `IsLUB` statements.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- A plane `(t, x) ↦ ⟪x, z⟫ + c - t H(z)` is a viscosity subsolution of `w_t + H(Dw) = 0`. -/
theorem isViscositySubsolution_plane {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (z : EuclideanSpace ℝ (Fin n)) (c T : ℝ) :
    IsViscositySubsolution (Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q))
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => ⟪p.2, z⟫ + c - p.1 * H z) := by
  intro φ hφ t₀ ht₀ x₀ hloc
  set ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p => ⟪p.2, z⟫ + c - p.1 * H z with hψ
  set D : ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (innerSL ℝ z).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))) -
      (H z) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)) with hD
  have hψD : HasFDerivAt ψ D (t₀, x₀) := by
    have h1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) => ⟪p.2, z⟫)
        ((innerSL ℝ z).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))) (t₀, x₀) := by
      have := (innerSL ℝ z).hasFDerivAt.comp (t₀, x₀) (hasFDerivAt_snd (𝕜 := ℝ)
        (E := ℝ) (F := EuclideanSpace ℝ (Fin n)) (p := (t₀, x₀)))
      refine this.congr_fderiv rfl |>.congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun p => by simp [real_inner_comm]
    have h2 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) => p.1 * H z)
        ((H z) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))) (t₀, x₀) := by
      have := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin n))
        (p := (t₀, x₀))).mul_const (H z)
      simpa [smul_comm] using this
    exact (h1.add_const c).sub h2
  have hφD : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (t₀, x₀) :=
    ((hφ.differentiable (by norm_num)) _).hasFDerivAt
  have hmax : IsLocalMax (fun p => ψ p - φ p) (t₀, x₀) := by
    exact hloc.isLocalMax ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩)
  have hzero := hmax.hasFDerivAt_eq_zero (hψD.sub hφD)
  have hDφ : fderiv ℝ φ (t₀, x₀) = D := (sub_eq_zero.mp hzero).symm
  rw [hDφ]
  have h1 : D (1, 0) = -H z := by simp [hD]
  have h2 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (D.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) = z := by
    apply toDual_symm_eq_of_apply
    intro v
    simp [hD]
  dsimp only
  rw [h1, h2]
  linarith

/-- **Theorem 3.14, the Hopf formula** (Tran, `thm: the Hopf formula`, `chapter3-HJ.tex`,
statement lines 698–708): let `H : ℝⁿ → ℝ` be Lipschitz and let `u₀` be convex and Lipschitz. If `u`
is Lipschitz on `ℝⁿ × [0, T]` for every `T > 0`, is a viscosity solution of
`u_t + H(Du) = 0` on `(0, T) × ℝⁿ` for every `T > 0`, and `u(0, ·) = u₀`, then for every `x` and
`T > 0`
`u(T, x) = sup_z (x · z - u₀*(z) - T H(z)) = sup_z inf_y (u₀(y) + (x - y) · z - T H(z))`.

Points of space-time are `(t, x)`. The Legendre transform `u₀*(z) = sup_y (y · z - u₀(y))` is
`+∞` for `z` outside the set `Z` where it is finite, so both suprema are taken over the `z ∈ Z`
only, as in the book's proof (line 712): `Z` is the set where `y ↦ y · z - u₀(y)` is bounded above.
On `Z` the inner infimum is a genuine infimum, `inf_y (u₀(y) + (x - y) · z) = x · z - u₀*(z)`, and
off `Z` it is `-∞`, so no real junk value occurs. Each supremum is stated as `IsLUB` of the set
of values, so that it exists and equals `u(T, x)`. The spatial gradient of a test function is a
continuous linear functional, as in `IsViscositySolution`, and `H` is applied to the vector it
represents, through `InnerProductSpace.toDual`.

The book also assumes `‖u₀‖_∞ ≤ C` (`con:g-Lip-Hopf formula`), which together with convexity forces
`u₀` to be constant; it is dropped here, which makes the statement stronger (see the misprint list
of Tran's book). -/
theorem hopf_formula {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} {CH : ℝ≥0} (hH : LipschitzWith CH H)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {C₀ : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀)
    (hu₀_cvx : ConvexOn ℝ Set.univ u₀)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_lip : ∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K u (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : ∀ T > 0, IsViscositySolution (Set.Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (x : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 < T) :
    IsLUB {c : ℝ | ∃ z : EuclideanSpace ℝ (Fin n),
        BddAbove (Set.range fun y => ⟪y, z⟫ - u₀ y) ∧
        c = ⟪x, z⟫ - (⨆ y, (⟪y, z⟫ - u₀ y)) - T * H z} (u (T, x)) ∧
    IsLUB {c : ℝ | ∃ z : EuclideanSpace ℝ (Fin n),
        BddAbove (Set.range fun y => ⟪y, z⟫ - u₀ y) ∧
        c = (⨅ y, (u₀ y + ⟪x - y, z⟫)) - T * H z} (u (T, x)) := by
  rw [hopf_second_set_eq (T := T) (H := H) (u₀ := u₀) x]
  suffices h : IsLUB {c : ℝ | ∃ z : EuclideanSpace ℝ (Fin n),
        BddAbove (Set.range fun y => ⟪y, z⟫ - u₀ y) ∧
        c = ⟪x, z⟫ - (⨆ y, (⟪y, z⟫ - u₀ y)) - T * H z} (u (T, x)) from ⟨h, h⟩
  obtain ⟨K, hK⟩ := hu_lip (T + 1) (by linarith)
  set T' := T + 1 with hT'
  have hT'0 : 0 < T' := by linarith
  set MH : ℝ := |H 0| + CH * C₀ with hMH
  set K0 : ℝ := max (K : ℝ) (max (C₀ : ℝ) MH) with hK0
  have hK0nn : 0 ≤ K0 := le_trans K.2 (le_max_left _ _)
  have hC₀K : (C₀ : ℝ) ≤ K0 := (le_max_left _ _).trans (le_max_right _ _)
  have hMHK : MH ≤ K0 := (le_max_right _ _).trans (le_max_right _ _)
  have hKK : (K : ℝ) ≤ K0 := le_max_left _ _
  have hdist : ∀ p q : ℝ × EuclideanSpace ℝ (Fin n),
      dist p q ≤ |p.1 - q.1| + ‖p.2 - q.2‖ := fun p q => by
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hu_form : ∀ p ∈ Icc 0 T' ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ q ∈ Icc 0 T' ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |u p - u q| ≤ K0 * (|p.1 - q.1| + ‖p.2 - q.2‖) := by
    intro p hp q hq
    have h1 := hK.dist_le_mul p hp q hq
    rw [Real.dist_eq] at h1
    refine h1.trans ?_
    calc (K : ℝ) * dist p q ≤ K0 * dist p q := mul_le_mul_of_nonneg_right hKK dist_nonneg
      _ ≤ K0 * (|p.1 - q.1| + ‖p.2 - q.2‖) := mul_le_mul_of_nonneg_left (hdist p q) hK0nn
  have hHab : ∀ p q, |H p - H q| ≤ (CH : ℝ) * ‖p - q‖ := fun p q => by
    have := hH.dist_le_mul p q
    rwa [Real.dist_eq, dist_eq_norm] at this
  -- the dual planes lie below `u`
  have hplane : ∀ z ∈ hopfZ u₀, hopfF u₀ H T x z ≤ u (T, x) := by
    intro z hz
    have hzn := norm_le_of_mem_hopfZ hu₀ hz
    have hlip : ∀ p ∈ Icc 0 T' ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        ∀ q ∈ Icc 0 T' ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |(⟪p.2, z⟫ + (-hopfL u₀ z) - p.1 * H z) - (⟪q.2, z⟫ + (-hopfL u₀ z) - q.1 * H z)| ≤
          K0 * (|p.1 - q.1| + ‖p.2 - q.2‖) := by
      intro p _ q _
      have h1 : |⟪p.2 - q.2, z⟫| ≤ C₀ * ‖p.2 - q.2‖ :=
        (abs_real_inner_le_norm (p.2 - q.2) z).trans (by
          have := mul_le_mul_of_nonneg_left hzn (norm_nonneg (p.2 - q.2))
          linarith)
      have h2 : |(p.1 - q.1) * H z| ≤ MH * |p.1 - q.1| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_le_of_norm_le hH hzn) (abs_nonneg _)
      have e : (⟪p.2, z⟫ + (-hopfL u₀ z) - p.1 * H z) - (⟪q.2, z⟫ + (-hopfL u₀ z) - q.1 * H z) =
          ⟪p.2 - q.2, z⟫ - (p.1 - q.1) * H z := by rw [inner_sub_left]; ring
      rw [e]
      have h3 : |⟪p.2 - q.2, z⟫ - (p.1 - q.1) * H z| ≤ |⟪p.2 - q.2, z⟫| + |(p.1 - q.1) * H z| :=
        abs_sub _ _
      have h4 : (C₀ : ℝ) * ‖p.2 - q.2‖ ≤ K0 * ‖p.2 - q.2‖ :=
        mul_le_mul_of_nonneg_right hC₀K (norm_nonneg _)
      have h5 : MH * |p.1 - q.1| ≤ K0 * |p.1 - q.1| :=
        mul_le_mul_of_nonneg_right hMHK (abs_nonneg _)
      nlinarith
    have := lipschitz_comparison (H := H) (C := CH) CH.2 hHab hT'0 hK0nn hlip hu_form
      (isViscositySubsolution_plane (H := H) z (-hopfL u₀ z) T') (hu_sol T' hT'0).2
      (fun y => by
        rw [hu_init y]
        have := hopfL_ge hz y
        simp only
        linarith)
    have h := this T ⟨hT, by linarith⟩ x
    simp only at h
    unfold hopfF
    linarith
  -- the Hopf value is a Lipschitz supersolution with the right initial data
  have hw_form : ∀ p ∈ Icc 0 T' ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ q ∈ Icc 0 T' ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        |hopfW u₀ H p.1 p.2 - hopfW u₀ H q.1 q.2| ≤ K0 * (|p.1 - q.1| + ‖p.2 - q.2‖) := by
    intro p _ q _
    have h1 := hopfW_lipschitz hu₀ hu₀_cvx hH p.1 q.1 p.2 q.2
    exact h1.trans (mul_le_mul_of_nonneg_right (max_le hC₀K hMHK)
      (add_nonneg (abs_nonneg _) (norm_nonneg _)))
  have hB := lipschitz_comparison (H := H) (C := CH) CH.2 hHab hT'0 hK0nn hu_form hw_form
    (hu_sol T' hT'0).1 (hopfW_isViscositySupersolution hu₀ hu₀_cvx hH T') (fun y => by
      simp only
      rw [hu_init y, hopfW_zero hu₀ hu₀_cvx hH y]) T ⟨hT, by linarith⟩ x
  simp only at hB
  obtain ⟨z, hz, hzF⟩ := exists_hopfF_eq_hopfW hu₀ hu₀_cvx hH T x
  refine ⟨fun c hc => ?_, fun b hb => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hc
    exact hplane z hz
  · have hmem : hopfF u₀ H T x z ∈ {c : ℝ | ∃ z : EuclideanSpace ℝ (Fin n),
        BddAbove (Set.range fun y => ⟪y, z⟫ - u₀ y) ∧
        c = ⟪x, z⟫ - (⨆ y, (⟪y, z⟫ - u₀ y)) - T * H z} := ⟨z, hz, rfl⟩
    have := hb hmem
    rw [hzF] at this
    exact hB.trans this

end PDEBase.HamiltonJacobi

end
