/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime
import PDEBase.HamiltonJacobi.CauchyExistenceNoStructure

/-! # Existence and uniqueness for the large-time cell evolution (Theorem 4.12)

This file supplies existence, Lipschitz uniqueness, and spatial periodicity of the evolution
solution `w` appearing in Theorem 4.12 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory
and Applications* (`chapter-periodic.tex`, statement lines 804–819, first proof lines 821–845),
removing the assumption that
`w` is given from `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime`.

* `IsPeriodicCoerciveHamiltonian.exists_unique_tendstoUniformly_effectiveHamiltonian`:
  Theorem 4.12 in full existence-and-uniqueness form, constructing `w` via Theorem 1.38
  (`cauchy_existence_uniqueness_no_structure`) for `w_t + H(y, p + D_y w) = 0`, `w(0, y) = 0`, and
  obtaining `w(t, y) / t → -effectiveHamiltonian hH p` uniformly in `y` as `t → ∞` from
  `IsPeriodicCoerciveHamiltonian.tendstoUniformly_effectiveHamiltonian`. Uniqueness is stated in
  the Lipschitz space-time class, matching Theorem 1.38 on `ℝⁿ`.
* `IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution`: any Lipschitz viscosity solution
  with `w(0, ·) = 0` is `ℤⁿ`-periodic in space, recovering the torus setting of the book.
-/

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma isViscositySubsolution_Ioi_of_forall_Ioo {d : ℕ}
    {H : ℝ → Eu d → (Eu d →L[ℝ] ℝ) → ℝ} {u : ℝ × Eu d → ℝ}
    (h : ∀ T : ℝ, 0 < T → IsViscositySubsolution (Ioo 0 T) H u) :
    IsViscositySubsolution (Ioi 0) H u := by
  intro φ hφ t₀ ht₀ x₀ hmax
  have hT : 0 < t₀ + 1 := by linarith [mem_Ioi.mp ht₀]
  have ht₀' : t₀ ∈ Ioo 0 (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hsub : Ioo (0 : ℝ) (t₀ + 1) ×ˢ (univ : Set (Eu d)) ⊆ Ioi 0 ×ˢ univ :=
    Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  exact h (t₀ + 1) hT φ hφ t₀ ht₀' x₀ (hmax.mono hsub)

private lemma isViscositySupersolution_Ioi_of_forall_Ioo {d : ℕ}
    {H : ℝ → Eu d → (Eu d →L[ℝ] ℝ) → ℝ} {u : ℝ × Eu d → ℝ}
    (h : ∀ T : ℝ, 0 < T → IsViscositySupersolution (Ioo 0 T) H u) :
    IsViscositySupersolution (Ioi 0) H u := by
  intro φ hφ t₀ ht₀ x₀ hmin
  have hT : 0 < t₀ + 1 := by linarith [mem_Ioi.mp ht₀]
  have ht₀' : t₀ ∈ Ioo 0 (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hsub : Ioo (0 : ℝ) (t₀ + 1) ×ˢ (univ : Set (Eu d)) ⊆ Ioi 0 ×ˢ univ :=
    Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  exact h (t₀ + 1) hT φ hφ t₀ ht₀' x₀ (hmin.mono hsub)

private lemma isViscositySolution_Ioi_of_forall_Ioo {d : ℕ}
    {H : ℝ → Eu d → (Eu d →L[ℝ] ℝ) → ℝ} {u : ℝ × Eu d → ℝ}
    (h : ∀ T : ℝ, 0 < T → IsViscositySolution (Ioo 0 T) H u) :
    IsViscositySolution (Ioi 0) H u :=
  ⟨isViscositySubsolution_Ioi_of_forall_Ioo fun T hT => (h T hT).1,
    isViscositySupersolution_Ioi_of_forall_Ioo fun T hT => (h T hT).2⟩

private lemma continuousOn_bdd_of_lipschitz_zero {n : ℕ} {w : ℝ × Eu n → ℝ} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hlip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu n,
      |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    (hw0 : ∀ y : Eu n, w (0, y) = 0) (T : ℝ) :
    ContinuousOn w (Icc 0 T ×ˢ (univ : Set (Eu n))) ∧
      Bornology.IsBounded (w '' (Icc 0 T ×ˢ (univ : Set (Eu n)))) := by
  refine ⟨?_, ?_⟩
  · have hLipOn : LipschitzOnWith (Real.toNNReal (L + C)) w
        (Icc (0 : ℝ) T ×ˢ (univ : Set (Eu n))) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
      have h := hlip a.1 ha.1.1 b.1 hb.1.1 a.2 b.2
      rw [Real.coe_toNNReal (L + C) (add_nonneg hL hC), Real.dist_eq, Prod.dist_eq]
      have hx : ‖a.2 - b.2‖ ≤ max (dist a.1 b.1) (dist a.2 b.2) := by
        rw [← dist_eq_norm]
        exact le_max_right _ _
      have ht : |a.1 - b.1| ≤ max (dist a.1 b.1) (dist a.2 b.2) := by
        rw [← Real.dist_eq]
        exact le_max_left _ _
      nlinarith
    exact hLipOn.continuousOn
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := C * max T 0)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    have hq0 : 0 ≤ q.1 := hq.1.1
    have hqT : q.1 ≤ max T 0 := hq.1.2.trans (le_max_left _ _)
    have h := hlip q.1 hq0 0 le_rfl q.2 q.2
    rw [sub_self, norm_zero, mul_zero, zero_add, hw0, sub_zero, sub_zero,
      abs_of_nonneg hq0] at h
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left hqT hC)

private lemma shifted_hamiltonian_bdd {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : Eu n) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ (y : Eu n) (ℓ : Eu n →L[ℝ] ℝ),
      ‖ℓ‖ ≤ R → |H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)| ≤ M := by
  intro R
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH (R + ‖p‖)
  refine ⟨B, fun y ℓ hℓ => hB y _ ?_⟩
  have hmap : ‖(InnerProductSpace.toDual ℝ (Eu n)).symm ℓ‖ = ‖ℓ‖ :=
    LinearIsometryEquiv.norm_map _ ℓ
  have h1 := norm_add_le p ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)
  linarith

private lemma shifted_hamiltonian_buc {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : Eu n) :
    ∀ R : ℝ, 0 < R →
      UniformContinuousOn
        (Function.uncurry fun (y : Eu n) (ℓ : Eu n →L[ℝ] ℝ) =>
          H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm ℓ))
        (univ ×ˢ ball (0 : Eu n →L[ℝ] ℝ) R) := by
  intro R hR
  let dualInv := (InnerProductSpace.toDual ℝ (Eu n)).symm
  have hdualInv : UniformContinuous dualInv :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub,
        LinearIsometryEquiv.norm_map]).uniformContinuous
  let ψ : Eu n × (Eu n →L[ℝ] ℝ) → Eu n × Eu n := fun z => (z.1, p + dualInv z.2)
  have hψ : UniformContinuous ψ :=
    uniformContinuous_fst.prodMk
      (uniformContinuous_const.add (hdualInv.comp uniformContinuous_snd))
  have hmaps : MapsTo ψ (univ ×ˢ ball (0 : Eu n →L[ℝ] ℝ) R)
      (univ ×ˢ ball (0 : Eu n) (R + ‖p‖)) := by
    rintro ⟨y, ℓ⟩ ⟨-, hℓ⟩
    refine ⟨trivial, ?_⟩
    rw [mem_ball_zero_iff] at hℓ ⊢
    have hmap : ‖(InnerProductSpace.toDual ℝ (Eu n)).symm ℓ‖ = ‖ℓ‖ :=
      LinearIsometryEquiv.norm_map _ ℓ
    exact (norm_add_le p _).trans_lt (by linarith)
  exact (hH.uniformContinuousOn_ball (R + ‖p‖)).comp hψ.uniformContinuousOn hmaps

private lemma shifted_hamiltonian_coer {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : Eu n) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ (y : Eu n) (ℓ : Eu n →L[ℝ] ℝ),
      R ≤ ‖ℓ‖ → M ≤ H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm ℓ) := by
  intro M
  obtain ⟨R₀, hR₀⟩ := hH.coercive M
  refine ⟨R₀ + ‖p‖, fun y ℓ hℓ => hR₀ y _ ?_⟩
  have hmap : ‖(InnerProductSpace.toDual ℝ (Eu n)).symm ℓ‖ = ‖ℓ‖ :=
    LinearIsometryEquiv.norm_map _ ℓ
  have htri := norm_sub_le (p + (InnerProductSpace.toDual ℝ (Eu n)).symm ℓ) p
  rw [add_sub_cancel_left, hmap] at htri
  linarith

private lemma isViscositySolution_translate_space {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) (p : Eu n)
    {w : ℝ × Eu n → ℝ}
    (hw : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm q)) w)
    (k : Fin n → ℤ) :
    IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm q))
      (fun z => w (z.1, z.2 + WithLp.toLp 2 (fun i => (k i : ℝ)))) := by
  let s : Eu n := WithLp.toLp 2 (fun i => (k i : ℝ))
  let Tback : ℝ × Eu n → ℝ × Eu n := fun q => (q.1, q.2 - s)
  have hTback_eq : Tback = fun q => q - ((0 : ℝ), s) := by
    ext q <;> simp [Tback]
  have hTback_c1 : ContDiff ℝ 1 Tback := by
    rw [hTback_eq]
    exact contDiff_id.sub contDiff_const
  have hTback_fd : ∀ q, HasFDerivAt Tback (ContinuousLinearMap.id ℝ (ℝ × Eu n)) q := fun q => by
    rw [hTback_eq]
    exact (hasFDerivAt_id q).sub_const ((0 : ℝ), s)
  have hfderiv_eq : ∀ (φ : ℝ × Eu n → ℝ), ContDiff ℝ 1 φ → ∀ t₀ x₀,
      fderiv ℝ (φ ∘ Tback) (t₀, x₀ + s) = fderiv ℝ φ (t₀, x₀) := by
    intro φ hφ t₀ x₀
    have hφd : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (Tback (t₀, x₀ + s)) := by
      have hsub : Tback (t₀, x₀ + s) = (t₀, x₀) := by
        simp [Tback]
      rw [hsub]
      exact (hφ.differentiable one_ne_zero _).hasFDerivAt
    have hcomp := hφd.comp (t₀, x₀ + s) (hTback_fd (t₀, x₀ + s))
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp.fderiv
  have hTback_tend : ∀ t₀ x₀,
      Tendsto Tback (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set (Eu n))] (t₀, x₀ + s))
        (𝓝 (t₀, x₀)) := by
    intro t₀ x₀
    have hcont : ContinuousAt Tback (t₀, x₀ + s) :=
      hTback_c1.continuous.continuousAt
    have hpt : Tback (t₀, x₀ + s) = (t₀, x₀) := by simp [Tback]
    rw [← hpt]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · intro φ hφ t₀ ht₀ x₀ hmax
    let ψ : ℝ × Eu n → ℝ := φ ∘ Tback
    have hψ_c1 : ContDiff ℝ 1 ψ := hφ.comp hTback_c1
    have hmax' : IsLocalMaxOn (fun q => w q - ψ q) (Ioi 0 ×ˢ univ) (t₀, x₀ + s) := by
      have hsub : Tendsto Tback (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set (Eu n))] (t₀, x₀ + s))
          (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set (Eu n))] (t₀, x₀)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hTback_tend t₀ x₀, eventually_nhdsWithin_of_forall fun q hq => ⟨hq.1, trivial⟩⟩
      filter_upwards [hsub.eventually hmax] with q hq
      have hlhs : ((Tback q).1, (Tback q).2 + s) = q :=
        Prod.ext rfl (sub_add_cancel q.2 s)
      have hrhs : Tback (t₀, x₀ + s) = (t₀, x₀) :=
        Prod.ext rfl (add_sub_cancel_right x₀ s)
      dsimp only [ψ, Function.comp_apply]
      rw [hrhs]
      dsimp only [s] at hlhs ⊢
      rw [hlhs] at hq
      exact hq
    have hineq := hw.1 ψ hψ_c1 t₀ ht₀ (x₀ + s) hmax'
    dsimp only [ψ] at hineq
    rw [hfderiv_eq φ hφ t₀ x₀] at hineq
    dsimp only [s] at hineq
    rw [hH.periodic k x₀ _] at hineq
    exact hineq
  · intro φ hφ t₀ ht₀ x₀ hmin
    let ψ : ℝ × Eu n → ℝ := φ ∘ Tback
    have hψ_c1 : ContDiff ℝ 1 ψ := hφ.comp hTback_c1
    have hmin' : IsLocalMinOn (fun q => w q - ψ q) (Ioi 0 ×ˢ univ) (t₀, x₀ + s) := by
      have hsub : Tendsto Tback (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set (Eu n))] (t₀, x₀ + s))
          (𝓝[Ioi (0 : ℝ) ×ˢ (univ : Set (Eu n))] (t₀, x₀)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hTback_tend t₀ x₀, eventually_nhdsWithin_of_forall fun q hq => ⟨hq.1, trivial⟩⟩
      filter_upwards [hsub.eventually hmin] with q hq
      have hlhs : ((Tback q).1, (Tback q).2 + s) = q :=
        Prod.ext rfl (sub_add_cancel q.2 s)
      have hrhs : Tback (t₀, x₀ + s) = (t₀, x₀) :=
        Prod.ext rfl (add_sub_cancel_right x₀ s)
      dsimp only [ψ, Function.comp_apply]
      rw [hrhs]
      dsimp only [s] at hlhs ⊢
      rw [hlhs] at hq
      exact hq
    have hineq := hw.2 ψ hψ_c1 t₀ ht₀ (x₀ + s) hmin'
    dsimp only [ψ] at hineq
    rw [hfderiv_eq φ hφ t₀ x₀] at hineq
    dsimp only [s] at hineq
    rw [hH.periodic k x₀ _] at hineq
    exact hineq

/-- **Theorem 4.12 with the solution constructed** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-periodic.tex`, statement lines 804–819, first proof lines 821–845).

Given `hH : IsPeriodicCoerciveHamiltonian H` and `p : ℝⁿ`, there exists a Lipschitz viscosity
solution `w` on `(0, ∞) × ℝⁿ` of `w_t + H(y, p + Dw) = 0` with `w(0, ·) = 0`, it is unique among
all Lipschitz viscosity solutions with initial value `0` (matching Theorem 1.38's uniqueness class;
see `cauchy_existence_uniqueness_no_structure`), and `w(t, y) / t → -H̄(p)` uniformly in `y` as
`t → ∞`. The book works on `𝕋ⁿ` and says "the unique viscosity solution"; on `ℝⁿ` uniqueness is
stated in the Lipschitz class (`cauchy_unique_of_lipschitz`). -/
theorem IsPeriodicCoerciveHamiltonian.exists_unique_tendstoUniformly_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ y, w (0, y) = 0) ∧
      IsViscositySolution (Ioi 0)
        (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w ∧
      (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
        |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
      (∀ v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
          |v (t, x) - v (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) →
        IsViscositySolution (Ioi 0)
          (fun _ y q => H y
              (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) v →
        (∀ y, v (0, y) = 0) →
        ∀ t : ℝ, 0 ≤ t → ∀ y : EuclideanSpace ℝ (Fin n), v (t, y) = w (t, y)) ∧
      TendstoUniformly (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) => w (t, y) / t)
        (fun _ => -effectiveHamiltonian hH p) atTop := by
  obtain ⟨w, hw0, _, _, hw_sol_Ioo, hw_lip, hw_uniq⟩ :=
    cauchy_existence_uniqueness_no_structure
      (shifted_hamiltonian_bdd hH p) (shifted_hamiltonian_buc hH p)
      (shifted_hamiltonian_coer hH p) (u₀ := fun _ : Eu n => (0 : ℝ))
      contDiff_const ⟨0, fun _ => by simp⟩ ⟨0, fun _ => by simp⟩
  have hw_sol : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm q)) w :=
    isViscositySolution_Ioi_of_forall_Ioo hw_sol_Ioo
  obtain ⟨L, C, hL, hC, hlip⟩ := hw_lip
  have hcb : ∀ T : ℝ, ContinuousOn w (Icc 0 T ×ˢ univ) ∧
      Bornology.IsBounded (w '' (Icc 0 T ×ˢ univ)) := fun T =>
    continuousOn_bdd_of_lipschitz_zero hL hC hlip hw0 T
  refine ⟨w, hw0, hw_sol, ⟨L, C, hL, hC, hlip⟩, ?_, ?_⟩
  · intro v hv_lip hv_sol hv0 t ht y
    exact hw_uniq v hv_lip
      (fun T hT => isViscositySolution_mono isOpen_Ioo Ioo_subset_Ioi_self hv_sol)
      hv0 t ht y
  · exact hH.tendstoUniformly_effectiveHamiltonian p hw_sol
      (fun T => (hcb T).1) (fun T => (hcb T).2) hw0

/-- **Spatial periodicity of the cell evolution**, a project lemma with no printed source: Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Theorem 4.12 (`chapter-periodic.tex`,
lines 804–819) poses this problem on `𝕋ⁿ`. Any Lipschitz viscosity solution on `(0, ∞) × ℝⁿ` of
`w_t + H(y, p + Dw) = 0` with `w(0, ·) = 0` is `ℤⁿ`-periodic in `y` for all `t ≥ 0`, recovering
the book's `𝕋ⁿ` formulation from the `ℝⁿ` statement. Coercivity of `H` is not used. -/
theorem IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
      |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    (hw_sol : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)
    (hw0 : ∀ y, w (0, y) = 0) :
    ∀ (k : Fin n → ℤ) (t : ℝ), 0 ≤ t → ∀ y : EuclideanSpace ℝ (Fin n),
      w (t, y + WithLp.toLp 2 (fun i => (k i : ℝ))) = w (t, y) := by
  intro k t ht y
  let s : Eu n := WithLp.toLp 2 (fun i => (k i : ℝ))
  let v : ℝ × Eu n → ℝ := fun z => w (z.1, z.2 + s)
  obtain ⟨L, C, hL, hC, hlip⟩ := hw_lip
  have hv_lip : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s' : ℝ, 0 ≤ s' → ∀ x z : Eu n,
      |v (t, x) - v (s', z)| ≤ L * ‖x - z‖ + C * |t - s'| := by
    refine ⟨L, C, hL, hC, fun t' ht' s' hs' x z => ?_⟩
    simpa only [v, add_sub_add_right_eq_sub] using hlip t' ht' s' hs' (x + s) (z + s)
  have hv_sol : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (Eu n)).symm q)) v :=
    isViscositySolution_translate_space hH p hw_sol k
  exact cauchy_unique_of_lipschitz
    (shifted_hamiltonian_bdd hH p) (shifted_hamiltonian_buc hH p)
    ⟨0, fun _ => abs_zero.le⟩ hv_lip ⟨L, C, hL, hC, hlip⟩
    (fun T _ => isViscositySolution_mono isOpen_Ioo Ioo_subset_Ioi_self hv_sol)
    (fun T _ => isViscositySolution_mono isOpen_Ioo Ioo_subset_Ioi_self hw_sol)
    (fun x => hw0 (x + s)) hw0 t ht y

end PDEBase.HamiltonJacobi

end
