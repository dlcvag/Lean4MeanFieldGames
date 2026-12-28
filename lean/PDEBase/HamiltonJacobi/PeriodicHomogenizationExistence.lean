/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.PeriodicHomogenization
import PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData

/-! # Homogenization of the Cauchy problem under the book's hypotheses (Theorem 4.7)

This file removes the extra hypotheses of `PDEBase.HamiltonJacobi.PeriodicHomogenization` so that
Theorem 4.7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`Homogenization`, `chapter-periodic.tex`, statement lines 430–447, proof lines 477–536 and
561–646) holds under `hH : IsPeriodicCoerciveHamiltonian H` and bounded Lipschitz initial data
`u₀` alone:

* `effective_solution_unique_of_lipschitz`: uniqueness in the Lipschitz class for
  `∂_t u + H̄(Du) = 0` via `cauchy_unique_of_lipschitz` (without a Lipschitz hypothesis in `p` on
  `H`, using only continuity of `effectiveHamiltonian hH`).
* `exists_uniform_lipschitz_solution_oscillating`: ε-uniform space-time Lipschitz bounds and
  existence of viscosity solutions `u^ε` to `∂_t u^ε + H(x/ε, Du^ε) = 0` on `(0, ∞) × ℝ^n`,
  from `exists_viscositySolution_cauchy_of_lipschitz_data`.
* `homogenization_cauchy_of_lipschitz_data`: full Theorem 4.7 statement with existence clause (i)
  and whole-family local uniform convergence clause (ii) for arbitrary Lipschitz solutions `uE ε`.
-/

open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Uniqueness for the effective equation without `H`-Lipschitz -/

private lemma effective_hamiltonian_bdd {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ (_ : Eu n) (p : Eu n →L[ℝ] ℝ),
      ‖p‖ ≤ R → |effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm p)| ≤ M := by
  intro R
  have hcont : Continuous
      (fun p : Eu n →L[ℝ] ℝ =>
        effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm p)) :=
    hH.continuous_effectiveHamiltonian.comp (InnerProductSpace.toDual ℝ (Eu n)).symm.continuous
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_closedBall (0 : Eu n →L[ℝ] ℝ) R).image hcont).isBounded
  refine ⟨M, fun _ p hp => ?_⟩
  have hmem : effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm p) ∈
      (fun q : Eu n →L[ℝ] ℝ =>
        effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm q)) ''
          closedBall (0 : Eu n →L[ℝ] ℝ) R :=
    ⟨p, by simpa [mem_closedBall_zero_iff] using hp, rfl⟩
  simpa only [Real.norm_eq_abs] using hM _ hmem

private lemma effective_hamiltonian_buc {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) :
    ∀ R : ℝ, 0 < R →
      UniformContinuousOn
        (Function.uncurry fun (_ : Eu n) (p : Eu n →L[ℝ] ℝ) =>
          effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm p))
        (univ ×ˢ ball (0 : Eu n →L[ℝ] ℝ) R) := by
  intro R _
  let φ : (Eu n →L[ℝ] ℝ) → ℝ := fun p =>
    effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm p)
  have hcont : Continuous φ :=
    hH.continuous_effectiveHamiltonian.comp (InnerProductSpace.toDual ℝ (Eu n)).symm.continuous
  have huc : UniformContinuousOn φ (closedBall (0 : Eu n →L[ℝ] ℝ) R) :=
    (isCompact_closedBall (0 : Eu n →L[ℝ] ℝ) R).uniformContinuousOn_of_continuous hcont.continuousOn
  have hmaps : MapsTo (Prod.snd : Eu n × (Eu n →L[ℝ] ℝ) → Eu n →L[ℝ] ℝ)
      (univ ×ˢ ball (0 : Eu n →L[ℝ] ℝ) R) (closedBall (0 : Eu n →L[ℝ] ℝ) R) := by
    rintro ⟨_, p⟩ ⟨-, hp⟩
    exact ball_subset_closedBall hp
  exact huc.comp uniformContinuous_snd.uniformContinuousOn hmaps

/-- **Uniqueness for the effective equation without a Lipschitz hypothesis on `H`** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, proof of Theorem 4.7 Step 3,
`chapter-periodic.tex`, line 534).

Two viscosity solutions on `(0, ∞) × ℝ^n` of `∂_t u + H̄(Du) = 0`, both Lipschitz in space and
time and taking the same bounded initial value `u₀`, agree on `[0, ∞) × ℝ^n`. Proved from
`cauchy_unique_of_lipschitz` using continuity of `effectiveHamiltonian hH`. -/
theorem effective_solution_unique_of_lipschitz {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |u₀ x| ≤ M)
    {w₁ w₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw₁_lip : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin n), |w₁ (t, x) - w₁ (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    (hw₂_lip : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin n), |w₂ (t, x) - w₂ (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    (hs₁ : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w₁)
    (hs₂ : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w₂)
    (hi₁ : ∀ x : EuclideanSpace ℝ (Fin n), w₁ (0, x) = u₀ x)
    (hi₂ : ∀ x : EuclideanSpace ℝ (Fin n), w₂ (0, x) = u₀ x) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n), w₁ (t, x) = w₂ (t, x) :=
  cauchy_unique_of_lipschitz (effective_hamiltonian_bdd hH) (effective_hamiltonian_buc hH)
    hu₀_bdd hw₁_lip hw₂_lip
    (fun _ _ => isViscositySolution_mono isOpen_Ioo Ioo_subset_Ioi_self hs₁)
    (fun _ _ => isViscositySolution_mono isOpen_Ioo Ioo_subset_Ioi_self hs₂)
    hi₁ hi₂

/-! ### Oscillating problem: ε-uniform Lipschitz existence -/

private lemma oscillating_bdd {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) (ε : ℝ) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ (x : Eu n) (ℓ : Eu n →L[ℝ] ℝ),
      ‖ℓ‖ ≤ R → |H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)| ≤ M := by
  intro R
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH R
  refine ⟨B, fun x ℓ hℓ => hB _ _ ?_⟩
  rwa [LinearIsometryEquiv.norm_map]

private lemma oscillating_buc {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) (ε : ℝ) :
    ∀ R : ℝ, 0 < R →
      UniformContinuousOn
        (Function.uncurry fun (x : Eu n) (ℓ : Eu n →L[ℝ] ℝ) =>
          H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ))
        (univ ×ˢ ball (0 : Eu n →L[ℝ] ℝ) R) := by
  intro R _
  let Lsmul : Eu n →L[ℝ] Eu n := ε⁻¹ • ContinuousLinearMap.id ℝ (Eu n)
  let ψ : Eu n × (Eu n →L[ℝ] ℝ) → Eu n × Eu n :=
    fun z => (Lsmul z.1, (InnerProductSpace.toDual ℝ (Eu n)).symm z.2)
  have hψ_eq : (fun z : Eu n × (Eu n →L[ℝ] ℝ) =>
      H (ε⁻¹ • z.1) ((InnerProductSpace.toDual ℝ (Eu n)).symm z.2)) =
      Function.uncurry H ∘ ψ := by
    ext ⟨x, ℓ⟩
    simp [ψ, Lsmul]
  let dualInv := (InnerProductSpace.toDual ℝ (Eu n)).symm
  have hdualInv : UniformContinuous dualInv :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub,
        LinearIsometryEquiv.norm_map]).uniformContinuous
  have hψ : UniformContinuous ψ :=
    (Lsmul.uniformContinuous.comp uniformContinuous_fst).prodMk
      (hdualInv.comp uniformContinuous_snd)
  have hmaps : MapsTo ψ (univ ×ˢ ball (0 : Eu n →L[ℝ] ℝ) R) (univ ×ˢ ball (0 : Eu n) R) := by
    rintro ⟨x, ℓ⟩ ⟨-, hℓ⟩
    refine ⟨trivial, ?_⟩
    rw [mem_ball_zero_iff] at hℓ ⊢
    rwa [LinearIsometryEquiv.norm_map]
  rw [show Function.uncurry (fun (x : Eu n) (ℓ : Eu n →L[ℝ] ℝ) =>
      H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) = Function.uncurry H ∘ ψ from hψ_eq]
  exact (hH.uniformContinuousOn_ball R).comp hψ.uniformContinuousOn hmaps

/-- **ε-uniform existence and Lipschitz estimates for the oscillating Cauchy problem** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, proof of Theorem 4.7 Step 1,
`chapter-periodic.tex`, line 482, which quotes Theorem 1.38, `a priori estimate gives
uniqueness`, with the remark after it for `u₀ ∈ BUC ∩ Lip`).

The spatial and temporal Lipschitz constants `(L, C)` depend only on `H` and the Lipschitz
constant `K` of `u₀`, and are quantified before `ε > 0`. Proved via
`exists_viscositySolution_cauchy_of_lipschitz_data`, using periodicity and coercivity: the bound of
`|H|` on `‖p‖ ≤ K` and a coercivity radius at that level do not change when `x` is rescaled. -/
theorem exists_uniform_lipschitz_solution_oscillating {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    {K : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |u₀ x| ≤ M)
    (hu₀_lip : LipschitzWith K u₀) :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
          IsViscositySolution (Ioi (0 : ℝ))
            (fun _ x ℓ => H (ε⁻¹ • x)
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u ∧
          (∀ x : EuclideanSpace ℝ (Fin n), u (0, x) = u₀ x) ∧
          ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin n),
            |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + C * |t - s| := by
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH (K : ℝ)
  let C₀ : ℝ := max B 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  obtain ⟨R₀, hR₀⟩ := hH.coercive C₀
  let L : ℝ := max (K : ℝ) R₀
  have hKL : (K : ℝ) ≤ L := le_max_left _ _
  have hL : 0 ≤ L := K.coe_nonneg.trans hKL
  refine ⟨L, C₀, hL, hC₀, fun ε _ => ?_⟩
  have hH_K : ∀ (x : Eu n) (p : Eu n →L[ℝ] ℝ),
      ‖p‖ ≤ (K : ℝ) → |H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm p)| ≤ C₀ := by
    intro x p hp
    have hp' : ‖(InnerProductSpace.toDual ℝ (Eu n)).symm p‖ ≤ (K : ℝ) := by
      rwa [LinearIsometryEquiv.norm_map]
    exact (hB _ _ hp').trans (le_max_left _ _)
  have hLcoer : ∀ (x : Eu n) (p : Eu n →L[ℝ] ℝ),
      L ≤ ‖p‖ → C₀ ≤ H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm p) := by
    intro x p hp
    have hp' : R₀ ≤ ‖(InnerProductSpace.toDual ℝ (Eu n)).symm p‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact (le_max_right _ _).trans hp
    exact hR₀ _ _ hp'
  obtain ⟨u, hinit, hsol, hlip⟩ := exists_viscositySolution_cauchy_of_lipschitz_data
    (oscillating_bdd hH ε) (oscillating_buc hH ε) hu₀_bdd hu₀_lip hC₀ hKL hH_K hLcoer
  exact ⟨u, hsol, hinit, hlip⟩

/-! ### Compactness and whole-family homogenization (Theorem 4.7) -/

private lemma continuousOn_Ioi_of_global_lip {n : ℕ} {w : ℝ × Eu n → ℝ} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hlip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu n,
      |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) :
    ContinuousOn w (Ioi (0 : ℝ) ×ˢ (univ : Set (Eu n))) := by
  rw [(isOpen_Ioi.prod isOpen_univ).continuousOn_iff]
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hLipOn : LipschitzOnWith (Real.toNNReal (L + C)) w
      (Icc (0 : ℝ) (t + 1) ×ˢ (univ : Set (Eu n))) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have h := hlip a.1 ha.1.1 b.1 hb.1.1 a.2 b.2
    rw [Real.coe_toNNReal (L + C) (add_nonneg hL hC), Real.dist_eq, Prod.dist_eq]
    have hx : ‖a.2 - b.2‖ ≤ max (dist a.1 b.1) (dist a.2 b.2) := by
      rw [← dist_eq_norm]; exact le_max_right _ _
    have ht' : |a.1 - b.1| ≤ max (dist a.1 b.1) (dist a.2 b.2) := by
      rw [← Real.dist_eq]; exact le_max_left _ _
    nlinarith
  have hn : Icc (0 : ℝ) (t + 1) ×ˢ (univ : Set (Eu n)) ∈ 𝓝 (t, x) :=
    prod_mem_nhds (Icc_mem_nhds ht (by linarith)) univ_mem
  exact hLipOn.continuousOn.continuousAt hn

private theorem exists_subseq_homogenization_limit_lip {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {u₀ : Eu n → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x : Eu n, |u₀ x| ≤ M)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) {uE : ℝ → ℝ × Eu n → ℝ}
    (hsol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) (uE ε))
    (hinit : ∀ ε : ℝ, 0 < ε → ∀ x : Eu n, uE ε (0, x) = u₀ x)
    (hlip : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu n,
      |uE ε (t, x) - uE ε (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (g : ℝ × Eu n → ℝ), StrictMono σ ∧
      (∀ N : ℕ, TendstoUniformlyOn (fun k => uE (ε (σ k))) g atTop (spaceTimeBox n N)) ∧
      IsViscositySolution (Ioi (0 : ℝ))
        (fun _ _ ℓ => effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) g ∧
      (∀ x : Eu n, g (0, x) = u₀ x) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu n,
        |g (t, x) - g (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) := by
  obtain ⟨M₀, hM₀⟩ := hu₀_bdd
  have hbd : ∀ N : ℕ, ∃ M Ls : ℝ, ∀ k, ∀ p ∈ Icc (0 : ℝ) N ×ˢ (univ : Set (Eu n)),
      |uE (ε k) p| ≤ M ∧ ∀ q ∈ Icc (0 : ℝ) N ×ˢ (univ : Set (Eu n)),
        |uE (ε k) p - uE (ε k) q| ≤ Ls * dist p q := by
    intro N
    refine ⟨M₀ + C * N, L + C, fun k p hp => ⟨?_, fun q hq => ?_⟩⟩
    · have h1 := hlip (ε k) (hε k) p.1 hp.1.1 0 le_rfl p.2 p.2
      rw [sub_self, norm_zero, mul_zero, zero_add, hinit (ε k) (hε k), sub_zero,
        abs_of_nonneg hp.1.1] at h1
      have h2 := abs_add_le (uE (ε k) p - u₀ p.2) (u₀ p.2)
      rw [sub_add_cancel] at h2
      have hCt : C * p.1 ≤ C * N := mul_le_mul_of_nonneg_left hp.1.2 hC
      linarith [h1, h2, hM₀ p.2]
    · have h1 := hlip (ε k) (hε k) p.1 hp.1.1 q.1 hq.1.1 p.2 q.2
      rw [Prod.dist_eq]
      have hx : ‖p.2 - q.2‖ ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
        rw [← dist_eq_norm]; exact le_max_right _ _
      have ht : |p.1 - q.1| ≤ max (dist p.1 q.1) (dist p.2 q.2) := by
        rw [← Real.dist_eq]; exact le_max_left _ _
      nlinarith
  obtain ⟨σ, g, hσ, hconv⟩ := exists_subseq_locally_uniform (fun k => uE (ε k)) hbd
  have hpt : ∀ p : ℝ × Eu n, 0 ≤ p.1 →
      Tendsto (fun k => uE (ε (σ k)) p) atTop (𝓝 (g p)) := by
    intro p hp
    obtain ⟨N, hN⟩ := exists_mem_spaceTimeBox p hp
    exact (hconv N).tendsto_at hN
  have hg_lip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu n,
      |g (t, x) - g (s, y)| ≤ L * ‖x - y‖ + C * |t - s| := by
    intro t ht s hs x y
    exact le_of_tendsto' (((hpt (t, x) ht).sub (hpt (s, y) hs)).abs) fun k =>
      hlip (ε (σ k)) (hε (σ k)) t ht s hs x y
  have hinitg : ∀ x : Eu n, g (0, x) = u₀ x := fun x =>
    tendsto_nhds_unique (hpt (0, x) le_rfl)
      (tendsto_const_nhds.congr fun k => (hinit _ (hε _) x).symm)
  have hlocal : TendstoLocallyUniformlyOn (fun k => uE (ε (σ k))) g atTop
      (Ioi (0 : ℝ) ×ˢ (univ : Set (Eu n))) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_Ioi.prod isOpen_univ)]
    intro K hK hKc
    obtain ⟨N, hN⟩ := exists_subset_spaceTimeBox hKc (fun p hp => (hK hp).1.le)
    exact (hconv N).mono hN
  refine ⟨σ, g, hσ, hconv, ?_, hinitg, hg_lip⟩
  exact isViscositySolution_homogenization_limit hH isOpen_Ioi (ε := fun k => ε (σ k))
    (fun k => hε _) (hε0.comp hσ.tendsto_atTop) (u := fun k => uE (ε (σ k)))
    (fun k => continuousOn_Ioi_of_global_lip hL hC (hlip (ε (σ k)) (hε (σ k))))
    hlocal (fun k => hsol _ (hε _))

/-- **Theorem 4.7 under the book's hypotheses alone** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `Homogenization`, `chapter-periodic.tex`, statement lines 430–447, proof lines
477–536 and 561–646).

Assuming only `hH : IsPeriodicCoerciveHamiltonian H` and bounded `K`-Lipschitz initial data `u₀`
(with no `H`-Lipschitz condition in `p` and no assumed oscillating family), there exists a Lipschitz
viscosity solution `ū` of the effective Cauchy problem `∂_t ū + H̄(Dū) = 0` on `(0, ∞) × ℝ^n`
with `ū(0, ·) = u₀`, unique in the Lipschitz space-time class (matching Theorem 1.38 on `ℝ^n`),
such that:
1. For every `ε > 0`, the oscillating problem has a Lipschitz viscosity solution with datum `u₀`.
2. Any family `uE ε` of Lipschitz viscosity solutions of `∂_t u^ε + H(x/ε, Du^ε) = 0` on
   `(0, ∞) × ℝ^n` with `uE ε (0, ·) = u₀`—even with Lipschitz constants allowed to depend on `ε`—
   converges uniformly to `ū` on every compact `Kc ⊆ [0, ∞) × ℝ^n` as `ε → 0⁺`. -/
theorem homogenization_cauchy_of_lipschitz_data {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    {K : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |u₀ x| ≤ M)
    (hu₀_lip : LipschitzWith K u₀) :
    ∃ ū : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      IsViscositySolution (Ioi (0 : ℝ))
        (fun _ _ ℓ => effectiveHamiltonian hH
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) ū ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ū (0, x) = u₀ x) ∧
      (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
        |ū (t, x) - ū (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
      (∀ w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        IsViscositySolution (Ioi (0 : ℝ))
          (fun _ _ ℓ => effectiveHamiltonian hH
              ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w →
        (∀ x : EuclideanSpace ℝ (Fin n), w (0, x) = u₀ x) →
        (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
          |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) →
        ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n), w (t, x) = ū (t, x)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
          IsViscositySolution (Ioi (0 : ℝ))
            (fun _ x ℓ => H (ε⁻¹ • x)
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u ∧
          (∀ x : EuclideanSpace ℝ (Fin n), u (0, x) = u₀ x) ∧
          ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
            |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
      (∀ uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ ε : ℝ, 0 < ε →
          IsViscositySolution (Ioi (0 : ℝ))
            (fun _ x ℓ => H (ε⁻¹ • x)
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (uE ε)) →
        (∀ ε : ℝ, 0 < ε → ∀ x : EuclideanSpace ℝ (Fin n), uE ε (0, x) = u₀ x) →
        (∀ ε : ℝ, 0 < ε →
          ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
            |uE ε (t, x) - uE ε (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) →
        ∀ Kc : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact Kc →
          Kc ⊆ Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) →
          TendstoUniformlyOn (fun ε => uE ε) ū (𝓝[>] 0) Kc) := by
  obtain ⟨L₀, C₀, hL₀, hC₀, hex_canon⟩ :=
    exists_uniform_lipschitz_solution_oscillating hH hu₀_bdd hu₀_lip
  let uCanon : ℝ → ℝ × Eu n → ℝ := fun ε =>
    if hε : 0 < ε then Classical.choose (hex_canon ε hε) else fun z => u₀ z.2
  have hcanon_sol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm ℓ)) (uCanon ε) := by
    intro ε hε
    dsimp only [uCanon]
    split_ifs
    exact (Classical.choose_spec (hex_canon ε hε)).1
  have hcanon_init : ∀ ε : ℝ, 0 < ε → ∀ x : Eu n, uCanon ε (0, x) = u₀ x := by
    intro ε hε
    dsimp only [uCanon]
    split_ifs
    exact (Classical.choose_spec (hex_canon ε hε)).2.1
  have hcanon_lip : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu n,
      |uCanon ε (t, x) - uCanon ε (s, y)| ≤ L₀ * ‖x - y‖ + C₀ * |t - s| := by
    intro ε hε
    dsimp only [uCanon]
    split_ifs
    exact (Classical.choose_spec (hex_canon ε hε)).2.2
  obtain ⟨_, ū, _, _, hū_sol, hū_init, hū_lip⟩ := exists_subseq_homogenization_limit_lip hH
    hu₀_bdd hL₀ hC₀ hcanon_sol hcanon_init hcanon_lip
    (ε := fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun k => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨ū, hū_sol, hū_init, ⟨L₀, C₀, hL₀, hC₀, hū_lip⟩, ?_, ?_, ?_⟩
  · intro w hw_sol hw_init hw_lip t ht x
    exact effective_solution_unique_of_lipschitz hH hu₀_bdd hw_lip
      ⟨L₀, C₀, hL₀, hC₀, hū_lip⟩ hw_sol hū_sol hw_init hū_init t ht x
  · intro ε hε
    exact ⟨uCanon ε, hcanon_sol ε hε, hcanon_init ε hε, L₀, C₀, hL₀, hC₀, hcanon_lip ε hε⟩
  · intro uE hsolE hinitE hlipE Kc hKc hKsub
    have hu_eq : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ x : Eu n, uE ε (t, x) = uCanon ε (t, x) := by
      intro ε hε t ht x
      exact cauchy_unique_of_lipschitz (oscillating_bdd hH ε) (oscillating_buc hH ε)
        hu₀_bdd (hlipE ε hε) ⟨L₀, C₀, hL₀, hC₀, hcanon_lip ε hε⟩
        (fun _ _ => isViscositySolution_mono isOpen_Ioo Ioo_subset_Ioi_self (hsolE ε hε))
        (fun _ _ => isViscositySolution_mono isOpen_Ioo Ioo_subset_Ioi_self (hcanon_sol ε hε))
        (hinitE ε hε) (hcanon_init ε hε) t ht x
    have hcanon_tend : TendstoUniformlyOn (fun ε => uCanon ε) ū (𝓝[>] 0) Kc := by
      by_contra hcon
      rw [Metric.tendstoUniformlyOn_iff] at hcon
      push Not at hcon
      obtain ⟨e, he, hfreq⟩ := hcon
      have hfreq' := hfreq.and_eventually (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
      obtain ⟨ns, hns, hns'⟩ := Filter.exists_seq_forall_of_frequently hfreq'
      have hns0 : Tendsto ns atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp hns).1
      have hnspos : ∀ k, 0 < ns k := fun k => (hns' k).2
      obtain ⟨σ, g, _, hconv, hsolg, hinitg, hlipg⟩ :=
        exists_subseq_homogenization_limit_lip hH hu₀_bdd hL₀ hC₀ hcanon_sol hcanon_init
          hcanon_lip hnspos hns0
      have hgū : ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set (Eu n)), g p = ū p := by
        rintro ⟨t, x⟩ ⟨ht, -⟩
        exact effective_solution_unique_of_lipschitz hH hu₀_bdd ⟨L₀, C₀, hL₀, hC₀, hlipg⟩
          ⟨L₀, C₀, hL₀, hC₀, hū_lip⟩ hsolg hū_sol hinitg hū_init t ht x
      obtain ⟨N, hN⟩ := exists_subset_spaceTimeBox hKc (fun p hp => (hKsub hp).1)
      have hu := (hconv N).mono hN
      rw [Metric.tendstoUniformlyOn_iff] at hu
      obtain ⟨k, hk⟩ := (hu e he).exists
      obtain ⟨y, hy, hdist⟩ := (hns' (σ k)).1
      have h1 := hk y hy
      rw [hgū y (hKsub hy)] at h1
      exact absurd h1 (not_lt.mpr hdist)
    rw [Metric.tendstoUniformlyOn_iff] at hcanon_tend ⊢
    intro e he
    filter_upwards [hcanon_tend e he, (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with
      ε hεc hεpos y hy
    have hpt : uE ε y = uCanon ε y := hu_eq ε hεpos y.1 (hKsub hy).1 y.2
    rw [hpt]
    exact hεc y hy

end PDEBase.HamiltonJacobi

end
