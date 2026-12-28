/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.VanishingDiscountBase
import PDEBase.HamiltonJacobi.VanishingDiscountDuality
import PDEBase.HamiltonJacobi.VanishingDiscountFunctionals
import PDEBase.HamiltonJacobi.VanishingDiscountLimits
import PDEBase.HamiltonJacobi.VanishingDiscountCore
import PDEBase.HamiltonJacobi.VanishingDiscountReduction

/-!
# The selection problem for the vanishing discount

Lemma 6.8, Theorem 6.9 and Theorem 6.10 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-convextorus.tex`, lines 430–606).

## Main declarations

* `PDEBase.HamiltonJacobi.nonneg_on_evalConeZero_of_weak_limit`: Lemma 6.8.
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Lemma 6.8, stability of the dual cones** (Tran, `lem: measures stab`,
`chapter-convextorus.tex`, statement lines 430–436, proof lines 438–449): fix `z`, let
`λⱼ > 0` tend to `0`, let `μⱼ` lie in the dual cone of `G_{z,λⱼ}`, and let `μⱼ → μ` weakly.
Then `μ` lies in the dual cone of `G₀`.

In Lean: `ℓ j` is nonnegative on `evalCone h z (lam j)`, `ℓ j f → ℓ₀ f` for every cost `f`, and the
conclusion is that `ℓ₀` is nonnegative on `evalConeZero h`. The functionals need not be measures:
the proof uses only `⟨μⱼ, u(z) - u⟩ = ℓ j (u(z) - u)` converging, which is the weak convergence
at the cost `u(z) - u`. -/
theorem nonneg_on_evalConeZero_of_weak_limit {n : ℕ} {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin n)) {lam : ℕ → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hlam : Tendsto lam atTop (𝓝 0))
    (ℓ : ℕ → PeriodicContinuousBall n h →ₗ[ℝ] ℝ)
    (hℓ : ∀ j, ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalCone h z (lam j) → 0 ≤ ℓ j f)
    (ℓ₀ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ)
    (hconv : ∀ f : PeriodicContinuousBall n h, Tendsto (fun j => ℓ j f) atTop (𝓝 (ℓ₀ f))) :
    ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalConeZero h → 0 ≤ ℓ₀ f :=
  nonneg_on_evalConeZero_of_tendsto_filter hh z hlam ℓ hℓ ℓ₀ hconv

/-- Uniform convergence as `λ → 0⁺` follows from a uniformly convergent subsequence of every
sequence `λⱼ ∈ (0, 1]` tending to `0`, along which the limit is `v`. -/
lemma tendstoUniformly_nhdsGT_of_subseq {α : Type*} {F : ℝ → α → ℝ} {v : α → ℝ}
    (h : ∀ ns : ℕ → ℝ, (∀ j, 0 < ns j) → (∀ j, ns j ≤ 1) → Tendsto ns atTop (𝓝 0) →
      ∃ ms : ℕ → ℕ, StrictMono ms ∧ TendstoUniformly (fun j => F (ns (ms j))) v atTop) :
    TendstoUniformly F v (𝓝[>] 0) := by
  have key : Tendsto (fun lam => UniformFun.ofFun (F lam)) (𝓝[>] 0) (𝓝 (UniformFun.ofFun v)) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨N, hN⟩ :=
        eventually_atTop.mp (hns.eventually (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)))
    have hns' : Tendsto (fun j => ns (N + j)) atTop (𝓝[>] 0) :=
      hns.comp (tendsto_atTop_mono (fun j => Nat.le_add_left j N) tendsto_id)
    obtain ⟨ms, hms, hunif⟩ := h (fun j => ns (N + j)) (fun j => (hN (N + j) (by omega)).1)
      (fun j => (hN (N + j) (by omega)).2.le) (tendsto_nhdsWithin_iff.mp hns').1
    refine ⟨fun j => N + ms j, ?_⟩
    rw [UniformFun.tendsto_iff_tendstoUniformly]
    exact hunif
  rw [UniformFun.tendsto_iff_tendstoUniformly] at key
  exact key

/-- **Theorem 6.10, the limit of the vanishing discount** (Tran,
`thm: selection problem vanishing discount with characterization`, `chapter-convextorus.tex`,
statement lines 527–538, proof lines 546–606): under the assumptions of Theorem 6.9,
`v^λ + λ⁻¹ H̄(0)`
converges as `λ → 0` to `v⁰ = sup_{v ∈ 𝓔} v`, where `𝓔` is the family of subsolutions `v` of the
cell problem `H(y, Dv) = H̄(0)` with `⟨μ, v⟩ ≤ 0` for every minimizing measure `μ ∈ 𝓜₀`.

The book's `𝓜₀` is the set of probability measures in the dual cone of `G₀` with
`∫ L dμ = -H̄(0)`, defined after the reduction at lines 52–86 to a Hamiltonian of the form
`H(y, p) = max_{|v| ≤ h} (p · v - L(y, v))` with `L` continuous. This statement is for such an `H`:
`hHL` says `H = H_L` for a cost `L`, in the `evalHamiltonian` of the specification. `𝓜₀` is the set
`M₀` of functionals `ℓ` nonnegative on `G₀`, equal to `1` on the cost `1`, with `ℓ L = -H̄(0)`; `𝓔`
is `periodicLipschitzSubsolutions H H̄(0)` cut by `ℓ (y ↦ v(y)) ≤ 0` for every `ℓ ∈ M₀`. -/
theorem IsPeriodicCoerciveHamiltonian.tendstoUniformly_discounted_add_effective_sSup {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    {h : ℝ} (hh : 0 < h) (L : PeriodicContinuousBall n h)
    (hHL : ∀ y p, H y p = evalHamiltonian h L.1 y p) :
    let M₀ : Set (PeriodicContinuousBall n h →ₗ[ℝ] ℝ) :=
      {ℓ | (∀ f : PeriodicContinuousBall n h, f.1 ∈ evalConeZero h → 0 ≤ ℓ f) ∧
        (∀ f : PeriodicContinuousBall n h,
          (∀ y, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) h, f.1 (y, v) = 1) →
            ℓ f = 1) ∧
        ℓ L = -effectiveHamiltonian hH 0}
    let E : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
      {v | v ∈ periodicLipschitzSubsolutions H (effectiveHamiltonian hH 0) ∧
        ∀ ℓ ∈ M₀, ∀ hv : IsPeriodicContinuousOnBall h
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => v q.1),
          ℓ ⟨fun q => v q.1, hv⟩ ≤ 0}
    TendstoUniformly
      (fun (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) =>
        discountedCellSolution hH lam 0 y + effectiveHamiltonian hH 0 / lam)
      (fun y => sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v y) '' E)) (𝓝[>] 0) := by
  intro M₀ E
  change TendstoUniformly (fun (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) =>
        discountedNormalized hH lam y)
      (fun y => sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v y) '' selectionSet hH h L))
      (𝓝[>] 0)
  refine tendstoUniformly_nhdsGT_of_subseq fun ns hpos hle hlim => ?_
  obtain ⟨ms, u, hms, hunif, hsub⟩ := exists_subseq_limit_discounted hH ns hpos hle hlim
  refine ⟨ms, hms, ?_⟩
  have hu : u ∈ selectionSet hH h L :=
    mem_selectionSet_of_limit hH hh L hHL (ns := fun j => ns (ms j)) (fun j => hpos _) hunif hsub
  have hlim' : Tendsto (fun j => ns (ms j)) atTop (𝓝 0) := hlim.comp hms.tendsto_atTop
  have hV : (fun y => sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v y) '' selectionSet hH h L))
      = u := by
    funext z
    refine IsGreatest.csSup_eq ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact le_of_mem_selectionSet hH hh L hHL (ns := fun j => ns (ms j)) (fun j => hpos _) hlim'
      hunif hv z
  rw [hV]
  exact hunif

/-- **Theorem 6.9, the selection problem for the vanishing discount** (Tran,
`thm: selection problem vanishing discount`, `chapter-convextorus.tex`, statement lines 465–469,
proof lines 471–514): let `H` be continuous, `ℤⁿ`-periodic in `y`, coercive and convex in `p`
(`condition H convex in torus`). For `λ > 0` let `v^λ` be the unique Lipschitz solution of
`λ v^λ + H(y, Dv^λ) = 0` on the torus. Then `v^λ + λ⁻¹ H̄(0)` converges in `C(𝕋ⁿ)` as `λ → 0`.

`v^λ` is `discountedCellSolution hH lam 0`, the unique bounded continuous viscosity solution on
`ℝⁿ` (it is periodic and Lipschitz). Convergence in `C(𝕋ⁿ)` is uniform convergence on `ℝⁿ` of the
periodic lifts, along `λ → 0⁺`, to some continuous function. -/
theorem IsPeriodicCoerciveHamiltonian.exists_tendstoUniformly_discounted_add_effective {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y)) :
    ∃ v₀ : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v₀ ∧
      TendstoUniformly
        (fun (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) =>
          discountedCellSolution hH lam 0 y + effectiveHamiltonian hH 0 / lam)
        v₀ (𝓝[>] 0) := by
  set c := effectiveHamiltonian hH 0 with hc
  obtain ⟨K, hK⟩ := exists_lipschitz_discounted_uniform hH
  obtain ⟨w, hwc, hwp, hws⟩ := isCellConstant_effectiveHamiltonian hH 0
  obtain ⟨Kw, hKw⟩ := hH.exists_lipschitz_of_subsolution 0 c hwc hws.1
  obtain ⟨h, hh, L, hL⟩ := exists_cost_eq_on_ball hH hconv ((K : ℝ) + Kw)
  have hH' := isPeriodicCoerciveHamiltonian_evalHamiltonian hh L
  set H' := evalHamiltonian h L.1 with hH'def
  have hρK : (K : ℝ) ≤ (K : ℝ) + Kw := by linarith [Kw.coe_nonneg]
  have hρKw : (Kw : ℝ) ≤ (K : ℝ) + Kw := by linarith [K.coe_nonneg]
  -- the effective Hamiltonians agree
  have hc' : effectiveHamiltonian hH' 0 = c := by
    refine effectiveHamiltonian_eq_of_isCellConstant hH' 0 ⟨w, hwc, hwp, ?_⟩
    have hws' := hws
    unfold IsCellSolution at hws' ⊢
    rw [isStaticViscositySolution_iff_of_isOpen isOpen_univ] at hws' ⊢
    obtain ⟨hsub, hsup⟩ := hws'
    refine ⟨fun y _ q hq => ?_, fun y _ q hq => ?_⟩
    · have hqK := AnalysisBase.Convex.norm_le_of_isSupergradient_lipschitz hKw hq
      have h1 := hsub y trivial q hq
      have : ‖0 + q‖ ≤ (K : ℝ) + Kw := by rw [zero_add]; linarith
      change H' y (0 + q) - c ≤ 0
      rw [hL y _ this]
      exact h1
    · have hqK := AnalysisBase.Convex.norm_le_of_isSubgradient_lipschitz hKw hq
      have h1 := hsup y trivial q hq
      have : ‖0 + q‖ ≤ (K : ℝ) + Kw := by rw [zero_add]; linarith
      change 0 ≤ H' y (0 + q) - c
      rw [hL y _ this]
      exact h1
  -- the discounted solutions agree
  have hv' : ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      discountedCellSolution hH' lam 0 = discountedCellSolution hH lam 0 := by
    intro lam hlam hlam1
    symm
    refine eq_discountedCellSolution hH' hlam 0 (continuous_discountedCellSolution hH hlam 0)
      (isBounded_range_discountedCellSolution hH hlam 0) ?_
    exact isStaticViscositySolution_of_eq_on_ball (ρ := (K : ℝ) + Kw) hL (hK lam hlam hlam1)
      hρK (isStaticViscositySolution_discountedCellSolution hH hlam 0) (by simp)
  have hconv' : ∀ y, ConvexOn ℝ Set.univ (H' y) :=
    (evalHamiltonian_properties hh L.2).2.2.1
  have hmain : TendstoUniformly (fun lam => discountedNormalized hH' lam)
      (fun y => sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v y) '' selectionSet hH' h L))
      (𝓝[>] 0) :=
    IsPeriodicCoerciveHamiltonian.tendstoUniformly_discounted_add_effective_sSup hH' hconv' hh L
      (fun y p => rfl)
  refine ⟨fun y => sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v y) '' selectionSet hH' h L),
    ?_, ?_⟩
  · refine hmain.continuous (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact continuous_discountedNormalized hH' hlam
  · rw [Metric.tendstoUniformly_iff] at hmain ⊢
    intro ε hε
    filter_upwards [hmain ε hε, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with lam h1 h2 y
    have := h1 y
    unfold discountedNormalized at this
    rw [hv' lam h2.1 h2.2.le, hc'] at this
    exact this

end PDEBase.HamiltonJacobi

end
