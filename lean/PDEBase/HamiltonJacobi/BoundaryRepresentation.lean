/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.BoundaryComparison
import PDEBase.HamiltonJacobi.BoundaryExitValue
import PDEBase.HamiltonJacobi.BoundarySupersolution

/-!
# Representation formulas for the state-constraint and Dirichlet problems

Theorems E.3 and E.5 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`appendix-boundary-value.tex`, lines 133–148 and 209–230). The book states both without proof.

For each problem the value function given by the formula is a viscosity solution, continuous on
the closed domain, and a comparison principle up to the boundary identifies every continuous
solution with it. For the Dirichlet problem the value is defined by the formula in the open
domain only, is uniformly continuous there, and is extended by continuity to the boundary.

## Main declarations

* `stateConstraint_isGLB_discountedAction`: Theorem E.3.
* `dirichlet_isGLB_discountedAction`: Theorem E.5.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem E.3** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm:HJ-state-constraint`, `appendix-boundary-value.tex`, lines 133–148): let `U` be a nonempty
bounded open set with smooth boundary, and `H` of class `C¹` on `closure U × ℝⁿ`, convex in `p`
on `closure U` and uniformly superlinear there, with Legendre transform `L`. The
state-constraint problem `u + H(x, Du) ≤ 0` in `U`, `u + H(x, Du) ≥ 0` on `closure U`, has a
viscosity solution continuous on `closure U`, and every such solution `u` satisfies, for
`x ∈ closure U`, `u(x) = inf ∫₀^∞ e^{-s} L(γ(s), -γ'(s)) ds` over absolutely continuous paths
`γ` with `γ(0) = x` and `γ([0, ∞)) ⊆ closure U`. -/
theorem stateConstraint_isGLB_discountedAction {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_ne : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hUρ : U = {x | ρ x < 0})
    (hρ_grad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn u (closure U) ∧
      IsStateConstraintViscositySolution U (fun x z p => z + H x p) u) ∧
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn u (closure U) →
      IsStateConstraintViscositySolution U (fun x z p => z + H x p) u →
      ∀ x ∈ closure U,
        IsGLB {A | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), γ 0 = x ∧
            (∀ s, 0 ≤ s → γ s ∈ closure U) ∧
            (∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) ∧
            IntegrableOn (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s))
              (Ici 0) ∧
            A = ∫ s in Ici (0 : ℝ),
              Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)}
          (u x) := by
  have hHc := hH.continuousOn
  have hU : IsOpen U := boundaryDomain_isOpen hρ.continuous hUρ
  have hwc := boundaryDiscountedValue_continuousOn hU_ne hU_bdd hρ hUρ hρ_grad hHc hH_conv hH_sup
  have hwsub := boundaryDiscountedValue_isSubsolution_interior hU hU_bdd hHc hH_conv hH_sup
  have hwsup := boundaryDiscountedValue_isSupersolution hU_ne hU_bdd hHc hH_conv hH_sup
  refine ⟨⟨boundaryDiscountedValue U H, hwc, hwsub, hwsup⟩, fun u hu ⟨husub, husup⟩ x hx => ?_⟩
  have h1 := stateConstraint_comparison hU_bdd hρ hUρ hρ_grad hHc hH_sup hu hwc husub hwsup x hx
  have h2 := stateConstraint_comparison hU_bdd hρ hUρ hρ_grad hHc hH_sup hwc hu hwsub husup x hx
  rw [le_antisymm h1 h2]
  exact boundaryDiscountedValue_isGLB hx
    (boundaryDiscountedCosts_bddBelow hU_bdd hHc hH_conv hH_sup x)

/-- **The exit-time value solves the Dirichlet problem.** The exit-time value has a continuous
extension to the closed domain, which is a viscosity solution of the Dirichlet problem. -/
theorem exists_dirichlet_solution_eq_exitValue {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_ne : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hUρ : U = {x | ρ x < 0})
    (hρ_grad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (frontier U)) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure U) ∧
      IsDirichletViscositySolution U (fun x z p => z + H x p) g w ∧
      ∀ x ∈ U, w x = boundaryExitValue U H g x ∧ IsGLB (boundaryExitCosts U H g x) (w x) := by
  have hU : IsOpen U := boundaryDomain_isOpen hρ.continuous hUρ
  have hUc : U ⊆ closure U := subset_closure
  have hfr : frontier U ⊆ closure U := frontier_subset_closure
  have hK := boundaryDomain_isCompact_closure hU_bdd
  -- bounds
  obtain ⟨G, hG⟩ := (hK.of_isClosed_subset isClosed_frontier hfr).exists_bound_of_continuousOn hg
  simp only [Real.norm_eq_abs] at hG
  obtain ⟨m, hm⟩ := boundary_lagrangian_lower_bound hU_bdd hH hH_conv hH_sup
  obtain ⟨M, hM'⟩ := boundary_lagrangian_bounded_on_ball hU_ne hU_bdd hH hH_conv hH_sup
    (R := 2) (by norm_num)
  have hM : ∀ z ∈ closure U, ∀ v, ‖v‖ ≤ 1 → |lagrangianOfHamiltonian H z v| ≤ M :=
    fun z hz v hv => hM' z hz v (by linarith)
  have hL := boundary_lagrangian_continuousOn_slice hU_bdd hH hH_conv hH_sup
  have hlow : ∀ x ∈ U, min m (-G) ∈ lowerBounds (boundaryExitCosts U H g x) := fun x hx =>
    boundaryExitCosts_lower_bound hU (fun z hz v => (min_le_left _ _).trans (hm z hz v))
      (fun z hz => (min_le_right _ _).trans (abs_le.mp (hG z hz)).1) hx
  have hbdd : ∀ y ∈ U, BddBelow (boundaryExitCosts U H g y) := fun y hy => ⟨_, hlow y hy⟩
  set V := boundaryExitValue U H g with hV
  obtain ⟨C, hC, hGC⟩ : ∃ C, (∀ z ∈ U, |V z| ≤ C) ∧ G ≤ C := by
    refine ⟨|M| + |min m (-G)| + |G|, fun z hz => abs_le.mpr ⟨?_, ?_⟩, ?_⟩
    · have : min m (-G) ≤ V z :=
        le_csInf ⟨_, boundaryExitCosts_nonempty hU hz⟩ (hlow z hz)
      linarith [neg_abs_le (min m (-G)), abs_nonneg M, abs_nonneg G]
    · have h1 : V z ≤ _ := csInf_le (hbdd z hz) (boundaryExitCosts_nonempty hU hz)
      have h2 := (abs_le.mp (hM z (hUc hz) 0 (by simp))).2
      linarith [le_abs_self M, abs_nonneg (min m (-G)), abs_nonneg G]
    · linarith [le_abs_self G, abs_nonneg M, abs_nonneg (min m (-G))]
  -- a step size for a given error
  have hstep : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ 3 * (h * (M + C)) ≤ ε := by
    intro ε hε
    refine ⟨ε / (3 * (|M + C| + 1)), by positivity, ?_⟩
    have h1 : ε / (3 * (|M + C| + 1)) * (M + C) ≤
        ε / (3 * (|M + C| + 1)) * (|M + C| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (M + C)]) (by positivity)
    have h2 : 3 * (ε / (3 * (|M + C| + 1)) * (|M + C| + 1)) = ε := by field_simp
    linarith
  -- uniform continuity in `U`
  have huc : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ x ∈ U, ∀ y ∈ U, dist x y < δ → V x ≤ V y + ε := by
    intro ε hε
    obtain ⟨h, hh, hhε⟩ := hstep ε hε
    obtain ⟨δ, hδ, hconn⟩ :=
      boundaryDomain_short_polygonal_connections_interior hU_bdd hρ hUρ hρ_grad hh
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    obtain ⟨a, b, hxa, hab, hby, hlen⟩ := hconn x hx y hy hxy
    have n1 := dist_nonneg (x := x) (y := a)
    have n2 := dist_nonneg (x := a) (y := b)
    have n3 := dist_nonneg (x := b) (y := y)
    have s1 := boundaryExitValue_le_add_of_segment hU hbdd hM hL hC hxa hh
      (by rw [← dist_eq_norm, dist_comm]; linarith)
    have s2 := boundaryExitValue_le_add_of_segment hU hbdd hM hL hC hab hh
      (by rw [← dist_eq_norm, dist_comm]; linarith)
    have s3 := boundaryExitValue_le_add_of_segment hU hbdd hM hL hC hby hh
      (by rw [← dist_eq_norm, dist_comm]; linarith)
    linarith
  have hlim : ∀ z ∈ closure U, ∃ y, Tendsto V (𝓝[U] z) (𝓝 y) := by
    intro z hz
    have := mem_closure_iff_nhdsWithin_neBot.mp hz
    refine cauchy_map_iff_exists_tendsto.mp ?_
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hd⟩ := huc (ε / 2) (by linarith)
    refine ⟨V '' (Metric.ball z (δ / 2) ∩ U), image_mem_map (inter_mem
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (half_pos hδ)))
      self_mem_nhdsWithin), ?_⟩
    rintro _ ⟨a, ⟨ha, haU⟩, rfl⟩ _ ⟨b, ⟨hb, hbU⟩, rfl⟩
    have hab : dist a b < δ := by
      have := dist_triangle_right a b z
      rw [Metric.mem_ball] at ha hb
      linarith
    have h1 := hd a haU b hbU hab
    have h2 := hd b hbU a haU (by rwa [dist_comm])
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  set w := extendFrom U V with hw
  have hwc : ContinuousOn w (closure U) := continuousOn_extendFrom subset_rfl hlim
  have hVc : ContinuousOn V U := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, hd⟩ := huc (ε / 2) (by linarith)
    refine ⟨δ, hδ, fun y hy hyx => ?_⟩
    have h1 := hd y hy x hx hyx
    have h2 := hd x hx y hy (by rwa [dist_comm])
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hwV : ∀ x ∈ U, w x = V x := extendFrom_extends hVc
  have hwt : ∀ z ∈ closure U, Tendsto V (𝓝[U] z) (𝓝 (w z)) := fun z hz =>
    tendsto_extendFrom (hlim z hz)
  have hwC : ∀ z ∈ closure U, |w z| ≤ C := by
    intro z hz
    have := mem_closure_iff_nhdsWithin_neBot.mp hz
    exact le_of_tendsto (hwt z hz).abs (eventually_mem_nhdsWithin.mono hC)
  -- the boundary values do not exceed `g`
  have hwg : ∀ z ∈ frontier U, w z ≤ g z := by
    intro z hz
    have := mem_closure_iff_nhdsWithin_neBot.mp (hfr hz)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨h, hh, hhε⟩ := hstep ε hε
    obtain ⟨δ, hδ, hconn⟩ :=
      boundaryDomain_short_polygonal_connections_with_endpoints hU_bdd hρ hUρ hρ_grad hh
    refine le_of_tendsto (hwt z (hfr hz)) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ)]
      with y hy hyz
    obtain ⟨a, b, hya, hab, hbz, hlen⟩ := hconn y (hUc hy) z (hfr hz) hyz
    have n1 := dist_nonneg (x := y) (y := a)
    have n2 := dist_nonneg (x := a) (y := b)
    have n3 := dist_nonneg (x := b) (y := z)
    have s1 := boundaryExitValue_le_add_of_segment hU hbdd hM hL hC
      (hya.trans (insert_subset hy subset_rfl)) hh
      (by rw [← dist_eq_norm, dist_comm]; linarith)
    have s2 := boundaryExitValue_le_add_of_segment hU hbdd hM hL hC hab hh
      (by rw [← dist_eq_norm, dist_comm]; linarith)
    have s3 := boundaryExitValue_le_segment_exit hU hbdd hM hL
      (hab (right_mem_segment ℝ a b)) hz ((hG z hz).trans hGC) hbz hh
      (by rw [← dist_eq_norm, dist_comm]; linarith)
    linarith
  refine ⟨w, hwc, ⟨?_, ?_⟩, fun x hx => ⟨hwV x hx, ?_⟩⟩
  · -- subsolution
    intro φ hφ x₀ _ hmax
    refine ⟨fun hx₀ => ?_, fun hx₀ => min_le_of_right_le (sub_nonpos.mpr (hwg x₀ hx₀))⟩
    refine boundary_add_hamiltonian_le_zero_of_inner_le hH_conv hH_sup (hUc hx₀) fun v => ?_
    rw [hwV x₀ hx₀]
    refine boundary_subsolution_inner_le_of_dpp hU hL hφ hx₀ (fun y hy => ?_) v
      fun t ht hsub hint => ?_
    · by_cases h : y = x₀
      · rw [h]
      · have := hmax y (hUc hy) h
        rw [hwV y hy, hwV x₀ hx₀] at this
        exact this.le
    · exact boundaryExitValue_le_run_add_value hU hbdd ht.le hsub
        (absolutelyContinuousOnInterval_segPath x₀ (x₀ - v) 0 1 0 t)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hint)
  · -- supersolution
    intro φ hφ x₀ hx₀ hmin
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ y + (w x₀ - φ x₀)
    have hψ : ContDiff ℝ 1 ψ := hφ.add contDiff_const
    have hψ0 : ψ x₀ = w x₀ := by simp [ψ]
    have hψg : gradient ψ x₀ = gradient φ x₀ := by
      simp only [gradient, ψ, fderiv_add_const]
    -- the inequality holds where the exit cost near `x₀` exceeds the value
    have key : (∃ κ > 0, ∃ r > 0, ∀ z ∈ frontier U, ‖z - x₀‖ < r → ψ z + κ ≤ g z) →
        0 ≤ w x₀ + H x₀ (gradient φ x₀) := by
      rintro ⟨κ, hκ, r, hr, hexit⟩
      rw [← hψg, ← hψ0]
      refine boundary_supersolution_of_near_optimal hU_bdd hH hH_conv hH_sup (w := w) (b := g)
        hψ hx₀ (fun y hy => ?_) hwC (S := frontier U) hκ hr hexit fun ε hε δ hδ => ?_
      · by_cases h : y = x₀
        · rw [h]; exact hψ0.le
        · have := hmin y hy h
          simp only [ψ]; linarith
      · have := mem_closure_iff_nhdsWithin_neBot.mp hx₀
        have ht : Tendsto (fun y => V y - ψ y) (𝓝[U] x₀) (𝓝 0) := by
          have := (hwt x₀ hx₀).sub (hψ.continuous.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := U)))
          rwa [hψ0, sub_self] at this
        obtain ⟨y, hyε, hyU, hyδ⟩ := ((ht.eventually_lt_const (half_pos hε)).and
          (eventually_mem_nhdsWithin.and
            (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x₀ hδ)))).exists
        rw [dist_eq_norm] at hyδ
        obtain ⟨A, hA, hAlt⟩ := exists_lt_of_csInf_lt ⟨_, boundaryExitCosts_nonempty hU hyU⟩
          (show boundaryExitValue U H g y < V y + ε / 2 by linarith)
        obtain ⟨γ, hγ0, hγU, hγ, hcase⟩ := boundaryExitCosts_cases hU hyU hA
        have h0 : γ 0 ∈ U := hγ0 ▸ hyU
        have hAψ : A ≤ ψ (γ 0) + ε := by rw [hγ0]; linarith
        -- a path that lasts until time `1`
        have hone : IntervalIntegrable (boundaryRunningCost H γ) volume 0 1 →
            (∀ t, 0 ≤ t → t ≤ 1 → γ t ∈ U ∧ (∫ s in (0 : ℝ)..t, boundaryRunningCost H γ s) +
              Real.exp (-t) * boundaryExitValue U H g (γ t) ≤ A) →
            ∃ (γ : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ),
              ‖γ 0 - x₀‖ < δ ∧ 0 < T ∧ T ≤ 1 ∧ (∀ s ∈ Icc 0 T, γ s ∈ closure U) ∧
              AbsolutelyContinuousOnInterval γ 0 T ∧
              IntervalIntegrable (fun s => Real.exp (-s) *
                lagrangianOfHamiltonian H (γ s) (-deriv γ s)) volume 0 T ∧
              (∀ t ∈ Ico 0 T, (∫ s in (0 : ℝ)..t,
                Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
                  Real.exp (-t) * w (γ t) ≤ ψ (γ 0) + ε) ∧
              ((T = 1 ∧ (∫ s in (0 : ℝ)..T,
                  Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
                    Real.exp (-T) * w (γ T) ≤ ψ (γ 0) + ε) ∨
                (γ T ∈ frontier U ∧ (∫ s in (0 : ℝ)..T,
                  Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
                    Real.exp (-T) * g (γ T) ≤ ψ (γ 0) + ε)) := by
          intro hi hrun
          have hrun' : ∀ t, 0 ≤ t → t ≤ 1 → (∫ s in (0 : ℝ)..t,
              Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
                Real.exp (-t) * w (γ t) ≤ ψ (γ 0) + ε := fun t ht ht1 => by
            obtain ⟨h1, h2⟩ := hrun t ht ht1
            rw [hwV _ h1]
            exact h2.trans hAψ
          exact ⟨γ, 1, by rwa [hγ0], one_pos, le_rfl, fun s hs => hγU s hs.1, hγ 1 one_pos,
            hi, fun t ht => hrun' t ht.1 ht.2.le, Or.inl ⟨rfl, hrun' 1 zero_le_one le_rfl⟩⟩
        rcases hcase with ⟨τ, hτ, hτi, rfl⟩ | ⟨hemp, hγi, rfl⟩
        · rcases le_or_gt τ 1 with hτ1 | hτ1
          · refine ⟨γ, τ, by rwa [hγ0], hτ.1.1, hτ1, fun s hs => hγU s hs.1, hγ τ hτ.1.1,
              hτi, fun t ht => ?_, Or.inr ⟨hτ.1.2, hAψ⟩⟩
            obtain ⟨h1, h2⟩ := boundaryExitValue_run_add_le_exit hbdd h0 hγU hγ hτ hτi
              ht.1 ht.2
            rw [hwV _ h1]
            exact h2.trans hAψ
          · refine hone (hτi.mono_set ?_) fun t ht ht1 =>
              boundaryExitValue_run_add_le_exit hbdd h0 hγU hγ hτ hτi ht (ht1.trans_lt hτ1)
            rw [uIcc_of_le zero_le_one, uIcc_of_le (zero_le_one.trans hτ1.le)]
            exact Icc_subset_Icc_right hτ1.le
        · refine hone ?_ fun t ht _ =>
            boundaryExitValue_run_add_le_never hbdd h0 hγU hγ hemp hγi ht
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact hγi.mono_set fun s hs => hs.1.le
    refine ⟨fun hx₀U => key ?_, fun hx₀f => ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
      refine ⟨1, one_pos, r, hr, fun z hz hzr => ?_⟩
      rw [hU.frontier_eq] at hz
      exact absurd (hball (by rwa [Metric.mem_ball, dist_eq_norm])) hz.2
    · rcases le_or_gt (g x₀) (w x₀) with h | h
      · exact le_max_of_le_right (sub_nonneg.mpr h)
      · refine le_max_of_le_left (key ?_)
        have ht : Tendsto (fun z => g z - ψ z) (𝓝[frontier U] x₀) (𝓝 (g x₀ - w x₀)) := by
          have := (hg x₀ hx₀f).tendsto.sub (hψ.continuous.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := frontier U)))
          rwa [hψ0] at this
        have hev := ht.eventually_const_lt (half_lt_self (sub_pos.mpr h))
        obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.mp hev
        refine ⟨(g x₀ - w x₀) / 2, half_pos (sub_pos.mpr h), r, hr, fun z hz hzr => ?_⟩
        have : (g x₀ - w x₀) / 2 < g z - ψ z :=
          hb ⟨by rwa [Metric.mem_ball, dist_eq_norm], hz⟩
        linarith
  · rw [hwV x hx]
    exact isGLB_csInf ⟨_, boundaryExitCosts_nonempty hU hx⟩ (hbdd x hx)

/-- **Theorem E.5** (Tran, label `thm:HJ-Dirichlet`, `appendix-boundary-value.tex`,
lines 209–230): under the hypotheses of Theorem E.3, with `g` continuous on `∂U`, the Dirichlet
problem `u + H(x, Du) = 0` in `U`, `u = g` on `∂U` (in the viscosity sense of Definition E.1),
has a viscosity solution continuous on `closure U`, and every such solution `u` satisfies, for
`x ∈ U`, `u(x) = inf (∫₀^τ e^{-s} L(γ(s), -γ'(s)) ds + e^{-τ} g(γ(τ)))` over absolutely
continuous paths `γ` with `γ(0) = x` and values in `closure U`, where `τ` is the first time
`t > 0` with `γ(t) ∈ ∂U`; for a path that never reaches `∂U`, `τ = ∞` and the cost is
`∫₀^∞ e^{-s} L(γ(s), -γ'(s)) ds`. -/
theorem dirichlet_isGLB_discountedAction {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_ne : U.Nonempty)
    (hU_bdd : Bornology.IsBounded U) {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hUρ : U = {x | ρ x < 0})
    (hρ_grad : ∀ x, ρ x = 0 → gradient ρ x ≠ 0)
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      H z.1 z.2) (closure U ×ˢ univ))
    (hH_conv : ∀ x ∈ closure U, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x ∈ closure U, ∀ p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (frontier U)) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn u (closure U) ∧
      IsDirichletViscositySolution U (fun x z p => z + H x p) g u) ∧
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn u (closure U) →
      IsDirichletViscositySolution U (fun x z p => z + H x p) g u →
      ∀ x ∈ U,
        IsGLB {A | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), γ 0 = x ∧
            (∀ s, 0 ≤ s → γ s ∈ closure U) ∧
            (∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) ∧
            (({t | 0 < t ∧ γ t ∈ frontier U}.Nonempty ∧
              IntervalIntegrable
                (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s))
                volume 0 (sInf {t | 0 < t ∧ γ t ∈ frontier U}) ∧
              A = (∫ s in (0 : ℝ)..sInf {t | 0 < t ∧ γ t ∈ frontier U},
                  Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)) +
                Real.exp (-sInf {t | 0 < t ∧ γ t ∈ frontier U}) *
                  g (γ (sInf {t | 0 < t ∧ γ t ∈ frontier U}))) ∨
            ({t | 0 < t ∧ γ t ∈ frontier U} = ∅ ∧
              IntegrableOn
                (fun s => Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s))
                (Ici 0) ∧
              A = ∫ s in Ici (0 : ℝ),
                Real.exp (-s) * lagrangianOfHamiltonian H (γ s) (-deriv γ s)))}
          (u x) := by
  have hHc := hH.continuousOn
  obtain ⟨w, hwc, hw, hwU⟩ := exists_dirichlet_solution_eq_exitValue hU_ne hU_bdd hρ hUρ hρ_grad
    hHc hH_conv hH_sup hg
  refine ⟨⟨w, hwc, hw⟩, fun u hu hus x hx => ?_⟩
  have hxc := subset_closure hx
  have h1 := dirichlet_comparison hU_bdd hρ hUρ hρ_grad hHc hH_sup hg hu hwc hus.1 hw.2 x hxc
  have h2 := dirichlet_comparison hU_bdd hρ hUρ hρ_grad hHc hH_sup hg hwc hu hw.1 hus.2 x hxc
  rw [le_antisymm h1 h2]
  exact (hwU x hx).2

end PDEBase.HamiltonJacobi

end
