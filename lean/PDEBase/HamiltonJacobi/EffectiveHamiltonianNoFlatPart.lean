/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian
import PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex
import PDEBase.HamiltonJacobi.MechanicalHamiltonian

/-!
# Absence of a Flat Part Along an Unbounded Zero Curve of the Potential

This file formalizes Theorem 4.26 (`thm: H bar has no flat part`, `chapter-periodic.tex`,
statement lines 1370–1382, proof lines 1386–1406) and Definition 4.22 (lines 1238–1242) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*.

For the mechanical Hamiltonian `H(y, p) = ½‖p‖² − V(y)` with continuous `ℤⁿ`-periodic
nonnegative `V`, if `{V = 0}` contains a unit-speed `C¹` curve `ξ : [0, ∞) → ℝⁿ` satisfying
`ξ(τ_m) / τ_m → p₀ ≠ 0` along a sequence `τ_m → ∞`, then `H̄(λ p₀) > 0` for every `λ > 0`
and `H̄` has no flat part at its minimum level `0` (`interior {p | H̄(p) = 0} = ∅`).

## Proof notes

* The first conjunct follows Tran's proof directly using the time-rescaled curve `γ(s) = ξ(α s)`
  (`α = λ ‖p₀‖²`) in the value-function form of Theorem 4.16
  (`IsPeriodicCoerciveHamiltonian.tendstoUniformly_neg_cauchyValue_div`).
* The second conjunct closes a step left implicit at the end of Tran's proof: by Lemma 4.21
  (`effectiveHamiltonian_half_sq_sub`), `H̄ ≥ 0 = H̄(0)`, so `{H̄ = 0}` is a sublevel set of the
  convex even function `H̄` (Theorems 4.14 and 4.18). If `interior {H̄ = 0}` were nonempty,
  symmetry and convexity would put `0` in `interior {H̄ = 0}`
  (`Convex.combo_interior_self_mem_interior`),
  placing small positive multiples `λ p₀` in `{H̄ = 0}` and contradicting the first conjunct.
* `HasFlatPartAtMin` (`TRAN-HBAR-FLAT-PARTS`) is not yet on `main`, so the conclusion states
  `interior {p | effectiveHamiltonian hH p = 0} = ∅` directly.

## Main declarations

* `PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub_no_flat_part`
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral

open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private lemma half_sq_sub_convexOn {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have h := ((convexOn_univ_norm (E := EuclideanSpace ℝ (Fin n))).pow
    (fun x _ => norm_nonneg x) 2).2 (Set.mem_univ a) (Set.mem_univ b) hs ht hst
  simp only [Pi.pow_apply, smul_eq_mul] at h ⊢
  have hV : s * V y + t * V y = V y := by rw [← add_mul, hst, one_mul]
  nlinarith

private lemma half_sq_sub_superlinear {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Superlinear (fun p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y) := by
  rw [Superlinear, Filter.tendsto_atTop]
  intro K
  let R : ℝ := max 1 (2 * (max K 0 + |V y|))
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop R] with r hr p hp
  subst hp
  have hp1 : 1 ≤ ‖p‖ := (le_max_left _ _).trans hr
  have hp2 : 2 * (max K 0 + |V y|) ≤ ‖p‖ := (le_max_right _ _).trans hr
  have hp_pos : 0 < ‖p‖ := by linarith
  have hVy : V y ≤ |V y| := le_abs_self (V y)
  have hVy_mul : |V y| ≤ |V y| * ‖p‖ := le_mul_of_one_le_right (abs_nonneg _) hp1
  have hK_le : K * ‖p‖ ≤ max K 0 * ‖p‖ :=
    mul_le_mul_of_nonneg_right (le_max_left K 0) hp_pos.le
  have hhalf_sq : max K 0 * ‖p‖ + |V y| * ‖p‖ ≤ 1 / 2 * ‖p‖ ^ 2 := by
    nlinarith [norm_nonneg p]
  rw [le_div_iff₀ hp_pos]
  linarith

private lemma half_sq_sub_lagrangian {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (z v : EuclideanSpace ℝ (Fin n)) :
    lagrangianOfHamiltonian (fun y p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y) z v =
      1 / 2 * ‖v‖ ^ 2 + V z := by
  have heq : (fun y p : EuclideanSpace ℝ (Fin n) => (1 / 2 : ℝ) * ‖p‖ ^ 2 - V y) =
      fun y p => (1 / 2 : ℝ) * ‖p‖ ^ 2 + (-V y) := by
    funext y p
    ring
  rw [heq, lagrangianOfHamiltonian_mechanical (fun y => -V y) z v]
  ring

/-- **Theorem 4.26** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
label `thm: H bar has no flat part`, `chapter-periodic.tex`, statement lines 1370–1382, proof lines
1386–1406; Definition 4.22, lines 1238–1242):

Let `H(y, p) = ½‖p‖² − V(y)` satisfy `IsPeriodicCoerciveHamiltonian` with continuous `V ≥ 0`.
Suppose there exists a unit-speed `C¹` curve `ξ : [0, ∞) → ℝⁿ` inside `{V = 0}` with
`ξ(τ_m) / τ_m → p₀ ≠ 0` as `τ_m → ∞`. Then `H̄(λ p₀) > 0` for all `λ > 0`, and consequently `H̄`
has no flat part at its minimum value `0` (`interior {p | H̄(p) = 0} = ∅`).

The first conjunct follows Tran's test-curve computation via Theorem 4.16; the second conjunct fills
in the convexity-and-evenness argument omitted at the end of Tran's proof, stating emptiness of the
interior directly because `HasFlatPartAtMin` is not on `main`. -/
theorem effectiveHamiltonian_half_sq_sub_no_flat_part {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : Continuous V)
    (hH : IsPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin n) => 1 / 2 * ‖p‖ ^ 2 - V y))
    (hVnn : ∀ y, 0 ≤ V y)
    {ξ ξ' : ℝ → EuclideanSpace ℝ (Fin n)}
    (hξ : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ξ (ξ' s) (Set.Ici 0) s)
    (hξ'_cont : ContinuousOn ξ' (Set.Ici 0))
    (hξ'_norm : ∀ s ∈ Set.Ici (0 : ℝ), ‖ξ' s‖ = 1)
    (hξ_zero : ∀ s ∈ Set.Ici (0 : ℝ), V (ξ s) = 0)
    {τ : ℕ → ℝ} (hτ : Filter.Tendsto τ Filter.atTop Filter.atTop)
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ≠ 0)
    (hlim : Filter.Tendsto (fun m => (τ m)⁻¹ • ξ (τ m)) Filter.atTop (nhds p₀)) :
    (∀ lam : ℝ, 0 < lam → 0 < effectiveHamiltonian hH (lam • p₀)) ∧
      interior {p | effectiveHamiltonian hH p = 0} = ∅ := by
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y p => 1 / 2 * ‖p‖ ^ 2 - V y
  have hconv : ∀ y, ConvexOn ℝ Set.univ (H y) := half_sq_sub_convexOn V
  have hsup : ∀ y, Superlinear (H y) := half_sq_sub_superlinear V
  have hray : ∀ lam : ℝ, 0 < lam → 0 < effectiveHamiltonian hH (lam • p₀) := by
    intro lam hlam
    let p : EuclideanSpace ℝ (Fin n) := lam • p₀
    let α : ℝ := lam * ‖p₀‖ ^ 2
    have hp₀_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀
    have hα : 0 < α := by dsimp only [α]; positivity
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s => ξ (α * s)
    let ω : ℝ → EuclideanSpace ℝ (Fin n) := fun s => α • ξ' (α * s)
    have hγ_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (ω s) (Set.Ici 0) s := by
      intro s hs
      have h1 := hξ (α * s) (mul_nonneg hα.le hs)
      have h2 : HasDerivWithinAt (fun r : ℝ => α * r) α (Set.Ici 0) s := by
        simpa using ((hasDerivAt_id s).const_mul α).hasDerivWithinAt
      have h3 := h1.scomp s h2 (fun r hr => mul_nonneg hα.le hr)
      simpa only [Function.comp_def, γ, ω] using h3
    have hγ_cont : ContinuousOn γ (Set.Ici 0) := fun s hs =>
      (hγ_deriv s hs).continuousWithinAt
    have hω_cont : ContinuousOn ω (Set.Ici 0) := by
      have h1 : ContinuousOn (fun r : ℝ => ξ' (α * r)) (Set.Ici 0) :=
        hξ'_cont.comp (continuous_const.mul continuous_id).continuousOn fun r hr =>
          mul_nonneg hα.le hr
      exact h1.const_smul α
    have hftc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∫ s in a..b, ω s = γ b - γ a := by
      intro a b ha hab
      have hIcc : Set.Icc a b ⊆ Set.Ici 0 := fun r hr => ha.trans hr.1
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (hγ_cont.mono hIcc)
        (fun r hr => ?_) ((hω_cont.mono hIcc).intervalIntegrable_of_Icc hab)
      exact (hγ_deriv r (ha.trans hr.1.le)).mono fun x hx => le_trans (ha.trans hr.1.le) hx.le
    have hpath_eq : ∀ {T : ℝ}, 0 ≤ T → ∀ s ∈ Set.Icc (0 : ℝ) T,
        PDEBase.Control.path (γ T) T ω s = γ s := by
      intro T _ s hs
      unfold PDEBase.Control.path
      rw [intervalIntegral.integral_symm s T, hftc hs.1 hs.2]
      abel
    let L' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z v => lagrangianOfHamiltonian H z v - inner ℝ p v
    have hL'_lb : ∀ z v, -(1 / 2 * ‖p‖ ^ 2) ≤ L' z v := fun z v => by
      dsimp only [L']
      rw [half_sq_sub_lagrangian V z v]
      have hsq : ‖v - p‖ ^ 2 = ‖v‖ ^ 2 - 2 * inner ℝ v p + ‖p‖ ^ 2 := norm_sub_sq_real v p
      have hV_nonneg : 0 ≤ V z := hVnn z
      have hnorm_nonneg : 0 ≤ ‖v - p‖ ^ 2 := sq_nonneg _
      rw [real_inner_comm] at hsq
      linarith
    have havg_bound : ∀ {T : ℝ}, 0 < T →
        inner ℝ p (T⁻¹ • (γ T - γ 0)) - 1 / 2 * α ^ 2 ≤
          -PDEBase.Control.cauchyValue L' (fun _ => 0) (γ T) T / T := by
      intro T hT
      have hω_int : IntervalIntegrable ω volume 0 T :=
        (hω_cont.mono (fun r (hr : r ∈ Set.Icc 0 T) => hr.1)).intervalIntegrable_of_Icc hT.le
      have hlin_int : IntervalIntegrable (fun s => inner ℝ p (ω s)) volume 0 T := by
        have h1 : IntervalIntegrable (fun s => (innerSL ℝ p) (ω s)) volume 0 T :=
          ⟨(innerSL ℝ p).integrable_comp hω_int.1, (innerSL ℝ p).integrable_comp hω_int.2⟩
        simpa only [innerSL_apply_apply] using h1
      have hrhs_int : IntervalIntegrable (fun s => 1 / 2 * α ^ 2 - inner ℝ p (ω s))
          volume 0 T := intervalIntegrable_const.sub hlin_int
      have hcongr_L' : EqOn (fun s => L' (PDEBase.Control.path (γ T) T ω s) (ω s))
          (fun s => 1 / 2 * α ^ 2 - inner ℝ p (ω s)) (Set.uIoc 0 T) := by
        intro s hs
        rw [Set.uIoc_of_le hT.le] at hs
        have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
        have hαs_nn : α * s ∈ Set.Ici (0 : ℝ) := mul_nonneg hα.le hs.1.le
        have hωs_norm : ‖ω s‖ = α := by
          simp only [ω, norm_smul, Real.norm_eq_abs, abs_of_pos hα, hξ'_norm _ hαs_nn, mul_one]
        dsimp only [L']
        rw [hpath_eq hT.le s hsIcc, half_sq_sub_lagrangian V (γ s) (ω s)]
        have hV0 : V (γ s) = 0 := hξ_zero _ hαs_nn
        rw [hV0, hωs_norm, add_zero]
      have hL'_int : IntervalIntegrable (fun s => L' (PDEBase.Control.path (γ T) T ω s) (ω s))
          volume 0 T := hrhs_int.congr fun s hs => (hcongr_L' hs).symm
      have hω_adm : PDEBase.Control.CauchyAdmissible L' (γ T) T ω := ⟨hω_int, hL'_int⟩
      have hle := PDEBase.Control.cauchyValue_le_action (u₀ := fun _ => (0 : ℝ)) (m₀ := (0 : ℝ))
        hL'_lb (fun _ => le_rfl) hT.le hω_adm
      have hint_eq : (∫ s in (0 : ℝ)..T, L' (PDEBase.Control.path (γ T) T ω s) (ω s)) =
          ∫ s in (0 : ℝ)..T, (1 / 2 * α ^ 2 - inner ℝ p (ω s)) :=
        intervalIntegral.integral_congr_ae (μ := volume)
          (Filter.Eventually.of_forall fun s hs => hcongr_L' hs)
      have hint_inner : (∫ s in (0 : ℝ)..T, inner ℝ p (ω s)) = inner ℝ p (γ T - γ 0) := by
        have hclm := (innerSL ℝ p).intervalIntegral_comp_comm hω_int
        have h1 : (∫ s in (0 : ℝ)..T, inner ℝ p (ω s)) =
            (innerSL ℝ p) (∫ s in (0 : ℝ)..T, ω s) := by
          simpa only [innerSL_apply_apply] using hclm
        rw [h1, hftc le_rfl hT.le, innerSL_apply_apply]
      have hact_eq : PDEBase.Control.cauchyAction L' (fun _ => 0) (γ T) T ω =
          T * (1 / 2 * α ^ 2) - inner ℝ p (γ T - γ 0) := by
        simp only [PDEBase.Control.cauchyAction, add_zero, hint_eq]
        rw [intervalIntegral.integral_sub intervalIntegrable_const hlin_int,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, hint_inner]
      have hdiv_le : -PDEBase.Control.cauchyAction L' (fun _ => 0) (γ T) T ω / T ≤
          -PDEBase.Control.cauchyValue L' (fun _ => 0) (γ T) T / T :=
        div_le_div_of_nonneg_right (neg_le_neg hle) hT.le
      have hlhs_eq : -PDEBase.Control.cauchyAction L' (fun _ => 0) (γ T) T ω / T =
          inner ℝ p (T⁻¹ • (γ T - γ 0)) - 1 / 2 * α ^ 2 := by
        rw [hact_eq, real_inner_smul_right]
        field_simp [hT.ne']
        ring
      rwa [hlhs_eq] at hdiv_le
    let Tm : ℕ → ℝ := fun m => τ m / α
    have hTm_top : Filter.Tendsto Tm Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hα hτ
    have hlhs_tend : Filter.Tendsto
        (fun m => inner ℝ p ((Tm m)⁻¹ • (γ (Tm m) - γ 0)) - 1 / 2 * α ^ 2)
        Filter.atTop (nhds (inner ℝ p (α • p₀ - 0) - 1 / 2 * α ^ 2)) := by
      have hinv : Filter.Tendsto (fun m => (τ m)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hτ
      have hterm1 : Filter.Tendsto (fun m => α • ((τ m)⁻¹ • ξ (τ m))) Filter.atTop
          (nhds (α • p₀)) := tendsto_const_nhds.smul hlim
      have hterm2 : Filter.Tendsto (fun m => (α * (τ m)⁻¹) • ξ 0) Filter.atTop
          (nhds ((α * 0) • ξ 0)) :=
        ((tendsto_const_nhds.mul hinv).smul tendsto_const_nhds)
      have hdiff : Filter.Tendsto
          (fun m => α • ((τ m)⁻¹ • ξ (τ m)) - (α * (τ m)⁻¹) • ξ 0)
          Filter.atTop (nhds (α • p₀ - 0)) := by
        simpa only [mul_zero, zero_smul] using hterm1.sub hterm2
      have hvec_eq : (fun m => (Tm m)⁻¹ • (γ (Tm m) - γ 0)) =ᶠ[Filter.atTop]
          fun m => α • ((τ m)⁻¹ • ξ (τ m)) - (α * (τ m)⁻¹) • ξ 0 := by
        filter_upwards with m
        have hαTm : α * Tm m = τ m := mul_div_cancel₀ (τ m) hα.ne'
        have hinv_Tm : (Tm m)⁻¹ = α * (τ m)⁻¹ := by
          dsimp only [Tm]
          rw [inv_div, div_eq_mul_inv]
        dsimp only [γ]
        rw [hαTm, hinv_Tm, mul_zero, smul_sub, smul_smul]
      have hdiff' := hdiff.congr' hvec_eq.symm
      exact (((innerSL ℝ p).continuous.tendsto _).comp hdiff').sub tendsto_const_nhds
    have hlim_val : inner ℝ p (α • p₀ - 0) - 1 / 2 * α ^ 2 = 1 / 2 * α ^ 2 := by
      dsimp only [p]
      rw [sub_zero, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp only [α]
      ring
    rw [hlim_val] at hlhs_tend
    have hrhs_tend : Filter.Tendsto
        (fun m => -PDEBase.Control.cauchyValue L' (fun _ => 0) (γ (Tm m)) (Tm m) / Tm m)
        Filter.atTop (nhds (effectiveHamiltonian hH p)) := by
      have htend := hH.tendstoUniformly_neg_cauchyValue_div hconv hsup p
      rw [Metric.tendstoUniformly_iff] at htend
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hTm_top.eventually (htend ε hε))
      refine ⟨N, fun m hm => ?_⟩
      rw [dist_comm]
      exact hN m hm (γ (Tm m))
    have hev_le :
        (fun m => inner ℝ p ((Tm m)⁻¹ • (γ (Tm m) - γ 0)) - 1 / 2 * α ^ 2) ≤ᶠ[Filter.atTop]
        fun m => -PDEBase.Control.cauchyValue L' (fun _ => 0) (γ (Tm m)) (Tm m) / Tm m := by
      filter_upwards [Filter.Tendsto.eventually_gt_atTop hTm_top 0] with m hm
      exact havg_bound hm
    have hfinal : 1 / 2 * α ^ 2 ≤ effectiveHamiltonian hH p :=
      le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hev_le
    have hpos : 0 < 1 / 2 * α ^ 2 := by positivity
    exact lt_of_lt_of_le hpos hfinal
  refine ⟨hray, ?_⟩
  let Z : Set (EuclideanSpace ℝ (Fin n)) := {p | effectiveHamiltonian hH p = 0}
  have hZ0 : ∀ p, 0 ≤ effectiveHamiltonian hH p :=
    (effectiveHamiltonian_half_sq_sub hV hH hVnn (hξ_zero 0 (by simp))).2
  have hZ_conv : Convex ℝ Z := by
    intro p hp q hq a b ha hb hab
    have hc := (hH.convexOn_effectiveHamiltonian hconv).2 (Set.mem_univ p) (Set.mem_univ q) ha hb
      hab
    change effectiveHamiltonian hH p = 0 at hp
    change effectiveHamiltonian hH q = 0 at hq
    simp only [hp, hq, smul_eq_mul, mul_zero, add_zero] at hc
    exact le_antisymm hc (hZ0 _)
  have hZ_neg : ∀ q ∈ Z, -q ∈ Z := by
    intro q hq
    have heven : ∀ y p : EuclideanSpace ℝ (Fin n), H y (-p) = H y p := fun y p => by
      simp [H, norm_neg]
    change effectiveHamiltonian hH (-q) = 0
    rw [hH.effectiveHamiltonian_neg hconv heven q]
    exact hq
  rw [Set.eq_empty_iff_forall_notMem]
  intro q hq_int
  have hqZ : q ∈ Z := interior_subset hq_int
  have hnegqZ : -q ∈ Z := hZ_neg q hqZ
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Z := by
    have hmem := hZ_conv.combo_interior_self_mem_interior hq_int hnegqZ
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (-q) = 0 := by
      rw [smul_neg, ← sub_eq_add_neg, sub_self]
    rwa [hzero] at hmem
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  have hp₀_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀
  let lam : ℝ := ε / (2 * ‖p₀‖)
  have hlam_pos : 0 < lam := by positivity
  have hball : lam • p₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
    dsimp only [lam]
    have hsimp : ε / (2 * ‖p₀‖) * ‖p₀‖ = ε / 2 := by
      field_simp [hp₀_pos.ne']
    rw [hsimp]
    linarith
  have hzero : effectiveHamiltonian hH (lam • p₀) = 0 := hε_ball hball
  exact (hray lam hlam_pos).ne' hzero

end PDEBase.HamiltonJacobi

end
