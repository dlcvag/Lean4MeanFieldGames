/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.AlmostPeriodicHamiltonian
import PDEBase.HamiltonJacobi.PerronStaticUnique
import PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell
import AnalysisBase.Convex.SupergradientOperations
import PDEBase.HamiltonJacobi.DiscountedCellTools

/-!
# Almost periodic discounted problems and Proposition 5.5

This file sets up the standing assumptions of Chapter 5 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-almostperiodic.tex`), lines
105–113 (`H AP periodic` and `H AP coercive`), verifies them for Example 5.4 (lines 115–123),
establishes the uniform-in-`λ` bounds and translation stability for the discounted equation
`λ v + H(y, p + Dv) = 0` in `ℝⁿ`, and proves Proposition 5.5 (`pro: AP osc`, lines 167–229):
`λ sup_y |v^λ(y) - v^λ(0)| → 0` as `λ → 0⁺`.

Notice that in Proposition 5.5 we restrict the Cauchy subsequence extraction of translates to the
single fixed radius `R = ‖p‖ + K + 1` fixed by coercivity, and assume only continuity and
boundedness of `v^λ` (a harmless generalization of `BUC`), following the book's contradiction proof
step by step.

## Main declarations

* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian` (in
  `PDEBase.Spec.HamiltonJacobi.AlmostPeriodicCell`)
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.exists_bound`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.uniformContinuousOn_ball`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.isCoerciveStaticHamiltonian_scaled`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.exists_subseq_translate_close`
* `PDEBase.HamiltonJacobi.example_quasiperiodic_isAlmostPeriodicCoerciveHamiltonian`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.exists_discounted_bounds`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.exists_discounted_solution`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.discounted_translate_bound`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.discounted_osc_small`
* `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.tendsto_discounted_osc`
-/

set_option autoImplicit false

open Set Filter Topology Metric BoundedContinuousFunction
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Convex (isSubgradient_sub_const isSubgradient_translate isSupergradient_sub_const
  isSupergradient_translate norm_le_of_isSubgradient_lipschitz norm_le_of_isSupergradient_lipschitz)

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Standing assumptions of Chapter 5 and supporting bridges -/

/-- **Boundedness on vertical strips** (`chapter-almostperiodic.tex`, lines 95–102): for every `R`,
`H` is bounded on `ℝⁿ × closedBall 0 R`. Derived from the `BoundedContinuousFunction` witness of
`IsAlmostPeriodicInSpace` at radius `max R 1 > 0`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.exists_bound {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (R : ℝ) :
    ∃ B : ℝ, ∀ y q : EuclideanSpace ℝ (Fin n), ‖q‖ ≤ R → |H y q| ≤ B := by
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right R 1)
  obtain ⟨h, hh_eq, -, -⟩ := hH.almostPeriodic R₀ hR₀
  refine ⟨‖h‖, fun y q hq => ?_⟩
  have hq' : q ∈ Metric.closedBall (0 : Eu n) R₀ := by
    rw [mem_closedBall_zero_iff]
    exact hq.trans (le_max_left R 1)
  rw [← hh_eq y ⟨q, hq'⟩]
  simpa [Real.norm_eq_abs] using h.norm_coe_le_norm (y, ⟨q, hq'⟩)

/-- **Uniform continuity on strips** (`chapter-almostperiodic.tex`, lines 95–102): for every `R`,
`Function.uncurry H` is uniformly continuous on `ℝⁿ × B(0, R)`, matching the `uc_ball` hypothesis
of `staticViscosity_comparison_of_lipschitz_left`/`_right`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.uniformContinuousOn_ball {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (R : ℝ) :
    UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right R 1)
  obtain ⟨h, hh_eq, huc, -⟩ := hH.almostPeriodic R₀ hR₀
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨y₁, q₁⟩ ⟨-, hq₁⟩ ⟨y₂, q₂⟩ ⟨-, hq₂⟩ hd
  have hq₁' : q₁ ∈ Metric.closedBall (0 : Eu n) R₀ := by
    rw [mem_closedBall_zero_iff]
    rw [mem_ball_zero_iff] at hq₁
    exact hq₁.le.trans (le_max_left R 1)
  have hq₂' : q₂ ∈ Metric.closedBall (0 : Eu n) R₀ := by
    rw [mem_closedBall_zero_iff]
    rw [mem_ball_zero_iff] at hq₂
    exact hq₂.le.trans (le_max_left R 1)
  have hdist : dist (y₁, (⟨q₁, hq₁'⟩ : Metric.closedBall (0 : Eu n) R₀))
      (y₂, (⟨q₂, hq₂'⟩ : Metric.closedBall (0 : Eu n) R₀)) < δ := by
    simpa only [Prod.dist_eq, Subtype.dist_eq] using hd
  have := hδ_uc hdist
  simpa only [Function.uncurry_apply_pair, hh_eq] using this

/-- **Scaled coercive static Hamiltonian** (`chapter-almostperiodic.tex`, lines 161–163): for any
`p` and `λ > 0`, `G(y, q) = H(y, p + q) / λ` satisfies `IsCoerciveStaticHamiltonian`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.isCoerciveStaticHamiltonian_scaled {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 < lam) :
    IsCoerciveStaticHamiltonian (fun y q => H y (p + q) / lam) where
  bdd_ball R _ := by
    obtain ⟨B, hB⟩ := hH.exists_bound (‖p‖ + R)
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B / lam, ?_⟩
    rintro _ ⟨⟨y, q⟩, ⟨-, hq⟩, rfl⟩
    rw [mem_ball_zero_iff] at hq
    have h1 : ‖p + q‖ ≤ ‖p‖ + R := (norm_add_le p q).trans (by linarith)
    have h2 := hB y (p + q) h1
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs]
    rw [abs_div, abs_of_pos hlam]
    exact div_le_div_of_nonneg_right h2 hlam.le
  uc_ball R _ := by
    have hshift : UniformContinuous (fun z : Eu n × Eu n => (z.1, p + z.2)) :=
      uniformContinuous_fst.prodMk (uniformContinuous_const.add uniformContinuous_snd)
    have hcomp : UniformContinuousOn (fun z : Eu n × Eu n => H z.1 (p + z.2))
        (Set.univ ×ˢ Metric.ball (0 : Eu n) R) := by
      refine (hH.uniformContinuousOn_ball (R + ‖p‖)).comp hshift.uniformContinuousOn ?_
      rintro ⟨y, q⟩ ⟨-, hq⟩
      refine ⟨trivial, ?_⟩
      rw [mem_ball_zero_iff] at hq ⊢
      have := norm_add_le p q
      simp only at hq ⊢
      linarith
    have haff : UniformContinuous (fun t : ℝ => t / lam) :=
      (LipschitzWith.of_dist_le_mul (K := (lam⁻¹).toNNReal) fun a b => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hlam.le)]
        have : a / lam - b / lam = (a - b) * lam⁻¹ := by ring
        rw [this, abs_mul, abs_of_pos (inv_pos.mpr hlam)]
        exact le_of_eq (mul_comm _ _)).uniformContinuous
    exact haff.comp_uniformContinuousOn hcomp
  coercive := by
    rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨R, hR⟩ := hH.coercive (b * lam)
    have hb : Bornology.IsBounded {q : Eu n | R + ‖p‖ ≤ ‖q‖}ᶜ :=
      (Metric.isBounded_closedBall (x := (0 : Eu n)) (r := R + ‖p‖)).subset fun q hq => by
        simp only [mem_compl_iff, Set.mem_ofPred_eq, not_le] at hq
        rw [mem_closedBall_zero_iff]
        exact hq.le
    filter_upwards [Bornology.isBounded_compl_iff.mp hb] with q hq
    refine le_ciInf fun y => ?_
    have h3 : ‖q‖ ≤ ‖p + q‖ + ‖p‖ := by
      have := norm_sub_le (p + q) p
      simpa using this
    have hq' : R + ‖p‖ ≤ ‖q‖ := hq
    have h4 := hR y (p + q) (by linarith)
    exact (le_div_iff₀ hlam).mpr h4

/-- **Sequential compactness of space translates at a fixed radius**
(`chapter-almostperiodic.tex`, lines 184–185 and 196–198): for any `R > 0` and any sequence
`z : ℕ → ℝⁿ`, there is a strictly increasing subsequence `φ` along which `y, q ↦ H (y + z (φ j)) q`
is uniformly Cauchy on `ℝⁿ × closedBall 0 R`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.exists_subseq_translate_close {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) {R : ℝ} (hR : 0 < R)
    (z : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
      ∀ y q : EuclideanSpace ℝ (Fin n), ‖q‖ ≤ R →
        |H (y + z (φ j)) q - H (y + z (φ k)) q| ≤ ε := by
  obtain ⟨h, hh_eq, -, hcomp⟩ := hH.almostPeriodic R hR
  let f : ℕ → ((Eu n × Metric.closedBall (0 : Eu n) R) →ᵇ ℝ) :=
    fun j => translateInSpace h (z j)
  have hmem : ∀ j, f j ∈ closure (Set.range (translateInSpace h)) :=
    fun j => subset_closure ⟨z j, rfl⟩
  obtain ⟨g, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨N, fun j k hj hk y q hq => ?_⟩
  have hqR : q ∈ Metric.closedBall (0 : Eu n) R := mem_closedBall_zero_iff.mpr hq
  let pt : Eu n × Metric.closedBall (0 : Eu n) R := (y, ⟨q, hqR⟩)
  have hj1 : dist (f (φ j) pt) (g pt) < ε / 2 :=
    (BoundedContinuousFunction.dist_coe_le_dist pt).trans_lt (hN j hj)
  have hk1 : dist (g pt) (f (φ k) pt) < ε / 2 := by
    rw [dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist pt).trans_lt (hN k hk)
  have htri : dist (f (φ j) pt) (f (φ k) pt) < ε := by
    calc dist (f (φ j) pt) (f (φ k) pt)
        ≤ dist (f (φ j) pt) (g pt) + dist (g pt) (f (φ k) pt) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hj1 hk1
      _ = ε := add_halves ε
  have hfj : f (φ j) pt = H (y + z (φ j)) q := by
    dsimp only [f, pt]
    rw [translateInSpace]
    exact hh_eq (y + z (φ j)) ⟨q, hqR⟩
  have hfk : f (φ k) pt = H (y + z (φ k)) q := by
    dsimp only [f, pt]
    rw [translateInSpace]
    exact hh_eq (y + z (φ k)) ⟨q, hqR⟩
  rw [← hfj, ← hfk, ← Real.dist_eq]
  exact htri.le

/-- **Example 5.4 satisfies the standing assumptions of Chapter 5** (Tran,
`chapter-almostperiodic.tex`, lines 115–123): in dimension `1`,
`H(y, p) = ‖p‖ - (2 - cos y - cos(√2 y))` is almost periodic in space and uniformly coercive. -/
theorem example_quasiperiodic_isAlmostPeriodicCoerciveHamiltonian :
    IsAlmostPeriodicCoerciveHamiltonian
      (fun y p : EuclideanSpace ℝ (Fin 1) =>
        ‖p‖ - (2 - Real.cos (y 0) - Real.cos (Real.sqrt 2 * y 0))) where
  almostPeriodic := example_quasiperiodic_isAlmostPeriodicInSpace
  coercive M := by
    refine ⟨M + 4, fun y p hp => ?_⟩
    have hc1 : -1 ≤ Real.cos (y 0) := (abs_le.mp (Real.abs_cos_le_one _)).1
    have hc2 : -1 ≤ Real.cos (Real.sqrt 2 * y 0) := (abs_le.mp (Real.abs_cos_le_one _)).1
    linarith

/-! ### Scaling and comparison for the discounted problem -/

private lemma solution_scale_iff {n : ℕ} {H : Eu n → Eu n → ℝ} (p : Eu n) {lam : ℝ}
    (hlam : 0 < lam) (v : Eu n → ℝ) :
    IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v ↔
      IsStaticViscositySolution Set.univ (fun y r q => r + H y (p + q) / lam) v := by
  have e : ∀ r h : ℝ, lam * r + h = lam * (r + h / lam) := fun r h => by field_simp
  have h1 : ∀ t : ℝ, lam * t ≤ 0 ↔ t ≤ 0 := fun t => by
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have := mul_pos hlam hc
      linarith
    · intro h
      nlinarith
  have h2 : ∀ t : ℝ, 0 ≤ lam * t ↔ 0 ≤ t := fun t => by
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have := mul_neg_of_pos_of_neg hlam hc
      linarith
    · intro h
      nlinarith
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨fun y hy q hq => ?_, fun y hy q hq => ?_⟩
    · have := hs y hy q hq
      simp only [e, h1] at this
      exact this
    · have := hp y hy q hq
      simp only [e, h2] at this
      exact this
  · rintro ⟨hs, hp⟩
    refine ⟨fun y hy q hq => ?_, fun y hy q hq => ?_⟩
    · have := hs y hy q hq
      change lam * _ + _ ≤ 0
      rw [e, h1]
      exact this
    · have := hp y hy q hq
      change 0 ≤ lam * _ + _
      rw [e, h2]
      exact this

private theorem almostPeriodic_discounted_comparison {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : Eu n) {lam : ℝ} (hlam : 0 < lam)
    {u v : Eu n → ℝ} {L : ℝ≥0}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_cont : Continuous u)
    (hv_bdd : Bornology.IsBounded (Set.range v)) (hv_lip : LipschitzWith L v)
    (hu : IsStaticViscositySubsolution Set.univ (fun y r q => lam * r + H y (p + q)) u)
    (hv : IsStaticViscositySupersolution Set.univ (fun y r q => lam * r + H y (p + q)) v) :
    ∀ x, u x ≤ v x := by
  have hG_uc := (hH.isCoerciveStaticHamiltonian_scaled p hlam).uc_ball
  refine staticViscosity_comparison_of_lipschitz_right (H := fun y q => H y (p + q) / lam)
    hG_uc hu_bdd hu_cont hv_bdd hv_lip ?_ ?_
  · intro y _ q hq
    exact (mul_add_le_zero_iff hlam _ _).mp (hu y trivial q hq)
  · intro y _ q hq
    exact (zero_le_mul_add_iff hlam _ _).mp (hv y trivial q hq)

/-! ### Uniform-in-`λ` bounds and existence for the discounted problem -/

/-- **Uniform-in-`λ` bounds for discounted solutions** (`chapter-almostperiodic.tex`, lines
187–194): for fixed `p`, there exist `C : ℝ` and `K : ℝ≥0` independent of `λ > 0` such that
every bounded continuous viscosity solution `v` of `λ v + H(y, p + Dv) = 0` in `ℝⁿ` satisfies
`|λ v y| ≤ C` everywhere and `LipschitzWith K v`. Proved by comparing with the constant sub- and
supersolutions `∓ C / λ` and then using coercivity of `H`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.exists_discounted_bounds {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ (C : ℝ) (K : ℝ≥0), ∀ lam : ℝ, 0 < lam → ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous v → Bornology.IsBounded (Set.range v) →
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v →
      (∀ y, |lam * v y| ≤ C) ∧ LipschitzWith K v := by
  obtain ⟨C, hC⟩ := hH.exists_bound ‖p‖
  have hCp : ∀ y : Eu n, |H y p| ≤ C := fun y => hC y p le_rfl
  obtain ⟨R, hR⟩ := hH.coercive (C + 1)
  refine ⟨C, (R + ‖p‖).toNNReal, fun lam hlam v hvc hvb hvs => ?_⟩
  have hG_uc := (hH.isCoerciveStaticHamiltonian_scaled p hlam).uc_ball
  have hvs' := (solution_scale_iff (H := H) p hlam v).mp hvs
  have hgrad0 : ∀ c : ℝ, ∀ y : Eu n, gradient (fun _ : Eu n => c) y = 0 := fun c y => by
    simp [gradient, fderiv_const_apply]
  have hsub_c : IsStaticViscositySubsolution Set.univ
      (fun y r q => r + H y (p + q) / lam) (fun _ => -(C / lam)) := by
    refine isStaticViscositySubsolution_of_contDiffOn isOpen_univ contDiffOn_const fun y _ => ?_
    rw [hgrad0, add_zero]
    have h1 := (abs_le.mp (hCp y)).2
    have h2 : H y p / lam ≤ C / lam := div_le_div_of_nonneg_right h1 hlam.le
    linarith
  have hsup_c : IsStaticViscositySupersolution Set.univ
      (fun y r q => r + H y (p + q) / lam) (fun _ => C / lam) := by
    refine isStaticViscositySupersolution_of_contDiffOn isOpen_univ contDiffOn_const fun y _ => ?_
    rw [hgrad0, add_zero]
    have h1 := (abs_le.mp (hCp y)).1
    have h2 : -(C / lam) ≤ H y p / lam := by
      have : -(C / lam) = (-C) / lam := by ring
      rw [this]
      exact div_le_div_of_nonneg_right h1 hlam.le
    linarith
  have hbdd_const : ∀ c : ℝ, Bornology.IsBounded (Set.range (fun _ : Eu n => c)) := fun c =>
    (Metric.isBounded_closedBall (x := c) (r := 0)).subset
      (by rintro _ ⟨_, rfl⟩; exact mem_closedBall_self le_rfl)
  have hlow := staticViscosity_comparison_of_lipschitz_left (H := fun y q => H y (p + q) / lam)
    hG_uc (hbdd_const _) (LipschitzWith.const _) hvb hvc hsub_c hvs'.2
  have hup := staticViscosity_comparison_of_lipschitz_right (H := fun y q => H y (p + q) / lam)
    hG_uc hvb hvc (hbdd_const _) (LipschitzWith.const _) hvs'.1 hsup_c
  have hcl : lam * (C / lam) = C := by field_simp
  have hbound : ∀ y, |lam * v y| ≤ C := fun y => by
    have hl := mul_le_mul_of_nonneg_left (hlow y) hlam.le
    have hu := mul_le_mul_of_nonneg_left (hup y) hlam.le
    have hnl : lam * -(C / lam) = -C := by field_simp
    rw [abs_le]
    constructor <;> linarith
  refine ⟨hbound, AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le hvc
    fun y q hq => ?_⟩
  have h1 : lam * v y + H y (p + q) ≤ 0 := hvs.1.le_zero trivial hq
  have h2 : H y (p + q) ≤ C := by
    have := (abs_le.mp (hbound y)).1
    linarith
  have h3 : ‖p + q‖ < R := by
    by_contra hnot
    have := hR y (p + q) (not_lt.mp hnot)
    linarith
  have h4 : ‖q‖ ≤ ‖p + q‖ + ‖p‖ := by
    have := norm_sub_le (p + q) p
    simpa using this
  exact h4.trans ((by linarith : ‖p + q‖ + ‖p‖ ≤ R + ‖p‖).trans (Real.le_coe_toNNReal _))

/-- **Existence for the discounted problem with uniform-in-`λ` constants**
(`chapter-almostperiodic.tex`, lines 160–163 and 187–194): for fixed `p`, there exist `C : ℝ` and
`K : ℝ≥0` such that for every `λ > 0`, `λ v + H(y, p + Dv) = 0` has a bounded `K`-Lipschitz
viscosity solution `v` in `ℝⁿ` satisfying `|λ v y| ≤ C`. Proved via Theorem 1.30
(`exists_lipschitz_staticViscositySolution_perron`) on the scaled Hamiltonian and
`exists_discounted_bounds`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.exists_discounted_solution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ (C : ℝ) (K : ℝ≥0), ∀ lam : ℝ, 0 < lam → ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous v ∧ Bornology.IsBounded (Set.range v) ∧ LipschitzWith K v ∧
      (∀ y, |lam * v y| ≤ C) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v := by
  obtain ⟨C, K, hbounds⟩ := hH.exists_discounted_bounds p
  refine ⟨C, K, fun lam hlam => ?_⟩
  have hG := hH.isCoerciveStaticHamiltonian_scaled p hlam
  obtain ⟨K₁, -, hbdd, hlip, hsol⟩ := exists_lipschitz_staticViscositySolution_perron hG
  let v : Eu n → ℝ :=
    perronStaticSupremum (fun y q => H y (p + q) / lam)
      (⨆ y : Eu n, |H y (p + 0) / lam|) K₁
  have hvb : Bornology.IsBounded (Set.range v) := by
    refine (Metric.isBounded_Icc (-(⨆ y : Eu n, |H y (p + 0) / lam|))
      (⨆ y : Eu n, |H y (p + 0) / lam|)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact hbdd x
  have hvs : IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v :=
    (solution_scale_iff (H := H) p hlam v).mpr hsol
  obtain ⟨hb_unif, hlip_unif⟩ := hbounds lam hlam v hlip.continuous hvb hvs
  exact ⟨v, hlip.continuous, hvb, hlip_unif, hb_unif, hvs⟩

/-! ### Translation stability and Proposition 5.5 -/

/-- **Approximate translation stability for discounted solutions**
(`chapter-almostperiodic.tex`, lines 199–220): if `v` is a bounded `K`-Lipschitz solution of
`λ v + H(y, p + Dv) = 0` and `|H(y + s, q) - H(y, q)| ≤ η` for all `y` and `‖q‖ ≤ ‖p‖ + K`,
then `λ |v(y + s) - v(y)| ≤ η` everywhere. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.discounted_translate_bound {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 < lam) {K : ℝ≥0} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_bdd : Bornology.IsBounded (Set.range v)) (hv_lip : LipschitzWith K v)
    (hv_sol : IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v)
    {η : ℝ} (hη : 0 ≤ η) (s : EuclideanSpace ℝ (Fin n))
    (hclose : ∀ y q : EuclideanSpace ℝ (Fin n), ‖q‖ ≤ ‖p‖ + (K : ℝ) →
      |H (y + s) q - H y q| ≤ η) :
    ∀ y : EuclideanSpace ℝ (Fin n), lam * |v (y + s) - v y| ≤ η := by
  have _ := hη
  let w : Eu n → ℝ := fun z => v (z + s)
  have hw_lip : LipschitzWith K w := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [w, dist_add_right] using hv_lip.dist_le_mul (x + s) (y + s)
  have hw_cont : Continuous w := hw_lip.continuous
  have hw_bdd : Bornology.IsBounded (Set.range w) :=
    hv_bdd.subset (by rintro _ ⟨y, rfl⟩; exact ⟨y + s, rfl⟩)
  have hcl : lam * (η / lam) = η := by field_simp
  have hw_sub : IsStaticViscositySubsolution Set.univ (fun y r q => lam * r + H y (p + q))
      (fun z => w z - η / lam) := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro y _ q hq
    have hq_w := (isSupergradient_sub_const w (η / lam) y q).mp hq
    have hq_v := (isSupergradient_translate v s y q).mp hq_w
    have hqK : ‖q‖ ≤ K := norm_le_of_isSupergradient_lipschitz hw_lip hq_w
    have hq_norm : ‖p + q‖ ≤ ‖p‖ + (K : ℝ) := by linarith [norm_add_le p q]
    have hH_close : H y (p + q) - H (y + s) (p + q) ≤ η :=
      by linarith [(abs_le.mp (hclose y (p + q) hq_norm)).1]
    have hsol_v : lam * v (y + s) + H (y + s) (p + q) ≤ 0 := hv_sol.1.le_zero trivial hq_v
    change lam * (v (y + s) - η / lam) + H y (p + q) ≤ 0
    nlinarith
  have hw_sup : IsStaticViscositySupersolution Set.univ (fun y r q => lam * r + H y (p + q))
      (fun z => w z - -(η / lam)) := by
    rw [isStaticViscositySupersolution_iff_of_isOpen isOpen_univ]
    intro y _ q hq
    have hq_w := (isSubgradient_sub_const w (-(η / lam)) y q).mp hq
    have hq_v := (isSubgradient_translate v s y q).mp hq_w
    have hqK : ‖q‖ ≤ K := norm_le_of_isSubgradient_lipschitz hw_lip hq_w
    have hq_norm : ‖p + q‖ ≤ ‖p‖ + (K : ℝ) := by linarith [norm_add_le p q]
    have hH_close : H (y + s) (p + q) - H y (p + q) ≤ η :=
      (abs_le.mp (hclose y (p + q) hq_norm)).2
    have hsol_v : 0 ≤ lam * v (y + s) + H (y + s) (p + q) := hv_sol.2.nonneg trivial hq_v
    change 0 ≤ lam * (v (y + s) - -(η / lam)) + H y (p + q)
    nlinarith
  intro y
  have hlow := almostPeriodic_discounted_comparison hH p hlam (isBounded_range_sub_const hw_bdd _)
    (hw_cont.sub continuous_const) hv_bdd hv_lip hw_sub hv_sol.2 y
  have hup := almostPeriodic_discounted_comparison hH p hlam hv_bdd hv_lip.continuous
    (isBounded_range_sub_const hw_bdd _) (lipschitzWith_sub_const hw_lip _) hv_sol.1 hw_sup y
  have hl1 : lam * (v (y + s) - η / lam) ≤ lam * v y := mul_le_mul_of_nonneg_left hlow hlam.le
  have hl2 : lam * v y ≤ lam * (v (y + s) - -(η / lam)) := mul_le_mul_of_nonneg_left hup hlam.le
  rw [← abs_of_pos hlam, ← abs_mul, abs_le]
  constructor <;> nlinarith

/-- **Proposition 5.5, pointwise form** (Tran, `pro: AP osc`, `chapter-almostperiodic.tex`,
statement lines 167–175, proof lines 178–229): for any family `v lam` (`λ > 0`) of bounded
continuous viscosity solutions of `λ w + H(y, p + Dw) = 0`, `λ |v lam y - v lam 0|` vanishes
uniformly in `y` as `λ → 0⁺`. Only continuity and boundedness of `v lam` are assumed (generalizing
the book's `BUC`), and the Cauchy subsequence of translates is extracted at the single radius
`R = ‖p‖ + K + 1` needed by the proof. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.discounted_osc_small {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ lam : ℝ, 0 < lam →
      Continuous (v lam) ∧ Bornology.IsBounded (Set.range (v lam)) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) (v lam)) :
    ∀ ε > 0, ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) lam₀, ∀ y : EuclideanSpace ℝ (Fin n),
      lam * |v lam y - v lam 0| ≤ ε := by
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hbad⟩ := hcon
  choose lam hlam_mem y hy_bad using fun j : ℕ => hbad (1 / ((j : ℝ) + 1)) (by positivity)
  have hlam_pos : ∀ j, 0 < lam j := fun j => (hlam_mem j).1
  have hlam_lt : ∀ j, lam j < 1 / ((j : ℝ) + 1) := fun j => (hlam_mem j).2
  have hlam_tend : Tendsto lam atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun j => (hlam_pos j).le)
      (Eventually.of_forall fun j => (hlam_lt j).le)
  obtain ⟨C, K, hbounds⟩ := hH.exists_discounted_bounds p
  let R : ℝ := ‖p‖ + (K : ℝ) + 1
  have hR : 0 < R := by positivity
  obtain ⟨φ, hφ, hsub⟩ := hH.exists_subseq_translate_close hR y
  obtain ⟨N, hN⟩ := hsub (δ / 4) (by linarith)
  have hlamφ : Tendsto (fun j => lam (φ j)) atTop (𝓝 0) := hlam_tend.comp hφ.tendsto_atTop
  have hterm : Tendsto (fun j => lam (φ j) * ((K : ℝ) * ‖y (φ N)‖)) atTop (𝓝 0) := by
    simpa using hlamφ.mul_const ((K : ℝ) * ‖y (φ N)‖)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hterm (δ / 4) (by linarith)
  let j : ℕ := max N M
  have hjN : N ≤ j := le_max_left N M
  have hjM : M ≤ j := le_max_right N M
  have hlamj_pos : 0 < lam (φ j) := hlam_pos (φ j)
  obtain ⟨hvc, hvb, hvs⟩ := hv (lam (φ j)) hlamj_pos
  obtain ⟨-, hvl⟩ := hbounds (lam (φ j)) hlamj_pos (v (lam (φ j))) hvc hvb hvs
  let s : Eu n := y (φ j) - y (φ N)
  have hclose : ∀ y' q : Eu n, ‖q‖ ≤ ‖p‖ + (K : ℝ) → |H (y' + s) q - H y' q| ≤ δ / 4 := by
    intro y' q hq
    have hqR : ‖q‖ ≤ R := by dsimp only [R]; linarith
    have he1 : y' + s = (y' - y (φ N)) + y (φ j) := by dsimp only [s]; abel
    have he2 : y' = (y' - y (φ N)) + y (φ N) := by abel
    rw [he1]
    nth_rw 2 [he2]
    exact hN j N hjN le_rfl (y' - y (φ N)) q hqR
  have htrans := hH.discounted_translate_bound p hlamj_pos hvb hvl hvs
    (by linarith : 0 ≤ δ / 4) s hclose (y (φ N))
  have hsum : y (φ N) + s = y (φ j) := by dsimp only [s]; abel
  rw [hsum] at htrans
  have hlip_y : |v (lam (φ j)) (y (φ N)) - v (lam (φ j)) 0| ≤ (K : ℝ) * ‖y (φ N)‖ := by
    have := hvl.dist_le_mul (y (φ N)) 0
    simpa [Real.dist_eq, dist_zero_right] using this
  have hmul_lip : lam (φ j) * |v (lam (φ j)) (y (φ N)) - v (lam (φ j)) 0| ≤
      lam (φ j) * ((K : ℝ) * ‖y (φ N)‖) :=
    mul_le_mul_of_nonneg_left hlip_y hlamj_pos.le
  have hsmall : lam (φ j) * ((K : ℝ) * ‖y (φ N)‖) < δ / 4 := by
    have := hM j hjM
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have htri : |v (lam (φ j)) (y (φ j)) - v (lam (φ j)) 0| ≤
      |v (lam (φ j)) (y (φ j)) - v (lam (φ j)) (y (φ N))| +
      |v (lam (φ j)) (y (φ N)) - v (lam (φ j)) 0| := abs_sub_le _ _ _
  have htot : lam (φ j) * |v (lam (φ j)) (y (φ j)) - v (lam (φ j)) 0| < δ / 2 := by
    have := mul_le_mul_of_nonneg_left htri hlamj_pos.le
    linarith [hy_bad (φ j)]
  linarith [hy_bad (φ j)]

/-- **Proposition 5.5** (Tran, `pro: AP osc`, `chapter-almostperiodic.tex`, statement lines
167–175, proof lines 178–229): for any family `v lam` (`λ > 0`) of bounded continuous viscosity
solutions of `λ w + H(y, p + Dw) = 0`,
`λ * ⨆ y, |v lam y - v lam 0| → 0` as `λ → 0⁺`. -/
theorem IsAlmostPeriodicCoerciveHamiltonian.tendsto_discounted_osc {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsAlmostPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ lam : ℝ, 0 < lam →
      Continuous (v lam) ∧ Bornology.IsBounded (Set.range (v lam)) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) (v lam)) :
    Filter.Tendsto
      (fun lam => lam * ⨆ y : EuclideanSpace ℝ (Fin n), |v lam y - v lam 0|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨lam₀, hlam₀, hosc⟩ := hH.discounted_osc_small p hv (ε / 2) (half_pos hε)
  refine ⟨lam₀, hlam₀, fun lam hlam_pos hlam_dist => ?_⟩
  rw [mem_Ioi] at hlam_pos
  rw [Real.dist_eq, sub_zero] at hlam_dist ⊢
  have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) lam₀ := ⟨hlam_pos, by linarith [le_abs_self lam]⟩
  obtain ⟨-, hvb, -⟩ := hv lam hlam_pos
  obtain ⟨B, hB⟩ := hvb.subset_closedBall (0 : ℝ)
  have hbdd : BddAbove (Set.range fun y : Eu n => |v lam y - v lam 0|) := by
    refine ⟨B + |v lam 0|, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy := hB ⟨y, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hy
    linarith [abs_sub (v lam y) (v lam 0)]
  have hnonneg : 0 ≤ ⨆ y : Eu n, |v lam y - v lam 0| :=
    (show (0 : ℝ) = |v lam 0 - v lam 0| by simp).trans_le (le_ciSup hbdd 0)
  have hsup : (⨆ y : Eu n, |v lam y - v lam 0|) ≤ (ε / 2) / lam := by
    refine ciSup_le fun y => ?_
    rw [le_div_iff₀ hlam_pos, mul_comm]
    exact hosc lam hlam_mem y
  have hmul : lam * (⨆ y : Eu n, |v lam y - v lam 0|) ≤ ε / 2 := by
    calc lam * (⨆ y : Eu n, |v lam y - v lam 0|)
        ≤ lam * ((ε / 2) / lam) := mul_le_mul_of_nonneg_left hsup hlam_pos.le
      _ = ε / 2 := by field_simp
  rw [abs_of_nonneg (mul_nonneg hlam_pos.le hnonneg)]
  linarith

end PDEBase.HamiltonJacobi

end
