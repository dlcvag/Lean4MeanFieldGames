/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.CellProblem
import PDEBase.HamiltonJacobi.PerronStaticUnique
import PDEBase.HamiltonJacobi.ConvexSubsolutions
import PDEBase.HamiltonJacobi.EikonalExamples
import AnalysisBase.Convex.SupergradientOperations
import PDEBase.HamiltonJacobi.DiscountedCellTools

/-!
# The cell problem: existence of the constant, and the effective Hamiltonian

This file formalizes the existence half of Theorem 4.3 (`Cell problem theorem`,
`chapter-periodic.tex`, statement lines 249–252, existence proof lines 262–325) and
Definition 4.4 (lines 255–259) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*. Uniqueness is `isCellConstant_unique` of `CellProblem.lean`.

## Proof outline (the book's)

1. For `λ > 0` the discounted equation `λ v + H(y, p + Dv) = 0` has a unique bounded continuous
   viscosity solution `v^λ`: this is the equation `v + G(y, Dv) = 0` of
   `PerronStaticUnique.lean` for `G(y, q) = H(y, p + q) / λ`.
2. By uniqueness applied to its translates, `v^λ` is `ℤⁿ`-periodic.
3. `|λ v^λ| ≤ C₀` and `v^λ` is Lipschitz with a constant independent of `λ`.
4. `w^λ = v^λ - v^λ(0)` is periodic, equi-Lipschitz and vanishes at `0`. By the Arzelà–Ascoli
   theorem on the cube `[0, 1]ⁿ` and periodicity, `w^{λ_j} → v` uniformly on `ℝⁿ` along a
   sequence, and `-λ_j v^{λ_j}(0) → c`.
5. By stability, `v` solves the cell problem with the constant `c`.

## Main declarations

* `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_tendstoLocallyUniformly`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_solution`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_lipschitz_cell_solution`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.existsUnique_isCellConstant`
* `PDEBase.HamiltonJacobi.isCellConstant_effectiveHamiltonian`,
  `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_of_isCellConstant`: the effective Hamiltonian
  `effectiveHamiltonian`, defined in `PDEBase.Spec.HamiltonJacobi.CellProblem`, is the constant
  of Theorem 4.3.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Convex (isSubgradient_sub_const isSupergradient_sub_const)

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Stability of supersolutions -/

/-- **Stability of static viscosity supersolutions under locally uniform convergence** (the
counterpart of `isStaticViscositySubsolution_of_tendstoLocallyUniformly`, used in Tran's proof of
Theorem 4.3, `chapter-periodic.tex`, line 321, "by stability results"): if continuous `u k`
converge locally uniformly to `v`, `err k → 0`, `F` is continuous, and each `u k` is a
supersolution of `F + err k = 0`, then `v` is a supersolution of `F = 0`. Proved by reflection
`u ↦ -u` from the subsolution theorem. -/
theorem isStaticViscositySupersolution_of_tendstoLocallyUniformly {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {err : ℕ → ℝ}
    (hu_cont : ∀ k, Continuous (u k))
    (htend : TendstoLocallyUniformly u v Filter.atTop)
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hsup : ∀ k, IsStaticViscositySupersolution Ω (fun x r p => F x r p + err k) (u k)) :
    IsStaticViscositySupersolution Ω F v := by
  have hF'_cont : ContinuousOn
      (fun q : Eu n × ℝ × Eu n => -F q.1 (-q.2.1) (-q.2.2)) (Ω ×ˢ Set.univ ×ˢ Set.univ) := by
    have hmap : ContinuousOn (fun q : Eu n × ℝ × Eu n => (q.1, -q.2.1, -q.2.2))
        (Ω ×ˢ Set.univ ×ˢ Set.univ) := by
      apply Continuous.continuousOn
      fun_prop
    exact (hF_cont.comp hmap (fun q hq => ⟨hq.1, trivial, trivial⟩)).neg
  have htend' : TendstoLocallyUniformly (fun k x => -u k x) (fun x => -v x) atTop := by
    rw [Metric.tendstoLocallyUniformly_iff] at htend ⊢
    intro ε hε x
    obtain ⟨t, ht, h⟩ := htend ε hε x
    exact ⟨t, ht, h.mono fun k hk y hy => by rw [dist_neg_neg]; exact hk y hy⟩
  have hsub : ∀ k, IsStaticViscositySubsolution Ω
      (fun x r p => -F x (-r) (-p) - err k) (fun x => -u k x) := by
    intro k
    have h := (isStaticViscositySubsolution_neg_iff (Ω := Ω)
      (F := fun x r p => F x r p + err k) (u := u k)).mpr (hsup k)
    intro y hy q hq
    have h1 := h y hy q hq
    have h2 : -(F y (-(-u k y)) (-q) + err k) ≤ 0 := h1
    show -F y (-(-u k y)) (-q) - err k ≤ 0
    linarith
  have key := isStaticViscositySubsolution_of_tendstoLocallyUniformly hΩ
    (F := fun x r p => -F x (-r) (-p)) hF'_cont (u := fun k x => -u k x) (v := fun x => -v x)
    (err := err) (fun k => (hu_cont k).neg) htend' herr hsub
  exact (isStaticViscositySubsolution_neg_iff (Ω := Ω) (F := F) (u := v)).mp key

/-! ### Cubes and periodic functions -/

/-! ### Translation and constants in the Fréchet differentials -/

/-! ### The discounted problem -/

private lemma isCoerciveStaticHamiltonian_scaled {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : Eu n) {lam : ℝ} (hlam : 0 < lam) :
    IsCoerciveStaticHamiltonian (fun y q => H y (p + q) / lam) where
  bdd_ball R _ := by
    obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH (‖p‖ + R)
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
        simp only [mem_compl_iff, mem_setOf_eq, not_le] at hq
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

private lemma exists_bounded_unique_solution {n : ℕ} {G : Eu n → Eu n → ℝ}
    (hG : IsCoerciveStaticHamiltonian G) :
    ∃ u : Eu n → ℝ, Continuous u ∧ Bornology.IsBounded (Set.range u) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + G x p) u ∧
      ∀ w : Eu n → ℝ, Bornology.IsBounded (Set.range w) → Continuous w →
        IsStaticViscositySolution Set.univ (fun x r p => r + G x p) w → w = u := by
  obtain ⟨C₁, -, hb, hl, hs⟩ := exists_lipschitz_staticViscositySolution_perron hG
  obtain ⟨C₁', -, -, huniq⟩ := perronStatic_unique_bounded_continuous hG
  have hu_bdd : Bornology.IsBounded (Set.range
      (perronStaticSupremum G (⨆ y : Eu n, |G y 0|) C₁)) := by
    refine (Metric.isBounded_Icc (-(⨆ y : Eu n, |G y 0|)) (⨆ y : Eu n, |G y 0|)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact hb x
  refine ⟨perronStaticSupremum G (⨆ y : Eu n, |G y 0|) C₁, hl.continuous, hu_bdd, hs,
    fun w hw hc hws => ?_⟩
  rw [huniq w hw hc hws, huniq _ hu_bdd hl.continuous hs]

private lemma solution_scale_iff {n : ℕ} {H : Eu n → Eu n → ℝ} (p : Eu n) {lam : ℝ}
    (hlam : 0 < lam) (v : Eu n → ℝ) :
    IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v ↔
      IsStaticViscositySolution Set.univ (fun y r q => r + H y (p + q) / lam) v := by
  have e : ∀ r h : ℝ, lam * r + h = lam * (r + h / lam) := by
    intro r h
    field_simp
  have h1 : ∀ t : ℝ, lam * t ≤ 0 ↔ t ≤ 0 := fun t => by
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have := mul_pos hlam hc
      linarith
    · intro h
      nlinarith
  have h2 : ∀ t : ℝ, 0 ≤ lam * t ↔ 0 ≤ t := fun t => by
    constructor
    · intro h
      by_contra hc
      push_neg at hc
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
      show lam * _ + _ ≤ 0
      rw [e, h1]
      exact this
    · have := hp y hy q hq
      show 0 ≤ lam * _ + _
      rw [e, h2]
      exact this

/-- **The discounted problem** (Tran, `chapter-periodic.tex`, lines 266–299, equation
`discounted lambda - proof of cell problem`): for a periodic coercive `H` and `p ∈ ℝⁿ`, there
are `C₀` and `K` such that, for every `λ > 0`, the equation `λ v + H(y, p + Dv) = 0` has a
continuous `ℤⁿ`-periodic viscosity solution `v` in `ℝⁿ` with `|λ v| ≤ C₀` and `v` `K`-Lipschitz.
The constants do not depend on `λ`. The solution is the only bounded continuous one (used
below to prove periodicity); it is not part of the statement. For `λ` the book divides by
`λ` and applies Theorem 1.30 to `H(y, p + q)/λ`; here the same is done in
`solution_scale_iff`. -/
theorem IsPeriodicCoerciveHamiltonian.exists_discounted_solution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ (C₀ : ℝ) (K : ℝ≥0), ∀ lam : ℝ, 0 < lam → ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous v ∧ IsPeriodic v ∧ LipschitzWith K v ∧ (∀ y, |lam * v y| ≤ C₀) ∧
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v := by
  obtain ⟨C₀, hC₀⟩ : ∃ C : ℝ, ∀ y, |H y p| ≤ C := by
    obtain ⟨B, hB⟩ := (isBounded_range_of_periodic
      (f := fun y => H y p) (hH.continuous.comp (continuous_id.prodMk continuous_const))
      (fun k x => hH.periodic k x p)).subset_closedBall (0 : ℝ)
    exact ⟨B, fun y => by simpa using hB ⟨y, rfl⟩⟩
  obtain ⟨R, hR⟩ := hH.coercive (C₀ + 1)
  refine ⟨C₀, (R + ‖p‖).toNNReal, fun lam hlam => ?_⟩
  have hG := isCoerciveStaticHamiltonian_scaled hH p hlam
  obtain ⟨u, hu_cont, hu_bdd, hu_sol, hu_uniq⟩ := exists_bounded_unique_solution hG
  have hu_sol' : IsStaticViscositySolution Set.univ (fun y r q => r + H y (p + q) / lam) u :=
    hu_sol
  have hu_sol'' := (solution_scale_iff (H := H) p hlam u).mpr hu_sol'
  -- the bound `|λ u| ≤ C₀`
  have hbound : ∀ y, |lam * u y| ≤ C₀ := by
    intro y
    have h1 := staticViscosity_abs_le_sup_zero hG hu_bdd hu_cont hu_sol y
    have h2 : (⨆ z : Eu n, |(fun y q => H y (p + q) / lam) z 0|) ≤ C₀ / lam := by
      refine ciSup_le fun z => ?_
      show |H z (p + 0) / lam| ≤ C₀ / lam
      rw [add_zero, abs_div, abs_of_pos hlam]
      exact div_le_div_of_nonneg_right (hC₀ z) hlam.le
    rw [abs_mul, abs_of_pos hlam]
    calc lam * |u y| ≤ lam * (C₀ / lam) := mul_le_mul_of_nonneg_left (h1.trans h2) hlam.le
      _ = C₀ := by field_simp
  refine ⟨u, hu_cont, ?_, ?_, hbound, hu_sol''⟩
  · -- periodicity, by uniqueness applied to the translates
    intro k x
    have hper : ∀ y r q, (fun y r q => r + H y (p + q) / lam) (y + WithLp.toLp 2
        (fun i => (k i : ℝ))) r q = (fun y r q => r + H y (p + q) / lam) y r q := by
      intro y r q
      show r + H (y + WithLp.toLp 2 (fun i => (k i : ℝ))) (p + q) / lam = r + H y (p + q) / lam
      rw [hH.periodic k y (p + q)]
    have hsol := isStaticViscositySolution_translate
      (WithLp.toLp 2 (fun i => (k i : ℝ))) hper hu_sol'
    have := hu_uniq (fun y => u (y + WithLp.toLp 2 (fun i => (k i : ℝ))))
      (hu_bdd.subset (by rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩))
      (hu_cont.comp (continuous_id.add continuous_const)) hsol
    exact congrFun this x
  · -- the Lipschitz bound, independent of `λ`
    refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le hu_cont
      fun y q hq => ?_
    have h1 : lam * u y + H y (p + q) ≤ 0 := hu_sol''.1.le_zero trivial hq
    have h2 : H y (p + q) ≤ C₀ := by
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

/-! ### Compactness: the Arzelà–Ascoli step -/

/-! ### Existence for the cell problem -/

/-- **Existence half of Theorem 4.3** (Tran, `chapter-periodic.tex`, statement lines 249–252, proof
lines 262–325): for `H` continuous, `ℤⁿ`-periodic in `y` and coercive uniformly in `y`, and every
`p`, there are a constant `c`, a periodic Lipschitz `v` with `v 0 = 0`, and `v` is a viscosity
solution of `H(y, p + Dv) = c` in `ℝⁿ`. The normalization is `v 0 = 0`, as the book's
`w^λ = v^λ - v^λ(0)` gives (the book's `min v = 0` at line 316 is a misprint, row 28 of
`paper_registry/misprints/Tran2021.md`). -/
theorem IsPeriodicCoerciveHamiltonian.exists_lipschitz_cell_solution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ (c : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ≥0),
      LipschitzWith K v ∧ IsPeriodic v ∧ v 0 = 0 ∧ IsCellSolution H p c v := by
  obtain ⟨C₀, K, hdisc⟩ := hH.exists_discounted_solution p
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℕ → ℝ, ∀ j, lam j = 1 / ((j : ℝ) + 1) := ⟨_, fun _ => rfl⟩
  have hlam_pos : ∀ j, 0 < lam j := fun j => by rw [hlam_def]; positivity
  have hlam_tend : Tendsto lam atTop (𝓝 0) := by
    have : lam = fun j : ℕ => 1 / ((j : ℝ) + 1) := funext hlam_def
    rw [this]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hvc hvp hvl hvb hvs using fun j : ℕ => hdisc (lam j) (hlam_pos j)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Eu n → ℝ, ∀ j y, w j y = v j y - v j 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ j, a j = -(lam j * v j 0) := ⟨_, fun _ => rfl⟩
  have hwL : ∀ j, LipschitzWith K (w j) := fun j => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := (hvl j).dist_le_mul x y
    simpa [hw, Real.dist_eq] using this
  have hwP : ∀ j, IsPeriodic (w j) := fun j k x => by
    rw [hw, hw, hvp j k x]
  have hw0 : ∀ j, w j 0 = 0 := fun j => by rw [hw, sub_self]
  have haB : ∀ j, |a j| ≤ C₀ := fun j => by rw [ha, abs_neg]; exact hvb j 0
  obtain ⟨Rc, hRc⟩ := exists_cell_norm_bound n
  have hwB : ∀ j y, |w j y| ≤ K * Rc := fun j y =>
    abs_le_of_periodic_lipschitz hRc (hwP j) (hwL j) (hw0 j) y
  obtain ⟨φ, v', c, hφ, hunif, hac, hvL, hvP, hv0⟩ :=
    exists_uniform_limit K C₀ w a hwL hwP hw0 haB
  have hlamφ : Tendsto (fun k => lam (φ k)) atTop (𝓝 0) := hlam_tend.comp hφ.tendsto_atTop
  have habs : Tendsto (fun k => |a (φ k) - c|) atTop (𝓝 0) := by
    have := (continuous_abs.tendsto _).comp (hac.sub_const c)
    simpa [Function.comp_def] using this
  obtain ⟨err, herr_def⟩ : ∃ err : ℕ → ℝ, ∀ k, err k = lam (φ k) * (K * Rc) + |a (φ k) - c| :=
    ⟨_, fun _ => rfl⟩
  have herr : Tendsto err atTop (𝓝 0) := by
    have : err = fun k => lam (φ k) * (K * Rc) + |a (φ k) - c| := funext herr_def
    rw [this]
    simpa using (hlamφ.mul_const ((K : ℝ) * Rc)).add habs
  have hFc : ContinuousOn (fun q : Eu n × ℝ × Eu n =>
      (fun (y : Eu n) (_ : ℝ) (q : Eu n) => H y (p + q) - c) q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
    have h1 : Continuous (fun q : Eu n × ℝ × Eu n => (q.1, p + q.2.2)) := by fun_prop
    exact ((hH.continuous.comp h1).sub continuous_const).continuousOn
  have hwc : ∀ k, Continuous (w (φ k)) := fun k => (hwL (φ k)).continuous
  have htloc : TendstoLocallyUniformly (fun k => w (φ k)) v' atTop :=
    hunif.tendstoLocallyUniformly
  -- the shifted function `w` is `v - v 0`, so the supergradients agree
  have hsuper : ∀ k y q, AnalysisBase.Convex.IsSupergradient (w (φ k)) y q →
      AnalysisBase.Convex.IsSupergradient (v (φ k)) y q := fun k y q h => by
    have e : w (φ k) = fun z => v (φ k) z - v (φ k) 0 := funext (hw _)
    rw [e] at h
    exact (isSupergradient_sub_const _ _ y q).mp h
  have hsubg : ∀ k y q, AnalysisBase.Convex.IsSubgradient (w (φ k)) y q →
      AnalysisBase.Convex.IsSubgradient (v (φ k)) y q := fun k y q h => by
    have e : w (φ k) = fun z => v (φ k) z - v (φ k) 0 := funext (hw _)
    rw [e] at h
    exact (isSubgradient_sub_const _ _ y q).mp h
  have hsub := isStaticViscositySubsolution_of_tendstoLocallyUniformly isOpen_univ
    (F := fun y _ q => H y (p + q) - c) hFc (u := fun k => w (φ k)) (err := err) hwc htloc herr
    (fun k y _ q hq => by
      have h1 : lam (φ k) * v (φ k) y + H y (p + q) ≤ 0 :=
        (hvs (φ k)).1.le_zero trivial
          (hsuper k y q (by rw [frechetSuperdiffWithin_univ] at hq; exact hq))
      have h3 := (abs_le.mp (hwB (φ k) y)).1
      rw [hw] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (hlam_pos (φ k)).le
      have h5 := le_abs_self (a (φ k) - c)
      rw [ha] at h5
      change H y (p + q) - c - err k ≤ 0
      rw [herr_def, ha]
      nlinarith)
  have hsup := isStaticViscositySupersolution_of_tendstoLocallyUniformly isOpen_univ
    (F := fun y _ q => H y (p + q) - c) hFc (u := fun k => w (φ k)) (err := err) hwc htloc herr
    (fun k y _ q hq => by
      have h1 : 0 ≤ lam (φ k) * v (φ k) y + H y (p + q) :=
        (hvs (φ k)).2.nonneg trivial
          (hsubg k y q (by rw [frechetSubdiffWithin_univ] at hq; exact hq))
      have h3 := (abs_le.mp (hwB (φ k) y)).2
      rw [hw] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (hlam_pos (φ k)).le
      have h5 := neg_abs_le (a (φ k) - c)
      change 0 ≤ H y (p + q) - c + err k
      rw [herr_def]
      rw [ha] at h5 ⊢
      nlinarith)
  exact ⟨c, v', K, hvL, hvP, hv0, hsub, hsup⟩

/-- **Existence half of Theorem 4.3**, in the form of Definition 4.4: a constant of the cell
problem exists (Tran, `chapter-periodic.tex`, lines 249–252, 262–325). -/
theorem IsPeriodicCoerciveHamiltonian.exists_isCellConstant {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ c : ℝ, IsCellConstant H p c := by
  obtain ⟨c, v, K, hl, hp, -, hs⟩ := hH.exists_lipschitz_cell_solution p
  exact ⟨c, v, hl.continuous, hp, hs⟩

/-- **Theorem 4.3** (Tran, `Cell problem theorem`, `chapter-periodic.tex`, lines 249–252): for
each `p` there is exactly one constant `c` for which the cell problem `H(y, p + Dv) = c` has a
continuous periodic (hence Lipschitz) viscosity solution. Existence is
`exists_isCellConstant`, uniqueness is `isCellConstant_unique`. -/
theorem IsPeriodicCoerciveHamiltonian.existsUnique_isCellConstant {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃! c : ℝ, IsCellConstant H p c := by
  obtain ⟨c, hc⟩ := hH.exists_isCellConstant p
  exact ⟨c, hc, fun c' hc' => isCellConstant_unique hH p hc' hc⟩

/-- The effective Hamiltonian is a constant of the cell problem (Definition 4.4). -/
theorem isCellConstant_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    IsCellConstant H p (effectiveHamiltonian hH p) :=
  Classical.epsilon_spec (hH.existsUnique_isCellConstant p).exists

/-- The effective Hamiltonian is the only constant of the cell problem (Definition 4.4). -/
theorem effectiveHamiltonian_eq_of_isCellConstant {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) {c : ℝ}
    (hc : IsCellConstant H p c) : effectiveHamiltonian hH p = c :=
  isCellConstant_unique hH p (isCellConstant_effectiveHamiltonian hH p) hc

end PDEBase.HamiltonJacobi

end
