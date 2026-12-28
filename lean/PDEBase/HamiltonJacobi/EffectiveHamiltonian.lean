/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.CellProblemExistence
import AnalysisBase.Convex.SupergradientOperations
import PDEBase.HamiltonJacobi.DiscountedCellTools

/-!
# First properties of the effective Hamiltonian

This file formalizes Sections 4.1 and 4.3 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-periodic.tex`): the rate of the discounted approximation (the exercise
`rate of convergence in cell problem`, lines 376–382, and Corollary 4.6, `coro: rate E-p`, lines
414–423), the rough bounds for `H̄` (`eq: rough bounds for H bar`, lines 682–684), Theorem 4.9
(`coninuity & coercivity`, statement lines 656–661, proof lines 663–730) and Corollary 4.10
(`cor: H bar locally Lip`, lines 734–738).

`H̄(p)` is `effectiveHamiltonian hH p`, with `hH : IsPeriodicCoerciveHamiltonian H`. The torus is
not used: a function on `𝕋ⁿ` is a `ℤⁿ`-periodic function on `ℝⁿ`.

## Proof outline (the book's)

1. A cell solution `v` with constant `H̄(p)` is bounded by some `M`, and `v - M - H̄(p)/λ` and
   `v + M - H̄(p)/λ` are a sub- and a supersolution of `λ w + H(y, p + Dw) = 0`. Comparison for
   the discounted equation (`staticViscosity_comparison_of_lipschitz_right`, after dividing by
   `λ`) gives `|w - (v - H̄(p)/λ)| ≤ M`.
2. Corollary 4.6 is the change of variables `x = λ y` in the viscosity inequalities.
3. At a maximum point of a periodic solution `0` is a supergradient, at a minimum point it is a
   subgradient: the rough bounds.
4. Coercivity follows from the lower rough bound. Continuity is by compactness (Arzelà–Ascoli and
   stability, as in `CellProblemExistence.lean`). The Lipschitz bound compares the discounted
   problems at `p` and `q`.

## Main declarations

* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_scaled_discounted_rate`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_rough_bounds`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_coercive`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.continuous_effectiveHamiltonian`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.lipschitzWith_effectiveHamiltonian`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.lipschitzOnWith_effectiveHamiltonian`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Convex (isSubgradient_sub_const isSupergradient_sub_const
  norm_le_of_isSubgradient_lipschitz norm_le_of_isSupergradient_lipschitz)

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Cubes and periodic functions -/

private lemma periodic_eq_shift {n : ℕ} {f : Eu n → ℝ} (hper : IsPeriodic f) (x : Eu n)
    (k : Fin n → ℤ) : f x = f (x - WithLp.toLp 2 (fun i => (k i : ℝ))) := by
  have := hper k (x - WithLp.toLp 2 (fun i => (k i : ℝ)))
  rwa [sub_add_cancel] at this

/-- A continuous periodic function attains its maximum and its minimum. -/
private lemma exists_isMax_isMin_of_periodic {n : ℕ} {v : Eu n → ℝ} (hv : Continuous v)
    (hper : IsPeriodic v) :
    (∃ x₀, ∀ x, v x ≤ v x₀) ∧ ∃ x₁, ∀ x, v x₁ ≤ v x := by
  have h0 : (0 : Eu n) ∈ cellCube n := fun i => by simp
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_cellCube n).exists_isMaxOn ⟨0, h0⟩ hv.continuousOn
  obtain ⟨x₁, -, hx₁⟩ := (isCompact_cellCube n).exists_isMinOn ⟨0, h0⟩ hv.continuousOn
  refine ⟨⟨x₀, fun x => ?_⟩, ⟨x₁, fun x => ?_⟩⟩
  · obtain ⟨k, hk⟩ := exists_cellCube_shift x
    rw [periodic_eq_shift hper x k]
    exact isMaxOn_iff.mp hx₀ _ hk
  · obtain ⟨k, hk⟩ := exists_cellCube_shift x
    rw [periodic_eq_shift hper x k]
    exact isMinOn_iff.mp hx₁ _ hk

/-! ### Constants in the Fréchet differentials -/

/-! ### The discounted problem: comparison -/

/-! ### The rate of the discounted approximation -/

/-- **The rate of the discounted approximation** (Tran, `rate of convergence in cell problem`,
`chapter-periodic.tex`, lines 376–382): for every `p` there is `C ≥ 0` such that for every
`λ > 0`, every bounded continuous viscosity solution `w` of `λ w + H(y, p + Dw) = 0` satisfies
`|λ w(y) + H̄(p)| ≤ C λ` for all `y`. The book writes `v^λ` for the (unique, periodic) such
solution and asks for the bound in `L^∞(𝕋ⁿ)`; since a bounded continuous solution is unique, the
statement for every bounded continuous solution is the same. -/
theorem IsPeriodicCoerciveHamiltonian.exists_discounted_rate {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous w → Bornology.IsBounded (Set.range w) →
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) w →
      ∀ y, |lam * w y + effectiveHamiltonian hH p| ≤ C * lam := by
  obtain ⟨v, hvc, hvp, hvs⟩ := isCellConstant_effectiveHamiltonian hH p
  set c : ℝ := effectiveHamiltonian hH p with hc
  obtain ⟨L, hL⟩ := hH.exists_lipschitz_of_subsolution p c hvc hvs.1
  have hvb := isBounded_range_of_periodic hvc hvp
  obtain ⟨M, hM⟩ := hvb.subset_closedBall (0 : ℝ)
  have hvM : ∀ y, |v y| ≤ M := fun y => by
    have := hM ⟨y, rfl⟩
    simpa using this
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hvM 0)
  refine ⟨2 * M, by positivity, fun lam hlam w hwc hwb hws y => ?_⟩
  obtain ⟨K, hK⟩ := lipschitz_of_discounted_subsolution hH p hlam hwc hwb hws.1
  have hcl : lam * (c / lam) = c := by field_simp
  -- the subsolution `v - M - c/λ` and the supersolution `v + M - c/λ`
  have hsubv : IsStaticViscositySubsolution Set.univ (fun y r q => lam * r + H y (p + q))
      (fun z => v z - (M + c / lam)) := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro x _ q hq
    have hq' := (isSupergradient_sub_const v _ x q).mp hq
    have h : H x (p + q) - c ≤ 0 := hvs.1.le_zero trivial hq'
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hvM x)).2 hlam.le
    show lam * (v x - (M + c / lam)) + H x (p + q) ≤ 0
    nlinarith
  have hsupv : IsStaticViscositySupersolution Set.univ (fun y r q => lam * r + H y (p + q))
      (fun z => v z - (c / lam - M)) := by
    rw [isStaticViscositySupersolution_iff_of_isOpen isOpen_univ]
    intro x _ q hq
    have hq' := (isSubgradient_sub_const v _ x q).mp hq
    have h : 0 ≤ H x (p + q) - c := hvs.2.nonneg trivial hq'
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hvM x)).1 hlam.le
    show 0 ≤ lam * (v x - (c / lam - M)) + H x (p + q)
    nlinarith
  have hlow := discounted_comparison hH p hlam (isBounded_range_sub_const hvb _)
    (hvc.sub continuous_const) hwb hK hsubv hws.2 y
  have hup := discounted_comparison hH p hlam hwb hwc (isBounded_range_sub_const hvb _)
    (lipschitzWith_sub_const hL _) hws.1 hsupv y
  have hlow' : v y - (M + c / lam) ≤ w y := hlow
  have hup' : w y ≤ v y - (c / lam - M) := hup
  have h1 := mul_le_mul_of_nonneg_left hlow' hlam.le
  have h2 := mul_le_mul_of_nonneg_left hup' hlam.le
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp (hvM y)).1 hlam.le
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp (hvM y)).2 hlam.le
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Change of variables -/

private lemma isSupergradient_scale {n : ℕ} (w : Eu n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x q : Eu n) (h : AnalysisBase.Convex.IsSupergradient (fun z => lam * w (lam⁻¹ • z)) x q) :
    AnalysisBase.Convex.IsSupergradient w (lam⁻¹ • x) q := by
  intro ε hε
  have hmap : Tendsto (fun h' : Eu n => lam • h') (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul lam : Continuous fun h' : Eu n => lam • h').tendsto 0
  filter_upwards [hmap.eventually (h ε hε)] with h' hh
  have e : lam⁻¹ • (x + lam • h') = lam⁻¹ • x + h' := by
    rw [smul_add, inv_smul_smul₀ hlam.ne']
  simp only [e, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hlam] at hh
  have : lam * w (lam⁻¹ • x + h') ≤
      lam * (w (lam⁻¹ • x) + inner ℝ q h' + ε * ‖h'‖) := by linarith
  exact le_of_mul_le_mul_left this hlam

private lemma isSubgradient_scale {n : ℕ} (w : Eu n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x q : Eu n) (h : AnalysisBase.Convex.IsSubgradient (fun z => lam * w (lam⁻¹ • z)) x q) :
    AnalysisBase.Convex.IsSubgradient w (lam⁻¹ • x) q := by
  intro ε hε
  have hmap : Tendsto (fun h' : Eu n => lam • h') (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul lam : Continuous fun h' : Eu n => lam • h').tendsto 0
  filter_upwards [hmap.eventually (h ε hε)] with h' hh
  have e : lam⁻¹ • (x + lam • h') = lam⁻¹ • x + h' := by
    rw [smul_add, inv_smul_smul₀ hlam.ne']
  simp only [e, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hlam] at hh
  have : lam * (w (lam⁻¹ • x) + inner ℝ q h' - ε * ‖h'‖) ≤ lam * w (lam⁻¹ • x + h') := by
    linarith
  exact le_of_mul_le_mul_left this hlam

/-- **Corollary 4.6** (Tran, `coro: rate E-p`, `chapter-periodic.tex`, lines 414–423): for every
`p` there is `C ≥ 0` such that for every `λ > 0` and every bounded continuous solution `w` of
`λ w + H(y, p + Dw) = 0`, the function `u(x) = λ w(x/λ)` is a viscosity solution of
`u + H(x/λ, p + Du) = 0` in `ℝⁿ` and `|u(x) + H̄(p)| ≤ C λ` for all `x`. In Lean `x/λ` is
`λ⁻¹ • x`. The book's `u^λ` is the case where `w = v^λ` is the periodic solution. -/
theorem IsPeriodicCoerciveHamiltonian.exists_scaled_discounted_rate {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous w → Bornology.IsBounded (Set.range w) →
      IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) w →
      IsStaticViscositySolution Set.univ (fun x r q => r + H (lam⁻¹ • x) (p + q))
        (fun x => lam * w (lam⁻¹ • x)) ∧
      ∀ x, |lam * w (lam⁻¹ • x) + effectiveHamiltonian hH p| ≤ C * lam := by
  obtain ⟨C, hC0, hC⟩ := hH.exists_discounted_rate p
  refine ⟨C, hC0, fun lam hlam w hwc hwb hws =>
    ⟨(isStaticViscositySolution_iff_of_isOpen isOpen_univ).2
      ⟨fun x _ q hq => ?_, fun x _ q hq => ?_⟩, fun x => hC lam hlam w hwc hwb hws _⟩⟩
  · exact hws.1.le_zero trivial (isSupergradient_scale w hlam x q hq)
  · exact hws.2.nonneg trivial (isSubgradient_scale w hlam x q hq)

/-! ### The rough bounds and coercivity -/

/-- **The rough bounds for `H̄`** (Tran, `eq: rough bounds for H bar`, `chapter-periodic.tex`,
lines 682–684, from part (a) of the proof of Theorem 4.9): `min_y H(y, p) ≤ H̄(p) ≤ max_y H(y, p)`.
The extrema over the torus are written as `⨅` and `⨆` over `ℝⁿ`, which is the same by
periodicity; the range of `y ↦ H(y, p)` is bounded, so these are the true infimum and supremum. -/
theorem IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_rough_bounds {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    (⨅ y, H y p) ≤ effectiveHamiltonian hH p ∧ effectiveHamiltonian hH p ≤ ⨆ y, H y p := by
  obtain ⟨v, hvc, hvp, hvs⟩ := isCellConstant_effectiveHamiltonian hH p
  have hbdd := isBounded_range_of_periodic
    (f := fun y => H y p) (hH.continuous.comp (continuous_id.prodMk continuous_const))
    (fun k x => hH.periodic k x p)
  obtain ⟨⟨x₀, hmax⟩, ⟨x₁, hmin⟩⟩ := exists_isMax_isMin_of_periodic hvc hvp
  have hsup : AnalysisBase.Convex.IsSupergradient v x₀ 0 := by
    intro ε hε
    refine Filter.Eventually.of_forall fun h => ?_
    have := hmax (x₀ + h)
    have := mul_nonneg hε.le (norm_nonneg h)
    simp only [inner_zero_left, add_zero]
    linarith
  have hsub : AnalysisBase.Convex.IsSubgradient v x₁ 0 := by
    intro ε hε
    refine Filter.Eventually.of_forall fun h => ?_
    have := hmin (x₁ + h)
    have := mul_nonneg hε.le (norm_nonneg h)
    simp only [inner_zero_left, add_zero]
    linarith
  have h1 : H x₀ (p + 0) - effectiveHamiltonian hH p ≤ 0 := hvs.1.le_zero trivial hsup
  have h2 : 0 ≤ H x₁ (p + 0) - effectiveHamiltonian hH p := hvs.2.nonneg trivial hsub
  rw [add_zero] at h1 h2
  exact ⟨(ciInf_le hbdd.bddBelow x₀).trans (by linarith),
    (by linarith : effectiveHamiltonian hH p ≤ H x₁ p).trans (le_ciSup hbdd.bddAbove x₁)⟩

/-- **Coercivity of `H̄`** (Tran, Theorem 4.9, `coninuity & coercivity`, `chapter-periodic.tex`,
statement lines 656–661, part (a) of the proof, lines 668–680): `H̄(p) → +∞` as `‖p‖ → ∞`, in the
form: for every `M` there is `R` with `M ≤ H̄(p)` whenever `R ≤ ‖p‖`. -/
theorem IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_coercive {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → M ≤ effectiveHamiltonian hH p := by
  intro M
  obtain ⟨R, hR⟩ := hH.coercive M
  exact ⟨R, fun p hp =>
    (le_ciInf fun y => hR y p hp).trans (hH.effectiveHamiltonian_rough_bounds p).1⟩

/-! ### Comparison of the discounted problems at `p` and `q` -/

/-- The core of parts (c) of Theorem 4.9 and of Corollary 4.10: if `H(y, q + z) ≤ H(y, p + z) + a`
whenever `H(y, p + z) ≤ H̄(p) + 1`, then `H̄(q) ≤ H̄(p) + a`. By the rate of the discounted
approximation, the supergradients of the solution at `p` all lie in that region for small `λ`;
the solution at `p`, lowered by `a/λ`, is then a subsolution of the discounted problem at `q`, and
comparison and `λ → 0` give the claim. -/
private lemma effectiveHamiltonian_le_of_perturbation {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {p q : Eu n} {a : ℝ}
    (hpert : ∀ y z : Eu n, H y (p + z) ≤ effectiveHamiltonian hH p + 1 →
      H y (q + z) ≤ H y (p + z) + a) :
    effectiveHamiltonian hH q ≤ effectiveHamiltonian hH p + a := by
  obtain ⟨Cp, hCp0, hCp⟩ := hH.exists_discounted_rate p
  obtain ⟨Cq, hCq0, hCq⟩ := hH.exists_discounted_rate q
  obtain ⟨C₀p, Kp, hdp⟩ := hH.exists_discounted_solution p
  obtain ⟨C₀q, Kq, hdq⟩ := hH.exists_discounted_solution q
  by_contra hcon
  push Not at hcon
  set d : ℝ := effectiveHamiltonian hH q - (effectiveHamiltonian hH p + a) with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  obtain ⟨lam, hlam, hl1, hl2⟩ : ∃ lam : ℝ, 0 < lam ∧ lam * Cp ≤ 1 ∧ lam * (Cp + Cq) < d := by
    have e1 : 1 / (Cp + 1) * (Cp + 1) = 1 := by field_simp
    have e2 : d / (2 * (Cp + Cq + 1)) * (2 * (Cp + Cq + 1)) = d := by field_simp
    have p1 : 0 < 1 / (Cp + 1) := by positivity
    have p2 : 0 < d / (2 * (Cp + Cq + 1)) := by positivity
    refine ⟨min (1 / (Cp + 1)) (d / (2 * (Cp + Cq + 1))), lt_min p1 p2, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right (min_le_left (1 / (Cp + 1)) (d / (2 * (Cp + Cq + 1))))
        (by positivity : (0 : ℝ) ≤ Cp + 1)
      have hpos := lt_min p1 p2
      nlinarith
    · have := mul_le_mul_of_nonneg_right (min_le_right (1 / (Cp + 1)) (d / (2 * (Cp + Cq + 1))))
        (by positivity : (0 : ℝ) ≤ 2 * (Cp + Cq + 1))
      have hpos := lt_min p1 p2
      nlinarith
  obtain ⟨wp, hwpc, hwpP, -, -, hwps⟩ := hdp lam hlam
  obtain ⟨wq, hwqc, hwqP, hwqL, -, hwqs⟩ := hdq lam hlam
  have hwpb := isBounded_range_of_periodic hwpc hwpP
  have hwqb := isBounded_range_of_periodic hwqc hwqP
  have hrp := hCp lam hlam wp hwpc hwpb hwps
  have hrq := hCq lam hlam wq hwqc hwqb hwqs
  have hcl : lam * (a / lam) = a := by field_simp
  have hsubp : IsStaticViscositySubsolution Set.univ (fun y r q' => lam * r + H y (q + q'))
      (fun z => wp z - a / lam) := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro x _ z hz
    have hz' := (isSupergradient_sub_const wp _ x z).mp hz
    have h : lam * wp x + H x (p + z) ≤ 0 := hwps.1.le_zero trivial hz'
    have habs := (abs_le.mp (hrp x)).1
    have hCl : Cp * lam ≤ 1 := by linarith
    have hreg : H x (p + z) ≤ effectiveHamiltonian hH p + 1 := by linarith
    have := hpert x z hreg
    show lam * (wp x - a / lam) + H x (q + z) ≤ 0
    nlinarith
  have hcomp := discounted_comparison hH q hlam (isBounded_range_sub_const hwpb _)
    (hwpc.sub continuous_const) hwqb hwqL hsubp hwqs.2 0
  have hcomp' : wp 0 - a / lam ≤ wq 0 := hcomp
  have h1 := mul_le_mul_of_nonneg_left hcomp' hlam.le
  have a1 := (abs_le.mp (hrp 0)).1
  have a2 := (abs_le.mp (hrq 0)).2
  nlinarith

/-! ### Theorem 4.9 (c) and Corollary 4.10 -/

/-- **Theorem 4.9, the Lipschitz bound** (Tran, `coninuity & coercivity`, `chapter-periodic.tex`,
statement lines 656–661, part (c) of the proof, lines 708–729): if `p ↦ H(y, p)` is
`C`-Lipschitz for every `y`, then `H̄` is `C`-Lipschitz. -/
theorem IsPeriodicCoerciveHamiltonian.lipschitzWith_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {C : ℝ≥0} (hLip : ∀ y, LipschitzWith C (H y)) :
    LipschitzWith C (effectiveHamiltonian hH) := by
  have key : ∀ p q : Eu n, effectiveHamiltonian hH q ≤
      effectiveHamiltonian hH p + C * dist q p := by
    intro p q
    refine effectiveHamiltonian_le_of_perturbation hH fun y z _ => ?_
    have h := (hLip y).dist_le_mul (q + z) (p + z)
    rw [dist_add_right, Real.dist_eq] at h
    have := (abs_le.mp h).2
    linarith
  refine LipschitzWith.of_dist_le_mul fun q p => ?_
  rw [Real.dist_eq, abs_le]
  have h1 := key p q
  have h2 := key q p
  rw [dist_comm p q] at h2
  constructor <;> linarith

/-- **Corollary 4.10** (Tran, `cor: H bar locally Lip`, `chapter-periodic.tex`, lines 734–738):
if `p ↦ H(y, p)` is Lipschitz on each ball, with a constant independent of `y`, then `H̄` is
Lipschitz on each ball. -/
theorem IsPeriodicCoerciveHamiltonian.lipschitzOnWith_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    (hLip : ∀ R : ℝ, ∃ L : ℝ≥0, ∀ y, LipschitzOnWith L (H y)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) :
    ∀ ρ : ℝ, ∃ L : ℝ≥0, LipschitzOnWith L (effectiveHamiltonian hH)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
  intro ρ
  set ρ₀ : ℝ := max ρ 0 with hρ₀
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH ρ₀
  obtain ⟨R', hR'⟩ := hH.coercive (B + 2)
  obtain ⟨L, hL⟩ := hLip (|R'| + 2 * ρ₀)
  have hupper : ∀ p : Eu n, ‖p‖ ≤ ρ₀ → effectiveHamiltonian hH p ≤ B := fun p hp =>
    (hH.effectiveHamiltonian_rough_bounds p).2.trans
      (ciSup_le fun y => (abs_le.mp (hB y p hp)).2)
  have key : ∀ p q : Eu n, ‖p‖ ≤ ρ₀ → ‖q‖ ≤ ρ₀ →
      effectiveHamiltonian hH q ≤ effectiveHamiltonian hH p + L * dist q p := by
    intro p q hp hq
    refine effectiveHamiltonian_le_of_perturbation hH fun y z hz => ?_
    have h1 : H y (p + z) ≤ B + 1 := by linarith [hupper p hp]
    have h2 : ‖p + z‖ < R' := by
      by_contra hnot
      have := hR' y (p + z) (not_lt.mp hnot)
      linarith
    have h3 : ‖q + z‖ ≤ |R'| + 2 * ρ₀ := by
      have e : q + z = (p + z) + (q - p) := by abel
      rw [e]
      have := norm_add_le (p + z) (q - p)
      have := norm_sub_le q p
      have := le_abs_self R'
      linarith
    have h4 : ‖p + z‖ ≤ |R'| + 2 * ρ₀ := by
      have := le_abs_self R'
      have : 0 ≤ ρ₀ := le_max_right _ _
      linarith
    have h := (hL y).dist_le_mul (q + z) (by simpa using h3) (p + z) (by simpa using h4)
    rw [dist_add_right, Real.dist_eq] at h
    have := (abs_le.mp h).2
    linarith
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun q hq p hp => ?_⟩
  have hq' : ‖q‖ ≤ ρ₀ := (mem_closedBall_zero_iff.mp hq).trans (le_max_left _ _)
  have hp' : ‖p‖ ≤ ρ₀ := (mem_closedBall_zero_iff.mp hp).trans (le_max_left _ _)
  rw [Real.dist_eq, abs_le]
  have h1 := key p q hp' hq'
  have h2 := key q p hq' hp'
  rw [dist_comm p q] at h2
  constructor <;> linarith

/-! ### Theorem 4.9 (b): continuity -/

/-- The step of part (b) of the proof of Theorem 4.9: along a sequence `q j → p`, a subsequence
of `H̄(q j)` converges to `H̄(p)`. The solutions `w j` of the cell problems at `q j` with
`w j 0 = 0` are equi-Lipschitz (rough bounds and coercivity), a subsequence converges uniformly
(Arzelà–Ascoli), and the limit solves the cell problem at `p` with the limit constant (stability),
which is `H̄(p)` by uniqueness. -/
private lemma exists_subseq_tendsto_effectiveHamiltonian {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {p : Eu n} {q : ℕ → Eu n}
    (hq : Tendsto q atTop (𝓝 p)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => effectiveHamiltonian hH (q (φ j))) atTop
        (𝓝 (effectiveHamiltonian hH p)) := by
  obtain ⟨P, hpP, hqP⟩ : ∃ P : ℝ, ‖p‖ ≤ P ∧ ∀ j, ‖q j‖ ≤ P := by
    obtain ⟨P0, hP0⟩ := hq.norm.bddAbove_range
    exact ⟨max P0 ‖p‖, le_max_right _ _, fun j => (hP0 ⟨j, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH P
  have ha : ∀ j, |effectiveHamiltonian hH (q j)| ≤ B := fun j => by
    have h := hH.effectiveHamiltonian_rough_bounds (q j)
    rw [abs_le]
    exact ⟨(le_ciInf fun y => (abs_le.mp (hB y _ (hqP j))).1).trans h.1,
      h.2.trans (ciSup_le fun y => (abs_le.mp (hB y _ (hqP j))).2)⟩
  obtain ⟨R, hR⟩ := hH.coercive (B + 1)
  have hw : ∀ j, ∃ w : Eu n → ℝ, Continuous w ∧ IsPeriodic w ∧ w 0 = 0 ∧
      LipschitzWith (R + P).toNNReal w ∧
      IsCellSolution H (q j) (effectiveHamiltonian hH (q j)) w := by
    intro j
    obtain ⟨v, hvc, hvp, hvs⟩ := isCellConstant_effectiveHamiltonian hH (q j)
    have hws : IsCellSolution H (q j) (effectiveHamiltonian hH (q j)) (fun z => v z - v 0) :=
      (isStaticViscositySolution_iff_of_isOpen isOpen_univ).2
        ⟨fun y _ z hz => hvs.1.le_zero trivial ((isSupergradient_sub_const v _ y z).mp hz),
          fun y _ z hz => hvs.2.nonneg trivial ((isSubgradient_sub_const v _ y z).mp hz)⟩
    refine ⟨fun z => v z - v 0, hvc.sub continuous_const, fun k x => ?_, by simp, ?_, hws⟩
    · show v (x + _) - v 0 = v x - v 0
      rw [hvp k x]
    · refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le
        (hvc.sub continuous_const) fun y z hz => ?_
      have h1 : H y (q j + z) - effectiveHamiltonian hH (q j) ≤ 0 := hws.1.le_zero trivial hz
      have h2 : ‖q j + z‖ < R := by
        by_contra hnot
        have := hR y (q j + z) (not_lt.mp hnot)
        have := (abs_le.mp (ha j)).2
        linarith
      have h3 : ‖z‖ ≤ ‖q j + z‖ + ‖q j‖ := by
        have := norm_sub_le (q j + z) (q j)
        simpa using this
      exact h3.trans ((by linarith [hqP j] : ‖q j + z‖ + ‖q j‖ ≤ R + P).trans
        (Real.le_coe_toNNReal _))
  choose w hwc hwP hw0 hwL hws using hw
  set K : ℝ≥0 := (R + P).toNNReal with hK
  obtain ⟨φ, v, c, hφ, hunif, hac, hvL, hvP, hv0⟩ :=
    exists_uniform_limit K B w (fun j => effectiveHamiltonian hH (q j)) hwL hwP hw0 ha
  have hqφ : Tendsto (fun j => q (φ j)) atTop (𝓝 p) := hq.comp hφ.tendsto_atTop
  -- a bound for `H` on `ℝⁿ × B̄(0, P + K)`
  obtain ⟨B', hB'⟩ := bounded_of_periodic_fst hH (P + K)
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set ℝ, ∀ j, S j = {t : ℝ | ∃ y z : Eu n, ‖z‖ ≤ K ∧
      t = |H y (p + z) - H y (q (φ j) + z)|} := ⟨_, fun _ => rfl⟩
  have hSbdd : ∀ j, BddAbove (S j) := fun j => by
    refine ⟨B' + B', ?_⟩
    rw [hS j]
    rintro _ ⟨y, z, hz, rfl⟩
    have h1 := hB' y (p + z) ((norm_add_le _ _).trans (by linarith))
    have h2 := hB' y (q (φ j) + z) ((norm_add_le _ _).trans (by linarith [hqP (φ j)]))
    calc |H y (p + z) - H y (q (φ j) + z)| ≤ |H y (p + z)| + |H y (q (φ j) + z)| := abs_sub _ _
      _ ≤ B' + B' := add_le_add h1 h2
  have hSne : ∀ j, (S j).Nonempty := fun j => by
    rw [hS j]
    exact ⟨_, 0, 0, by simp, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, ∀ j, δ j = sSup (S j) := ⟨_, fun _ => rfl⟩
  have hδ_ge : ∀ j y z, ‖z‖ ≤ K → |H y (p + z) - H y (q (φ j) + z)| ≤ δ j := fun j y z hz => by
    rw [hδ j]
    exact le_csSup (hSbdd j) (by rw [hS j]; exact ⟨y, z, hz, rfl⟩)
  have hδ_nonneg : ∀ j, 0 ≤ δ j := fun j => by
    rw [hδ j]
    exact Real.sSup_nonneg (by rw [hS j]; rintro _ ⟨y, z, -, rfl⟩; exact abs_nonneg _)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have huc := uniformContinuousOn_of_periodic_fst hH.continuous hH.periodic (P + K)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, hηc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp hqφ η hη] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nonneg j), hδ j]
    have : sSup (S j) ≤ ε / 2 := by
      refine csSup_le (hSne j) ?_
      rw [hS j]
      rintro _ ⟨y, z, hz, rfl⟩
      have hp' : ‖p + z‖ ≤ P + K := (norm_add_le _ _).trans (by linarith)
      have hq' : ‖q (φ j) + z‖ ≤ P + K :=
        (norm_add_le _ _).trans (by linarith [hqP (φ j)])
      have := hηc (y, p + z) ⟨trivial, by simpa using hp'⟩ (y, q (φ j) + z)
        ⟨trivial, by simpa using hq'⟩ (by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨by simpa using hη, ?_⟩
          rw [dist_add_right]
          rw [dist_comm]
          exact hj)
      simp only [Function.uncurry_apply_pair, Real.dist_eq] at this
      exact this.le
    linarith
  have habs : Tendsto (fun j => |effectiveHamiltonian hH (q (φ j)) - c|) atTop (𝓝 0) := by
    have := (continuous_abs.tendsto _).comp (hac.sub_const c)
    simpa [Function.comp_def] using this
  obtain ⟨err, herr_def⟩ : ∃ err : ℕ → ℝ,
      ∀ j, err j = δ j + |effectiveHamiltonian hH (q (φ j)) - c| := ⟨_, fun _ => rfl⟩
  have herr : Tendsto err atTop (𝓝 0) := by
    have : err = fun j => δ j + |effectiveHamiltonian hH (q (φ j)) - c| := funext herr_def
    rw [this]
    simpa using hδ_tend.add habs
  have hFc : ContinuousOn (fun z : Eu n × ℝ × Eu n =>
      (fun (y : Eu n) (_ : ℝ) (z : Eu n) => H y (p + z) - c) z.1 z.2.1 z.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
    have h1 : Continuous (fun z : Eu n × ℝ × Eu n => (z.1, p + z.2.2)) := by fun_prop
    exact ((hH.continuous.comp h1).sub continuous_const).continuousOn
  have hwc' : ∀ j, Continuous (w (φ j)) := fun j => hwc _
  have htloc : TendstoLocallyUniformly (fun j => w (φ j)) v atTop :=
    hunif.tendstoLocallyUniformly
  have hsub := isStaticViscositySubsolution_of_tendstoLocallyUniformly isOpen_univ
    (F := fun y _ z => H y (p + z) - c) hFc (u := fun j => w (φ j)) (err := err) hwc' htloc herr
    (fun j y _ z hz => by
      rw [frechetSuperdiffWithin_univ] at hz
      have hzK : ‖z‖ ≤ K := norm_le_of_isSupergradient_lipschitz (hwL (φ j)) hz
      have h1 : H y (q (φ j) + z) - effectiveHamiltonian hH (q (φ j)) ≤ 0 :=
        (hws (φ j)).1.le_zero trivial hz
      have h2 := hδ_ge j y z hzK
      have h3 := le_abs_self (H y (p + z) - H y (q (φ j) + z))
      have h4 := le_abs_self (effectiveHamiltonian hH (q (φ j)) - c)
      change H y (p + z) - c - err j ≤ 0
      rw [herr_def]
      linarith)
  have hsup := isStaticViscositySupersolution_of_tendstoLocallyUniformly isOpen_univ
    (F := fun y _ z => H y (p + z) - c) hFc (u := fun j => w (φ j)) (err := err) hwc' htloc herr
    (fun j y _ z hz => by
      rw [frechetSubdiffWithin_univ] at hz
      have hzK : ‖z‖ ≤ K := norm_le_of_isSubgradient_lipschitz (hwL (φ j)) hz
      have h1 : 0 ≤ H y (q (φ j) + z) - effectiveHamiltonian hH (q (φ j)) :=
        (hws (φ j)).2.nonneg trivial hz
      have h2 := hδ_ge j y z hzK
      have h3 := neg_abs_le (H y (p + z) - H y (q (φ j) + z))
      have h4 := neg_abs_le (effectiveHamiltonian hH (q (φ j)) - c)
      change 0 ≤ H y (p + z) - c + err j
      rw [herr_def]
      linarith)
  have hcell : IsCellConstant H p c := ⟨v, hvL.continuous, hvP, hsub, hsup⟩
  refine ⟨φ, hφ, ?_⟩
  rw [effectiveHamiltonian_eq_of_isCellConstant hH p hcell]
  exact hac

/-- **Theorem 4.9, continuity** (Tran, `coninuity & coercivity`, `chapter-periodic.tex`,
statement lines 656–661, part (b) of the proof, lines 688–706): `H̄` is continuous. -/
theorem IsPeriodicCoerciveHamiltonian.continuous_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) : Continuous (effectiveHamiltonian hH) := by
  rw [continuous_iff_seqContinuous]
  intro q p hqp
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, -, hφ⟩ := exists_subseq_tendsto_effectiveHamiltonian hH (q := fun j => q (ns j))
    (hqp.comp hns)
  exact ⟨φ, hφ⟩

end PDEBase.HamiltonJacobi

end
