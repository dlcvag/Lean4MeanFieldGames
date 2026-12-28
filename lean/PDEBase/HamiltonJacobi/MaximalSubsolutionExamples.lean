/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.MetricSubsolutions
import PDEBase.HamiltonJacobi.EikonalExamples
import AnalysisBase.Convex.SupergradientOperations

/-!
# Maximal Subsolutions: the Norm Hamiltonian and `|Dv| = V`

This file formalizes Example 2.42 and Proposition 2.43 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`,
lines 1548–1592), on top of `PDEBase.HamiltonJacobi.MetricSubsolutions`.

## Main declarations

* `isCoerciveStaticHamiltonian_norm_sub`, `isCoerciveStaticHamiltonian_norm`
* `norm_mem_admissibleSubsolutionLevels_iff` (Example 2.42, existence exactly for `μ ≥ 0`)
* `metricSubsolution_norm`, `maximalSubsolution_norm` (Example 2.42, `m_μ(x, y) = μ ‖x - y‖`)
* `norm_isStaticViscositySolution_eikonal_punctured`,
  `norm_not_isStaticViscositySupersolution_eikonal_univ` (Example 2.42)
* `zero_mem_globalLipschitzSubsolutions_norm_sub`, `zero_mem_admissibleSubsolutionLevels_norm_sub`,
  `maximalSubsolution_norm_sub_nonneg`, `maximalSubsolution_norm_sub_zero`,
  `maximalSubsolution_norm_sub_not_isStaticViscositySupersolution` (Proposition 2.43, `V(0) > 0`)
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Convex (norm_le_of_isSupergradient_lipschitz)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Coercivity of `‖p‖ - V(x)` -/

/-- The Hamiltonian `H(x, p) = ‖p‖ - V(x)` with `V` bounded and uniformly continuous satisfies
Tran's standing coercivity assumption `con:H-maximal-sub-coercive` (the hypothesis of
Section 2.6 on `H`; `chapter2-HJ.tex`, Example 2.42 and Proposition 2.43, lines 1548–1592). -/
theorem isCoerciveStaticHamiltonian_norm_sub {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_bdd : Bornology.IsBounded (Set.range V)) (hV_uc : UniformContinuous V) :
    IsCoerciveStaticHamiltonian
        (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) := by
  obtain ⟨B, hB⟩ := hV_bdd.subset_closedBall (0 : ℝ)
  have hVB : ∀ x, |V x| ≤ B := fun x => by
    have := hB ⟨x, rfl⟩
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  refine ⟨fun R _ => ?_, fun R _ => ?_, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + B)).subset ?_
    rintro _ ⟨⟨x, p⟩, ⟨_, hp⟩, rfl⟩
    rw [mem_ball_zero_iff] at hp
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have h1 := hVB x
    have h2 := abs_le.mp h1
    have h3 : 0 ≤ ‖p‖ := norm_nonneg p
    show |‖p‖ - V x| ≤ R + B
    rw [abs_le]
    constructor <;> linarith
  · have : UniformContinuous (Function.uncurry fun (x : E n) (p : E n) => ‖p‖ - V x) :=
      (uniformContinuous_norm.comp uniformContinuous_snd).sub
        (hV_uc.comp uniformContinuous_fst)
    exact this.uniformContinuousOn
  · have h := tendsto_atTop_add_const_right _ (-B) (tendsto_norm_cobounded_atTop (E := E n))
    refine tendsto_atTop_mono (fun p => ?_) h
    refine le_ciInf fun x => ?_
    have := (abs_le.mp (hVB x)).2
    linarith

/-- The norm Hamiltonian `H(x, p) = ‖p‖` is coercive in Tran's sense (Example 2.42,
`chapter2-HJ.tex`, line 1553, "`H` satisfies `con:H-maximal-sub-coercive`"). -/
theorem isCoerciveStaticHamiltonian_norm {n : ℕ} :
    IsCoerciveStaticHamiltonian
        (fun (_ : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖) := by
  have h := isCoerciveStaticHamiltonian_norm_sub (n := n) (V := fun _ => 0)
    (Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 0))
      (by rintro _ ⟨x, rfl⟩; simp)) uniformContinuous_const
  simpa using h

/-! ### Example 2.42 -/

/-- **Example 2.42, existence** (Tran, label `ex: m-mu`, `chapter2-HJ.tex`, lines 1548–1560):
for `H(x, p) = ‖p‖`, the equation `‖Dv‖ = μ` has a Lipschitz viscosity subsolution on `ℝⁿ`
exactly when `μ ≥ 0`. (The book states `μ_* = 0`; this is the same statement for every level,
and it is valid in every dimension.) -/
theorem norm_mem_admissibleSubsolutionLevels_iff {n : ℕ} {μ : ℝ} :
    μ ∈ admissibleSubsolutionLevels
        (fun (_ : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖) ↔ 0 ≤ μ := by
  constructor
  · rintro ⟨v, ⟨K, hv_lip⟩, hv_sub⟩
    have hex : ∃ x : E n, DifferentiableAt ℝ v x := by
      by_contra hnone
      push Not at hnone
      have huniv : MeasureTheory.volume (Set.univ : Set (E n)) = 0 := by
        have hsub : (Set.univ : Set (E n)) ⊆ {x | ¬ DifferentiableAt ℝ v x} :=
          fun x _ => hnone x
        exact MeasureTheory.measure_mono_null hsub
          (MeasureTheory.ae_iff.mp hv_lip.ae_differentiableAt)
      have hpos : 0 < MeasureTheory.volume (Set.univ : Set (E n)) :=
        isOpen_univ.measure_pos MeasureTheory.volume ⟨0, trivial⟩
      exact hpos.ne' huniv
    obtain ⟨x, hx⟩ := hex
    have hineq : ‖gradient v x‖ - μ ≤ 0 :=
      staticViscositySubsolution_le_zero_of_differentiableAt hv_sub trivial hx
    linarith [norm_nonneg (gradient v x)]
  · intro hμ
    refine ⟨fun _ => 0, ⟨0, LipschitzWith.const 0⟩, ?_⟩
    refine isStaticViscositySubsolution_of_contDiffOn isOpen_univ contDiffOn_const fun x _ => ?_
    have hgrad : gradient (fun _ : E n => (0 : ℝ)) x = 0 := by simp [gradient]
    rw [hgrad]
    simpa using hμ

/-- **Example 2.42, the maximal subsolution with a vertex** (Tran, label `ex: m-mu`,
`chapter2-HJ.tex`, lines 1560–1563, with the vertex of Definition 2.44): for `H(x, p) = ‖p‖` and
`μ ≥ 0`, `m_μ(x, y) = μ ‖x - y‖`. -/
theorem metricSubsolution_norm {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (x y : EuclideanSpace ℝ (Fin n)) :
    metricSubsolution (fun (_ : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖) μ x
        y = μ * ‖x - y‖ := by
  have hlevel : μ ∈ admissibleSubsolutionLevels (fun (_ : E n) (p : E n) => ‖p‖) :=
    norm_mem_admissibleSubsolutionLevels_iff.mpr hμ
  have hC : ∀ (a p : E n), ‖p‖ ≤ μ → ‖p‖ ≤ ((μ.toNNReal : ℝ≥0) : ℝ) := fun a p h => by
    rwa [Real.coe_toNNReal _ hμ]
  -- the candidate `z ↦ μ ‖z - y‖`
  set w : E n → ℝ := fun z => μ * ‖z - y‖ with hw
  have hw_lip : LipschitzWith μ.toNNReal w := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    rw [Real.coe_toNNReal _ hμ, Real.dist_eq, dist_eq_norm]
    have h1 : |‖a - y‖ - ‖b - y‖| ≤ ‖a - b‖ := by
      have := abs_norm_sub_norm_le (a - y) (b - y)
      rwa [sub_sub_sub_cancel_right] at this
    calc |w a - w b| = μ * |‖a - y‖ - ‖b - y‖| := by
          simp only [hw, ← mul_sub, abs_mul, abs_of_nonneg hμ]
      _ ≤ μ * ‖a - b‖ := mul_le_mul_of_nonneg_left h1 hμ
  have hw_sub : IsStaticViscositySubsolution Set.univ
      (fun (_ : E n) _ (p : E n) => ‖p‖ - μ) w := by
    rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
    intro z _ p hp
    have := norm_le_of_isSupergradient_lipschitz hw_lip hp
    rw [Real.coe_toNNReal _ hμ] at this
    show ‖p‖ - μ ≤ 0
    linarith
  have hw_mem : w ∈ globalLipschitzSubsolutions (fun (_ : E n) (p : E n) => ‖p‖) μ :=
    ⟨⟨_, hw_lip⟩, hw_sub⟩
  apply le_antisymm
  · obtain ⟨v₀, hv₀⟩ := hlevel
    refine csSup_le ⟨_, v₀, hv₀, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv_lip := lipschitzWith_of_isStaticViscositySubsolution_sub hC
      hv.1.choose_spec.continuous hv.2
    have hd := lipschitzWith_iff_dist_le_mul.mp hv_lip x y
    rw [Real.dist_eq, Real.coe_toNNReal _ hμ, dist_eq_norm] at hd
    exact (abs_le.mp hd).2
  · have hle : w x - w y ≤ metricSubsolution (fun (_ : E n) (p : E n) => ‖p‖) μ x y :=
      le_csSup (metricSubsolution_bddAbove isCoerciveStaticHamiltonian_norm x y) ⟨w, hw_mem, rfl⟩
    simpa [hw] using hle

/-- **Example 2.42, the maximal subsolution with vertex `0`** (Tran, label `ex: m-mu`,
`chapter2-HJ.tex`, lines 1560–1563): for `H(x, p) = ‖p‖` and `μ ≥ 0`, `m_μ(x) = μ ‖x‖`. -/
theorem maximalSubsolution_norm {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ (Fin n)) :
    maximalSubsolution (fun (_ : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖) μ
        x = μ * ‖x‖ := by
  rw [maximalSubsolution, metricSubsolution_norm hμ, sub_zero]

/-- **Example 2.42, `m_1 = ‖·‖` solves `‖Du‖ = 1` away from the origin** (Tran, label `ex: m-mu`,
`chapter2-HJ.tex`, lines 1564–1569): `x ↦ ‖x‖` is a viscosity solution of `‖Du‖ - 1 = 0` in
`ℝⁿ \ {0}`. (The book does not state this away from the origin; it is the contrast with the next
result and is Theorem 2.39 for this `H`.) For `n = 0` the set `ℝⁿ \ {0}` is empty and the
statement is vacuous. -/
theorem norm_isStaticViscositySolution_eikonal_punctured {n : ℕ} :
    IsStaticViscositySolution (Set.univ \ {(0 : EuclideanSpace ℝ (Fin n))})
      (fun (_ : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - 1) (fun x => ‖x‖) := by
  rw [isStaticViscositySolution_iff_of_isOpen (isOpen_univ.sdiff isClosed_singleton)]
  refine ⟨fun x hx p hp => norm_isStaticViscositySubsolution_eikonal.le_zero trivial hp, ?_⟩
  intro x hx p hp
  have hx0 : x ≠ 0 := fun h => hx.2 (by simp [h])
  rw [(frechetDifferentials_norm_of_ne_zero hx0).2, mem_singleton_iff] at hp
  subst hp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  show 0 ≤ ‖‖x‖⁻¹ • x‖ - 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
  norm_num

/-- **Example 2.42, `m_1 = ‖·‖` is not a viscosity supersolution of `‖Du‖ = 1` in `ℝⁿ`**
(Tran, label `ex: m-mu`, `chapter2-HJ.tex`, lines 1567–1570): it fails the supersolution test
at `x = 0`, for every `n` (in dimension `0`, too, since `0` is a subgradient there). -/
theorem norm_not_isStaticViscositySupersolution_eikonal_univ {n : ℕ} :
    ¬ IsStaticViscositySupersolution (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun (_ : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - 1) (fun x => ‖x‖) := fun hsup =>
  norm_not_isStaticViscositySupersolution_eikonal
    ((isStaticViscositySupersolution_iff_of_isOpen Metric.isOpen_ball).2
      fun x _ p hp => hsup.nonneg trivial hp)

/-! ### Proposition 2.43, the case `V(0) > 0` -/

/-- **Proposition 2.43, `μ = 0` is admissible** (Tran, label `prop: m-0`, `chapter2-HJ.tex`,
lines 1575–1581, "It is clear that `0` is a global subsolution"): for `H(x, p) = ‖p‖ - V(x)` with
`V ≥ 0`, the zero function is a Lipschitz viscosity subsolution of `H(x, Dv) = 0`. -/
theorem zero_mem_globalLipschitzSubsolutions_norm_sub {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_nonneg : ∀ x, 0 ≤ V x) :
    (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) ∈
      globalLipschitzSubsolutions
          (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0 := by
  refine ⟨⟨0, LipschitzWith.const 0⟩, ?_⟩
  refine isStaticViscositySubsolution_of_contDiffOn isOpen_univ contDiffOn_const fun x _ => ?_
  have hgrad : gradient (fun _ : E n => (0 : ℝ)) x = 0 := by simp [gradient]
  rw [hgrad]
  simpa using hV_nonneg x

/-- **Proposition 2.43, the level `μ = 0` is admissible** (Tran, label `prop: m-0`,
`chapter2-HJ.tex`, lines 1575–1581): `0 ∈ admissibleSubsolutionLevels H`, which says `μ_* ≤ 0`
in the book's words. -/
theorem zero_mem_admissibleSubsolutionLevels_norm_sub {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_nonneg : ∀ x, 0 ≤ V x) :
    (0 : ℝ) ∈ admissibleSubsolutionLevels
        (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) :=
  ⟨_, zero_mem_globalLipschitzSubsolutions_norm_sub hV_nonneg⟩

/-- **Proposition 2.43, `m₀ ≥ 0`** (Tran, label `prop: m-0`, `chapter2-HJ.tex`,
lines 1575–1581): for `H(x, p) = ‖p‖ - V(x)` with `V` bounded, uniformly continuous and
nonnegative, `m₀(x) ≥ 0` for all `x`. -/
theorem maximalSubsolution_norm_sub_nonneg {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_bdd : Bornology.IsBounded (Set.range V)) (hV_uc : UniformContinuous V)
    (hV_nonneg : ∀ x, 0 ≤ V x) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ maximalSubsolution
        (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0 x := by
  have h := le_csSup
    (metricSubsolution_bddAbove (μ := 0) (isCoerciveStaticHamiltonian_norm_sub hV_bdd hV_uc) x 0)
    ⟨_, zero_mem_globalLipschitzSubsolutions_norm_sub hV_nonneg, rfl⟩
  simpa [maximalSubsolution, metricSubsolution] using h

/-- **Proposition 2.43, `m₀(0) = 0`** (Tran, label `prop: m-0`, `chapter2-HJ.tex`,
lines 1575–1581): for `H(x, p) = ‖p‖ - V(x)` with `V ≥ 0`, `m₀(0) = 0`. -/
theorem maximalSubsolution_norm_sub_zero {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_nonneg : ∀ x, 0 ≤ V x) :
    maximalSubsolution
        (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0 0 = 0 :=
  metricSubsolution_self (zero_mem_admissibleSubsolutionLevels_norm_sub hV_nonneg) 0

/-- **Proposition 2.43, the case `V(0) > 0`** (Tran, label `prop: m-0`, `chapter2-HJ.tex`,
lines 1583–1592): for `H(x, p) = ‖p‖ - V(x)` with `V` bounded, uniformly continuous and
nonnegative, and `V(0) > 0`, `m₀` is not a viscosity supersolution of `‖Dv‖ - V = 0` in `ℝⁿ`: the
zero function touches it from below at the origin. No condition on `n` is needed. -/
theorem maximalSubsolution_norm_sub_not_isStaticViscositySupersolution {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_bdd : Bornology.IsBounded (Set.range V)) (hV_uc : UniformContinuous V)
    (hV_nonneg : ∀ x, 0 ≤ V x) (hV0 : 0 < V 0) :
    ¬ IsStaticViscositySupersolution (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun (x : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - V x)
      (maximalSubsolution
          (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0) := by
  intro hsup
  have h0 : (0 : E n) ∈ AnalysisBase.Convex.frechetSubdiff
      (maximalSubsolution (fun (x : E n) (p : E n) => ‖p‖ - V x) 0) 0 := by
    intro ε hε
    refine Eventually.of_forall fun h => ?_
    have hm := maximalSubsolution_norm_sub_nonneg hV_bdd hV_uc hV_nonneg (0 + h)
    rw [maximalSubsolution_norm_sub_zero hV_nonneg]
    simp only [inner_zero_left, add_zero, zero_add] at hm ⊢
    nlinarith [norm_nonneg h]
  have := hsup.nonneg trivial h0
  simp only [norm_zero] at this
  linarith

/-- **Proposition 2.43, the case `V(0) = 0`** (Tran, label `prop: m-0`, `chapter2-HJ.tex`,
lines 1594–1612): for `H(x, p) = ‖p‖ - V(x)` with `V` bounded, uniformly continuous and
nonnegative, and `V(0) = 0`, `m₀` is a viscosity solution of `‖Dv‖ - V = 0` in `ℝⁿ`.

It is a subsolution in `ℝⁿ` (Corollary 2.41) and a supersolution in `ℝⁿ \ {0}` (Theorem 2.39).
At the origin the book shows that `m₀` is differentiable with `Dm₀(0) = 0`, and concludes; the
test there reads `‖p‖ - V(0) = ‖p‖ ≥ 0` for every subgradient `p`, which holds for every `p`, so
the differentiability is not needed. -/
theorem maximalSubsolution_norm_sub_isStaticViscositySolution {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_bdd : Bornology.IsBounded (Set.range V)) (hV_uc : UniformContinuous V)
    (hV_nonneg : ∀ x, 0 ≤ V x) (hV0 : V 0 = 0) :
    IsStaticViscositySolution (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun (x : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - V x)
      (maximalSubsolution
          (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0) := by
  have hH := isCoerciveStaticHamiltonian_norm_sub hV_bdd hV_uc
  have hμ := zero_mem_admissibleSubsolutionLevels_norm_sub hV_nonneg
  obtain ⟨-, -, -, hsup⟩ := maximalSubsolution_isStaticViscositySolution hH hμ
  have hsub := metricSubsolution_isStaticViscositySubsolution hH hμ 0
  have hΩ : IsOpen (Set.univ \ {0} : Set (E n)) := isOpen_univ.sdiff isClosed_singleton
  refine ⟨?_, ?_⟩
  · intro x hx p hp
    have := hsub x hx p hp
    simpa only [sub_zero] using this
  · rw [isStaticViscositySupersolution_iff_of_isOpen isOpen_univ]
    intro x _ p hp
    by_cases hx0 : x = 0
    · subst hx0
      show 0 ≤ ‖p‖ - V 0
      rw [hV0, sub_zero]
      exact norm_nonneg p
    · have := (isStaticViscositySupersolution_iff_of_isOpen hΩ).1 hsup x ⟨trivial, hx0⟩ p hp
      simpa only [sub_zero] using this

/-- **Proposition 2.43** (Tran, label `prop: m-0`, `chapter2-HJ.tex`, lines 1575–1612): for
`H(x, p) = ‖p‖ - V(x)` with `V` bounded, uniformly continuous and nonnegative, `m₀` is a viscosity
solution of `‖Dv‖ - V = 0` in `ℝⁿ` if and only if `V(0) = 0`. -/
theorem maximalSubsolution_norm_sub_isStaticViscositySolution_iff {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV_bdd : Bornology.IsBounded (Set.range V)) (hV_uc : UniformContinuous V)
    (hV_nonneg : ∀ x, 0 ≤ V x) :
    IsStaticViscositySolution (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun (x : EuclideanSpace ℝ (Fin n)) (_ : ℝ) p => ‖p‖ - V x)
      (maximalSubsolution
          (fun (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) => ‖p‖ - V x) 0) ↔
      V 0 = 0 := by
  constructor
  · intro hsol
    by_contra hne
    exact maximalSubsolution_norm_sub_not_isStaticViscositySupersolution hV_bdd hV_uc hV_nonneg
      (lt_of_le_of_ne (hV_nonneg 0) (Ne.symm hne)) hsol.2
  · exact maximalSubsolution_norm_sub_isStaticViscositySolution hV_bdd hV_uc hV_nonneg

end PDEBase.HamiltonJacobi
