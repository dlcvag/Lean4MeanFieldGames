/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Domains.PeriodicConvolution
import AnalysisBase.Convex.SupergradientLipschitz
import PDEBase.Spec.HamiltonJacobi.StaticViscosity
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.HamiltonJacobi.StaticViscosity
import PDEBase.HamiltonJacobi.StaticComparisonLipschitz

/-!
# The cell problem: uniqueness of the constant

This file formalizes the uniqueness half of Theorem 4.3 (`Cell problem theorem`,
`chapter-periodic.tex`, statement lines 249–252, proof of uniqueness lines 326–344) and the
definition of the constant in Definition 4.4 (lines 255–259) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*.

The torus is not used: a function on `𝕋ⁿ` is a `ℤⁿ`-periodic function on `ℝⁿ`, and the cell
problem `H(y, p + Dv) = c` is posed in `ℝⁿ`, in the viscosity sense of
`IsStaticViscositySolution`.

## Proof outline (the book's)

1. A continuous periodic function is bounded and uniformly continuous in the first variable,
   so a continuous periodic `H` is uniformly continuous on `ℝⁿ × B(0, R)`.
2. A viscosity subsolution of `H(y, p + Dv) = c` has its supergradients in a fixed ball by
   coercivity, so it is Lipschitz (the argument of Lemma 1.32, Lemma 1.33).
3. If `c₁ < c₂`, then for small `δ > 0` the function `v₁` is a subsolution and `v₂` a
   supersolution of `δ w + H(y, p + Dw) = (c₁ + c₂)/2`. Dividing by `δ`, this is the static
   equation `w + G(y, Dw) = 0` of `staticViscosity_comparison_of_lipschitz_right`, so `v₁ ≤ v₂`.
   Applied to `v₁ + C` for every `C`, this is absurd.

## Main declarations

* `PDEBase.HamiltonJacobi.isCellConstant_unique`: uniqueness half of Theorem 4.3.

The definitions `IsPeriodicCoerciveHamiltonian` (the basic assumptions of Chapter 4),
`IsCellSolution` (the cell problem, `Lec31-Cell`) and `IsCellConstant` (Definition 4.4, without
the existence claim) are in `PDEBase.Spec.HamiltonJacobi.CellProblem`.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

/-! ### Cubes, periodic functions and compactness -/

/-- The closed unit cube `[0, 1]ⁿ` in `ℝⁿ`, a fundamental domain of `ℤⁿ`. -/
def cellCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

/-- The unit cube is compact. -/
lemma isCompact_cellCube (n : ℕ) : IsCompact (cellCube n) := by
  have hBc : IsCompact (Set.pi univ (fun _ : Fin n => Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have := hBc.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous
  convert this using 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact hy i (mem_univ i)

/-- Every point of `ℝⁿ` differs from a point of the unit cube by an integer vector. -/
lemma exists_cellCube_shift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ k : Fin n → ℤ, x - WithLp.toLp 2 (fun i => (k i : ℝ)) ∈ cellCube n := by
  refine ⟨fun i => ⌈x i⌉ - 1, fun i => ?_⟩
  have h1 := Int.le_ceil (x i)
  have h2 := Int.ceil_lt_add_one (x i)
  simp only [PiLp.sub_apply, Int.cast_sub, Int.cast_one]
  constructor <;> linarith

/-- A continuous function `H(y, q)`, `ℤⁿ`-periodic in `y`, is bounded on `ℝⁿ × B̄(0, R)`. -/
lemma bounded_of_periodic_fst {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (R : ℝ) :
    ∃ B : ℝ, ∀ y q : EuclideanSpace ℝ (Fin n), ‖q‖ ≤ R → |H y q| ≤ B := by
  have hK : IsCompact (cellCube n ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    (isCompact_cellCube n).prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (hK.image hH.continuous).isBounded
  refine ⟨B, fun y q hq => ?_⟩
  obtain ⟨k, hk⟩ := exists_cellCube_shift y
  have e : H y q = H (y - WithLp.toLp 2 (fun i => (k i : ℝ))) q := by
    have := hH.periodic k (y - WithLp.toLp 2 (fun i => (k i : ℝ))) q
    rwa [sub_add_cancel] at this
  rw [e]
  have := hB (H (y - WithLp.toLp 2 (fun i => (k i : ℝ))) q)
    ⟨(y - WithLp.toLp 2 (fun i => (k i : ℝ)), q), ⟨hk, by simpa using hq⟩, rfl⟩
  simpa using this

/-- The compactness step of Tran's proof (`chapter-periodic.tex`, lines 300–310, repeated at
lines 693–699 of the proof of Theorem 4.9 (b)): periodic, `K`-Lipschitz functions `w j` vanishing
at `0` and reals `a j` in `[-B, B]` have a subsequence along which `w j` converges uniformly on
`ℝⁿ` to a periodic `K`-Lipschitz `v` with `v 0 = 0`, and `a j` converges. Uniform convergence
on the cube `[0, 1]ⁿ`, from Mathlib's Arzelà–Ascoli theorem, is lifted by periodicity. -/
theorem exists_uniform_limit {n : ℕ} (K : ℝ≥0) (B : ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (a : ℕ → ℝ)
    (hL : ∀ j, LipschitzWith K (w j)) (hP : ∀ j, IsPeriodic (w j)) (h0 : ∀ j, w j 0 = 0)
    (ha : ∀ j, |a j| ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ), StrictMono φ ∧
      TendstoUniformly (fun j => w (φ j)) v atTop ∧ Tendsto (fun j => a (φ j)) atTop (𝓝 c) ∧
      LipschitzWith K v ∧ IsPeriodic v ∧ v 0 = 0 := by
  have : CompactSpace (cellCube n) := isCompact_iff_compactSpace.mp (isCompact_cellCube n)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (isCompact_cellCube n).isBounded
  let f : ℕ → (BoundedContinuousFunction (cellCube n) ℝ) := fun j =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => w j x.1, (hL j).continuous.comp continuous_subtype_val⟩
  have hf : ∀ j x, f j x = w j x.1 := fun j x => rfl
  have hbound : ∀ j (x : cellCube n), |w j x.1| ≤ K * R := by
    intro j x
    have := (hL j).dist_le_mul x.1 0
    rw [Real.dist_eq, h0, sub_zero, dist_zero_right] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hR _ x.2) K.coe_nonneg)
  have hKc : IsCompact (closure (Set.range f)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-(K * R)) (K * R)) isCompact_Icc
      (Set.range f) ?_ ?_
    · rintro g x ⟨j, rfl⟩
      exact abs_le.mp (hbound j x)
    · have hlip : ∀ g : Set.range f,
          LipschitzWith K ((g : BoundedContinuousFunction (cellCube n) ℝ) : cellCube n → ℝ) := by
        rintro ⟨_, j, rfl⟩
        exact ((hL j).comp (LipschitzWith.subtype_val (cellCube n))).weaken (by simp)
      exact (LipschitzWith.uniformEquicontinuous _ K hlip).equicontinuous
  have hcomp : IsCompact (closure (Set.range f) ×ˢ Icc (-B) B) := hKc.prod isCompact_Icc
  obtain ⟨⟨g, c⟩, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun j => (f j, a j))
    (fun j => ⟨subset_closure ⟨j, rfl⟩, abs_le.mp (ha j)⟩)
  have hg : Tendsto (fun j => f (φ j)) atTop (𝓝 g) := (continuous_fst.tendsto _).comp hlim
  have hc : Tendsto (fun j => a (φ j)) atTop (𝓝 c) := (continuous_snd.tendsto _).comp hlim
  choose k hk using fun x : EuclideanSpace ℝ (Fin n) => exists_cellCube_shift x
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
    g ⟨x - WithLp.toLp 2 (fun i => (k x i : ℝ)), hk x⟩
  have hwv : ∀ j x, w j x = f j ⟨x - WithLp.toLp 2 (fun i => (k x i : ℝ)), hk x⟩ := by
    intro j x
    have := hP j (k x) (x - WithLp.toLp 2 (fun i => (k x i : ℝ)))
    rw [sub_add_cancel] at this
    exact this
  have hunif : TendstoUniformly (fun j => w (φ j)) v atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hg ε hε] with j hj x
    show dist (v x) (w (φ j) x) < ε
    rw [hwv (φ j) x]
    calc dist (v x) (f (φ j) ⟨x - WithLp.toLp 2 (fun i => (k x i : ℝ)), hk x⟩)
        ≤ dist g (f (φ j)) := BoundedContinuousFunction.dist_coe_le_dist _
      _ < ε := by rw [dist_comm]; exact hj
  have hpt : ∀ x, Tendsto (fun j => w (φ j) x) atTop (𝓝 (v x)) := fun x => hunif.tendsto_at x
  refine ⟨φ, v, c, hφ, hunif, hc, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    exact le_of_tendsto' ((hpt x).dist (hpt y)) fun j => (hL (φ j)).dist_le_mul x y
  · intro k' x
    exact tendsto_nhds_unique (hpt (x + WithLp.toLp 2 (fun i => (k' i : ℝ))))
      ((hpt x).congr fun j => (hP (φ j) k' x).symm)
  · exact tendsto_nhds_unique (hpt 0) (tendsto_const_nhds.congr fun j => (h0 _).symm)

/-! ### Periodic functions -/

private lemma exists_cell_shift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ k : Fin n → ℤ, ∀ i, (x - WithLp.toLp 2 (fun i => (k i : ℝ))) i ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨fun i => ⌈x i⌉ - 1, fun i => ?_⟩
  have h1 := Int.le_ceil (x i)
  have h2 := Int.ceil_lt_add_one (x i)
  simp only [PiLp.sub_apply, Int.cast_sub, Int.cast_one]
  constructor <;> linarith

private lemma isCompact_unit_cube (n : ℕ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (-1 : ℝ) 2} := by
  have hBc : IsCompact (Set.pi univ (fun _ : Fin n => Icc (-1 : ℝ) 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have := hBc.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous
  convert this using 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact hy i (mem_univ i)

/-- A continuous `ℤⁿ`-periodic real function on `ℝⁿ` is bounded. -/
theorem isBounded_range_of_periodic {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (hper : IsPeriodic f) : Bornology.IsBounded (Set.range f) := by
  have hK := (isCompact_unit_cube n).image hf
  refine hK.isBounded.subset ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := exists_cell_shift x
  refine ⟨x - WithLp.toLp 2 (fun i => (k i : ℝ)), fun i => ?_, ?_⟩
  · exact ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  · have := hper k (x - WithLp.toLp 2 (fun i => (k i : ℝ)))
    rw [sub_add_cancel] at this
    exact this.symm

/-- A continuous function on `ℝⁿ × ℝⁿ`, periodic in the first variable, is uniformly continuous
on `ℝⁿ × B̄(0, R)`. -/
theorem uniformContinuousOn_of_periodic_fst {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous (Function.uncurry g))
    (hper : ∀ (k : Fin n → ℤ) (y q : EuclideanSpace ℝ (Fin n)),
      g (y + WithLp.toLp 2 (fun i => (k i : ℝ))) q = g y q) (R : ℝ) :
    UniformContinuousOn (Function.uncurry g)
      (Set.univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) := by
  have hK : IsCompact ({x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (-1 : ℝ) 2} ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    (isCompact_unit_cube n).prod (isCompact_closedBall _ _)
  have huc := hK.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  rintro ⟨y, q⟩ ⟨-, hq⟩ ⟨y', q'⟩ ⟨-, hq'⟩ hd
  rw [Prod.dist_eq, max_lt_iff] at hd
  obtain ⟨hdy, hdq⟩ := hd
  obtain ⟨k, hk⟩ := exists_cell_shift y
  set s : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (k i : ℝ)) with hs
  have hvu : ∀ i, |y' i - y i| ≤ dist y y' := by
    intro i
    have := PiLp.norm_apply_le (y' - y) i
    rw [dist_comm, dist_eq_norm]
    simpa using this
  have hy1 : dist y y' < 1 := lt_of_lt_of_le hdy (min_le_right _ _)
  have hgy : g y q = g (y - s) q := by
    have := hper k (y - s) q
    rw [sub_add_cancel] at this
    exact this
  have hgy' : g y' q' = g (y' - s) q' := by
    have := hper k (y' - s) q'
    rw [sub_add_cancel] at this
    exact this
  have hmem1 : (y - s) ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (-1 : ℝ) 2} := by
    intro i
    exact ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have hmem2 : (y' - s) ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (-1 : ℝ) 2} := by
    intro i
    have h2 := abs_le.1 ((hvu i).trans hy1.le)
    have h3 : (y' - s) i = (y - s) i + (y' i - y i) := by simp
    rw [h3]
    constructor <;> linarith [(hk i).1, (hk i).2, h2.1, h2.2]
  have hdist : dist (y' - s) (y - s) = dist y' y := by simp
  have := h (y - s, q) ⟨hmem1, hq⟩ (y' - s, q') ⟨hmem2, hq'⟩ (by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simp only [dist_sub_right]
      exact lt_of_lt_of_le hdy (min_le_left _ _)
    · exact lt_of_lt_of_le hdq (min_le_left _ _))
  simp only [Function.uncurry_apply_pair] at this ⊢
  rw [hgy, hgy']
  exact this

/-- A continuous periodic Hamiltonian is uniformly continuous on `ℝⁿ × B(0, R)`, the hypothesis
of `staticViscosity_comparison_of_lipschitz_right`. -/
theorem IsPeriodicCoerciveHamiltonian.uniformContinuousOn_ball {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (R : ℝ) :
    UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
  (uniformContinuousOn_of_periodic_fst hH.continuous hH.periodic R).mono
    (prod_mono (Subset.refl _) ball_subset_closedBall)

/-! ### Lipschitz bound -/

/-- **Lipschitz bound for subsolutions** (the argument of Tran's Lemma 1.32, used at
`chapter-periodic.tex`, line 332): a continuous viscosity subsolution of
`H(y, p + Dv) = c` is globally Lipschitz when `H` is coercive uniformly in `y`. -/
theorem IsPeriodicCoerciveHamiltonian.exists_lipschitz_of_subsolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v)
    (hsub : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v) :
    ∃ L : ℝ≥0, LipschitzWith L v := by
  obtain ⟨R, hR⟩ := hH.coercive (c + 1)
  refine ⟨(R + ‖p‖).toNNReal, AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le
    hv fun y q hq => ?_⟩
  have h1 : H y (p + q) - c ≤ 0 := hsub.le_zero trivial hq
  have h2 : ‖p + q‖ < R := by
    by_contra hnot
    have := hR y (p + q) (not_lt.mp hnot)
    linarith
  have h3 : ‖q‖ ≤ ‖p + q‖ + ‖p‖ := by
    have := norm_sub_le (p + q) p
    simpa using this
  exact h3.trans ((by linarith : ‖p + q‖ + ‖p‖ ≤ R + ‖p‖).trans (Real.le_coe_toNNReal _))

/-! ### Comparison for the cell problem -/

/-- **The reduction behind comparison at strict cell levels** (Tran, `chapter-periodic.tex`,
lines 336–339): let `c₁ < c₂`, let `v₁` be a bounded viscosity subsolution of
`H(y, p + Dv) = c₁` and `v₂` a bounded viscosity supersolution of `H(y, p + Dv) = c₂`. For small
`δ > 0` they are a subsolution and a supersolution of the discounted equation
`w + G(y, Dw) = 0` with `G(y, q) = (H(y, p + q) - (c₁ + c₂)/2) / δ`, and `G` is uniformly continuous
on `ℝⁿ × B(0, R)`. So any comparison principle for such discounted equations that applies to
`v₁` and `v₂` gives `v₁ ≤ v₂`. -/
theorem cellComparison_of_discountedComparison {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_uc : ∀ R : ℝ, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (p : EuclideanSpace ℝ (Fin n)) {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₁_bdd : Bornology.IsBounded (Set.range v₁))
    (hv₂_bdd : Bornology.IsBounded (Set.range v₂))
    (h₁ : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c₁) v₁)
    (h₂ : IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - c₂) v₂)
    (hcomp : ∀ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ R > 0, UniformContinuousOn (Function.uncurry G)
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) →
      IsStaticViscositySubsolution Set.univ (fun x r q => r + G x q) v₁ →
      IsStaticViscositySupersolution Set.univ (fun x r q => r + G x q) v₂ →
      ∀ x, v₁ x ≤ v₂ x) :
    ∀ x, v₁ x ≤ v₂ x := by
  obtain ⟨M₁, hM₁⟩ := hv₁_bdd.subset_closedBall (0 : ℝ)
  obtain ⟨M₂, hM₂⟩ := hv₂_bdd.subset_closedBall (0 : ℝ)
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℝ, (∀ x, |v₁ x| ≤ M) ∧ (∀ x, |v₂ x| ≤ M) := by
    refine ⟨max M₁ M₂, fun x => ?_, fun x => ?_⟩
    · have := hM₁ ⟨x, rfl⟩
      simp only [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · have := hM₂ ⟨x, rfl⟩
      simp only [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      exact this.trans (le_max_right _ _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM1 0)
  have hd : 0 < c₂ - c₁ := sub_pos.mpr hc
  obtain ⟨δ, hδ, hδM⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * M < (c₂ - c₁) / 2 := by
    refine ⟨(c₂ - c₁) / (4 * (M + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set m : ℝ := (c₁ + c₂) / 2 with hm
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y q => (H y (p + q) - m) / δ
  have hG_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry G)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
    intro R hR
    have hshift : UniformContinuous
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (z.1, p + z.2)) :=
      uniformContinuous_fst.prodMk (uniformContinuous_const.add uniformContinuous_snd)
    have hcomp : UniformContinuousOn
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => H z.1 (p + z.2))
        (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
      refine (hH_uc (R + ‖p‖)).comp hshift.uniformContinuousOn ?_
      rintro ⟨y, q⟩ ⟨-, hq⟩
      refine ⟨trivial, ?_⟩
      rw [mem_ball_zero_iff] at hq ⊢
      have := norm_add_le p q
      simp only at hq ⊢
      linarith
    have haff : UniformContinuous (fun t : ℝ => (t - m) / δ) :=
      (LipschitzWith.of_dist_le_mul (K := (δ⁻¹).toNNReal) fun a b => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
        have : (a - m) / δ - (b - m) / δ = (a - b) * δ⁻¹ := by ring
        rw [this, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
        exact le_of_eq (mul_comm _ _)).uniformContinuous
    exact haff.comp_uniformContinuousOn hcomp
  refine hcomp G hG_uc ?_ ?_
  · intro y _ q hq
    have h := h₁ y trivial q hq
    simp only at h ⊢
    have hv := (abs_le.mp (hM1 y)).2
    have : (H y (p + q) - m) / δ ≤ -(c₂ - c₁) / 2 / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      rw [hm]; linarith
    have h3 : -(c₂ - c₁) / 2 / δ = -((c₂ - c₁) / 2 / δ) := by ring
    have h4 : M < (c₂ - c₁) / 2 / δ := by
      rw [lt_div_iff₀ hδ]; linarith
    change v₁ y + (H y (p + q) - m) / δ ≤ 0
    linarith
  · intro y _ q hq
    have h := h₂ y trivial q hq
    simp only at h ⊢
    have hv := (abs_le.mp (hM2 y)).1
    have : (c₂ - c₁) / 2 / δ ≤ (H y (p + q) - m) / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      rw [hm]; linarith
    have h4 : M < (c₂ - c₁) / 2 / δ := by
      rw [lt_div_iff₀ hδ]; linarith
    change 0 ≤ v₂ y + (H y (p + q) - m) / δ
    linarith

/-- **Comparison for the discounted cell problem** (Tran, `chapter-periodic.tex`, lines 336–339):
if `c₁ < c₂`, `v₁` is a bounded continuous viscosity subsolution of `H(y, p + Dv) = c₁`, and `v₂`
is a bounded Lipschitz viscosity supersolution of `H(y, p + Dv) = c₂`, then `v₁ ≤ v₂`. It is the
comparison principle for `δ w + H(y, p + Dw) = (c₁ + c₂)/2` with `δ` small, divided by `δ`. -/
theorem IsPeriodicCoerciveHamiltonian.comparison {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hv₁_cont : Continuous v₁) (hv₁_bdd : Bornology.IsBounded (Set.range v₁))
    (hv₂_bdd : Bornology.IsBounded (Set.range v₂)) (hv₂_lip : LipschitzWith L v₂)
    (h₁ : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c₁) v₁)
    (h₂ : IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - c₂) v₂) :
    ∀ x, v₁ x ≤ v₂ x :=
  cellComparison_of_discountedComparison hH.uniformContinuousOn_ball p hc hv₁_bdd hv₂_bdd h₁ h₂
    fun _ hG hsub hsup =>
      staticViscosity_comparison_of_lipschitz_right hG hv₁_bdd hv₁_cont hv₂_bdd hv₂_lip hsub hsup

/-- **Comparison for the discounted cell problem, Lipschitz subsolution**: as
`IsPeriodicCoerciveHamiltonian.comparison`, with the Lipschitz function the subsolution `v₁`
instead of the supersolution (the book's `δ w + H = (c₁ + c₂)/2` comparison, used with the cell
solution as the Lipschitz function). -/
theorem IsPeriodicCoerciveHamiltonian.comparison_of_lipschitz_left {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hv₂_cont : Continuous v₂) (hv₁_bdd : Bornology.IsBounded (Set.range v₁))
    (hv₂_bdd : Bornology.IsBounded (Set.range v₂)) (hv₁_lip : LipschitzWith L v₁)
    (h₁ : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c₁) v₁)
    (h₂ : IsStaticViscositySupersolution Set.univ (fun y _ q => H y (p + q) - c₂) v₂) :
    ∀ x, v₁ x ≤ v₂ x :=
  cellComparison_of_discountedComparison hH.uniformContinuousOn_ball p hc hv₁_bdd hv₂_bdd h₁ h₂
    fun _ hG hsub hsup =>
      staticViscosity_comparison_of_lipschitz_left hG hv₁_bdd hv₁_lip hv₂_bdd hv₂_cont hsub hsup

/-- Adding a constant to a subsolution of an equation that does not depend on the value of the
unknown gives a subsolution. -/
lemma subsolution_add_const {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ y r r' q, F y r q = F y r' q)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (C : ℝ)
    (h : IsStaticViscositySubsolution Set.univ F v) :
    IsStaticViscositySubsolution Set.univ F (fun y => v y + C) := by
  rw [isStaticViscositySubsolution_iff_of_isOpen isOpen_univ]
  intro y _ q hq
  have hq' : q ∈ AnalysisBase.Convex.frechetSuperdiff v y := by
    rw [AnalysisBase.Convex.mem_frechetSuperdiff] at hq ⊢
    intro ε hε
    filter_upwards [hq ε hε] with h hh
    linarith
  rw [hF y _ (v y) q]
  exact h.le_zero trivial hq'

/-- **Uniqueness half of Theorem 4.3** (Tran, `chapter-periodic.tex`, statement lines 249–252,
proof lines 326–344): at most one constant `c` is a constant of the cell problem at `p`. -/
theorem isCellConstant_unique {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) {c₁ c₂ : ℝ}
    (h₁ : IsCellConstant H p c₁) (h₂ : IsCellConstant H p c₂) : c₁ = c₂ := by
  have key : ∀ {c₁ c₂ : ℝ}, IsCellConstant H p c₁ → IsCellConstant H p c₂ → ¬ c₁ < c₂ := by
    intro c₁ c₂ h₁ h₂ hc
    obtain ⟨v₁, hv₁c, hv₁p, hv₁s⟩ := h₁
    obtain ⟨v₂, hv₂c, hv₂p, hv₂s⟩ := h₂
    obtain ⟨L, hL⟩ := hH.exists_lipschitz_of_subsolution p c₂ hv₂c hv₂s.1
    have hv₁b := isBounded_range_of_periodic hv₁c hv₁p
    have hv₂b := isBounded_range_of_periodic hv₂c hv₂p
    set C : ℝ := v₂ 0 - v₁ 0 + 1 with hC
    have hcomp := hH.comparison p hc (v₁ := fun y => v₁ y + C) (v₂ := v₂) (L := L)
      (hv₁c.add continuous_const)
      (by
        obtain ⟨B, hB⟩ := hv₁b.subset_closedBall (0 : ℝ)
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
        refine ⟨B + |C|, ?_⟩
        rintro _ ⟨x, rfl⟩
        have := hB ⟨x, rfl⟩
        simp only [mem_closedBall_zero_iff, Real.norm_eq_abs] at this ⊢
        have := abs_add_le (v₁ x) C
        linarith)
      hv₂b hL
      (subsolution_add_const (fun y r r' q => rfl) C hv₁s.1) hv₂s.2 0
    linarith
  rcases lt_trichotomy c₁ c₂ with h | h | h
  · exact absurd h (key h₁ h₂)
  · exact h
  · exact absurd h (key h₂ h₁)

end PDEBase.HamiltonJacobi
