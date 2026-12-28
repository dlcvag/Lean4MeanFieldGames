/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.MaximalSubsolutionFormulas
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Smoothing
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Paths
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Lagrangian
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Glb
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Front

/-!
# Theorem 2.47: the action formula for the maximal subsolution with a vertex

Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`, lines 1719–1800:
for `H` convex, uniformly superlinear, bounded and uniformly continuous on `ℝⁿ × B(0, R)`, and
`μ ≥ μ_*`, the maximal subsolution `m_μ(x)` is the infimum of `∫₀ᵗ (L(γ, γ') + μ) ds` over
absolutely continuous paths from `0` to `x`.

The proof follows the book. Step 1 (`m_μ ≤ w`) mollifies a subsolution (`Smoothing`). Step 2
shows that `w` is a Lipschitz subsolution by dynamic programming (`dpp`) and a test along
straight segments. The book does not say why `w` is finite; here it is the nonnegativity of the
action of a loop, which follows from the existence of subsolutions at every level above `μ_*`.

## Main declarations

* `PDEBase.HamiltonJacobi.segCost`: the cost of a straight segment.
* `PDEBase.HamiltonJacobi.pathActionSet_dpp`: dynamic programming for the actions.
* `PDEBase.HamiltonJacobi.sub_le_integral_lagrangian_of_ac`: Step 1.
* `PDEBase.HamiltonJacobi.maximalSubsolution_isGLB_pathActionSet_aux`: Theorem 2.47.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace Interval

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The cost `∫₀^{T'} (L(y + (s / T')(x - y), (x - y) / T') + μ) ds` of the straight segment from
`y` to `x` in time `T'`. -/
def segCost {n : ℕ} (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) (T' : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T', (L (y + (s / T') • (x - y)) ((1 / T') • (x - y)) + μ)

/-- **Step 1 of Tran's Theorem 2.47 along an absolutely continuous path** (`chapter2-HJ.tex`,
lines 1740–1768): a global Lipschitz subsolution `v` of `H(x, Dv) = ν` satisfies
`v(γ(t)) - v(γ(0)) ≤ ∫₀ᵗ (L(γ, γ') + ν) ds` for every absolutely continuous path along which
`L(γ, γ')` is integrable. -/
theorem sub_le_integral_lagrangian_of_ac {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
    {ν : ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : v ∈ globalLipschitzSubsolutions H ν)
    {t : ℝ} (ht : 0 < t) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : AbsolutelyContinuousOnInterval γ 0 t)
    (hint : IntervalIntegrable (fun s => lagrangianOfHamiltonian H (γ s) (deriv γ s)) volume 0 t) :
    v (γ t) - v (γ 0) ≤
      ∫ s in (0 : ℝ)..t, (lagrangianOfHamiltonian H (γ s) (deriv γ s) + ν) := by
  obtain ⟨⟨K, hK⟩, hsub⟩ := hv
  refine subsolution_sub_le_integral_of_ac hH_bdd hH_uc hH_conv hK hsub ht hγ
    (F := fun s => lagrangianOfHamiltonian H (γ s) (deriv γ s) + ν)
    (hint.add intervalIntegrable_const) (C := 1) ?_
  refine Filter.Eventually.of_forall fun s q η hη hq => ?_
  have := inner_le_lagrangianOfHamiltonian_add hH_bdd hH_conv hH_sup (γ s) q (deriv γ s)
  linarith

/-- **Dynamic programming for the actions** (Tran, proof of Theorem 2.47, Step 2,
`chapter2-HJ.tex`, lines 1771–1780): the action of a path from `0` to `y`, followed by the
straight segment from `y` to `x` in time `T'`, is the action of a path from `0` to `x`. -/
theorem pathActionSet_dpp {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hcont : Continuous (Function.uncurry (lagrangianOfHamiltonian H)))
    {y x : EuclideanSpace ℝ (Fin n)} {T' A₀ : ℝ} (hT' : 0 < T')
    (hA₀ : A₀ ∈ pathActionSet (lagrangianOfHamiltonian H) μ {0} y) :
    A₀ + segCost (lagrangianOfHamiltonian H) μ y x T' ∈
      pathActionSet (lagrangianOfHamiltonian H) μ {0} x := by
  obtain ⟨t, ht, γ, hac, hγ0, hγt, hint, rfl⟩ := hA₀
  set L := lagrangianOfHamiltonian H with hL
  set ζ : ℝ → EuclideanSpace ℝ (Fin n) := concatPath γ (segPath y x t T') t with hζ
  have hσcont : Continuous (segPath y x t T') := by
    obtain ⟨M, hM⟩ := exists_lipschitzWith_segPath y x t T'
    exact hM.continuous
  have hint₁ : IntervalIntegrable (fun s => L (γ s) (deriv γ s) + μ) volume 0 t :=
    hint.add intervalIntegrable_const
  have hint₂ : IntervalIntegrable
      (fun s => L (segPath y x t T' s) (deriv (segPath y x t T') s) + μ) volume t (t + T') := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [deriv_segPath]
    exact (hcont.comp (hσcont.prodMk continuous_const)).add continuous_const
  obtain ⟨hintζ, hsum⟩ := integral_concatPath (fun z v => L z v + μ) (γ := γ)
    (σ := segPath y x t T') ht.le hT'.le hint₁ hint₂
  have hseg : ∫ s in t..(t + T'), (L (segPath y x t T' s) (deriv (segPath y x t T') s) + μ) =
      segCost L μ y x T' := by
    simp only [deriv_segPath, segPath, segCost]
    have := intervalIntegral.integral_comp_sub_right
      (fun s => L (y + (s / T') • (x - y)) ((1 / T') • (x - y)) + μ) (a := t) (b := t + T') t
    rw [this]
    simp
  refine ⟨t + T', by linarith, ζ, ?_, ?_, ?_, ?_, ?_⟩
  · exact absolutelyContinuousOnInterval_concatPath ht.le hT'.le hac
      (absolutelyContinuousOnInterval_segPath y x t T' _ _) (by rw [hγt, segPath_start])
  · rw [hζ, concatPath_apply_left _ _ ht.le]; exact hγ0
  · rw [hζ, concatPath_apply_right _ _ (by linarith), segPath_end y x hT'.ne']
  · have := hintζ.sub (intervalIntegrable_const (c := μ) (μ := volume) (a := 0) (b := t + T'))
    simpa using this
  · rw [hsum, hseg]

/-- **Loops have nonnegative action** (the book uses this implicitly for `w(0) = 0`): if
`μ_* ≤ μ`, every path from `0` to `0` has action `≥ 0`. -/
theorem nonneg_of_mem_pathActionSet_zero {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
    (hμ : criticalSubsolutionLevel H ≤ μ) {A : ℝ}
    (hA : A ∈ pathActionSet (lagrangianOfHamiltonian H) μ {0} 0) : 0 ≤ A := by
  have hcoer := isCoerciveStaticHamiltonian_of_superlinear hH_bdd hH_uc hH_sup
  obtain ⟨t, ht, γ, hac, hγ0, hγt, hint, rfl⟩ := hA
  have hγ0' : γ 0 = 0 := hγ0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ν : ℝ := μ + ε / (2 * t) with hν
  have hνμ : μ < ν := by rw [hν]; have : 0 < ε / (2 * t) := by positivity
                         linarith
  have hne := admissibleSubsolutionLevels_nonempty hcoer
  have hlt : sInf (admissibleSubsolutionLevels H) < ν := lt_of_le_of_lt hμ hνμ
  obtain ⟨ν', hν'mem, hν'lt⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨v, hv⟩ := admissibleSubsolutionLevels_upperClosed hν'mem hν'lt.le
  have key := sub_le_integral_lagrangian_of_ac hH_bdd hH_uc hH_conv hH_sup hv ht hac hint
  rw [hγt, hγ0', sub_self] at key
  have hsplit : ∫ s in (0 : ℝ)..t, (lagrangianOfHamiltonian H (γ s) (deriv γ s) + ν) =
      (∫ s in (0 : ℝ)..t, (lagrangianOfHamiltonian H (γ s) (deriv γ s) + μ)) +
        t * (ν - μ) := by
    have h1 : ∀ s, lagrangianOfHamiltonian H (γ s) (deriv γ s) + ν =
        (lagrangianOfHamiltonian H (γ s) (deriv γ s) + μ) + (ν - μ) := fun s => by ring
    simp only [h1]
    rw [intervalIntegral.integral_add (hint.add intervalIntegrable_const)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    simp
  rw [hsplit] at key
  have : t * (ν - μ) = ε / 2 := by rw [hν]; field_simp; ring
  linarith

/-- A jointly continuous function of two variables is continuous in the first one. -/
theorem continuous_apply_right {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β → γ} [TopologicalSpace γ] (hf : Continuous (Function.uncurry f)) (b : β) :
    Continuous (fun a => f a b) :=
  hf.comp (continuous_id.prodMk continuous_const)

/-- The cost of a straight segment of duration `T' ≥ ‖x - y‖` is at most `T' * C₁`, where
`C₁ = M + |μ|` and `M` bounds `|L|` on `ℝⁿ × B(0, 2)`. -/
theorem segCost_le {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ M : ℝ}
    (hcont : Continuous (Function.uncurry L))
    (hM : ∀ x v, ‖v‖ < 2 → |L x v| ≤ M) {y x : EuclideanSpace ℝ (Fin n)} {T' : ℝ}
    (hT' : 0 < T') (hle : ‖x - y‖ ≤ T') : segCost L μ y x T' ≤ T' * (M + |μ|) := by
  have hint : IntervalIntegrable
      (fun s => L (y + (s / T') • (x - y)) ((1 / T') • (x - y)) + μ) volume 0 T' := by
    refine Continuous.intervalIntegrable ?_ _ _
    have hc : Continuous (fun s : ℝ => y + (s / T') • (x - y)) := by fun_prop
    exact (hcont.comp (hc.prodMk continuous_const)).add continuous_const
  have hmono := intervalIntegral.integral_mono_on hT'.le hint
    (intervalIntegrable_const (c := M + |μ|)) (fun s _ => by
      have hv : ‖(1 / T') • (x - y)‖ < 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / T'), one_div,
          inv_mul_lt_iff₀ hT']
        linarith
      have := hM (y + (s / T') • (x - y)) _ hv
      have h2 := (abs_le.mp this).2
      have h3 := le_abs_self μ
      linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  exact hmono

/-- A function `w` with the dynamic programming inequality `w(x) ≤ w(y) + segCost y x T'` is
Lipschitz. -/
theorem lipschitzWith_of_dpp {n : ℕ} {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ M : ℝ} (hcont : Continuous (Function.uncurry L)) (hM : ∀ x v, ‖v‖ < 2 → |L x v| ≤ M)
    (hM0 : 0 ≤ M) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdpp : ∀ y x' : EuclideanSpace ℝ (Fin n), ∀ T' : ℝ, 0 < T' →
      w x' ≤ w y + segCost L μ y x' T') :
    ∃ K : ℝ≥0, LipschitzWith K w := by
  set C₁ : ℝ := M + |μ| with hC₁
  have hC₁nn : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hlip : ∀ x' y : EuclideanSpace ℝ (Fin n), w x' ≤ w y + C₁ * ‖x' - y‖ := by
    intro x' y
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set T' : ℝ := ‖x' - y‖ + ε / (C₁ + 1) with hT'
    have hpos : 0 < ε / (C₁ + 1) := by positivity
    have hT'pos : 0 < T' := by positivity
    have h1 := hdpp y x' T' hT'pos
    have h2 := segCost_le (μ := μ) hcont hM hT'pos (by rw [hT']; linarith)
    have h3 : T' * C₁ ≤ C₁ * ‖x' - y‖ + ε := by
      rw [hT']
      have : ε / (C₁ + 1) * C₁ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      nlinarith
    linarith
  refine ⟨C₁.toNNReal, LipschitzWith.of_dist_le_mul fun x' y => ?_⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC₁nn, abs_le]
  have h1 := hlip x' y
  have h2 := hlip y x'
  rw [norm_sub_rev] at h2
  constructor <;> linarith

/-- A function `w` with the dynamic programming inequality `w(x) ≤ w(y) + segCost y x T'` is a
static viscosity subsolution of `H(x, Dw) - μ ≤ 0` (Tran, proof of Theorem 2.47, Step 2,
`chapter2-HJ.tex`, lines 1781–1800). -/
theorem isStaticViscositySubsolution_of_dpp {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hcont : Continuous (Function.uncurry (lagrangianOfHamiltonian H)))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdpp : ∀ y x' : EuclideanSpace ℝ (Fin n), ∀ T' : ℝ, 0 < T' →
      w x' ≤ w y + segCost (lagrangianOfHamiltonian H) μ y x' T') :
    IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - μ) w := by
  intro x' _ p hp
  show H x' p - μ ≤ 0
  have : H x' p ≤ μ := by
    refine hamiltonian_le_of_inner_le hH_conv hH_sup fun v => ?_
    refine inner_le_of_local_dpp hp fun c' hc' => ?_
    set gap : ℝ := c' - (lagrangianOfHamiltonian H x' v + μ) with hgap
    have hgappos : 0 < gap := by rw [hgap]; linarith
    have hcv := continuous_apply_right hcont v
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hcv.continuousAt gap hgappos
    have hδ2 : 0 < δ / (‖v‖ + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδ2] with s hs
    have hs0 : 0 < s := hs.1
    have h1 := hdpp (x' - s • v) x' s hs0
    have hxy : x' - (x' - s • v) = s • v := sub_sub_cancel _ _
    have h2 : segCost (lagrangianOfHamiltonian H) μ (x' - s • v) x' s ≤ s * c' := by
      have hint : IntervalIntegrable
          (fun r => lagrangianOfHamiltonian H (x' - s • v + (r / s) • (x' - (x' - s • v)))
            ((1 / s) • (x' - (x' - s • v))) + μ) volume 0 s := by
        refine Continuous.intervalIntegrable ?_ _ _
        have hc : Continuous (fun r : ℝ => x' - s • v + (r / s) • (x' - (x' - s • v))) := by
          fun_prop
        exact (hcont.comp (hc.prodMk continuous_const)).add continuous_const
      have hmono := intervalIntegral.integral_mono_on hs0.le hint
        (intervalIntegrable_const (c := c')) (fun r hr => by
          have e2 : (1 / s) • (x' - (x' - s • v)) = v := by
            rw [hxy, smul_smul, one_div, inv_mul_cancel₀ hs0.ne', one_smul]
          have e3 : x' - s • v + (r / s) • (x' - (x' - s • v)) = x' + (r - s) • v := by
            rw [hxy, smul_smul, div_mul_cancel₀ _ hs0.ne', sub_smul]; abel
          rw [e2, e3]
          have hdist : dist (x' + (r - s) • v) x' < δ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonpos (by linarith [hr.2])]
            have h4 : -(r - s) ≤ s := by linarith [hr.1]
            calc -(r - s) * ‖v‖ ≤ s * ‖v‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg v)
              _ ≤ s * (‖v‖ + 1) := by nlinarith
              _ < δ / (‖v‖ + 1) * (‖v‖ + 1) :=
                  mul_lt_mul_of_pos_right hs.2 (by positivity)
              _ = δ := by field_simp
          have := hδ' hdist
          rw [Real.dist_eq] at this
          have h5 := (abs_lt.mp this).2
          rw [hgap] at h5
          linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      exact hmono
    linarith
  linarith

/-- **Tran's Theorem 2.47, the proof** (`chapter2-HJ.tex`, lines 1719–1800). -/
theorem maximalSubsolution_isGLB_pathActionSet_aux {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
    {μ : ℝ} (hμ : criticalSubsolutionLevel H ≤ μ) (x : EuclideanSpace ℝ (Fin n)) :
    IsGLB (pathActionSet (lagrangianOfHamiltonian H) μ {0} x) (maximalSubsolution H μ x) := by
  have hcont := continuous_lagrangianOfHamiltonian hH_bdd hH_uc hH_conv hH_sup
  have hnn0 := fun {A : ℝ} (hA : A ∈ pathActionSet (lagrangianOfHamiltonian H) μ {0} 0) =>
    nonneg_of_mem_pathActionSet_zero hH_bdd hH_uc hH_conv hH_sup hμ hA
  obtain ⟨M₂, hM₂⟩ := lagrangianOfHamiltonian_bounded_on_ball hH_bdd hH_conv hH_sup
    (R := 2) two_pos
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 0 (by simp))
  set L := lagrangianOfHamiltonian H with hL
  set P : EuclideanSpace ℝ (Fin n) → Set ℝ := fun y => pathActionSet L μ {0} y with hP
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => sInf (P y) with hw
  have hbaseT : ∀ t : ℝ, 0 < t → (∫ _ in (0 : ℝ)..t, (L 0 0 + μ)) ∈ P 0 := by
    intro t ht
    refine ⟨t, ht, fun _ => 0, (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin n))).lipschitzOnWith
      |>.absolutelyContinuousOnInterval, rfl, rfl, ?_, ?_⟩
    · simp
    · simp
  have hne : ∀ y, (P y).Nonempty := fun y =>
    ⟨_, pathActionSet_dpp (x := y) (T' := 1) hcont one_pos (hbaseT 1 one_pos)⟩
  have hbdd : ∀ y, BddBelow (P y) := fun y =>
    ⟨-segCost L μ y 0 1, fun A hA => by
      have := hnn0 (pathActionSet_dpp (x := 0) (T' := 1) hcont one_pos hA)
      linarith⟩
  have hdpp : ∀ y x' : EuclideanSpace ℝ (Fin n), ∀ T' : ℝ, 0 < T' →
      w x' ≤ w y + segCost L μ y x' T' := by
    intro y x' T' hT'
    have : w x' - segCost L μ y x' T' ≤ w y := by
      refine le_csInf (hne y) fun A hA => ?_
      have := csInf_le (hbdd x') (pathActionSet_dpp hcont hT' hA)
      have h2 : w x' ≤ A + segCost L μ y x' T' := this
      linarith
    linarith
  obtain ⟨K, hK⟩ := lipschitzWith_of_dpp (μ := μ) hcont hM₂ hM₂0 hdpp
  have hwsub := isStaticViscositySubsolution_of_dpp (μ := μ) hcont hH_conv hH_sup hdpp
  have hwG : w ∈ globalLipschitzSubsolutions H μ := ⟨⟨K, hK⟩, hwsub⟩
  have hw0 : w 0 = 0 := by
    refine le_antisymm ?_ (le_csInf (hne 0) fun A hA => hnn0 hA)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set t : ℝ := ε / (|L 0 0 + μ| + 1) with ht
    have htpos : 0 < t := by positivity
    have h1 := csInf_le (hbdd 0) (hbaseT t htpos)
    have h2 : w 0 ≤ ∫ _ in (0 : ℝ)..t, (L 0 0 + μ) := h1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
    have h3 : t * (L 0 0 + μ) ≤ ε := by
      calc t * (L 0 0 + μ) ≤ t * |L 0 0 + μ| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) htpos.le
        _ ≤ t * (|L 0 0 + μ| + 1) := by nlinarith
        _ = ε := by rw [ht]; field_simp
    linarith
  refine isGLB_maximalSubsolution_of hwG hw0 (hne x) rfl fun v hv A hA => ?_
  obtain ⟨t, ht, γ, hac, hγ0, hγt, hint, rfl⟩ := hA
  have hγ0' : γ 0 = 0 := hγ0
  have key := sub_le_integral_lagrangian_of_ac hH_bdd hH_uc hH_conv hH_sup hv ht hac hint
  rw [hγt, hγ0'] at key
  exact key

end PDEBase.HamiltonJacobi

end
