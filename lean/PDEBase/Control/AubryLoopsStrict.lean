/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLoopsLoops
import PDEBase.HamiltonJacobi.AubrySet.Strict

/-!
# The action inequality for a strict subsolution

Helper file for `PDEBase.Control.AubryLagrangian`, for Step 1 of the proof of Theorem 7.42 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines
1814–1853).

If `y` is not in the projected Aubry set, there is a Lipschitz periodic subsolution `w` of
`H(x, Dw) = c` that is differentiable on `B(y, ρ)` with `H(z, Dw(z)) ≤ c - η` there
(`exists_strict_subsolution_of_not_mem`). The book integrates `ξ' · Dw(ξ) ≤ L(ξ, ξ') + H(ξ, Dw(ξ))`
along the path `ξ` while it is in the ball. To avoid the chain rule for the nondifferentiable `w`,
the same is done here with Step 1 for the Hamiltonian `H + η χ`, where `χ` is a periodic bump
function that is positive exactly near `y + ℤⁿ`: `w` is a subsolution of `H + η χ = c`, whose
Lagrangian is `L - η χ`, so that
`w(γ b) - w(γ a) + η ∫ₐᵇ χ(γ) ≤ ∫ₐᵇ (L(γ, γ') + c)` for every curve.

## Main declarations

* `PDEBase.Control.sub_le_of_isActionCurve_of_hamiltonian`: Step 1 for a general Hamiltonian
* `PDEBase.Control.periodicBump`
* `PDEBase.Control.strict_lower_bound`: the action inequality for a strict subsolution
* `PDEBase.Control.not_mem_loops_of_not_mem_aubry`: Step 1 of Theorem 7.42 -/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral Metric

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- **Step 1 along a curve for a general Hamiltonian** (Tran, proof of Theorem 2.47,
`chapter2-HJ.tex`, lines 1740–1768): if `H` is bounded and uniformly continuous on
`ℝⁿ × B(0, R)`, convex and superlinear, a Lipschitz subsolution `v` of `H(x, Dv) = ν` satisfies
`v(γ b) - v(γ a) ≤ ∫ₐᵇ (L'(γ, ω) + ν)` along every curve for the Legendre transform `L'` of
`H`. -/
theorem sub_le_of_isActionCurve_of_hamiltonian {H L' : Euc n → Euc n → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : Euc n) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
    (hLH : lagrangianOfHamiltonian H = L') {ν : ℝ} {v : Euc n → ℝ}
    (hv : v ∈ globalLipschitzSubsolutions H ν) {γ ω : ℝ → Euc n} {a b : ℝ}
    (h : IsActionCurve L' γ ω a b) : v (γ b) - v (γ a) ≤ actionOf L' ν γ ω a b := by
  obtain ⟨ω', ⟨hω1, hω2⟩, hpath0, heq⟩ := h.exists_path ν
  have ht : 0 < b - a := by linarith [h.lt]
  have hac := absolutelyContinuousOnInterval_path (x := γ b) hω1
  have hae := ae_lagrangian_path_eq (L := L') (x := γ b) hω1
  have hint : IntervalIntegrable
      (fun s => lagrangianOfHamiltonian H (path (γ b) (b - a) ω' s)
        (deriv (path (γ b) (b - a) ω') s)) volume 0 (b - a) := by
    rw [hLH]
    refine intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp hω2).congr
      ((ae_restrict_iff' measurableSet_uIoc).mpr ?_))
    filter_upwards [hae] with s hs hmem
    exact (hs hmem).symm
  have key := sub_le_integral_lagrangian_of_ac hH_bdd hH_uc hH_conv hH_sup hv ht hac hint
  rw [hLH] at key
  have hcongr : ∫ s in (0 : ℝ)..(b - a),
      (L' (path (γ b) (b - a) ω' s) (deriv (path (γ b) (b - a) ω') s) + ν) =
      ∫ s in (0 : ℝ)..(b - a), (L' (path (γ b) (b - a) ω' s) (ω' s) + ν) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hmem
    rw [hs hmem]
  rw [hcongr, path_self, hpath0] at key
  rw [heq]
  exact key

/-- The set `y + ℤⁿ` of the lattice translates of `y`. -/
def baseLattice (y : Euc n) : Set (Euc n) := Set.range fun k : Fin n → ℤ => y + latticeVec k

/-- **The periodic bump function** `χ(x) = max (1 - 2 dist(x, y + ℤⁿ) / ρ, 0)`: `ℤⁿ`-periodic,
between `0` and `1`, positive exactly at the points at distance `< ρ / 2` of `y + ℤⁿ`, and at least
`1 / 2` at the points at distance `≤ ρ / 4`. -/
def periodicBump (y : Euc n) (ρ : ℝ) (x : Euc n) : ℝ :=
  max (1 - 2 * infDist x (baseLattice y) / ρ) 0

lemma periodicBump_nonneg (y : Euc n) (ρ : ℝ) (x : Euc n) : 0 ≤ periodicBump y ρ x :=
  le_max_right _ _

lemma periodicBump_le_one (y : Euc n) {ρ : ℝ} (hρ : 0 < ρ) (x : Euc n) :
    periodicBump y ρ x ≤ 1 := by
  refine max_le ?_ zero_le_one
  have : 0 ≤ 2 * infDist x (baseLattice y) / ρ := by
    have := infDist_nonneg (x := x) (s := baseLattice y)
    positivity
  linarith

lemma periodicBump_lipschitz (y : Euc n) {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (Real.toNNReal (2 / ρ)) (periodicBump y ρ) := by
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have h1 := infDist_le_infDist_add_dist (x := x) (y := x') (s := baseLattice y)
  have h2 := infDist_le_infDist_add_dist (x := x') (y := x) (s := baseLattice y)
  rw [dist_comm x' x] at h2
  have hd : |infDist x (baseLattice y) - infDist x' (baseLattice y)| ≤ dist x x' :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
  have e : (1 - 2 * infDist x (baseLattice y) / ρ) - (1 - 2 * infDist x' (baseLattice y) / ρ) =
      -(2 / ρ) * (infDist x (baseLattice y) - infDist x' (baseLattice y)) := by ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / ρ)]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

lemma periodicBump_uniformContinuous (y : Euc n) {ρ : ℝ} (hρ : 0 < ρ) :
    UniformContinuous (periodicBump y ρ) :=
  (periodicBump_lipschitz y hρ).uniformContinuous

lemma periodicBump_continuous (y : Euc n) {ρ : ℝ} (hρ : 0 < ρ) : Continuous (periodicBump y ρ) :=
  (periodicBump_lipschitz y hρ).continuous

/-- The bump is positive only near `y + ℤⁿ`. -/
lemma exists_lattice_of_periodicBump_pos (y : Euc n) {ρ : ℝ} (hρ : 0 < ρ) {x : Euc n}
    (hx : 0 < periodicBump y ρ x) : ∃ k : Fin n → ℤ, dist x (y + latticeVec k) < ρ / 2 := by
  have hne : (baseLattice y).Nonempty := ⟨y + latticeVec 0, 0, rfl⟩
  have h1 : infDist x (baseLattice y) < ρ / 2 := by
    by_contra hge
    push_neg at hge
    have : 1 - 2 * infDist x (baseLattice y) / ρ ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hρ]; linarith
    have h2 : periodicBump y ρ x ≤ 0 := max_le this le_rfl
    linarith
  obtain ⟨z, ⟨k, rfl⟩, hz⟩ := (infDist_lt_iff hne).1 h1
  exact ⟨k, hz⟩

/-- The bump is at least `1 / 2` within `ρ / 4` of `y + ℤⁿ`. -/
lemma periodicBump_ge_half (y : Euc n) {ρ : ℝ} (hρ : 0 < ρ) {x : Euc n} (k : Fin n → ℤ)
    (hx : dist x (y + latticeVec k) ≤ ρ / 4) : 1 / 2 ≤ periodicBump y ρ x := by
  have h1 : infDist x (baseLattice y) ≤ ρ / 4 :=
    (infDist_le_dist_of_mem (show y + latticeVec k ∈ baseLattice y from ⟨k, rfl⟩)).trans hx
  refine le_trans ?_ (le_max_left _ _)
  have : 2 * infDist x (baseLattice y) / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]; linarith
  linarith

/-- `H + η χ`, the Hamiltonian for which a strict subsolution is a subsolution. -/
def strictHamiltonian (L : Euc n → Euc n → ℝ) (y : Euc n) (ρ η : ℝ) (x p : Euc n) : ℝ :=
  hamOfTonelli L x p + η * periodicBump y ρ x

/-- The Legendre transform of `H + η χ` is `L - η χ`. -/
lemma lagrangianOfHamiltonian_strictHamiltonian (hL : IsPeriodicTonelli L θ) (y : Euc n) (ρ : ℝ)
    {η : ℝ} (hη : 0 ≤ η) :
    lagrangianOfHamiltonian (strictHamiltonian L y ρ η) =
      fun x v => L x v - η * periodicBump y ρ x := by
  funext x v
  have hconv : ConvexOn ℝ Set.univ (strictHamiltonian L y ρ η x) :=
    (convexOn_hamOfTonelli hL x).add (convexOn_const (η * periodicBump y ρ x) convex_univ)
  have hsup : Superlinear (strictHamiltonian L y ρ η x) := by
    refine Filter.tendsto_atTop_mono (fun p => ?_) (superlinear_hamOfTonelli hL x)
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg p)
    have := mul_nonneg hη (periodicBump_nonneg y ρ x)
    simp only [strictHamiltonian]
    linarith
  rw [lagrangianOfHamiltonian_eq_iSup hconv hsup v]
  show _ = L x v - η * periodicBump y ρ x
  set g : ℝ := η * periodicBump y ρ x with hg
  set F : Euc n → ℝ := fun p => inner ℝ p v - hamOfTonelli L x p with hF
  have hFle : ∀ p, F p ≤ L x v := fun p => by
    have := inner_sub_le_hamOfTonelli hL x p v
    simp only [hF]
    linarith
  have hFb : BddAbove (range F) := ⟨L x v, by rintro _ ⟨p, rfl⟩; exact hFle p⟩
  have hFg : ∀ p, inner ℝ p v - strictHamiltonian L y ρ η x p = F p - g := fun p => by
    simp only [strictHamiltonian, hF, hg]
    ring
  simp_rw [hFg]
  have hsupF : ⨆ p, F p = L x v := by
    have := lagrangianOfHamiltonian_eq_iSup (convexOn_hamOfTonelli hL x)
      (superlinear_hamOfTonelli hL x) v
    rw [lagrangianOfHamiltonian_hamOfTonelli hL] at this
    exact this.symm
  have hFgb : BddAbove (range fun p => F p - g) :=
    ⟨L x v - g, by rintro _ ⟨p, rfl⟩; linarith [hFle p]⟩
  rw [← hsupF]
  apply le_antisymm
  · exact ciSup_le fun p => by linarith [le_ciSup hFb p]
  · have : ⨆ p, F p ≤ (⨆ p, (F p - g)) + g :=
      ciSup_le fun p => by linarith [le_ciSup hFgb p]
    linarith

lemma strictHamiltonian_bdd (hL : IsPeriodicTonelli L θ) (y : Euc n) {ρ : ℝ} (hρ : 0 < ρ)
    {η : ℝ} (hη : 0 ≤ η) :
    ∀ R > 0, ∃ M, ∀ x q : Euc n, ‖q‖ < R → |strictHamiltonian L y ρ η x q| ≤ M := by
  intro R hR
  obtain ⟨M, hM⟩ := hamOfTonelli_bdd hL R hR
  refine ⟨M + η, fun x q hq => ?_⟩
  have h1 := hM x q hq
  have h2 := periodicBump_nonneg y ρ x
  have h3 := periodicBump_le_one y hρ x
  simp only [strictHamiltonian]
  have h4 : |η * periodicBump y ρ x| ≤ η := by
    rw [abs_of_nonneg (mul_nonneg hη h2)]
    nlinarith
  exact (abs_add_le _ _).trans (by linarith)

lemma strictHamiltonian_uc (hL : IsPeriodicTonelli L θ) (y : Euc n) {ρ : ℝ} (hρ : 0 < ρ)
    (η : ℝ) :
    ∀ R > 0, UniformContinuousOn (Function.uncurry (strictHamiltonian L y ρ η))
      (Set.univ ×ˢ Metric.ball (0 : Euc n) R) := by
  intro R hR
  have hA := (isPeriodicCoerciveHamiltonian_hamOfTonelli hL).uniformContinuousOn_ball R
  rw [uniformContinuousOn_iff_restrict] at hA ⊢
  have hB : UniformContinuous fun z : (Set.univ ×ˢ Metric.ball (0 : Euc n) R : Set (Euc n × Euc n))
      =>
      η * periodicBump y ρ (z : Euc n × Euc n).1 := by
    have h1 : UniformContinuous fun z : (Set.univ ×ˢ Metric.ball (0 : Euc n) R :
        Set (Euc n × Euc n)) => periodicBump y ρ (z : Euc n × Euc n).1 :=
      (periodicBump_uniformContinuous y hρ).comp
        (uniformContinuous_fst.comp uniformContinuous_subtype_val)
    exact h1.const_smul η
  exact hA.add hB

lemma strictHamiltonian_sup (hL : IsPeriodicTonelli L θ) (y : Euc n) (ρ : ℝ) {η : ℝ}
    (hη : 0 ≤ η) :
    ∀ K : ℝ, ∃ R : ℝ, ∀ x q : Euc n, R ≤ ‖q‖ → K * ‖q‖ ≤ strictHamiltonian L y ρ η x q := by
  intro K
  obtain ⟨R, hR⟩ := hamOfTonelli_superlinear hL K
  refine ⟨R, fun x q hq => ?_⟩
  have := hR x q hq
  have := mul_nonneg hη (periodicBump_nonneg y ρ x)
  simp only [strictHamiltonian]
  linarith

/-- A strict subsolution is a subsolution of `H + η χ = c`. -/
lemma mem_globalLipschitzSubsolutions_strict (hL : IsPeriodicTonelli L θ) {c : ℝ}
    {w : Euc n → ℝ} (hw : w ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c) {y : Euc n}
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hstrict : ∀ z ∈ ball y ρ, DifferentiableAt ℝ w z ∧
      hamOfTonelli L z (gradient w z) ≤ c - η) :
    w ∈ globalLipschitzSubsolutions (strictHamiltonian L y ρ η) c := by
  refine ⟨hw.1, ?_⟩
  intro x _ p hp
  have h1 := hw.2.2 x (mem_univ x) p hp
  change strictHamiltonian L y ρ η x p - c ≤ 0
  by_cases hχ : periodicBump y ρ x = 0
  · simp only [strictHamiltonian, hχ, mul_zero, add_zero]
    exact h1
  · have hpos : 0 < periodicBump y ρ x :=
      lt_of_le_of_ne (periodicBump_nonneg y ρ x) (Ne.symm hχ)
    obtain ⟨k, hk⟩ := exists_lattice_of_periodicBump_pos y hρ hpos
    obtain ⟨z, rfl⟩ : ∃ z, x = z + latticeVec k := ⟨x - latticeVec k, by simp⟩
    have hzball : z ∈ ball y ρ := by
      rw [mem_ball]
      rw [dist_add_right] at hk
      linarith
    obtain ⟨hd, hH⟩ := hstrict z hzball
    have hdx : DifferentiableAt ℝ w (z + latticeVec k) :=
      (differentiableAt_add_lattice_iff_of_isPeriodic hw.2.1 z k).2 hd
    have hgx : gradient w (z + latticeVec k) = gradient w z :=
      gradient_add_lattice_of_isPeriodic hw.2.1 z k
    have hp' : p = gradient w (z + latticeVec k) := by
      have hsing :=
        (AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient hdx).1
      rw [frechetSuperdiffWithin_univ, hsing, Set.mem_singleton_iff] at hp
      exact hp
    have hHx : hamOfTonelli L (z + latticeVec k) p ≤ c - η := by
      rw [hp', hgx, hamOfTonelli_periodic hL k z]
      exact hH
    have h3 := mul_le_mul_of_nonneg_left (periodicBump_le_one y hρ (z + latticeVec k)) hη
    simp only [strictHamiltonian]
    linarith

/-- The continuous bump along a curve is integrable. -/
lemma intervalIntegrable_periodicBump_comp {γ ω : ℝ → Euc n} {a b : ℝ}
    (h : IsActionCurve L γ ω a b) (y : Euc n) {ρ : ℝ} (hρ : 0 < ρ) :
    IntervalIntegrable (fun s => periodicBump y ρ (γ s)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le h.lt.le]
  exact (periodicBump_continuous y hρ).comp_continuousOn h.continuousOn

/-- **The action inequality for a strict subsolution** (Tran, proof of Theorem 7.42, Step 1,
`chapter-weakkam.tex`, lines 1830–1853): if `w` is a Lipschitz periodic subsolution with
`H(z, Dw(z)) ≤ c - η` on `B(y, ρ)`, then for every curve
`w(γ b) - w(γ a) + η ∫ₐᵇ χ(γ) ≤ ∫ₐᵇ (L(γ, ω) + c)`, where `χ` is the periodic bump of `y + ℤⁿ`
(`periodicBump`), at least `1 / 2` within `ρ / 4` of `y + ℤⁿ`. -/
theorem strict_lower_bound (hL : IsPeriodicTonelli L θ) {c : ℝ} {w : Euc n → ℝ}
    (hw : w ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c) {y : Euc n} {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hstrict : ∀ z ∈ ball y ρ, DifferentiableAt ℝ w z ∧
      hamOfTonelli L z (gradient w z) ≤ c - η)
    {γ ω : ℝ → Euc n} {a b : ℝ} (h : IsActionCurve L γ ω a b) :
    w (γ b) - w (γ a) + η * ∫ s in a..b, periodicBump y ρ (γ s) ≤ actionOf L c γ ω a b := by
  have hχint := intervalIntegrable_periodicBump_comp h y hρ
  have hcurve : IsActionCurve (fun x v => L x v - η * periodicBump y ρ x) γ ω a b :=
    { lt := h.lt
      int_vel := h.int_vel
      eq_int := h.eq_int
      int_lag := h.int_lag.sub (hχint.const_mul η) }
  have key := sub_le_of_isActionCurve_of_hamiltonian (strictHamiltonian_bdd hL y hρ hη)
    (strictHamiltonian_uc hL y hρ η)
    (fun x => (convexOn_hamOfTonelli hL x).add (convexOn_const _ convex_univ))
    (strictHamiltonian_sup hL y ρ hη) (lagrangianOfHamiltonian_strictHamiltonian hL y ρ hη)
    (mem_globalLipschitzSubsolutions_strict hL hw hρ hη hstrict) hcurve
  have hact : actionOf (fun x v => L x v - η * periodicBump y ρ x) c γ ω a b =
      actionOf L c γ ω a b - η * ∫ s in a..b, periodicBump y ρ (γ s) := by
    unfold actionOf
    have e : ∀ s, (L (γ s) (ω s) - η * periodicBump y ρ (γ s)) + c =
        (L (γ s) (ω s) + c) - η * periodicBump y ρ (γ s) := fun s => by ring
    simp only [e]
    rw [intervalIntegral.integral_sub (h.int_lag_add c) (hχint.const_mul η),
      intervalIntegral.integral_const_mul]
  linarith

/-- **Step 1 of Theorem 7.42** (Tran, `chapter-weakkam.tex`, lines 1814–1853): a point at which
the loops of duration `> δ` have action with infimum `0` lies in the projected Aubry set. If it
does not, a strict subsolution `w` at `y` bounds the action of a loop from below by
`η ∫ χ(γ)`; a loop of small action stays within `ρ / 4` of its base point for a time `s₁` that
does not depend on the loop (the Lipschitz estimate `exists_dist_le`, which replaces the book's
uniform speed bound for minimizers), so its action is at least `η s₁ / 2`. -/
theorem projectedAubrySetByLoops_subset (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) {δ : ℝ} (hδ : 0 < δ) :
    projectedAubrySetByLoops L c δ ⊆ projectedAubrySet (hamOfTonelli L) c := by
  intro y hy
  have hy' : IsGLB (loopActionValues L c δ y) 0 := hy
  by_contra hyA
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  obtain ⟨w, ρ, η, hw, hρ, hη, hstrict, -⟩ := exists_strict_subsolution_of_not_mem hH hc hyA
  obtain ⟨K₀, hK₀⟩ := hw.1
  obtain ⟨C, hC0, hC⟩ := exists_dist_le hL c hw hK₀
  set s₁ : ℝ := min δ (ρ / (8 * (C + 1))) with hs₁
  have hC1 : 0 < C + 1 := by linarith
  have hs₁pos : 0 < s₁ := lt_min hδ (div_pos hρ (by linarith))
  have hs₁δ : s₁ ≤ δ := min_le_left _ _
  set ε : ℝ := min (ρ / 8) (η * s₁ / 4) with hε
  have hεpos : 0 < ε := lt_min (by linarith) (by have := mul_pos hη hs₁pos; linarith)
  -- a loop of small action
  obtain ⟨r, hr, hrε⟩ : ∃ r ∈ loopActionValues L c δ y, r < ε := by
    by_contra hno
    push_neg at hno
    have : ε ≤ 0 := hy'.2 (fun r hr => hno r hr)
    linarith
  obtain ⟨t, ω, k, ht, hcur, hs, he, hact⟩ := exists_curve_of_mem_loop hδ hr
  have ht0 : 0 < t := hδ.trans ht
  -- the excess of the loop is its action
  have hex : actionOf L c (path y t ω) ω 0 t - (w (path y t ω t) - w (path y t ω 0)) = r := by
    rw [hact, he, hs, hw.2.1 k y]
    ring
  -- the loop stays near its starting point
  have hnear : ∀ s ∈ Icc (0 : ℝ) s₁, dist (path y t ω s) (y + latticeVec k) ≤ ρ / 4 := by
    intro s hs'
    have hst : s ≤ t := hs'.2.trans (hs₁δ.trans ht.le)
    have := hC hcur (le_refl 0) hs'.1 hst
    rw [hex, sub_zero] at this
    rw [dist_eq_norm, ← hs]
    have h1 : C * s ≤ ρ / 8 := by
      have hs2 : s ≤ ρ / (8 * (C + 1)) := hs'.2.trans (min_le_right _ _)
      have hCC : C / (C + 1) ≤ 1 := by rw [div_le_one hC1]; linarith
      have hC1' : C + 1 ≠ 0 := hC1.ne'
      calc C * s ≤ C * (ρ / (8 * (C + 1))) := mul_le_mul_of_nonneg_left hs2 hC0
        _ = ρ / 8 * (C / (C + 1)) := by field_simp
        _ ≤ ρ / 8 * 1 := mul_le_mul_of_nonneg_left hCC (by linarith)
        _ = ρ / 8 := mul_one _
    have h2 : r ≤ ρ / 8 := hrε.le.trans (min_le_left _ _)
    linarith
  have hbump : ∀ s ∈ Icc (0 : ℝ) s₁, 1 / 2 ≤ periodicBump y ρ (path y t ω s) := fun s hs' =>
    periodicBump_ge_half y hρ k (hnear s hs')
  have hχint := intervalIntegrable_periodicBump_comp hcur y hρ
  have hint1 : s₁ / 2 ≤ ∫ s in (0 : ℝ)..t, periodicBump y ρ (path y t ω s) := by
    have hle : ∫ s in (0 : ℝ)..s₁, periodicBump y ρ (path y t ω s) ≤
        ∫ s in (0 : ℝ)..t, periodicBump y ρ (path y t ω s) := by
      refine intervalIntegral.integral_mono_interval (le_refl 0) hs₁pos.le (hs₁δ.trans ht.le) ?_
          hχint
      exact Filter.Eventually.of_forall fun s => periodicBump_nonneg y ρ _
    have hge : ∫ s in (0 : ℝ)..s₁, (1 / 2 : ℝ) ≤
        ∫ s in (0 : ℝ)..s₁, periodicBump y ρ (path y t ω s) := by
      refine intervalIntegral.integral_mono_on hs₁pos.le intervalIntegrable_const ?_ hbump
      exact intervalIntegrable_of_mem_Icc hχint ⟨le_rfl, ht0.le⟩ ⟨hs₁pos.le, hs₁δ.trans ht.le⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hge
    linarith
  have key := strict_lower_bound hL hw hρ hη.le hstrict hcur
  rw [hact, he, hs, hw.2.1 k y] at key
  have h3 : η * (s₁ / 2) ≤ η * ∫ s in (0 : ℝ)..t, periodicBump y ρ (path y t ω s) :=
    mul_le_mul_of_nonneg_left hint1 hη.le
  have h4 : ε ≤ η * s₁ / 4 := min_le_right _ _
  nlinarith [mul_pos hη hs₁pos]

end PDEBase.Control

end
