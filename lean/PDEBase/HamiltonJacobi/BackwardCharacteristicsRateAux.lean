/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.TonelliHamiltonianBasics
import PDEBase.HamiltonJacobi.ActionInequality
import PDEBase.HamiltonJacobi.CellProblemExistence
import PDEBase.HamiltonJacobi.EffectiveHamiltonian
import PDEBase.Spec.HamiltonJacobi.Characteristics

/-!
# Backward characteristics: the comparison of the cell constants and the velocity bound

Helper file for `PDEBase.HamiltonJacobi.BackwardCharacteristicsRate`, which proves Theorem 6.17 and
Corollary 6.18 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-convextorus.tex`, lines 845–920).

Let `H` be periodic, coercive and Tonelli, let `v` be a continuous periodic solution of the cell
problem at `p` and `ξ` a backward characteristic of `v`.

## Main results

* `PDEBase.HamiltonJacobi.exists_lipschitz_cell_uniform`: the cell solutions at the points of a
  ball have a common Lipschitz constant.
* `PDEBase.HamiltonJacobi.compare_effectiveHamiltonian_of_backwardCharacteristic`: the inequality
  `H̄(q) - H̄(p) ≥ (q - p) · (ξ(t) - ξ(0)) / t - C / |t|` for `|q - p| ≤ 1` (display
  `eq: compare H at different p` of the book), from the action inequality at `q`.
* `PDEBase.HamiltonJacobi.norm_sub_le_of_backwardCharacteristic`: the average velocity
  `|ξ(t) - ξ(0)| / |t|` is bounded, uniformly in `v`, `x` and `ξ`.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral
open scoped NNReal RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

variable {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ}

/-- The effective Hamiltonian is bounded by the bound of `H` on a ball of momenta. -/
theorem effectiveHamiltonian_le_of_bound (hH : IsPeriodicCoerciveHamiltonian H)
    {q : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hM : ∀ y, |H y q| ≤ M) :
    effectiveHamiltonian hH q ≤ M := by
  have hbdd := isBounded_range_of_periodic
    (f := fun y => H y q) (hH.continuous.comp (continuous_id.prodMk continuous_const))
    (fun k x => hH.periodic k x q)
  exact (hH.effectiveHamiltonian_rough_bounds q).2.trans
    (ciSup_le fun y => (le_abs_self _).trans (hM y))

/-- **Uniform Lipschitz bound for the cell solutions**: the continuous solutions of the cell
problem at the points `q` with `‖q‖ ≤ Q`, with the constant `H̄(q)`, have a common Lipschitz
constant. It is the argument of `IsPeriodicCoerciveHamiltonian.exists_lipschitz_of_subsolution`,
with the level bounded by the bound of `H` on `ℝⁿ × B(0, Q + 1)`. -/
theorem exists_lipschitz_cell_uniform (hH : IsPeriodicCoerciveHamiltonian H) (Q : ℝ) :
    ∃ K : ℝ≥0, ∀ q : EuclideanSpace ℝ (Fin n), ‖q‖ ≤ Q →
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v →
        IsCellSolution H q (effectiveHamiltonian hH q) v → LipschitzWith K v := by
  obtain ⟨M, hM⟩ := bounded_of_periodic_fst hH Q
  obtain ⟨R, hR⟩ := hH.coercive (M + 1)
  refine ⟨(R + Q).toNNReal, fun q hq v hv hvs => ?_⟩
  refine AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le hv
    fun y q' hq' => ?_
  have h1 : H y (q + q') - effectiveHamiltonian hH q ≤ 0 := hvs.1.le_zero trivial hq'
  have h2 : effectiveHamiltonian hH q ≤ M := effectiveHamiltonian_le_of_bound hH
    (fun y => hM y q hq)
  have h3 : ‖q + q'‖ < R := by
    by_contra hnot
    have := hR y (q + q') (not_lt.mp hnot)
    linarith
  have h4 : ‖q'‖ ≤ ‖q + q'‖ + ‖q‖ := by
    have := norm_sub_le (q + q') q
    simpa using this
  exact h4.trans ((by linarith : ‖q + q'‖ + ‖q‖ ≤ R + Q).trans (Real.le_coe_toNNReal _))

/-- A periodic Lipschitz function has an oscillation bounded by its Lipschitz constant times a
constant that depends on the dimension only. -/
theorem exists_abs_sub_le_of_periodic_lipschitz (n : ℕ) :
    ∃ R : ℝ, ∀ (K : ℝ≥0) (v : EuclideanSpace ℝ (Fin n) → ℝ), IsPeriodic v → LipschitzWith K v →
      ∀ a b, |v a - v b| ≤ K * R := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (isCompact_cellCube n).isBounded
  refine ⟨2 * R, fun K v hP hL a b => ?_⟩
  obtain ⟨k, hk⟩ := exists_cellCube_shift a
  obtain ⟨m, hm⟩ := exists_cellCube_shift b
  have ea : v a = v (a - WithLp.toLp 2 (fun i => (k i : ℝ))) := by
    have := hP k (a - WithLp.toLp 2 (fun i => (k i : ℝ)))
    rwa [sub_add_cancel] at this
  have eb : v b = v (b - WithLp.toLp 2 (fun i => (m i : ℝ))) := by
    have := hP m (b - WithLp.toLp 2 (fun i => (m i : ℝ)))
    rwa [sub_add_cancel] at this
  have h1 := hL.dist_le_mul (a - WithLp.toLp 2 (fun i => (k i : ℝ)))
    (b - WithLp.toLp 2 (fun i => (m i : ℝ)))
  rw [Real.dist_eq, ← ea, ← eb] at h1
  have h2 : dist (a - WithLp.toLp 2 (fun i => (k i : ℝ)))
      (b - WithLp.toLp 2 (fun i => (m i : ℝ))) ≤ 2 * R := by
    have := dist_le_norm_add_norm (a - WithLp.toLp 2 (fun i => (k i : ℝ)))
      (b - WithLp.toLp 2 (fun i => (m i : ℝ)))
    linarith [hR _ hk, hR _ hm]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)

/-- A curve that is `C¹` on `(-∞, 0]` has an interval integrable derivative on `[t, 0]`, and the
fundamental theorem of calculus holds there. -/
theorem integral_deriv_of_contDiffOn_Iic {ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffOn ℝ 1 ξ (Iic 0)) {t : ℝ} (ht : t < 0) :
    IntervalIntegrable (deriv ξ) volume t 0 ∧ ∫ s in t..0, deriv ξ s = ξ 0 - ξ t := by
  have hd : ∀ s ∈ Iio (0 : ℝ), DifferentiableAt ℝ ξ s := fun s hs =>
    ((hξ.contDiffAt (Iic_mem_nhds hs)).differentiableAt (by norm_num))
  have hcont : ContinuousOn (derivWithin ξ (Iic 0)) (Iic 0) :=
    hξ.continuousOn_derivWithin (uniqueDiffOn_Iic 0) (by norm_num)
  have hint0 : IntervalIntegrable (derivWithin ξ (Iic 0)) volume t 0 :=
    (hcont.mono (by
      rw [uIcc_of_le ht.le]
      exact fun s hs => hs.2)).intervalIntegrable
  have hint : IntervalIntegrable (deriv ξ) volume t 0 := by
    refine hint0.congr_uIoo (fun s hs => ?_)
    rw [uIoo_of_le ht.le] at hs
    have hs0 : s ∈ Iio (0 : ℝ) := hs.2
    exact ((hd s hs0).derivWithin (uniqueDiffOn_Iic 0 s (Iio_subset_Iic_self hs0)))
  refine ⟨hint, ?_⟩
  refine integral_eq_sub_of_hasDeriv_right_of_le ht.le ?_ (fun s hs => ?_) hint
  · exact (hξ.continuousOn.mono (fun s hs => hs.2))
  · exact (hd s hs.2).hasDerivAt.hasDerivWithinAt

/-- **The comparison of the cell constants** (Tran, display `eq: compare H at different p`,
used in the proofs of Theorems 6.12 and 6.17, `chapter-convextorus.tex`, lines 857–881): there is
`C ≥ 0`, depending only on `H` and `p`, such that for every continuous periodic solution `v` of
the cell problem at `p`, every backward characteristic `ξ` of `v`, every `q` with `|q - p| ≤ 1` and
every `t < 0`,
`H̄(q) - H̄(p) ≥ (q - p) · (ξ(t) - ξ(0)) / t - C / |t|`.
It is the action inequality along `ξ` for a solution of the cell problem at `q`, compared with the
calibration of `ξ` at `p`. -/
theorem compare_effectiveHamiltonian_of_backwardCharacteristic
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
      (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
      Continuous v → IsPeriodic v → IsCellSolution H p (effectiveHamiltonian hH p) v →
      IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ →
      ∀ q : EuclideanSpace ℝ (Fin n), ‖q - p‖ ≤ 1 → ∀ t : ℝ, t < 0 →
        ⟪q - p, t⁻¹ • (ξ t - ξ 0)⟫ ≤
          effectiveHamiltonian hH q - effectiveHamiltonian hH p + C / (-t) := by
  obtain ⟨K, hK⟩ := exists_lipschitz_cell_uniform hH (‖p‖ + 1)
  obtain ⟨R, hR⟩ := exists_abs_sub_le_of_periodic_lipschitz n
  refine ⟨2 * (K * max R 0), by positivity, fun v x ξ hv hvp hvs hξ q hq t ht => ?_⟩
  obtain ⟨w, hwc, hwp, hws⟩ := isCellConstant_effectiveHamiltonian hH q
  have hvL : LipschitzWith K v := hK p (by linarith) v hv hvs
  have hqn : ‖q‖ ≤ ‖p‖ + 1 := by
    have := norm_le_norm_add_norm_sub' q p
    linarith
  have hwL : LipschitzWith K w := hK q hqn w hwc hws
  obtain ⟨hC1, -, -, hcal⟩ := hξ
  obtain ⟨hint, heq⟩ := hcal 0 t ht le_rfl
  obtain ⟨M', hM'⟩ := (hC1.mono (Icc_subset_Iic_self : Icc t 0 ⊆ Iic 0)).exists_lipschitzOnWith
    (by norm_num) (convex_Icc t 0) isCompact_Icc
  have hγ : LipschitzOnWith M' ξ (Icc (-(-t)) 0) := by rwa [neg_neg]
  have act := action_inequality_of_isStaticViscositySubsolution
    (IsTonelliHamiltonian.bdd_ball hH) (fun R _ => hH.uniformContinuousOn_ball R)
    (IsTonelliHamiltonian.convexOn hH hT) (IsTonelliHamiltonian.superlinear hH hT) q
    (effectiveHamiltonian hH q) hwL hws.1 (by linarith : 0 < -t) hγ
  rw [neg_neg] at act
  set c := effectiveHamiltonian hH p with hc
  set c' := effectiveHamiltonian hH q with hc'
  set I := ∫ s in t..0, lagrangianOfHamiltonian H (ξ s) (deriv ξ s) with hI
  have e1 : ∫ s in t..0, (lagrangianOfHamiltonian H (ξ s) (deriv ξ s) + c) = I + c * (0 - t) := by
    rw [integral_add hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have e2 : ∫ s in t..0, (lagrangianOfHamiltonian H (ξ s) (deriv ξ s) + c') =
      I + c' * (0 - t) := by
    rw [integral_add hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [e2] at act
  rw [e1] at heq
  have o1 := hR K v hvp hvL (ξ 0) (ξ t)
  have o2 := hR K w hwp hwL (ξ 0) (ξ t)
  have hRK : (K : ℝ) * R ≤ K * max R 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) K.coe_nonneg
  have o1' := (abs_le.1 o1).2
  have o2' := (abs_le.1 o2).1
  have hin : ⟪q - p, ξ 0 - ξ t⟫ = ⟪q, ξ 0 - ξ t⟫ - ⟪p, ξ 0 - ξ t⟫ := inner_sub_left _ _ _
  have hp' : ⟪p, ξ 0 - ξ t⟫ = ⟪p, ξ 0⟫ - ⟪p, ξ t⟫ := inner_sub_right _ _ _
  have hq' : ⟪q, ξ 0 - ξ t⟫ = ⟪q, ξ 0⟫ - ⟪q, ξ t⟫ := inner_sub_right _ _ _
  have key : ⟪q - p, ξ 0 - ξ t⟫ ≤ (c' - c) * (-t) + 2 * (K * max R 0) := by
    rw [hin] at *
    nlinarith
  have hdir : t⁻¹ • (ξ t - ξ 0) = (-t)⁻¹ • (ξ 0 - ξ t) := by
    rw [inv_neg, neg_smul, ← smul_neg, neg_sub]
  rw [hdir, inner_smul_right]
  have htpos : 0 < -t := by linarith
  have : (-t)⁻¹ * ⟪q - p, ξ 0 - ξ t⟫ ≤ (-t)⁻¹ * ((c' - c) * (-t) + 2 * (K * max R 0)) :=
    mul_le_mul_of_nonneg_left key (inv_nonneg.2 htpos.le)
  have e3 : (-t)⁻¹ * ((c' - c) * (-t) + 2 * (K * max R 0)) =
      c' - c + 2 * (K * max R 0) / (-t) := by
    have ht0 : t ≠ 0 := ht.ne
    field_simp
    ring
  linarith

/-- **The average velocity of a backward characteristic is bounded**: there is `V`, depending only
on `H` and `p`, with `|ξ(t) - ξ(0)| ≤ V |t|` for every backward characteristic `ξ` of every
continuous periodic solution `v` of the cell problem at `p`, and every `t < 0`. This is the bound
`|ξ'| ≤ C` of Theorem 6.11 in the form needed by the proof of Theorem 6.17 for `-1 ≤ t < 0`
(`chapter-convextorus.tex`, line 861); it follows from the linear growth of the Lagrangian with any
slope, and the calibration of `ξ`. -/
theorem norm_sub_le_of_backwardCharacteristic
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ V : ℝ, ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
      (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
      Continuous v → IsPeriodic v → IsCellSolution H p (effectiveHamiltonian hH p) v →
      IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ →
      ∀ t : ℝ, t < 0 → ‖ξ t - ξ 0‖ ≤ V * (-t) := by
  obtain ⟨K, hK⟩ := exists_lipschitz_cell_uniform hH ‖p‖
  obtain ⟨M, hM⟩ := hT.lagrangian_lower_bound hH
    (by positivity : (0 : ℝ) ≤ ‖p‖ + K + 1)
  refine ⟨|M - effectiveHamiltonian hH p|, fun v x ξ hv hvp hvs hξ t ht => ?_⟩
  have hvL : LipschitzWith K v := hK p le_rfl v hv hvs
  obtain ⟨hC1, -, -, hcal⟩ := hξ
  obtain ⟨hint, heq⟩ := hcal 0 t ht le_rfl
  obtain ⟨hdint, hftc⟩ := integral_deriv_of_contDiffOn_Iic hC1 ht
  set c := effectiveHamiltonian hH p with hc
  set Λ : ℝ := ‖p‖ + K + 1 with hΛ
  have hnint : IntervalIntegrable (fun s => ‖deriv ξ s‖) volume t 0 := hdint.norm
  have hlow : IntervalIntegrable (fun s => Λ * ‖deriv ξ s‖ - M + c) volume t 0 :=
    ((hnint.const_mul Λ).sub intervalIntegrable_const).add intervalIntegrable_const
  have hmono : ∫ s in t..0, (Λ * ‖deriv ξ s‖ - M + c) ≤
      ∫ s in t..0, (lagrangianOfHamiltonian H (ξ s) (deriv ξ s) + c) :=
    integral_mono_on ht.le hlow (hint.add intervalIntegrable_const) (fun s _ => by
      have := hM (ξ s) (deriv ξ s)
      linarith)
  have e1 : ∫ s in t..0, (Λ * ‖deriv ξ s‖ - M + c) =
      Λ * (∫ s in t..0, ‖deriv ξ s‖) + (c - M) * (0 - t) := by
    have i1 : ∫ s in t..0, Λ * ‖deriv ξ s‖ = Λ * ∫ s in t..0, ‖deriv ξ s‖ :=
      intervalIntegral.integral_const_mul _ _
    have i2 : ∫ _s in t..0, M = (0 - t) • M := intervalIntegral.integral_const M
    have i3 : ∫ _s in t..0, c = (0 - t) • c := intervalIntegral.integral_const c
    rw [integral_add ((hnint.const_mul Λ).sub intervalIntegrable_const) intervalIntegrable_const,
      integral_sub (hnint.const_mul Λ) intervalIntegrable_const, i1, i2, i3]
    simp only [smul_eq_mul]
    ring
  have hnorm : ‖ξ 0 - ξ t‖ ≤ ∫ s in t..0, ‖deriv ξ s‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm ht.le
  rw [e1] at hmono
  rw [← heq] at hmono
  have h1 : ⟪p, ξ 0 - ξ t⟫ ≤ ‖p‖ * ‖ξ 0 - ξ t‖ := real_inner_le_norm _ _
  have h2 : v (ξ 0) - v (ξ t) ≤ K * ‖ξ 0 - ξ t‖ := by
    have := hvL.dist_le_mul (ξ 0) (ξ t)
    rw [Real.dist_eq, dist_eq_norm] at this
    exact (le_abs_self _).trans this
  have h3 : ⟪p, ξ 0 - ξ t⟫ = ⟪p, ξ 0⟫ - ⟪p, ξ t⟫ := inner_sub_right _ _ _
  have hΛ0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have h4 : ‖ξ 0 - ξ t‖ ≤ (M - c) * (-t) := by
    have h5 : Λ * ‖ξ 0 - ξ t‖ ≤ Λ * ∫ s in t..0, ‖deriv ξ s‖ :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    have h6 : Λ * ‖ξ 0 - ξ t‖ = ‖p‖ * ‖ξ 0 - ξ t‖ + K * ‖ξ 0 - ξ t‖ + ‖ξ 0 - ξ t‖ := by
      rw [hΛ]; ring
    linarith
  rw [norm_sub_rev]
  refine h4.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))

end PDEBase.HamiltonJacobi
