/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ExistenceMFGFluxMain
import Papers.GomesRicciardi2026.ExistenceMFGContact
import Papers.GomesRicciardi2026.RelaxedExistenceMain

/-!
# `teo:ex_mfg`: existence of a weak solution (packet P12, 2040–2178)

Record: `docs/proposals/GR-EXISTENCE-MFG.md`.

## The terminal condition

`IsWeakSolution` asks `u(T) = u_T` for the trace (`terminal_trace`), as the paper's Definition
does. The class `𝒦` asks only `v(T) ≤ u_T`, and the paper's passage 2028–2036 for the equality
passes to the limit `∫ φ dv^n_t → ∫ φ dv_t` against a test that does not vanish at `t = T`, which
is equivalent to the conclusion. The equality is proved instead for *some* minimizer by a barrier
(`exists_relaxed_minimizer_terminal_eq`, `TerminalBarrierMin.lean`), as in Cardaliaguet's periodic
paper (Proposition 3.4, inequality (25)): `max(v, u_T − K(T−t))` is again a minimizer.

## The results

* `exists_weak_solution_of_minimizer` (`ExistenceMFGAssemble.lean`): a weak solution from a
  minimizer of `𝒦` that attains `u_T`, with the hypotheses of the challenge and `BoundaryHolder`
  (proved by `boundaryHolder`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

section Main

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- `max (α, f(·,0))` is in `L^{q'}` if `α` is. -/
theorem memLp_max_f0 (hp : Hypothesis a b T H Hp f m0 j uT q r C) {α : SpaceTime N → ℝ}
    (hα : MemLp α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)) :
    MemLp (fun z => max (α z) (f z.1 z.2 0)) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) := by
  have hcyl : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T :=
    ae_restrict_mem (measurableSet_cylinder a b T)
  have hmeas : AEStronglyMeasurable (fun z => max (α z) (f z.1 z.2 0)) (cylMeasure a b T) :=
    (hα.aestronglyMeasurable.aemeasurable.max (f_zero_aemeasurable hp)).aestronglyMeasurable
  refine MemLp.mono' (hα.norm.add (memLp_const C)) hmeas ?_
  filter_upwards [hcyl] with z hz
  have h3 := f_zero_abs_le hp (Ioo_subset_Icc_self hz.1) hz.2
  rw [Real.norm_eq_abs]
  change |max (α z) (f z.1 z.2 0)| ≤ ‖α z‖ + C
  rw [abs_le] at h3 ⊢
  have h4 := le_abs_self (α z)
  have h5 := neg_abs_le (α z)
  rw [Real.norm_eq_abs]
  constructor
  · have := le_max_left (α z) (f z.1 z.2 0)
    linarith [abs_nonneg (α z)]
  · refine max_le ?_ ?_ <;> linarith [abs_nonneg (α z)]

/-- A test `ξ ∈ W^{1,∞}` has bounded derivatives in the open cylinder. -/
theorem TestLip.deriv_bound (ξ : TestLip N a b T) :
    ∃ K : ℝ, ∀ z ∈ cylinder a b T, |ξ.timeDeriv z| ≤ K ∧ ∀ i, |ξ.spaceGrad z i| ≤ K := by
  obtain ⟨K, hK⟩ := ξ.lipschitz
  refine ⟨(K : ℝ), fun z hz => ?_⟩
  have hn : closedCylinder a b T ∈ 𝓝 z :=
    mem_of_superset ((isOpen_cylinder a b T).mem_nhds hz) (cylinder_subset_closedCylinder a b T)
  have h := norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) hn hK
  have hb : ∀ v : SpaceTime N, ‖v‖ ≤ 1 → |fderiv ℝ ξ.toFun z v| ≤ (K : ℝ) := fun v hv => by
    have := (fderiv ℝ ξ.toFun z).le_opNorm v
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ ξ.toFun z v‖ ≤ ‖fderiv ℝ ξ.toFun z‖ * ‖v‖ := this
      _ ≤ (K : ℝ) * 1 := by gcongr
      _ = K := mul_one _
  refine ⟨?_, fun i => ?_⟩
  · refine hb (1, 0) ?_
    simp [Prod.norm_def]
  · refine hb (0, Pi.single i 1) ?_
    simp only [Prod.norm_def, norm_zero]
    refine max_le zero_le_one ?_
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    by_cases h : k = i <;> simp [h]

theorem continuous_vnorm' : Continuous (vnorm : Point N → ℝ) := by
  unfold vnorm dotProduct
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul (continuous_apply i))

/-- `|∇u|^r` is integrable for `∇u ∈ L^r`. -/
theorem integrable_vnorm_rpow {g : SpaceTime N → Point N}
    (hg : ∀ i, MemLp (fun z => g z i) (ENNReal.ofReal r) (cylMeasure a b T)) (hr : 1 < r) :
    Integrable (fun z => vnorm (g z) ^ r) (cylMeasure a b T) := by
  have hgm : MemLp g (ENNReal.ofReal r) (cylMeasure a b T) := memLp_pi_iff.mpr hg
  have hI := hgm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at hI
  refine (hI.const_mul ((N : ℝ) ^ r)).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((continuous_vnorm'.measurable.comp_aemeasurable
      hgm.aestronglyMeasurable.aemeasurable).pow_const r).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (vnorm_nonneg _) _), ← Real.mul_rpow
      (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (vnorm_nonneg _) (vnorm_le_card_mul_norm _) (by linarith)

/-- The Lagrangian cost on `{m > 0}` where `w = -m p`: `ℓ = m H^*(x,p)`. -/
theorem lag_eq_of_flux {x : Point N} {m ℓ : ℝ} {w p : Point N} (hm : 0 < m)
    (hℓ : ((ℓ : ℝ) : EReal) = perspective (LagE H x) (m, toE w)) (hw : w = -(m • p)) :
    ℓ = m * Hstar H x p := by
  rw [perspective_of_pos _ hm, EReal.coe_eq_coe_iff] at hℓ
  have hv : WithLp.ofLp (m⁻¹ • toE w) = m⁻¹ • w := by simp [toE]
  rw [hℓ]
  unfold LagE
  rw [hv, hw, smul_neg, smul_smul, inv_mul_cancel₀ hm.ne', one_smul, neg_neg]

/-- At `m = 0` with `w = 0` the Lagrangian cost is `0`. -/
theorem lag_eq_zero_vac {x : Point N} {ℓ : ℝ}
    (hℓ : ((ℓ : ℝ) : EReal) = perspective (LagE H x) ((0 : ℝ), toE (0 : Point N))) : ℓ = 0 := by
  have : ((0 : ℝ), toE (0 : Point N)) = (0 : ℝ × EuclideanSpace ℝ (Fin N)) := by
    ext <;> simp [toE]
  rw [this, perspective_zero] at hℓ
  exact_mod_cast hℓ

/-- `terminalPairing` depends on `w` only up to almost everywhere equality. -/
theorem terminalPairing_congr {w w' : SpaceTime N → Point N}
    (h : ∀ᵐ z ∂(cylMeasure a b T), w z = w' z) :
    terminalPairing a b T m0 j uT w = terminalPairing a b T m0 j uT w' := by
  have : (∫ z, w z ⬝ gradField uT z.2 ∂(cylMeasure a b T)) =
      ∫ z, w' z ⬝ gradField uT z.2 ∂(cylMeasure a b T) :=
    integral_congr_ae (by filter_upwards [h] with z hz; rw [hz])
  simp only [terminalPairing, this]

end Main

end GomesRicciardiChallenge
end
