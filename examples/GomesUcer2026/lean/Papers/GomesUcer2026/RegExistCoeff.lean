/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MintyOperator
import Papers.GomesUcer2026.MintyPair
import Papers.GomesUcer2026.BasicEnergy
import AnalysisBase.Lp.GrowthExponents
import AnalysisBase.Convex.GammaPower

/-!
# Regularized existence, step 1: the coefficients of `A_ε[m, u]` lie in the dual exponents

Gomes and Üçer, proof of `prop:regularized-solutions` and of the unlabelled proposition preceding
`defAepsi` (`main.tex` 1468–1498, 1500–1519): for every `m ∈ L^β` and every `u ∈ W^{1,γ}`
(no sign condition on `m`, and `u` not restricted at `t = T`), the coefficient functions of the
form `⟨A_ε[m, u], (η, φ)⟩`,

* `u_t - H(z, Du, m)` in `L^{β′}` (against `η ∈ L^β`),
* `-m + ε |u_t|^{γ-2} u_t` in `L^{γ′}` (against `φ_t ∈ L^γ`),
* `m D_pH(z, Du, m) + ε |Du|^{γ-2} Du` in `L^{γ′}` (against `Dφ ∈ L^γ`),
* `m₀` bounded (against the initial trace),

lie in the dual exponents, so that every integral of `form` is a genuine integral. Here `H(z, p, m)`
is evaluated at `Real.toNNReal (m z)`, which is the only way `Regularized` and `form` write it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Exponents

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- The conjugate exponent of `b = β` is `β′`. -/
theorem conj_b : ENNReal.conjExponent b = ENNReal.ofReal (bp β) := by
  have hb := D.hb
  subst hb
  have := holder_bp D.hβ
  exact ENNReal.HolderConjugate.conjExponent_eq

/-- The conjugate exponent of `g = γ` is `γ′`. -/
theorem conj_g : ENNReal.conjExponent g = ENNReal.ofReal (gamma α β).conjExponent := by
  have hg := D.hg
  subst hg
  have := (Real.HolderConjugate.conjExponent D.gamma_gt_one).ennrealOfReal
  exact ENNReal.HolderConjugate.conjExponent_eq

/-- `γ′ ≤ β`. -/
theorem conjExponent_gamma_le : (gamma α β).conjExponent ≤ β := by
  have hβ := D.hβ
  have hγ := D.gamma_gt_one
  have h := (gamma_gt D.hα hβ).le
  unfold bp at h
  rw [div_le_iff₀ (by linarith)] at h
  show gamma α β / (gamma α β - 1) ≤ β
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `β′ ≤ γ`. -/
theorem bp_le_gamma : bp β ≤ gamma α β := (gamma_gt D.hα D.hβ).le

end Exponents

section Memberships

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem coe_toNNReal_le_abs (x : ℝ) : ((Real.toNNReal x : ℝ≥0) : ℝ) ≤ |x| := by
  rw [Real.coe_toNNReal']
  exact max_le (le_abs_self x) (abs_nonneg x)

theorem aesm_toNNReal_m (m : CylinderLp d T b) :
    AEStronglyMeasurable (fun z => Real.toNNReal (m z)) (cylinderMeasure d T) :=
  (continuous_real_toNNReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable m))

/-- `u_t - H(z, Du, m) ∈ L^{β′}` for every `m ∈ L^β` and `u ∈ W^{1,γ}`. -/
theorem memLp_hj (m : CylinderLp d T b) (u : SobolevGraph d T g) :
    MemLp (hj D m u) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  have hβ := D.hβ
  have hα := D.hα
  have hdt : MemLp (dt u) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
    (memLp_dt D u).mono_exponent (ENNReal.ofReal_le_ofReal (bp_le_gamma D))
  have hH : MemLp (fun z => D.H z (dx u z) (Real.toNNReal (m z))) (ENNReal.ofReal (bp β))
      (cylinderMeasure d T) := by
    obtain ⟨C', hC', hH⟩ := H_abs_le D
    refine AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth (a := α) (b := β) (C := C') hα hβ hC'.le
      (p := dx u) (m := fun z => m z) (V := D.V) (memLp_dx D u) (memLp_m D m) D.potential
      (aesm_H_comp D (memLp_dx D u).aestronglyMeasurable (aesm_toNNReal_m D m)) ?_
    filter_upwards [hH] with z hz
    refine (hz (dx u z) (Real.toNNReal (m z))).trans ?_
    have h1 : ((Real.toNNReal (m z) : ℝ≥0) : ℝ) ^ (β - 1) ≤ |m z| ^ (β - 1) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg _) (coe_toNNReal_le_abs D _) (by linarith)
    have h2 : D.V z ≤ |D.V z| := le_abs_self _
    refine mul_le_mul_of_nonneg_left ?_ hC'.le
    linarith
  exact hdt.sub hH

/-- `m D_pH(z, Du, m) ∈ L^{γ′}` for every `m ∈ L^β` and `u ∈ W^{1,γ}`. -/
theorem memLp_drift (m : CylinderLp d T b) (u : SobolevGraph d T g) :
    MemLp (fun z => m z • D.G z (dx u z) (Real.toNNReal (m z)))
      (ENNReal.ofReal (gamma α β).conjExponent) (cylinderMeasure d T) := by
  have hβ := D.hβ
  have hα := D.hα
  have hα0 : 0 < α := by linarith
  refine AnalysisBase.Lp.memLp_smul_of_mfg_drift_growth (a := α) (b := β) (C := D.C) hα hβ D.hC.le
    (p := dx u) (m := fun z => m z) (V := D.V) (D := fun z => D.G z (dx u z) (Real.toNNReal (m z)))
    (memLp_dx D u) (memLp_m D m) D.potential
    (aesm_G_comp D (memLp_dx D u).aestronglyMeasurable (aesm_toNNReal_m D m)) ?_
  filter_upwards [D.growth, D.potential_one] with z hz hV1
  refine (hz (dx u z) (Real.toNNReal (m z))).2.1.trans ?_
  have hθ : 0 ≤ (α - 1) / α * (β - 1) := mul_nonneg (div_nonneg (by linarith) hα0.le) (by linarith)
  have hθ' : 0 ≤ (α - 1) / α := div_nonneg (by linarith) hα0.le
  have h1 : ((Real.toNNReal (m z) : ℝ≥0) : ℝ) ^ ((α - 1) / α * (β - 1)) ≤
      |m z| ^ ((α - 1) / α * (β - 1)) :=
    Real.rpow_le_rpow (NNReal.coe_nonneg _) (coe_toNNReal_le_abs D _) hθ
  have h2 : D.V z ^ ((α - 1) / α) ≤ |D.V z| ^ ((α - 1) / α) :=
    Real.rpow_le_rpow (by linarith) (le_abs_self _) hθ'
  refine mul_le_mul_of_nonneg_left ?_ D.hC.le
  linarith

end Memberships

section PowerMap

/-- The power map `v ↦ ‖v‖^(γ-2) • v` of an `L^γ` function lies in `L^{γ′}`
(`main.tex` 1516–1517, `norm_norm_rpow_smul`). -/
theorem memLp_powerMap {γ : ℝ} (hγ : 1 < γ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : Ω → F}
    (hf : MemLp f (ENNReal.ofReal γ) μ) :
    MemLp (fun z => ‖f z‖ ^ (γ - 2) • f z) (ENNReal.ofReal γ.conjExponent) μ := by
  refine MemLp.of_le (memLp_norm_rpow_conj hγ hf)
    ((AnalysisBase.Convex.continuous_norm_rpow_smul hγ).comp_aestronglyMeasurable
      hf.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  rw [AnalysisBase.Convex.norm_norm_rpow_smul hγ, Real.norm_of_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _)]

/-- The scalar power map `|a|^(γ-2) a` of an `L^γ` function lies in `L^{γ′}`. -/
theorem memLp_powerMap_real {γ : ℝ} (hγ : 1 < γ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal γ) μ) :
    MemLp (fun z => |f z| ^ (γ - 2) * f z) (ENNReal.ofReal γ.conjExponent) μ := by
  simpa only [Real.norm_eq_abs, smul_eq_mul] using memLp_powerMap hγ hf

end PowerMap

end

end Papers.GomesUcer2026
