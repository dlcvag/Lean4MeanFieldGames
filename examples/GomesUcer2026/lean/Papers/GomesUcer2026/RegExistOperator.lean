/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.RegExistCoeff
import AnalysisBase.Sobolev.CylinderDual

/-!
# Regularized existence, step 2: `A_ε[m, u]` is a bounded linear functional of the test variable

Gomes and Üçer, proof of the proposition before `defAepsi` (`main.tex` 1472–1485, "the estimates
above are linear in `(η, ν)` and bounded by `C_{μ,υ} ‖(η, ν)‖_X`, hence `A[μ, υ] ∈ X'`") and of
`prop:regularized-solutions` (1516–1517, the regularizing term is integrable by Hölder with `γ′`
and `γ`).

* `integrable_form_parts`: the four integrands of `form D ε m u η φ` are integrable for all
  `m ∈ L^β` of any sign, `u, φ ∈ W^{1,γ}`, `η ∈ L^β`; this is the third clause of `Regularized`.
* `exists_functional`: there is a bounded linear functional `F` on `L^β × W^{1,γ}` with
  `F (η, φ) = form D ε m u η φ`; it is produced by `existsUnique_cylinder_coefficient_functional`
  (the library's dual identification) with the coefficients of step 1.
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

section Integrability

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem memLp_dx_conj_pair {f w : Q d → ℝ}
    (hf : MemLp f (ENNReal.ofReal (gamma α β).conjExponent) (cylinderMeasure d T))
    (hw : MemLp w (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T)) :
    Integrable (fun z => f z * w z) (cylinderMeasure d T) := by
  have := (Real.HolderConjugate.conjExponent D.gamma_gt_one).symm.ennrealOfReal
  exact hf.integrable_mul hw

theorem integrable_hj_mul_eta (m : CylinderLp d T b) (u : SobolevGraph d T g)
    (η : CylinderLp d T b) :
    Integrable (fun z => hj D m u z * η z) (cylinderMeasure d T) := by
  have := (holder_bp D.hβ).symm
  exact (memLp_hj D m u).integrable_mul (memLp_m D η)

/-- `m · φ_t` is integrable. -/
theorem integrable_m_mul_dt (m : CylinderLp d T b) (φ : SobolevGraph d T g) :
    Integrable (fun z => m z * dt φ z) (cylinderMeasure d T) := by
  have := holder_bp D.hβ
  exact (memLp_m D m).integrable_mul
    ((memLp_dt D φ).mono_exponent (ENNReal.ofReal_le_ofReal (bp_le_gamma D)))

theorem integrable_transport_all (m : CylinderLp d T b) (u φ : SobolevGraph d T g) :
    Integrable (transport D m u φ) (cylinderMeasure d T) := by
  have h1 := integrable_m_mul_dt D m φ
  have h2 : Integrable (fun z => inner ℝ (m z • D.G z (dx u z) (Real.toNNReal (m z)))
      (dx φ z)) (cylinderMeasure d T) :=
    integrable_inner_of_memLp (memLp_drift D m u) (memLp_dx D φ) D.gamma_gt_one
  refine (h2.sub h1).congr (Eventually.of_forall fun z => ?_)
  simp only [transport, inner_smul_left, conj_trivial, Pi.sub_apply]
  ring

theorem integrable_regularizer_all (u φ : SobolevGraph d T g) :
    Integrable (regularizer (gamma α β) u φ) (cylinderMeasure d T) := by
  have hγ := D.gamma_gt_one
  have h1 : Integrable (fun z => inner ℝ (‖dx u z‖ ^ (gamma α β - 2) • dx u z) (dx φ z))
      (cylinderMeasure d T) :=
    integrable_inner_of_memLp (memLp_powerMap hγ (memLp_dx D u)) (memLp_dx D φ) hγ
  have h2 := memLp_dx_conj_pair D (memLp_powerMap_real hγ (memLp_dt D u)) (memLp_dt D φ)
  exact h1.add h2

theorem integrable_boundary_all (φ : SobolevGraph d T g) :
    Integrable (fun x => D.m₀ x * initialTrace D.hT g φ x) (torusMeasure d) := by
  obtain ⟨M, -, hM⟩ := exists_bound_m₀ D
  have hint : Integrable (fun x => initialTrace D.hT g φ x) (torusMeasure d) :=
    (Lp.memLp (initialTrace D.hT g φ)).integrable (Fact.out : 1 ≤ g)
  refine hint.bdd_mul (c := M) D.m₀_continuous.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x

/-- The four integrands of `form` are integrable (the third clause of `Regularized`), for every
`m ∈ L^β` and `u ∈ W^{1,γ}`. -/
theorem integrable_form_parts (m : CylinderLp d T b) (u : SobolevGraph d T g) :
    ∀ (η : CylinderLp d T b) (φ : SobolevGraph d T g),
      Integrable (fun z => hj D m u z * η z) (cylinderMeasure d T) ∧
      Integrable (transport D m u φ) (cylinderMeasure d T) ∧
      Integrable (regularizer (gamma α β) u φ) (cylinderMeasure d T) ∧
      Integrable (fun x => D.m₀ x * initialTrace D.hT g φ x) (torusMeasure d) :=
  fun η φ => ⟨integrable_hj_mul_eta D m u η, integrable_transport_all D m u φ,
    integrable_regularizer_all D u φ, integrable_boundary_all D φ⟩

end Integrability

section Functional

theorem inner_eq_sum {d : ℕ} (x y : E d) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- `A_ε[m, u]` is a bounded linear functional of the test variable `(η, φ) ∈ L^β × W^{1,γ}`
(`main.tex` 1482–1483, 1516–1517), for every `m ∈ L^β` of any sign and `u ∈ W^{1,γ}`. -/
theorem exists_functional (ε : ℝ) (m : CylinderLp d T b) (u : SobolevGraph d T g) :
    ∃ F : StrongDual ℝ (CylinderLp d T b × SobolevGraph d T g),
      ∀ (η : CylinderLp d T b) (φ : SobolevGraph d T g), F (η, φ) = form D ε m u η φ := by
  have hγ := D.gamma_gt_one
  have hcg := conj_g D
  have hcb := conj_b D
  -- the coefficients
  have hf : MemLp (hj D m u) (ENNReal.conjExponent b) (cylinderMeasure d T) := by
    rw [hcb]; exact memLp_hj D m u
  have hm' : MemLp (fun z => m z) (ENNReal.ofReal (gamma α β).conjExponent)
      (cylinderMeasure d T) :=
    (memLp_m D m).mono_exponent (ENNReal.ofReal_le_ofReal (conjExponent_gamma_le D))
  have ha : MemLp (fun z => -(m z) + ε * (|dt u z| ^ (gamma α β - 2) * dt u z))
      (ENNReal.conjExponent g) (cylinderMeasure d T) := by
    rw [hcg]; exact hm'.neg.add ((memLp_powerMap_real hγ (memLp_dt D u)).const_mul ε)
  have hb : ∀ i : Fin d, MemLp (fun z => m z * (D.G z (dx u z) (Real.toNNReal (m z))) i +
      ε * ((‖dx u z‖ ^ (gamma α β - 2) • dx u z) i)) (ENNReal.conjExponent g)
      (cylinderMeasure d T) := by
    intro i
    rw [hcg]
    have h1 := (memLp_drift D m u).eval_piLp i
    have h2 := (memLp_powerMap hγ (memLp_dx D u)).eval_piLp i
    exact (h1.add (h2.const_mul ε)).ae_eq (Eventually.of_forall fun z => by simp)
  have hc : MemLp D.m₀ (ENNReal.conjExponent g) (torusMeasure d) := by
    obtain ⟨M, -, hM⟩ := exists_bound_m₀ D
    exact MemLp.of_bound D.m₀_continuous.aestronglyMeasurable M
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)
  obtain ⟨F, hF, -⟩ := AnalysisBase.Sobolev.existsUnique_cylinder_coefficient_functional
    D.hT (p := b) (q := g) (hj D m u)
    (fun z => -(m z) + ε * (|dt u z| ^ (gamma α β - 2) * dt u z))
    (fun i z => m z * (D.G z (dx u z) (Real.toNNReal (m z))) i +
      ε * ((‖dx u z‖ ^ (gamma α β - 2) • dx u z) i)) D.m₀ hf ha hb hc
  refine ⟨F, fun η φ => ?_⟩
  rw [hF η φ,
    ← AnalysisBase.Sobolev.CylinderTraceTheorem.initialTrace_apply_eq_initialSlice D.hT φ]
  obtain ⟨i1, i2, i3, -⟩ := integrable_form_parts D m u η φ
  have pt : ∀ z, hj D m u z * η z + (-(m z) + ε * (|dt u z| ^ (gamma α β - 2) * dt u z)) *
      φ.1 (some none) z + ∑ i, (m z * (D.G z (dx u z) (Real.toNNReal (m z))) i +
      ε * ((‖dx u z‖ ^ (gamma α β - 2) • dx u z) i)) * φ.1 (some (some i)) z =
      hj D m u z * η z + (transport D m u φ z + ε * regularizer (gamma α β) u φ z) := by
    intro z
    have e1 : ∑ i, (m z * (D.G z (dx u z) (Real.toNNReal (m z))) i +
        ε * ((‖dx u z‖ ^ (gamma α β - 2) • dx u z) i)) * φ.1 (some (some i)) z =
        m z * inner ℝ (D.G z (dx u z) (Real.toNNReal (m z))) (dx φ z) +
        ε * inner ℝ (‖dx u z‖ ^ (gamma α β - 2) • dx u z) (dx φ z) := by
      rw [inner_eq_sum, inner_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [dx, PiLp.toLp_apply]; ring
    rw [e1]
    simp only [transport, regularizer, dt]
    ring
  rw [integral_congr_ae (Eventually.of_forall pt)]
  have i23 : Integrable (fun z => transport D m u φ z + ε * regularizer (gamma α β) u φ z)
      (cylinderMeasure d T) := i2.add (i3.const_mul ε)
  rw [integral_add i1 i23, integral_add i2 (i3.const_mul ε), integral_const_mul]
  simp only [form, boundary]
  ring

end Functional

end

end Papers.GomesUcer2026
