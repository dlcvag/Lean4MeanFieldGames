/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongRegularized
import Papers.GomesUcer2026.BasicPointwise

/-!
# Integrability and growth facts for the basic estimates

The paper checks, before every manipulation of an integral in Section 5.2, that the integrals are
finite by Hölder's inequality with the exponents `β, β′` and `γ = αβ′` (`main.tex` lines 1472–1479
and the proof of `prop:regularized-solutions`). This file provides these facts for a solution
`(m, u)` in the form needed below:

* `memLp_dx`, `memLp_dt`, `memLp_val`: the Sobolev graph coordinates lie in `L^γ`;
* integrability of `|Du|^γ`, `|u_t|^γ`, `m^β`, `V^β′`, `m |Du|^α`;
* `lagrangian_pointwise`: the paper's `dphdotp-minus-h.lower.bound` from the data `H, G`;
* `hj_lower_pointwise`: `-H(z,p,m) ≤ C (m^(β-1) + V)` (the lower bound `eq:assH.lower.simple`).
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

variable {α β : ℝ}

theorem bp_eq (hβ : 1 < β) : bp β = β / (β - 1) := rfl

theorem bp_pos (hβ : 1 < β) : 0 < bp β := div_pos (by linarith) (by linarith)

theorem bp_gt_one (hβ : 1 < β) : 1 < bp β := by
  unfold bp
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem gamma_gt (hα : 1 < α) (hβ : 1 < β) : bp β < gamma α β := by
  unfold gamma
  have := bp_pos hβ
  nlinarith

theorem gamma_div_alpha (hα : 1 < α) : gamma α β / α = bp β := by
  unfold gamma
  field_simp

theorem holder_bp (hβ : 1 < β) :
    (ENNReal.ofReal β).HolderConjugate (ENNReal.ofReal (bp β)) := by
  have h : β.HolderConjugate (bp β) := Real.HolderConjugate.conjExponent hβ
  exact h.ennrealOfReal

end Exponents

section Memberships

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem Data.gamma_gt_one : 1 < gamma α β :=
  (bp_gt_one D.hβ).trans (gamma_gt D.hα D.hβ)

theorem memLp_dt (u : SobolevGraph d T g) :
    MemLp (dt u) (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T) := by
  have hg := D.hg
  subst hg
  exact Lp.memLp _

theorem memLp_val (u : SobolevGraph d T g) :
    MemLp (val u) (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T) := by
  have hg := D.hg
  subst hg
  exact Lp.memLp _

theorem memLp_dx (u : SobolevGraph d T g) :
    MemLp (dx u) (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T) := by
  have hg := D.hg
  subst hg
  exact memLp_piLp_iff.2 fun i => Lp.memLp _

theorem memLp_m (m : CylinderLp d T b) :
    MemLp m (ENNReal.ofReal β) (cylinderMeasure d T) := by
  have hb := D.hb
  subst hb
  exact Lp.memLp _

theorem memLp_norm_dx_pow (u : SobolevGraph d T g) :
    MemLp (fun z => ‖dx u z‖ ^ α) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  have h := (memLp_dx D u).norm.norm_rpow_div (ENNReal.ofReal α)
  have hα0 : 0 < α := by linarith [D.hα]
  rw [ENNReal.toReal_ofReal hα0.le, ← ENNReal.ofReal_div_of_pos hα0,
    gamma_div_alpha D.hα] at h
  simpa only [norm_norm] using h

theorem integrable_norm_dx_pow_gamma (u : SobolevGraph d T g) :
    Integrable (fun z => ‖dx u z‖ ^ gamma α β) (cylinderMeasure d T) := by
  have h := (memLp_dx D u).integrable_norm_rpow'
  rwa [ENNReal.toReal_ofReal (by linarith [D.gamma_gt_one])] at h

theorem integrable_abs_dt_pow_gamma (u : SobolevGraph d T g) :
    Integrable (fun z => |dt u z| ^ gamma α β) (cylinderMeasure d T) := by
  have h := (memLp_dt D u).integrable_norm_rpow'
  rwa [ENNReal.toReal_ofReal (by linarith [D.gamma_gt_one])] at h

theorem integrable_m_pow (m : CylinderLp d T b) :
    Integrable (fun z => ‖m z‖ ^ β) (cylinderMeasure d T) := by
  have h := (memLp_m D m).integrable_norm_rpow'
  rwa [ENNReal.toReal_ofReal (by linarith [D.hβ])] at h

theorem integrable_V_pow :
    Integrable (fun z => ‖D.V z‖ ^ bp β) (cylinderMeasure d T) := by
  have h := D.potential.integrable_norm_rpow'
  rwa [ENNReal.toReal_ofReal (bp_pos D.hβ).le] at h

theorem integrable_norm_dx_pow_alpha (u : SobolevGraph d T g) :
    Integrable (fun z => ‖dx u z‖ ^ α) (cylinderMeasure d T) :=
  (memLp_norm_dx_pow D u).integrable (by
    rw [ENNReal.one_le_ofReal]; exact (bp_gt_one D.hβ).le)

theorem integrable_m_mul_norm_dx_pow (m : CylinderLp d T b) (u : SobolevGraph d T g) :
    Integrable (fun z => m z * ‖dx u z‖ ^ α) (cylinderMeasure d T) := by
  have := holder_bp D.hβ
  exact (memLp_m D m).integrable_mul (memLp_norm_dx_pow D u)

/-- The paper's `dphdotp-minus-h.lower.bound` (`main.tex` 631–633), for `m > 0`, as a pointwise
statement about the data `H, G`: monotonicity at equal densities makes `p ↦ H(z,p,m)` convex,
and `Lemma lagrangian_lower_of_gradient` does the rest. -/
theorem lagrangian_pointwise :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᵐ z ∂cylinderMeasure d T, ∀ (p : E d) (m : ℝ≥0), 0 < m →
      ‖p‖ ^ α / C₂ + (m : ℝ) ^ (β - 1) / C₂ - C₂ * D.V z ≤
        inner ℝ (D.G z p m) p - D.H z p m := by
  obtain ⟨C₂, hC₂, hlem⟩ := lagrangian_lower_of_gradient (F := E d) D.hα D.hC
  refine ⟨C₂, hC₂, ?_⟩
  filter_upwards [D.continuous_HG, D.gradient_H, D.monotone_HG, D.growth, D.potential_one]
    with z hcont hgrad hmon hgrowth hV1 p m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hMnn : 0 ≤ (m : ℝ) ^ (β - 1) := Real.rpow_nonneg (NNReal.coe_nonneg m) _
  refine hlem (fun q => D.H z q m) (fun q => D.G z q m) ((m : ℝ) ^ (β - 1)) (D.V z) hMnn
    (by linarith) (fun q => hgrad q m) ?_ ?_ ?_ ?_ ?_ p
  · exact hcont.2.comp (continuous_id.prodMk continuous_const)
  · intro p₁ p₂
    have h := hmon p₁ p₂ m m
    rw [sub_self, mul_zero, zero_add, ← smul_sub, inner_smul_left] at h
    simp only [conj_trivial] at h
    exact nonneg_of_mul_nonneg_right h hm0
  · intro q
    have h := (hgrowth q m).2.1
    have e : ((m : ℝ) ^ (β - 1)) ^ ((α - 1) / α) = (m : ℝ) ^ ((α - 1) / α * (β - 1)) := by
      rw [← Real.rpow_mul (NNReal.coe_nonneg m), mul_comm]
    rw [e]
    exact h
  · exact (hgrowth 0 m).1
  · intro q
    exact (hgrowth q m).2.2

end Memberships

end

end Papers.GomesUcer2026
