/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalAdmissible
import Papers.GomesUcer2026.MaximalInitial
import Papers.GomesUcer2026.MaximalLeftTrace
import Papers.GomesUcer2026.StrongBVFinal
import Papers.GomesUcer2026.StrongIsWeak

/-!
# Pointwise and integral tools for the cross estimate `mDu-shift` (`main.tex` 3040-3105)

* `young_G_pointwise`: `M ⟨D_pH(z,p,M), q⟩ ≤ (1/(2C)) M |q|^α + c M (|p|^α + M^{β-1} + V)`,
  the Young inequality used for the term `m D_pH(Du,m) · Du(t+s,x+y)`;
* `integral_mul_le_young`: `∫ M f ≤ ∫ M^β + c_F ∫ f^{β'}`, the Hölder step in the form of Young's
  inequality, for the error terms `m (m(t+s,x+y)^{β-1} + V(t+s,x+y))` and `m V`;
* `integral_posPart_initial_le_const`: `∫ u⁺(0,·) ≤ C`, uniformly in the solution.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGluing
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Tools

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D in
/-- **Young's inequality for the transport term** (`main.tex` 3085-3095): for almost every `z`,
all `M ≥ 0` and `p, q`,
`M ⟨D_pH(z,p,M), q⟩ ≤ (1/(2C)) M |q|^α + c M (|p|^α + M^{β-1} + V(z))`. -/
theorem young_G_pointwise :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ z ∂cylinderMeasure d T, ∀ (M : ℝ) (p q : E d), 0 ≤ M →
      M * inner ℝ (D.G z p (Real.toNNReal M)) q ≤
        1 / (2 * D.C) * (M * ‖q‖ ^ α) + c * (M * (‖p‖ ^ α + M ^ (β - 1) + D.V z)) := by
  have hα := D.hα
  have hβ := D.hβ
  have hC := D.hC
  have hα0 : 0 < α := by linarith
  have hθ : 0 < 1 / (2 * D.C) := by positivity
  have hpq : α.HolderConjugate α.conjExponent := Real.HolderConjugate.conjExponent hα
  obtain ⟨c₁, hc₁, hY⟩ := young_eps (p := α.conjExponent) (q := α) hpq.symm hθ
  set r : ℝ := α.conjExponent with hr
  have hr1 : 1 < r := hpq.symm.lt
  have hrα : (α - 1) * r = α := by rw [hr, Real.conjExponent]; field_simp
  have hrβ : (α - 1) / α * (β - 1) * r = β - 1 := by rw [hr, Real.conjExponent]; field_simp
  have hrV : (α - 1) / α * r = 1 := by rw [hr, Real.conjExponent]; field_simp
  refine ⟨c₁ * (3 * D.C) ^ r, by positivity, ?_⟩
  filter_upwards [D.growth, D.potential_one] with z hgr hV M p q hM
  have hA := (hgr p (Real.toNNReal M)).2.1
  rw [Real.coe_toNNReal _ hM] at hA
  set A : ℝ := ‖D.G z p (Real.toNNReal M)‖ with hAdef
  have hA0 : 0 ≤ A := norm_nonneg _
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg _
  have hV0 : 0 ≤ D.V z := by linarith
  have hin : inner ℝ (D.G z p (Real.toNNReal M)) q ≤ A * ‖q‖ := real_inner_le_norm _ _
  have hy := hY A ‖q‖ hA0 hq0
  have h1 : 0 ≤ ‖p‖ ^ (α - 1) := Real.rpow_nonneg (norm_nonneg _) _
  have h2 : 0 ≤ M ^ ((α - 1) / α * (β - 1)) := Real.rpow_nonneg hM _
  have h3 : 0 ≤ D.V z ^ ((α - 1) / α) := Real.rpow_nonneg hV0 _
  have hAr : A ^ r ≤ (D.C * (‖p‖ ^ (α - 1) + M ^ ((α - 1) / α * (β - 1)) +
      D.V z ^ ((α - 1) / α))) ^ r := Real.rpow_le_rpow hA0 hA (by linarith)
  have h3s := rpow_sum_three_le h1 h2 h3 hr1.le
  rw [Real.mul_rpow hC.le (by positivity)] at hAr
  have e1 : (‖p‖ ^ (α - 1)) ^ r = ‖p‖ ^ α := by rw [← Real.rpow_mul (norm_nonneg _), hrα]
  have e2 : (M ^ ((α - 1) / α * (β - 1))) ^ r = M ^ (β - 1) := by
    rw [← Real.rpow_mul hM, hrβ]
  have e3 : (D.V z ^ ((α - 1) / α)) ^ r = D.V z := by
    rw [← Real.rpow_mul hV0, hrV, Real.rpow_one]
  rw [e1, e2, e3] at h3s
  have hAr' : A ^ r ≤ (3 * D.C) ^ r * (‖p‖ ^ α + M ^ (β - 1) + D.V z) := by
    rw [Real.mul_rpow (by norm_num) hC.le]
    calc A ^ r ≤ D.C ^ r * (3 ^ r * (‖p‖ ^ α + M ^ (β - 1) + D.V z)) :=
          hAr.trans (mul_le_mul_of_nonneg_left h3s (Real.rpow_nonneg hC.le _))
      _ = 3 ^ r * D.C ^ r * (‖p‖ ^ α + M ^ (β - 1) + D.V z) := by ring
  calc M * inner ℝ (D.G z p (Real.toNNReal M)) q ≤ M * (A * ‖q‖) :=
        mul_le_mul_of_nonneg_left hin hM
    _ ≤ M * (1 / (2 * D.C) * ‖q‖ ^ α + c₁ * A ^ r) := mul_le_mul_of_nonneg_left hy hM
    _ ≤ M * (1 / (2 * D.C) * ‖q‖ ^ α + c₁ * ((3 * D.C) ^ r *
          (‖p‖ ^ α + M ^ (β - 1) + D.V z))) := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        have := mul_le_mul_of_nonneg_left hAr' hc₁.le
        linarith
    _ = _ := by ring

end Tools

section Young

variable {d : ℕ} {β : ℝ}

/-- **The Hölder step in Young form**: `∫ M f ≤ ∫ M^β + c_F ∫ f^{β'}`. -/
theorem integral_mul_le_young {ν : Measure (Q d)} {M f : Q d → ℝ} {cF : ℝ}
    (hF : ∀ m W : ℝ, 0 ≤ m → 0 ≤ W → m * W ≤ 1 * m ^ β + cF * W ^ (β / (β - 1)))
    (hMi : Integrable (fun z => M z ^ β) ν) (hfi : Integrable (fun z => f z ^ (β / (β - 1))) ν)
    (hMf : Integrable (fun z => M z * f z) ν) (hM0 : ∀ᵐ z ∂ν, 0 ≤ M z)
    (hf0 : ∀ᵐ z ∂ν, 0 ≤ f z) :
    ∫ z, M z * f z ∂ν ≤ ∫ z, M z ^ β ∂ν + cF * ∫ z, f z ^ (β / (β - 1)) ∂ν := by
  have hsum : Integrable (fun z => 1 * M z ^ β + cF * f z ^ (β / (β - 1))) ν :=
    (hMi.const_mul 1).add (hfi.const_mul cF)
  have h := integral_mono_ae hMf hsum
    (by filter_upwards [hM0, hf0] with z h1 h2; exact hF _ _ h1 h2)
  rw [integral_add (hMi.const_mul 1) (hfi.const_mul cF), integral_const_mul,
    integral_const_mul] at h
  linarith

end Young

section Initial

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

include D in
/-- **`uplus-initial:mfgsolution`** (`main.tex` 2888-2905): `∫ u⁺(0,·) ≤ C` with `C` independent of
the solution, for any bound `Ku` of `|u_T|`. -/
theorem integral_posPart_initial_le_const (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    {Ku : ℝ} (hKu0 : 0 ≤ Ku) (hKu : ∀ x, |terminalValue D x| ≤ Ku) :
    ∃ C : ℝ, ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      (∫ x, max (a x) 0 ∂torusMeasure d) ≤ C := by
  set W : UnitAddTorus (Fin d) → ℝ := fun x =>
    ∫ t in Ioo 0 T, D.C * (‖m (t, x)‖ ^ (β - 1) + D.V (t, x)) with hW
  refine ⟨Ku + ∫ x, max (W x) 0 ∂torusMeasure d, fun u gr τ a bT hsol => ?_⟩
  obtain ⟨hWint, hab⟩ := initial_sub_terminal_le D hsol hm
  have hWp : Integrable (fun x => max (W x) 0) (torusMeasure d) := hWint.pos_part
  have hai : Integrable a (torusMeasure d) := hsol.traces.2.2.1
  have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
  have hint : Integrable (fun x => Ku + max (W x) 0) (torusMeasure d) :=
    (integrable_const _).add hWp
  have h1 : (∫ x, max (a x) 0 ∂torusMeasure d) ≤ ∫ x, (Ku + max (W x) 0) ∂torusMeasure d := by
    refine integral_mono_ae hai.pos_part hint ?_
    filter_upwards [hab, hsol.terminal_le] with x h1 h2
    have h3 := (le_abs_self (terminalValue D x)).trans (hKu x)
    have h5 := le_max_left (W x) 0
    have h6 := le_max_right (W x) 0
    exact max_le (by linarith) (by linarith)
  rw [integral_add (integrable_const _) hWp, integral_const, hν1] at h1
  simpa using h1

end Initial

section Cut

variable {d : ℕ} {T : ℝ}

/-- An almost-everywhere property transfers to the shifted points on the part `t < T - s`. -/
theorem ae_shift_cut {s : ℝ} (hs0 : 0 ≤ s) (y : UnitAddTorus (Fin d)) {P : Q d → Prop}
    (h : ∀ᵐ w ∂cylinderMeasure d T, P w) :
    ∀ᵐ z ∂cylinderMeasure d T, z.1 < T - s → P (z.1 + s, z.2 + y) := by
  have := ae_shifted' (T := T) hs0 y h
  rw [← cylinderMeasure_sub_eq hs0] at this
  exact (ae_restrict_iff' (measurableSet_lt_sub T s)).1 this

end Cut

end

end Papers.GomesUcer2026
