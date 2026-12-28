/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongDefs

/-!
# Lemma `lem:deviation-bound` (`main.tex` 671-710)

`deviation_quadruple`: under Assumption 5 (`HighestOrderFree`), for some constant `c > 1`,
for a.e. `z`, a.e. `z'` and all `(p₁, m₁)`, `(p₂, m₂)`,
`|H(z,p₁,m₁) - H(z',p₂,m₂)| ≤ c (R(m₁+m₂) + |p₁-p₂|)(|p₁|^α + |p₂|^α + V z + V z')^{1-1/c}`.

The constant is "possibly redefined" in the paper (`main.tex` 677). Here it is one constant `c`,
both in front and in the exponent: `c ≥ C`, `c ≥ α` and `c ≥ 2 C (1 + K)`, where `K` is a level
with `{V ≤ K}` of positive measure (the paper's "essential infimum over `(t̄,x̄)`"). The proof is
the paper's: a fixed `z̄`, the triangle inequality through `H(z̄, p_i, 0)`, the mean value
inequality for `H(z̄, ·, 0)` with the growth bound of `D_pH` (the paper writes it as the integral
form of the fundamental theorem of calculus), and the enlargement of the exponent.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

section Deviation

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- A level `K ≥ 1` such that `{V ≤ K}` is not null (the essential infimum of `V` is finite, since
`∫ V^β' ≤ C` on a cylinder of positive mass). -/
theorem exists_level : ∃ K : ℝ, 1 ≤ K ∧ ¬ ∀ᵐ z ∂cylinderMeasure d T, K < D.V z := by
  have hq := bp_pos D.hβ
  set q := bp β with hqdef
  set lam : ℝ := 2 * D.C / T with hlam
  have hT := D.hT
  have hC := D.hC
  have hlam0 : 0 < lam := by positivity
  refine ⟨max 1 (lam ^ (1 / q)), le_max_left _ _, fun hall => ?_⟩
  have hint : Integrable (fun z => D.V z ^ q) (cylinderMeasure d T) := by
    refine (integrable_V_pow D).congr ?_
    filter_upwards [D.potential_one] with z hz
    rw [Real.norm_of_nonneg (by linarith)]
  have hle : ∀ᵐ z ∂cylinderMeasure d T, lam ≤ D.V z ^ q := by
    filter_upwards [hall] with z hz
    have h1 : lam ^ (1 / q) ≤ D.V z := (le_max_right _ _).trans hz.le
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hlam0.le _) h1 hq.le
    rwa [← Real.rpow_mul hlam0.le, one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one] at h2
  have h3 := integral_mono_ae (integrable_const lam) hint hle
  rw [integral_const, smul_eq_mul, measureReal_def, cylinderMeasure_univ,
    ENNReal.toReal_ofReal hT.le] at h3
  have h4 := D.potential_bound
  have h5 : T * lam = 2 * D.C := by rw [hlam]; field_simp
  linarith

omit D in
/-- Mean value inequality for a function with gradient `g` bounded on a ball. -/
theorem abs_sub_le_of_gradient {f : E d → ℝ} {g : E d → E d}
    (hf : ∀ p, HasGradientAt f (g p) p) {M B : ℝ} (hB : ∀ q, ‖q‖ ≤ M → ‖g q‖ ≤ B)
    {p₁ p₂ : E d} (h₁ : ‖p₁‖ ≤ M) (h₂ : ‖p₂‖ ≤ M) : |f p₁ - f p₂| ≤ B * ‖p₁ - p₂‖ := by
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := f)
    (f' := fun q => (InnerProductSpace.toDual ℝ (E d)) (g q)) (s := Metric.closedBall 0 M)
    (fun x _ => (hf x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => by
      rw [LinearIsometryEquiv.norm_map]
      exact hB x (by simpa using hx))
    (convex_closedBall 0 M) (x := p₂) (y := p₁) (by simpa using h₂) (by simpa using h₁)
  simpa [Real.norm_eq_abs] using this

omit D in
/-- Elementary real inequality used three times: for `x ≥ 1`, `x ≤ (1+K) S`, `e₀ ≤ e ≤ 1`,
`x^e₀ ≤ (1+K) S^e`. -/
theorem pow_aux {x S K e₀ e : ℝ} (hK : 0 ≤ K) (hx : 1 ≤ x) (hS : 1 ≤ S)
    (hxS : x ≤ (1 + K) * S) (h0 : e₀ ≤ e) (he1 : e ≤ 1) (he0 : 0 ≤ e) :
    x ^ e₀ ≤ (1 + K) * S ^ e := by
  calc x ^ e₀ ≤ x ^ e := Real.rpow_le_rpow_of_exponent_le hx h0
    _ ≤ ((1 + K) * S) ^ e := Real.rpow_le_rpow (by linarith : (0:ℝ) ≤ x) hxS he0
    _ = (1 + K) ^ e * S ^ e := Real.mul_rpow (by linarith : (0:ℝ) ≤ 1 + K) (by linarith : (0:ℝ) ≤ S)
    _ ≤ (1 + K) ^ (1 : ℝ) * S ^ e := by
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 1 + K) he1)
          (Real.rpow_nonneg (by linarith) _)
    _ = (1 + K) * S ^ e := by rw [Real.rpow_one]

/-- **Lemma `lem:deviation-bound`** (`main.tex` 671-710, `eq:devH-quadruple`): the deviation of
`H` between arbitrary quadruples, under Assumption 5. The constant `c > 1` appears in front and in
the exponent, as the paper's "`C` is possibly redefined". -/
theorem deviation_quadruple (hR : HighestOrderFree D) : ∃ c : ℝ, 1 < c ∧
    ∀ᵐ z ∂cylinderMeasure d T, ∀ᵐ z' ∂cylinderMeasure d T,
      ∀ (p₁ p₂ : E d) (m₁ m₂ : ℝ≥0),
        |D.H z p₁ m₁ - D.H z' p₂ m₂| ≤ c * (hR.R (m₁ + m₂) + ‖p₁ - p₂‖) *
          (‖p₁‖ ^ α + ‖p₂‖ ^ α + D.V z + D.V z') ^ (1 - 1 / c) := by
  obtain ⟨K, hK1, hK⟩ := exists_level D
  have hC := D.hC
  have hα := D.hα
  have hα0 : 0 < α := by linarith
  set A : ℝ := 2 * D.C * (1 + K) with hA
  set c : ℝ := max (max D.C α) (max 2 A) with hc
  have hc2 : 2 ≤ c := (le_max_left 2 A).trans (le_max_right _ _)
  have hcC : D.C ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hcα : α ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hcA : A ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hc0 : 0 < c := by linarith
  set e : ℝ := 1 - 1 / c with he
  have he1 : e ≤ 1 := by
    rw [he]
    have : 0 < 1 / c := by positivity
    linarith
  have he0 : 0 ≤ e := by
    rw [he]
    have : 1 / c ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hc2
    linarith
  have he0C : 1 - 1 / D.C ≤ e := by
    rw [he]; have := one_div_le_one_div_of_le hC hcC; linarith
  have he0α : 1 - 1 / α ≤ e := by
    rw [he]; have := one_div_le_one_div_of_le hα0 hcα; linarith
  refine ⟨c, by linarith, ?_⟩
  filter_upwards [hR.bound, D.potential_one] with z hz hzV
  filter_upwards [hR.bound, D.potential_one] with z' hz' hz'V
  have hev : ∀ᵐ zb ∂cylinderMeasure d T, (∀ (p : E d) (m : ℝ≥0), |D.H z p m - D.H zb p 0| ≤
        D.C * hR.R m * (‖p‖ ^ α + D.V z + D.V zb) ^ (1 - 1 / D.C)) ∧
      (∀ (p : E d) (m : ℝ≥0), |D.H z' p m - D.H zb p 0| ≤
        D.C * hR.R m * (‖p‖ ^ α + D.V z' + D.V zb) ^ (1 - 1 / D.C)) ∧
      (∀ p (m : ℝ≥0), ‖D.G zb p m‖ ≤ D.C * (‖p‖ ^ (α - 1) +
        (m : ℝ) ^ (((α - 1) / α) * (β - 1)) + D.V zb ^ ((α - 1) / α))) ∧
      (∀ p m, HasGradientAt (fun q => D.H zb q m) (D.G zb p m) p) ∧ 1 ≤ D.V zb := by
    filter_upwards [hz, hz', D.growth, D.gradient_H, D.potential_one] with zb h1 h2 h3 h4 h5
    exact ⟨h1, h2, fun p m => (h3 p m).2.1, h4, h5⟩
  obtain ⟨zb, ⟨h1, h2, h3, h4, h5⟩, hzb⟩ : ∃ zb, ((∀ (p : E d) (m : ℝ≥0), |D.H z p m - D.H zb p 0| ≤
        D.C * hR.R m * (‖p‖ ^ α + D.V z + D.V zb) ^ (1 - 1 / D.C)) ∧
      (∀ (p : E d) (m : ℝ≥0), |D.H z' p m - D.H zb p 0| ≤
        D.C * hR.R m * (‖p‖ ^ α + D.V z' + D.V zb) ^ (1 - 1 / D.C)) ∧
      (∀ p (m : ℝ≥0), ‖D.G zb p m‖ ≤ D.C * (‖p‖ ^ (α - 1) +
        (m : ℝ) ^ (((α - 1) / α) * (β - 1)) + D.V zb ^ ((α - 1) / α))) ∧
      (∀ p m, HasGradientAt (fun q => D.H zb q m) (D.G zb p m) p) ∧ 1 ≤ D.V zb) ∧
      D.V zb ≤ K := by
    by_contra hne
    apply hK
    filter_upwards [hev] with zb hzb
    by_contra hle
    exact hne ⟨zb, hzb, not_lt.1 hle⟩
  have hne : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ α := fun x hx => Real.rpow_nonneg hx _
  intro p₁ p₂ m₁ m₂
  set S : ℝ := ‖p₁‖ ^ α + ‖p₂‖ ^ α + D.V z + D.V z' with hS
  have hn1 := hne ‖p₁‖ (norm_nonneg _)
  have hn2 := hne ‖p₂‖ (norm_nonneg _)
  have hS2 : 2 ≤ S := by rw [hS]; linarith
  have hS1 : 1 ≤ S := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hR1 : hR.R m₁ ≤ hR.R (m₁ + m₂) := hR.R_mono (le_self_add)
  have hR2 : hR.R m₂ ≤ hR.R (m₁ + m₂) := hR.R_mono (le_add_self)
  have hRn1 : 0 ≤ hR.R m₁ := by linarith [hR.R_ge_one m₁]
  have hRn2 : 0 ≤ hR.R m₂ := by linarith [hR.R_ge_one m₂]
  have hRn : 0 ≤ hR.R (m₁ + m₂) := by linarith [hR.R_ge_one (m₁ + m₂)]
  set Se : ℝ := S ^ e with hSe
  have hSe0 : 0 ≤ Se := Real.rpow_nonneg (by linarith) _
  set Y : ℝ := D.C * (1 + K) * Se with hY
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg hC.le (by linarith)) hSe0
  -- term 1
  have t1 : |D.H z p₁ m₁ - D.H zb p₁ 0| ≤ hR.R (m₁ + m₂) * Y := by
    refine (h1 p₁ m₁).trans ?_
    have hb : (‖p₁‖ ^ α + D.V z + D.V zb) ^ (1 - 1 / D.C) ≤ (1 + K) * Se :=
      pow_aux hK0 (by linarith) hS1 (by
        have h := le_mul_of_one_le_right hK0 hS1
        have e : (1 + K) * S = S + K * S := by ring
        linarith [hS]) he0C he1 he0
    calc D.C * hR.R m₁ * (‖p₁‖ ^ α + D.V z + D.V zb) ^ (1 - 1 / D.C)
        ≤ D.C * hR.R m₁ * ((1 + K) * Se) := by gcongr
      _ ≤ D.C * hR.R (m₁ + m₂) * ((1 + K) * Se) := by gcongr
      _ = hR.R (m₁ + m₂) * Y := by rw [hY]; ring
  have t2 : |D.H zb p₂ 0 - D.H z' p₂ m₂| ≤ hR.R (m₁ + m₂) * Y := by
    rw [abs_sub_comm]
    refine (h2 p₂ m₂).trans ?_
    have hb : (‖p₂‖ ^ α + D.V z' + D.V zb) ^ (1 - 1 / D.C) ≤ (1 + K) * Se :=
      pow_aux hK0 (by linarith) hS1 (by
        have h := le_mul_of_one_le_right hK0 hS1
        have e : (1 + K) * S = S + K * S := by ring
        linarith [hS]) he0C he1 he0
    calc D.C * hR.R m₂ * (‖p₂‖ ^ α + D.V z' + D.V zb) ^ (1 - 1 / D.C)
        ≤ D.C * hR.R m₂ * ((1 + K) * Se) := by gcongr
      _ ≤ D.C * hR.R (m₁ + m₂) * ((1 + K) * Se) := by gcongr
      _ = hR.R (m₁ + m₂) * Y := by rw [hY]; ring
  -- term 3 (mean value inequality)
  have t3 : |D.H zb p₁ 0 - D.H zb p₂ 0| ≤ Y * ‖p₁ - p₂‖ := by
    have hB : ∀ q : E d, ‖q‖ ≤ max ‖p₁‖ ‖p₂‖ → ‖D.G zb q 0‖ ≤ Y := by
      intro q hq
      have hqS : ‖q‖ ^ α ≤ S := by
        rcases max_cases ‖p₁‖ ‖p₂‖ with ⟨hm, -⟩ | ⟨hm, -⟩
        · rw [hm] at hq
          have := Real.rpow_le_rpow (norm_nonneg _) hq hα0.le
          rw [hS]; linarith
        · rw [hm] at hq
          have := Real.rpow_le_rpow (norm_nonneg _) hq hα0.le
          rw [hS]; linarith
      have hx : (α - 1) / α = 1 - 1 / α := by field_simp
      have hx0 : 0 ≤ (α - 1) / α := div_nonneg (by linarith) hα0.le
      have hx1 : (α - 1) / α ≤ 1 := by
        rw [hx]
        have : 0 < 1 / α := by positivity
        linarith
      have e1 : ‖q‖ ^ (α - 1) ≤ S ^ ((α - 1) / α) := by
        have : ‖q‖ ^ (α - 1) = (‖q‖ ^ α) ^ ((α - 1) / α) := by
          rw [← Real.rpow_mul (norm_nonneg _)]
          congr 1; field_simp
        rw [this]
        exact Real.rpow_le_rpow (hne _ (norm_nonneg _)) hqS hx0
      have hSx1 : 1 ≤ S ^ ((α - 1) / α) := Real.one_le_rpow hS1 hx0
      have e2 : D.V zb ^ ((α - 1) / α) ≤ K * S ^ ((α - 1) / α) := by
        calc D.V zb ^ ((α - 1) / α) ≤ K ^ ((α - 1) / α) :=
              Real.rpow_le_rpow (by linarith) hzb hx0
          _ ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hx1
          _ = K := Real.rpow_one K
          _ ≤ K * S ^ ((α - 1) / α) := le_mul_of_one_le_right hK0 hSx1
      have e3 : S ^ ((α - 1) / α) ≤ Se := by
        rw [hSe, hx]
        exact Real.rpow_le_rpow_of_exponent_le hS1 he0α
      have hz0 : (((0 : ℝ≥0) : ℝ)) ^ (((α - 1) / α) * (β - 1)) = 0 := by
        rw [NNReal.coe_zero]
        exact Real.zero_rpow (mul_pos (div_pos (by linarith) hα0) (by linarith [D.hβ])).ne'
      have := h3 q 0
      rw [hz0, add_zero] at this
      have hsum : ‖q‖ ^ (α - 1) + D.V zb ^ ((α - 1) / α) ≤ (1 + K) * Se :=
        calc _ ≤ S ^ ((α - 1) / α) + K * S ^ ((α - 1) / α) := add_le_add e1 e2
          _ = (1 + K) * S ^ ((α - 1) / α) := by ring
          _ ≤ (1 + K) * Se := mul_le_mul_of_nonneg_left e3 (by linarith)
      calc ‖D.G zb q 0‖ ≤ _ := this
        _ ≤ D.C * ((1 + K) * Se) := mul_le_mul_of_nonneg_left hsum hC.le
        _ = Y := by rw [hY]; ring
    exact (abs_sub_le_of_gradient (f := fun q => D.H zb q 0) (g := fun q => D.G zb q 0)
      (fun p => h4 p 0) hB (le_max_left _ _) (le_max_right _ _)).trans_eq (by ring)
  -- assemble
  have hδ := norm_nonneg (p₁ - p₂)
  have hAle : A * ((hR.R (m₁ + m₂) + ‖p₁ - p₂‖) * Se) ≤
      c * (hR.R (m₁ + m₂) + ‖p₁ - p₂‖) * Se := by
    have h0 : 0 ≤ (hR.R (m₁ + m₂) + ‖p₁ - p₂‖) * Se := by positivity
    calc A * ((hR.R (m₁ + m₂) + ‖p₁ - p₂‖) * Se)
        ≤ c * ((hR.R (m₁ + m₂) + ‖p₁ - p₂‖) * Se) := mul_le_mul_of_nonneg_right hcA h0
      _ = _ := by ring
  have tri : |D.H z p₁ m₁ - D.H z' p₂ m₂| ≤
      |D.H z p₁ m₁ - D.H zb p₁ 0| + |D.H zb p₁ 0 - D.H zb p₂ 0| +
        |D.H zb p₂ 0 - D.H z' p₂ m₂| := by
    have e : D.H z p₁ m₁ - D.H z' p₂ m₂ = (D.H z p₁ m₁ - D.H zb p₁ 0) +
        (D.H zb p₁ 0 - D.H zb p₂ 0) + (D.H zb p₂ 0 - D.H z' p₂ m₂) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc |D.H z p₁ m₁ - D.H z' p₂ m₂|
      ≤ hR.R (m₁ + m₂) * Y + Y * ‖p₁ - p₂‖ + hR.R (m₁ + m₂) * Y := by linarith
    _ ≤ A * ((hR.R (m₁ + m₂) + ‖p₁ - p₂‖) * Se) := by
        have e : A * ((hR.R (m₁ + m₂) + ‖p₁ - p₂‖) * Se) =
            2 * (hR.R (m₁ + m₂) + ‖p₁ - p₂‖) * Y := by
          rw [hA, hY]; ring
        rw [e]
        linarith [mul_nonneg hY0 hδ]
    _ ≤ _ := hAle


end Deviation

end

end Papers.GomesUcer2026
