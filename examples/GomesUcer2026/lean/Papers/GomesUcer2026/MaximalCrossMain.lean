/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalCross

/-!
# The cross estimate `mDu-shift:mfgsolution` for strong solutions (`main.tex` 3012-3105)

**Conditional on Step 2** (`UpsilonImproved`, the conclusion of Lemma `lem:upsilon-improved`) only,
and for `s ∈ (0,T)`. Theorem `mDu_shift_of_step2`.

The argument is the paper's: `admissible_glue` gives that the glued, translated `u` is an
admissible test value; `transport_tested_of_step2` gives
`∫ m₀ (υ(0) - u(0)) ≤ ∫ m (-(υ - u)_t^{ac} + D_pH(Du,m) · D(υ - u))`; the Hamilton-Jacobi
inequality at the shifted point, the coercivity bound for `H`, the energy bound at the point,
Young's inequality for `m D_pH · Du(t+s,x+y)`, and Hölder's inequality for the error terms bound
the right-hand side by `-(1/2C) L + C'`, where `L = ∫ m |Du(t+s,x+y)|^α`; the left-hand side is
bounded below by `-C ∫ u⁻(0) - C`, with `u(s⁺) ≥ u(s⁻)` and the left-trace bound.

The argument of the paper is followed with two differences: the energy term
`∫ m (H(Du,m) - D_pH · Du)` is bounded by `C ∫ m V` with the pointwise inequality of
`energy_pointwise_le` (instead of through `m|Du|^α` and `mDualpha-basic`), and the
absorption uses the finiteness of `L` given by `FourBounds`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGluing
open AnalysisBase.Sobolev.CylinderTranslation
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Arith

/-- The arithmetic of the pointwise inequality, for `z.1 < T - s`. -/
theorem cross_arith {C C₂ c M nz nw Xw Yz Iw Iz W0w W0z Vz Mrp : ℝ} (hC : 0 < C) (hM : 0 ≤ M)
    (hV : 0 ≤ Vz) (hMrp : 0 ≤ Mrp) (hc : 0 ≤ c) (hC₂ : 0 ≤ C₂)
    (h1 : -nw ≤ -Xw / C + W0w) (h2 : M * (nz - Iz) ≤ C₂ * (M * Vz))
    (h3 : M * Iw ≤ 1 / (2 * C) * (M * Xw) + c * (M * (Yz + Mrp + Vz)))
    (h4 : W0z = C * (Mrp + Vz)) :
    M * (-nw + nz) + M * (Iw - Iz) ≤
      (-(1 / (2 * C)) * (M * Xw) + M * W0w) + (c * (M * Yz) + (c + C₂) / C * (M * W0z)) := by
  have e1 : M * (-nw) ≤ M * (-Xw / C + W0w) := mul_le_mul_of_nonneg_left h1 hM
  have e2 : (c + C₂) / C * (M * W0z) = (c + C₂) * (M * (Mrp + Vz)) := by
    rw [h4]; field_simp <;> ring
  have e4 : M * (-Xw / C + W0w) = -(2 * (1 / (2 * C))) * (M * Xw) + M * W0w := by
    field_simp <;> ring
  have k1 : 0 ≤ M * Mrp := mul_nonneg hM hMrp
  have k2 : 0 ≤ M * Vz := mul_nonneg hM hV
  have k3 : 0 ≤ c * (M * Mrp) := mul_nonneg hc k1
  have k4 : 0 ≤ C₂ * (M * Mrp) := mul_nonneg hC₂ k1
  have e5 : (c + C₂) * (M * (Mrp + Vz)) = c * (M * Mrp) + c * (M * Vz) + C₂ * (M * Mrp) +
      C₂ * (M * Vz) := by ring
  have e6 : c * (M * (Yz + Mrp + Vz)) = c * (M * Yz) + c * (M * Mrp) + c * (M * Vz) := by ring
  have e7 : M * (-nw + nz) + M * (Iw - Iz) = M * (-nw) + M * (nz - Iz) + M * Iw := by ring
  rw [e7, e2, e5]
  rw [e6] at h3
  nlinarith [e1, e4, h2, h3, k3, k4]

/-- The arithmetic of the pointwise inequality, for `z.1 ≥ T - s`. -/
theorem cross_arith' {C C₂ c M nz Iz Yz W0z Vz Mrp : ℝ} (hC : 0 < C) (hM : 0 ≤ M)
    (hV : 0 ≤ Vz) (hMrp : 0 ≤ Mrp) (hc : 0 ≤ c) (hC₂ : 0 ≤ C₂) (hY : 0 ≤ Yz)
    (h2 : M * (nz - Iz) ≤ C₂ * (M * Vz)) (h4 : W0z = C * (Mrp + Vz)) :
    M * (-(0 - nz) + (-Iz)) ≤ c * (M * Yz) + (c + C₂) / C * (M * W0z) := by
  have e2 : (c + C₂) / C * (M * W0z) = (c + C₂) * (M * (Mrp + Vz)) := by
    rw [h4]; field_simp <;> ring
  have k1 : 0 ≤ M * Mrp := mul_nonneg hM hMrp
  have k2 : 0 ≤ M * Vz := mul_nonneg hM hV
  have k3 : 0 ≤ c * (M * Yz) := mul_nonneg hc (mul_nonneg hM hY)
  have e5 : (c + C₂) * (M * (Mrp + Vz)) = c * (M * Mrp) + c * (M * Vz) + C₂ * (M * Mrp) +
      C₂ * (M * Vz) := by ring
  have e7 : M * (-(0 - nz) + (-Iz)) = M * (nz - Iz) := by ring
  rw [e7, e2, e5]
  nlinarith [mul_nonneg hc k1, mul_nonneg hc k2, mul_nonneg hC₂ k1]

/-- The pointwise lower bound for the initial-data term. -/
theorem data_arith {m₀ M₀ Ku u a : ℝ} (h0 : 0 ≤ m₀) (h1 : m₀ ≤ M₀) (hK : 0 ≤ Ku) :
    -(M₀ * max (-u) 0) - 2 * Ku * M₀ - M₀ * max a 0 ≤ m₀ * (u - 2 * Ku - a) := by
  have a1 : -(M₀ * max (-u) 0) ≤ m₀ * u := by
    rcases le_total 0 u with hu | hu
    · rw [max_eq_right (by linarith : -u ≤ 0)]
      nlinarith [mul_nonneg h0 hu]
    · rw [max_eq_left (by linarith : 0 ≤ -u)]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hu)]
  have a2 : -(2 * Ku * M₀) ≤ -(2 * Ku * m₀) := by
    nlinarith [mul_nonneg hK (sub_nonneg.2 h1)]
  have a3 : -(M₀ * max a 0) ≤ -(m₀ * a) := by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) ha]
    · rw [max_eq_right ha]
      nlinarith [mul_nonneg h0 (neg_nonneg.2 ha)]
  have e : m₀ * (u - 2 * Ku - a) = m₀ * u - 2 * Ku * m₀ - m₀ * a := by ring
  rw [e]
  linarith

/-- The last step of the cross estimate: `L ≤ C₁ + K A` with `K, A ≥ 0` gives
`L ≤ (|C₁| + K) + (|C₁| + K) A`. -/
theorem final_arith {L C₁ K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (h : L ≤ C₁ + K * A) :
    L ≤ |C₁| + K + (|C₁| + K) * A := by
  nlinarith [le_abs_self C₁, mul_nonneg (abs_nonneg C₁) hA, mul_nonneg hK hA]

end Arith

section Main

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

/-- The data terms of the cross estimate: with `|m₀| ≤ M₀` and `K ≥ 0`, the initial pairing
`∫ m₀ (u_R(x+y) - 2K - a)` of the glued test is bounded below by
`-M₀ ∫ u_R⁻ - 2 K M₀ - M₀ ∫ a⁺`. -/
theorem data_term_lower {M₀ Ku : ℝ} (hM₀ : ∀ x, |D.m₀ x| ≤ M₀) (hKu0 : 0 ≤ Ku)
    {uR a : UnitAddTorus (Fin d) → ℝ} (huR : Integrable uR (torusMeasure d))
    (hai : Integrable a (torusMeasure d)) (y : UnitAddTorus (Fin d)) :
    -(M₀ * ∫ x, max (-(uR x)) 0 ∂torusMeasure d) - 2 * Ku * M₀ -
        M₀ * ∫ x, max (a x) 0 ∂torusMeasure d ≤
      ∫ x, D.m₀ x * (uR (x + y) - 2 * Ku - a x) ∂torusMeasure d := by
  have hmpa := measurePreserving_add_right (torusMeasure d) y
  have hm₀m : AEStronglyMeasurable D.m₀ (torusMeasure d) := D.m₀_continuous.aestronglyMeasurable
  have hm₀b : ∀ᵐ x ∂torusMeasure d, ‖D.m₀ x‖ ≤ M₀ :=
    Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM₀ x
  have hRy : Integrable (fun x => uR (x + y)) (torusMeasure d) :=
    hmpa.integrable_comp_of_integrable huR
  have hυa : Integrable (fun x => uR (x + y) - 2 * Ku - a x) (torusMeasure d) :=
    (hRy.sub (integrable_const _)).sub hai
  have hLi : Integrable (fun x => D.m₀ x * (uR (x + y) - 2 * Ku - a x)) (torusMeasure d) :=
    hυa.bdd_mul hm₀m hm₀b
  have hΘi : Integrable (fun x => -(M₀ * max (-(uR (x + y))) 0) - 2 * Ku * M₀ -
      M₀ * max (a x) 0) (torusMeasure d) :=
    (((hRy.neg_part).const_mul M₀).neg.sub (integrable_const _)).sub
      ((hai.pos_part).const_mul M₀)
  have hΘle : (∫ x, (-(M₀ * max (-(uR (x + y))) 0) - 2 * Ku * M₀ - M₀ * max (a x) 0)
      ∂torusMeasure d) ≤ ∫ x, D.m₀ x * (uR (x + y) - 2 * Ku - a x) ∂torusMeasure d := by
    refine integral_mono hΘi hLi fun x => ?_
    have h1 := hM₀ x
    rw [abs_of_nonneg (D.m₀_nonnegative x)] at h1
    exact data_arith (D.m₀_nonnegative x) h1 hKu0
  have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
  have hΘval : (∫ x, (-(M₀ * max (-(uR (x + y))) 0) - 2 * Ku * M₀ - M₀ * max (a x) 0)
      ∂torusMeasure d) = -(M₀ * ∫ x, max (-(uR x)) 0 ∂torusMeasure d) - 2 * Ku * M₀ -
        M₀ * ∫ x, max (a x) 0 ∂torusMeasure d := by
    have j1 : Integrable (fun x => M₀ * max (-(uR (x + y))) 0) (torusMeasure d) :=
      hRy.neg_part.const_mul M₀
    have j2 : Integrable (fun x => -(M₀ * max (-(uR (x + y))) 0)) (torusMeasure d) := j1.neg
    have j3 : Integrable (fun x => -(M₀ * max (-(uR (x + y))) 0) - 2 * Ku * M₀)
        (torusMeasure d) := j2.sub (integrable_const _)
    have j4 : Integrable (fun x => M₀ * max (a x) 0) (torusMeasure d) :=
      hai.pos_part.const_mul M₀
    rw [integral_sub j3 j4, integral_sub j2 (integrable_const _), integral_neg,
      integral_const_mul, integral_const_mul, integral_const, hν1]
    have : (∫ x, max (-(uR (x + y))) 0 ∂torusMeasure d) = ∫ x, max (-(uR x)) 0 ∂torusMeasure d :=
      integral_add_right_eq_self (fun x => max (-(uR x)) 0) y
    rw [this]
    simp [integral_const_mul]
  rw [← hΘval]
  exact hΘle

/-- The pointwise inequality of the cross estimate: below the seam `t < T - s` the integrand of
the tested transport inequality is at most `-(1/2C) m |Du(t+s,x+y)|^α + m W₀(t+s,x+y)` plus the
unshifted terms `c m |Du|^α + (c + C₂)/C · m W₀`, and above the seam it is at most the unshifted
terms. -/
theorem cross_pointwise {u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
    {a bT : UnitAddTorus (Fin d) → ℝ} (hsol : IsMFGSolutionCyl D m u gr τ a bT)
    {s Ku C₂ c c₀ : ℝ} (hs0 : 0 ≤ s) (y : UnitAddTorus (Fin d)) (hc : 0 < c) (hC₂ : 0 < C₂)
    (hen : ∀ᵐ z ∂cylinderMeasure d T, ∀ (M h : ℝ) (p q : E d),
      0 ≤ M → (0 < M → h = D.H z p (Real.toNNReal M)) → ‖q‖ ≤ (0 : ℝ) →
      M * (h - inner ℝ (D.G z p (Real.toNNReal M)) p) +
          inner ℝ (M • D.G z p (Real.toNNReal M)) q ≤
        -(1 / (2 * C₂)) * (M * ‖p‖ ^ α) + C₂ * (M * D.V z) +
          (0 : ℝ) * D.C * c₀ * (D.V z ^ bp β + 1))
    (hY : ∀ᵐ z ∂cylinderMeasure d T, ∀ (M : ℝ) (p q : E d), 0 ≤ M →
      M * inner ℝ (D.G z p (Real.toNNReal M)) q ≤
        1 / (2 * D.C) * (M * ‖q‖ ^ α) + c * (M * (‖p‖ ^ α + M ^ (β - 1) + D.V z)))
    {W₀ : Q d → ℝ} (hW₀ : W₀ = fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z))
    (hW₀0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ W₀ z)
    {τυ : SignedMeasure (Q d)} {gυ : Q d → E d}
    (hτυ : τυ =
      glueMeasure T s Ku (τ.map (fun z : Q d => (z.1, z.2 + -y))) (fun x => bT (x + y)))
    (hgυ : gυ = glueGrad T s (fun z => gr (z.1, z.2 + y))) :
    ∀ᵐ z ∂cylinderMeasure d T,
      (z.1 < T - s → transportIntegrand (T := T) D m gr τ gυ τυ gr z ≤
        (-(1 / (2 * D.C)) * (m z * ‖gr (z.1 + s, z.2 + y)‖ ^ α) +
          m z * W₀ (z.1 + s, z.2 + y)) +
        (c * (m z * ‖gr z‖ ^ α) + (c + C₂) / D.C * (m z * W₀ z))) ∧
      (¬ z.1 < T - s → transportIntegrand (T := T) D m gr τ gυ τυ gr z ≤
        c * (m z * ‖gr z‖ ^ α) + (c + C₂) / D.C * (m z * W₀ z)) := by
  subst hW₀ hτυ hgυ
  have hC := D.hC
  set μ := cylinderMeasure d T with hμ
  have hm0 := hsol.density_nonneg
  have hn := glue_translate_rnDeriv (K := Ku) (τ := τ) hs0 hsol.value_bv.2.2.2.1 y
    (fun x => bT (x + y))
  set τυ := glueMeasure T s Ku (τ.map (fun z : Q d => (z.1, z.2 + -y))) (fun x => bT (x + y))
    with hτυ
  set gυ := glueGrad T s (fun z => gr (z.1, z.2 + y)) with hgυ
  set W₀ : Q d → ℝ := fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z) with hW₀
  have hwfacts : ∀ᵐ w ∂μ, 0 ≤ m w ∧
      (-(τ.rnDeriv μ w) + D.H w (gr w) (Real.toNNReal (m w)) ≤ 0) ∧
      ∀ (p : E d) (mm : ℝ≥0), ‖p‖ ^ α / D.C - D.C * ((mm : ℝ) ^ (β - 1) + D.V w) ≤
        D.H w p mm := by
    filter_upwards [hm0, hsol.hj_le, D.growth] with w h1 h2 h3
    exact ⟨h1, h2, fun p mm => (h3 p mm).2.2⟩
  have hwcut := ae_shift_cut (T := T) hs0 y hwfacts
  filter_upwards [hn, hm0, hsol.hj_eq, hY, hen, D.potential_one, hW₀0, hwcut]
    with z hnz hmz hhj hYz henz hV1 hW0z hwz
  have hV0 : 0 ≤ D.V z := by linarith
  have hX : 0 ≤ ‖gr z‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hMrp : 0 ≤ m z ^ (β - 1) := Real.rpow_nonneg hmz _
  have h4z : W₀ z = D.C * (m z ^ (β - 1) + D.V z) := by
    simp only [hW₀, Real.norm_of_nonneg hmz]
  have h2z : m z * (τ.rnDeriv μ z - inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (gr z)) ≤
      C₂ * (m z * D.V z) := by
    have hE := henz (m z) (τ.rnDeriv μ z) (gr z) 0 hmz
      (fun hpos => by have := hhj hpos; linarith) (by simp)
    simp only [inner_zero_right, add_zero, zero_mul] at hE
    have : 0 ≤ 1 / (2 * C₂) * (m z * ‖gr z‖ ^ α) :=
      mul_nonneg (by positivity) (mul_nonneg hmz hX)
    linarith
  constructor
  · intro hz
    have hn' : τυ.rnDeriv μ z = τ.rnDeriv μ (z.1 + s, z.2 + y) := by
      rw [hnz]; simp [shiftExtend, hz]; rfl
    have hgz : gυ z = gr (z.1 + s, z.2 + y) := by simp [hgυ, glueGrad, hz]
    obtain ⟨hmw, hjw, hgw⟩ := hwz hz
    have hgw' := hgw (gr (z.1 + s, z.2 + y)) (Real.toNNReal (m (z.1 + s, z.2 + y)))
    rw [Real.coe_toNNReal _ hmw] at hgw'
    have h1 : -(τ.rnDeriv μ (z.1 + s, z.2 + y)) ≤
        -(‖gr (z.1 + s, z.2 + y)‖ ^ α) / D.C + W₀ (z.1 + s, z.2 + y) := by
      have e : -(‖gr (z.1 + s, z.2 + y)‖ ^ α) / D.C = -(‖gr (z.1 + s, z.2 + y)‖ ^ α / D.C) :=
        neg_div _ _
      simp only [hW₀, Real.norm_of_nonneg hmw]
      rw [e]
      linarith
    have hFe : transportIntegrand (T := T) D m gr τ gυ τυ gr z =
        m z * (-(τυ.rnDeriv μ z - τ.rnDeriv μ z) +
          inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (gυ z - gr z)) := rfl
    rw [hFe, hn', hgz]
    have := cross_arith (C := D.C) (C₂ := C₂) (c := c) hC hmz hV0 hMrp hc.le hC₂.le h1
      h2z (hYz (m z) (gr z) (gr (z.1 + s, z.2 + y)) hmz) h4z
    rw [inner_sub_right]
    linarith [this]
  · intro hz
    have hn' : τυ.rnDeriv μ z = 0 := by rw [hnz]; simp [shiftExtend, hz]
    have hgz : gυ z = 0 := by simp [hgυ, glueGrad, hz]
    have e : inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (0 - gr z) =
        -inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (gr z) := by simp
    have hFe : transportIntegrand (T := T) D m gr τ gυ τυ gr z =
        m z * (-(τυ.rnDeriv μ z - τ.rnDeriv μ z) +
          inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (gυ z - gr z)) := rfl
    rw [hFe, hn', hgz, e]
    have := cross_arith' (C := D.C) (C₂ := C₂) (c := c) hC hmz hV0 hMrp hc.le hC₂.le hX
      h2z h4z
    linarith [this]

include D in
/-- **Cross estimate `mDu-shift:mfgsolution`** (`main.tex` 3012-3105), for `s ∈ (0,T)`,
**conditional on Step 2** (`UpsilonImproved`, the conclusion of Lemma `lem:upsilon-improved`) only:
there is a constant `C`, depending on the data and on `m` but not on `u`, `s`, `y`, with
`∫_0^{T-s} ∫ m |Du(t+s,x+y)|^α ≤ C + C ∫ u⁻(0,x) dx`.
The cases `s = 0` and `s = T` are not included. -/
theorem mDu_shift_of_step2 (hR : RemedyBound D)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      FourBounds T α β m gr τ → FifthBound T β D.H gr τ → UpsilonImproved D m gr τ a →
      ∀ s ∈ Ioo 0 T, ∀ y : UnitAddTorus (Fin d),
        (∫ z, m z * ‖gr (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤
          C + C * ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  have hβ := D.hβ
  have hα := D.hα
  have hC := D.hC
  obtain ⟨Ku, hKu0, hKu⟩ := exists_bound_uT D
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_m₀ D
  obtain ⟨C₂, c₀, hC₂, hc₀, hen⟩ := energy_pointwise_le D (K := (0 : ℝ)) le_rfl
  obtain ⟨c, hc, hY⟩ := young_G_pointwise D
  obtain ⟨cF, hcF, hF⟩ := mul_le_eps_bp hβ (θ := (1 : ℝ)) one_pos
  obtain ⟨C₃, hC₃⟩ := uminus_initial_and_mDu_bound D hm
  obtain ⟨CL, hCL⟩ := integral_negPart_of_leftTrace_le D hm
  obtain ⟨Cp, hCp⟩ := integral_posPart_initial_le_const D hm hKu0 hKu
  set μ := cylinderMeasure d T with hμ
  set W₀ : Q d → ℝ := fun z => D.C * (‖m z‖ ^ (β - 1) + D.V z) with hW₀
  have hbp : 0 < bp β := bp_pos hβ
  have hW₀mem : MemLp W₀ (ENNReal.ofReal (bp β)) μ :=
    ((memLp_pow_of_memLp hβ hm).add D.potential).const_mul D.C
  have hW₀0 : ∀ᵐ z ∂μ, 0 ≤ W₀ z := (weight_facts D hm).2
  have hW₀β : Integrable (fun z => W₀ z ^ (β / (β - 1))) μ := by
    have := hW₀mem.integrable_norm_rpow'
    rw [ENNReal.toReal_ofReal hbp.le] at this
    refine this.congr ?_
    filter_upwards [hW₀0] with z hz
    rw [Real.norm_of_nonneg hz]; rfl
  have hmβ' : Integrable (fun z => ‖m z‖ ^ β) μ := by
    have := hm.integrable_norm_rpow'
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  set Bm : ℝ := ∫ z, ‖m z‖ ^ β ∂μ with hBm
  set BW : ℝ := ∫ z, W₀ z ^ (β / (β - 1)) ∂μ with hBW
  have hBm0 : 0 ≤ Bm := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _
  have hBW0 : 0 ≤ BW := integral_nonneg_of_ae (by
    filter_upwards [hW₀0] with z hz; exact Real.rpow_nonneg hz _)
  set Bc : ℝ := (1 + (c + C₂) / D.C) * (Bm + cF * BW) + c * C₃ with hBc
  set C₁ : ℝ := 2 * D.C * (Bc + M₀ * CL + 2 * Ku * M₀ + M₀ * Cp) with hC₁
  refine ⟨|C₁| + 2 * D.C * M₀, by positivity, ?_⟩
  intro u gr τ a bT hsol h4 h5 hup s hs y
  have hs0 : 0 ≤ s := hs.1.le
  have hm0 := hsol.density_nonneg
  have hvi := strong_is_weak_cyl D hsol h4
  obtain ⟨uL, uR, huL, huR, hLav, hLR, hυ⟩ := admissible_glue D hsol h4 h5 hR hKu hs y
  obtain ⟨hFint, hFle⟩ := transport_tested_of_step2 D hup hvi h4 h5 hυ
  set τυ := glueMeasure T s Ku (τ.map (fun z : Q d => (z.1, z.2 + -y))) (fun x => bT (x + y))
    with hτυ
  set gυ := glueGrad T s (fun z => gr (z.1, z.2 + y)) with hgυ
  -- the measures
  set I : Set (Q d) := {z | z.1 < T - s} with hIdef
  have hI : MeasurableSet I := measurableSet_lt_sub T s
  have hν : μ.restrict I = cylinderMeasure d (T - s) := cylinderMeasure_sub_eq hs0
  have hmν : MemLp m (ENNReal.ofReal β) (cylinderMeasure d (T - s)) :=
    hm.mono_measure (cylinderMeasure_sub_le hs0)
  have hm0ν : ∀ᵐ z ∂cylinderMeasure d (T - s), 0 ≤ m z := ae_nonneg_sub hs0 hm0
  have hmβ : Integrable (fun z => m z ^ β) μ := by
    refine hmβ'.congr ?_
    filter_upwards [hm0] with z hz
    rw [Real.norm_of_nonneg hz]
  have hBmeq : ∫ z, m z ^ β ∂μ = Bm := by
    refine integral_congr_ae ?_
    filter_upwards [hm0] with z hz
    rw [Real.norm_of_nonneg hz]
  have hmβ0 : ∀ᵐ z ∂μ, 0 ≤ m z ^ β := by
    filter_upwards [hm0] with z hz; exact Real.rpow_nonneg hz _
  -- the shifted integrable pieces on the cylinder of height `T - s`
  obtain ⟨Cs, hCs0, hCs⟩ := h4.2.2.2
  have hP1 : Integrable (fun z : Q d => m z * ‖gr (z.1 + s, z.2 + y)‖ ^ α)
      (cylinderMeasure d (T - s)) := (hCs s ⟨hs0, hs.2.le⟩ y).1
  have hP23 : Integrable (fun z : Q d => m z * W₀ (z.1 + s, z.2 + y))
      (cylinderMeasure d (T - s)) :=
    integrable_mul_bp D hmν (memLp_shifted hs0 y hW₀mem)
  have hP23le : (∫ z, m z * W₀ (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) ≤
      Bm + cF * BW := by
    have h1 := integral_mul_le_young (ν := cylinderMeasure d (T - s)) (M := m)
      (f := fun z : Q d => W₀ (z.1 + s, z.2 + y)) hF (integrable_sub hs0 hmβ)
      (integrable_shifted hs0 y hW₀β) hP23 hm0ν (ae_shifted' hs0 y hW₀0 |>.mono fun z hz => hz)
    have h2 : (∫ z, m z ^ β ∂cylinderMeasure d (T - s)) ≤ Bm := by
      rw [← hBmeq]; exact integral_sub_le hs0 hmβ hmβ0
    have h3 := integral_shifted_le hs0 y hW₀β (hW₀0.mono fun z hz => Real.rpow_nonneg hz _)
    have h4' := mul_le_mul_of_nonneg_left h3 hcF.le
    linarith
  -- the unshifted pieces on the cylinder
  have hMW : Integrable (fun z => m z * W₀ z) μ := integrable_mul_bp D hm hW₀mem
  have hMWle : (∫ z, m z * W₀ z ∂μ) ≤ Bm + cF * BW := by
    have h1 := integral_mul_le_young (ν := μ) (M := m) (f := W₀) hF hmβ hW₀β hMW hm0 hW₀0
    rw [hBmeq] at h1; exact h1
  have hGr : Integrable (fun z => m z * ‖gr z‖ ^ α) μ := by
    have := (hCs 0 ⟨le_rfl, D.hT.le⟩ 0).1
    simpa using this
  have hGrle := (hC₃ u gr τ a bT hsol hGr).2
  -- the pointwise inequality
  set ρ₁ : Q d → ℝ := fun z => -(1 / (2 * D.C)) * (m z * ‖gr (z.1 + s, z.2 + y)‖ ^ α) +
    m z * W₀ (z.1 + s, z.2 + y) with hρ₁
  set ρ₂ : Q d → ℝ := fun z => c * (m z * ‖gr z‖ ^ α) + (c + C₂) / D.C * (m z * W₀ z) with hρ₂
  have hpt : ∀ᵐ z ∂μ, (z.1 < T - s → transportIntegrand (T := T) D m gr τ gυ τυ gr z ≤
      ρ₁ z + ρ₂ z) ∧ (¬ z.1 < T - s → transportIntegrand (T := T) D m gr τ gυ τυ gr z ≤ ρ₂ z) :=
    cross_pointwise D hsol hs0 y hc hC₂ hen hY hW₀ hW₀0 hτυ hgυ
  -- integrals
  have hρ₁i : Integrable ρ₁ (cylinderMeasure d (T - s)) :=
    (hP1.const_mul (-(1 / (2 * D.C)))).add hP23
  have hρ₂i : Integrable ρ₂ μ := (hGr.const_mul c).add (hMW.const_mul _)
  have hρ₁I : Integrable ρ₁ (μ.restrict I) := by rw [hν]; exact hρ₁i
  have hFI : (∫ z in I, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂μ) ≤
      ∫ z in I, (ρ₁ z + ρ₂ z) ∂μ :=
    integral_mono_ae hFint.integrableOn (hρ₁I.add hρ₂i.integrableOn)
      ((ae_restrict_iff' hI).2 (hpt.mono fun z h hz => h.1 hz))
  have hFIc : (∫ z in Iᶜ, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂μ) ≤
      ∫ z in Iᶜ, ρ₂ z ∂μ :=
    integral_mono_ae hFint.integrableOn hρ₂i.integrableOn
      ((ae_restrict_iff' hI.compl).2 (hpt.mono fun z h hz => h.2 hz))
  have hsplitF := integral_add_compl hI hFint
  have hsplit2 := integral_add_compl hI hρ₂i
  have hρ₁₂ : (∫ z in I, (ρ₁ z + ρ₂ z) ∂μ) =
      (∫ z, ρ₁ z ∂cylinderMeasure d (T - s)) + ∫ z in I, ρ₂ z ∂μ := by
    rw [integral_add hρ₁I hρ₂i.integrableOn, hν]
  have hρ₁val : (∫ z, ρ₁ z ∂cylinderMeasure d (T - s)) =
      -(1 / (2 * D.C)) * (∫ z, m z * ‖gr (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) +
        ∫ z, m z * W₀ (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s) := by
    simp only [hρ₁]
    rw [integral_add (hP1.const_mul _) hP23, integral_const_mul]
  have hρ₂val : (∫ z, ρ₂ z ∂μ) = c * (∫ z, m z * ‖gr z‖ ^ α ∂μ) +
      (c + C₂) / D.C * ∫ z, m z * W₀ z ∂μ := by
    simp only [hρ₂]
    rw [integral_add (hGr.const_mul c) (hMW.const_mul _), integral_const_mul, integral_const_mul]
  set L : ℝ := ∫ z, m z * ‖gr (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s) with hL
  have hFtot : (∫ z, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂μ) ≤
      -(1 / (2 * D.C)) * L + Bc := by
    have hc1 : 0 ≤ (c + C₂) / D.C := by positivity
    have e1 := mul_le_mul_of_nonneg_left hMWle hc1
    have e2 := mul_le_mul_of_nonneg_left hGrle hc.le
    rw [hBc]
    linarith [hsplitF, hsplit2, hFI, hFIc, hρ₁₂, hρ₁val, hρ₂val, hP23le, e1, e2]
  -- the data terms
  have hΘ := data_term_lower D hM₀ hKu0 huR hsol.traces.2.2.1 y
  have hRL : (∫ x, max (-(uR x)) 0 ∂torusMeasure d) ≤ ∫ x, max (-(uL x)) 0 ∂torusMeasure d :=
    integral_mono_ae huR.neg_part huL.neg_part (by
      filter_upwards [hLR] with x hx
      exact max_le_max (by linarith) le_rfl)
  have hLneg := hCL u gr τ a bT hsol s hs uL huL hLav
  have hpos := hCp u gr τ a bT hsol
  have hA0 : 0 ≤ ∫ x, max (-(a x)) 0 ∂torusMeasure d :=
    integral_nonneg fun x => le_max_right _ _
  have hsum := hFle
  have hR1 := mul_le_mul_of_nonneg_left (hRL.trans hLneg) hM₀0
  have hP1' := mul_le_mul_of_nonneg_left hpos hM₀0
  have hmain : (1 / (2 * D.C)) * L ≤ Bc + M₀ * (CL + ∫ x, max (-(a x)) 0 ∂torusMeasure d) +
      2 * Ku * M₀ + M₀ * Cp := by
    linarith [hΘ, hsum, hFtot, hR1, hP1']
  have hL2 : L ≤ C₁ + 2 * D.C * M₀ * ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
    have h := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 2 * D.C)
    have e : 2 * D.C * (1 / (2 * D.C) * L) = L := by field_simp
    rw [e] at h
    have e2 : 2 * D.C * (Bc + M₀ * (CL + ∫ x, max (-(a x)) 0 ∂torusMeasure d) +
        2 * Ku * M₀ + M₀ * Cp) = C₁ + 2 * D.C * M₀ * ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
      rw [hC₁]; ring
    linarith
  exact final_arith (by positivity) hA0 hL2

end Main

end

end Papers.GomesUcer2026
