/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.UniquenessUps

/-!
# Lemma `lem:upsilontest-wo-mintegr` (`main.tex` 3740-3830)

For a solution `(m,u)` and a `StrictTest` value `υ`,
`∫ m₀ (υ(0) - u(0)) ≤ ∫ m (-(υ - u)_t^{ac} + D_pH(Du,m)·D(υ - u))` and the integrand is integrable
(`transportIntegrand`).

* `convex_dir_quotient`: the difference quotients of a convex differentiable function in a
  direction are nondecreasing in the step and converge to the directional derivative;
* `flip_quotient`: `∫ m₀ (υ(0) - u(0)) ≤ ∫ I_λ` where
  `I_λ = m(-(υ - u)_t^{ac} + (H(Du + λ D(υ - u), m) - H(Du, m))/λ)`
  (`transport-test-flipped-conv.comb`, from `tested_flip` for `(1-λ)u + λυ`);
* `upsilontest_wo_mintegr`: the limit `λ → 0` (monotone convergence from above, with the upper
  bound the integrable `m(-υ_t^{ac} + H(Dυ,m))`; reverse Fatou in the paper).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Quotient

variable {d : ℕ}

/-- Difference quotients of a convex differentiable function in a fixed direction. -/
theorem convex_dir_quotient {F : E d → ℝ} (hconv : ConvexOn ℝ univ F) {G p w : E d}
    (hgrad : HasGradientAt F G p) :
    (∀ t t' : ℝ, 0 < t' → t' ≤ t →
      (F (p + t' • w) - F p) / t' ≤ (F (p + t • w) - F p) / t) ∧
    Tendsto (fun t : ℝ => (F (p + t • w) - F p) / t) (𝓝[>] 0) (𝓝 (inner ℝ G w)) := by
  set φ : ℝ → ℝ := fun s => F (p + s • w) with hφ
  have hφc : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun s _ t _ a c ha hc hac => ?_⟩
    have := hconv.2 (mem_univ (p + s • w)) (mem_univ (p + t • w)) ha hc hac
    obtain rfl : c = 1 - a := by linarith
    have e : p + (a • s + (1 - a) • t) • w = a • (p + s • w) + (1 - a) • (p + t • w) := by
      module
    simpa only [hφ, e] using this
  refine ⟨fun t t' ht' hle => ?_, ?_⟩
  · have h := hφc.secant_mono (a := 0) (mem_univ 0) (mem_univ t') (mem_univ t) ht'.ne'
      (by linarith : t ≠ 0) hle
    simpa [hφ] using h
  · have hline : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have hH : HasDerivAt φ (inner ℝ G w) 0 := by
      have := hgrad.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
      convert this using 1 <;>
        first | rfl | simp [hφ, Function.comp_def, InnerProductSpace.toDual_apply_apply]
    have := hH.tendsto_slope_zero_right
    refine this.congr fun t => ?_
    simp [hφ, div_eq_inv_mul, smul_eq_mul]

end Quotient

section Main

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {f : ℝ≥0 → ℝ} {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ} {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- `I_λ = m(-(υ - u)_t^{ac} + (H(Du + λ D(υ - u), m) - H(Du, m))/λ)`
(`transport-test-flipped-conv.comb`). -/
def quotInt (m : Q d → ℝ) (gr gυ : Q d → E d) (τ τυ : SignedMeasure (Q d)) (lam : ℝ)
    (z : Q d) : ℝ :=
  m z * (-(τυ.rnDeriv (cylinderMeasure d T) z - τ.rnDeriv (cylinderMeasure d T) z) +
    (D.H z (gr z + lam • (gυ z - gr z)) (Real.toNNReal (m z)) -
      D.H z (gr z) (Real.toNNReal (m z))) / lam)

/-- **`transport-test-flipped-conv.comb`** (`main.tex` 3796-3802): for `0 < λ ≤ 1`,
`∫ I_λ` is integrable and bounded below by `∫ m₀ (υ(0) - u(0))`. -/
theorem flip_quotient (hR : HighestOrderFree D) {c : ℝ} (hsep : SeparatedDeviation D f c)
    (hsol : IsMFGSolutionCyl D m u gr τ a bT) (h4 : FourBounds T α β m gr τ)
    (h5 : FifthBound T β D.H gr τ) (hυ : StrictTest D υ gυ τυ aυ bυ) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1) :
    Integrable (quotInt D m gr gυ τ τυ lam) (cylinderMeasure d T) ∧
    (∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d) ≤
      ∫ z, quotInt D m gr gυ τ τυ lam z ∂cylinderMeasure d T := by
  have hu := strictTest_of_solution D hsol h4 h5
  have hlam := StrictTest.convex D hu hυ h0.le h1
  obtain ⟨hint, hineq⟩ := tested_flip D hR hsep hsol h4 h5 hlam
  have hJ : ∀ᵐ z ∂cylinderMeasure d T,
      m z * (-(((1 - lam) • τ + lam • τυ).rnDeriv (cylinderMeasure d T) z) +
        D.H z ((1 - lam) • gr z + lam • gυ z) (Real.toNNReal (m z))) =
      lam * quotInt D m gr gυ τ τυ lam z := by
    filter_upwards [rnDeriv_lincomb (T := T) τ τυ (1 - lam) lam, hsol.hj_eq,
      hsol.density_nonneg] with z hrn heq hz
    have e0 : m z * (-(τ.rnDeriv (cylinderMeasure d T) z) +
        D.H z (gr z) (Real.toNNReal (m z))) = 0 := by
      rcases hz.lt_or_eq with h | h
      · rw [heq h, mul_zero]
      · rw [← h, zero_mul]
    have hg : (1 - lam) • gr z + lam • gυ z = gr z + lam • (gυ z - gr z) := by module
    rw [hrn, hg]
    unfold quotInt
    have h2 : lam * (m z * (-(τυ.rnDeriv (cylinderMeasure d T) z -
        τ.rnDeriv (cylinderMeasure d T) z) + (D.H z (gr z + lam • (gυ z - gr z))
          (Real.toNNReal (m z)) - D.H z (gr z) (Real.toNNReal (m z))) / lam)) =
        m z * (-(lam * (τυ.rnDeriv (cylinderMeasure d T) z -
        τ.rnDeriv (cylinderMeasure d T) z)) + (D.H z (gr z + lam • (gυ z - gr z))
          (Real.toNNReal (m z)) - D.H z (gr z) (Real.toNNReal (m z)))) := by
      field_simp
    rw [h2]
    linear_combination e0
  have hI : Integrable (quotInt D m gr gυ τ τυ lam) (cylinderMeasure d T) := by
    refine (hint.const_mul lam⁻¹).congr ?_
    filter_upwards [hJ] with z hz
    rw [hz]; field_simp
  refine ⟨hI, ?_⟩
  have hint0 : ∫ z, quotInt D m gr gυ τ τυ lam z ∂cylinderMeasure d T =
      lam⁻¹ * ∫ z, m z * (-(((1 - lam) • τ + lam • τυ).rnDeriv (cylinderMeasure d T) z) +
        D.H z ((1 - lam) • gr z + lam • gυ z) (Real.toNNReal (m z))) ∂cylinderMeasure d T := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hJ] with z hz
    rw [hz]; field_simp
  have ha : Integrable (fun x => D.m₀ x * (aυ x - a x)) (torusMeasure d) :=
    integrable_m₀_mul D (hυ.traces.2.2.1.sub hsol.traces.2.2.1)
  have hL : (∫ x, D.m₀ x * ((1 - lam) * a x + lam * aυ x - a x) ∂torusMeasure d) =
      lam * ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  rw [hint0]
  rw [hL] at hineq
  have := mul_le_mul_of_nonneg_left hineq (inv_nonneg.2 h0.le)
  rw [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul] at this
  exact this

/-- **Lemma `lem:upsilontest-wo-mintegr`** (`main.tex` 3740-3830): for a solution `(m,u)` and a
strict test value `υ`, the transport integrand is integrable and
`∫ m₀ (υ(0) - u(0)) ≤ ∫ m (-(υ - u)_t^{ac} + D_pH(Du,m)·D(υ - u))`. -/
theorem upsilontest_wo_mintegr (hR : HighestOrderFree D) {c : ℝ} (hsep : SeparatedDeviation D f c)
    (hsol : IsMFGSolutionCyl D m u gr τ a bT) (h4 : FourBounds T α β m gr τ)
    (h5 : FifthBound T β D.H gr τ) (hυ : StrictTest D υ gυ τυ aυ bυ) :
    Integrable (transportIntegrand (T := T) D m gr τ gυ τυ gr) (cylinderMeasure d T) ∧
    (∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d) ≤
      ∫ z, transportIntegrand (T := T) D m gr τ gυ τυ gr z ∂cylinderMeasure d T := by
  set L : ℝ := ∫ x, D.m₀ x * (aυ x - a x) ∂torusMeasure d with hL
  set lam : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hlam
  have hlam0 : ∀ n, 0 < lam n := fun n => by simp only [hlam]; positivity
  have hlam1 : ∀ n, lam n ≤ 1 := fun n => by
    simp only [hlam]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hlamlim : Tendsto lam atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hlam0⟩
  have hlamanti : Antitone lam := fun n k hnk => by
    simp only [hlam]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (n : ℝ) ≤ k := Nat.cast_le.2 hnk
    linarith
  set μ := cylinderMeasure d T with hμ
  set g : ℕ → Q d → ℝ := fun n => quotInt D m gr gυ τ τυ (lam n) with hg
  set I1 : Q d → ℝ := quotInt D m gr gυ τ τυ 1 with hI1
  set I0 : Q d → ℝ := transportIntegrand (T := T) D m gr τ gυ τυ gr with hI0
  have hfq := fun n => flip_quotient D hR hsep hsol h4 h5 hυ (hlam0 n) (hlam1 n)
  have hfq1 := flip_quotient D hR hsep hsol h4 h5 hυ one_pos le_rfl
  -- pointwise facts
  have hpt : ∀ᵐ z ∂μ, (∀ n, I0 z ≤ g n z) ∧ (∀ n, g n z ≤ I1 z) ∧
      (∀ n k, n ≤ k → g k z ≤ g n z) ∧ Tendsto (fun n => g n z) atTop (𝓝 (I0 z)) := by
    filter_upwards [H_convexOn D, D.gradient_H, hsol.density_nonneg] with z hconv hgrad hz
    set mm : ℝ≥0 := Real.toNNReal (m z) with hmm
    obtain ⟨hmono, hlim⟩ := convex_dir_quotient (hconv mm) (hgrad (gr z) mm) (w := gυ z - gr z)
    set q : ℝ → ℝ := fun t => (D.H z (gr z + t • (gυ z - gr z)) mm - D.H z (gr z) mm) / t
      with hq
    have hmono' : ∀ t t' : ℝ, 0 < t' → t' ≤ t → q t' ≤ q t := hmono
    have hlim' : Tendsto q (𝓝[>] 0) (𝓝 (inner ℝ (D.G z (gr z) mm) (gυ z - gr z))) := hlim
    set c0 : ℝ := -(τυ.rnDeriv μ z - τ.rnDeriv μ z) with hc0
    have hgn : ∀ n, g n z = m z * (c0 + q (lam n)) := fun n => rfl
    have hI1z : I1 z = m z * (c0 + q 1) := rfl
    have hI0z : I0 z = m z * (c0 + inner ℝ (D.G z (gr z) mm) (gυ z - gr z)) := rfl
    have hlow : ∀ n, inner ℝ (D.G z (gr z) mm) (gυ z - gr z) ≤ q (lam n) := fun n => by
      refine le_of_tendsto hlim' ?_
      filter_upwards [Ioo_mem_nhdsGT (hlam0 n)] with t ht
      exact hmono' (lam n) t ht.1 ht.2.le
    refine ⟨fun n => ?_, fun n => ?_, fun n k hnk => ?_, ?_⟩
    · rw [hgn, hI0z]
      exact mul_le_mul_of_nonneg_left (by linarith [hlow n]) hz
    · rw [hgn, hI1z]
      exact mul_le_mul_of_nonneg_left (by linarith [hmono' 1 (lam n) (hlam0 n) (hlam1 n)]) hz
    · rw [hgn, hgn]
      have hh := hmono' (lam n) (lam k) (hlam0 k) (hlamanti hnk)
      exact mul_le_mul_of_nonneg_left (by linarith) hz
    · have h1 : Tendsto (fun n => q (lam n)) atTop (𝓝 (inner ℝ (D.G z (gr z) mm) (gυ z - gr z))) :=
        hlim'.comp hlamlim
      simp only [hgn, hI0z]
      exact (h1.const_add c0).const_mul (m z)
  have hI0m : AEStronglyMeasurable I0 μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hfq n).1.aestronglyMeasurable)
      (hpt.mono fun z hz => hz.2.2.2)
  have hle10 : ∀ᵐ z ∂μ, I0 z ≤ I1 z := hpt.mono fun z hz => (hz.1 0).trans (hz.2.1 0)
  -- Fatou / monotone convergence for `I1 - g n ↑ I1 - I0`
  have hhn : ∀ n, ∫⁻ z, ENNReal.ofReal (I1 z - g n z) ∂μ ≤ ENNReal.ofReal ((∫ z, I1 z ∂μ) - L) := by
    intro n
    have hi : Integrable (fun z => I1 z - g n z) μ := hfq1.1.sub (hfq n).1
    rw [← ofReal_integral_eq_lintegral_ofReal hi (hpt.mono fun z hz => sub_nonneg.2 (hz.2.1 n))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_sub hfq1.1 (hfq n).1]
    linarith [(hfq n).2]
  have hmeas : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (I1 z - g n z)) μ := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hfq1.1.aestronglyMeasurable.sub (hfq n).1.aestronglyMeasurable).aemeasurable
  have hmono' : ∀ᵐ z ∂μ, Monotone fun n => ENNReal.ofReal (I1 z - g n z) := by
    filter_upwards [hpt] with z hz n k hnk
    apply ENNReal.ofReal_le_ofReal
    have := hz.2.2.1 n k hnk
    linarith
  have hlim' : ∀ᵐ z ∂μ, Tendsto (fun n => ENNReal.ofReal (I1 z - g n z)) atTop
      (𝓝 (ENNReal.ofReal (I1 z - I0 z))) := by
    filter_upwards [hpt] with z hz
    exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hz.2.2.2)
  have hmc := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (f := fun n z => ENNReal.ofReal (I1 z - g n z)) (F := fun z => ENNReal.ofReal (I1 z - I0 z))
    hmeas hmono' hlim'
  have hF : ∫⁻ z, ENNReal.ofReal (I1 z - I0 z) ∂μ ≤ ENNReal.ofReal ((∫ z, I1 z ∂μ) - L) :=
    le_of_tendsto' hmc hhn
  have hI10 : Integrable (fun z => I1 z - I0 z) μ := by
    refine ⟨hfq1.1.aestronglyMeasurable.sub hI0m, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hle10.mono fun z hz => sub_nonneg.2 hz)]
    exact lt_of_le_of_lt hF ENNReal.ofReal_lt_top
  have hI0i : Integrable I0 μ := (hfq1.1.sub hI10).congr (Eventually.of_forall fun z => by
    simp only [Pi.sub_apply]; ring)
  refine ⟨hI0i, ?_⟩
  have hdom := tendsto_integral_of_dominated_convergence (μ := μ) (F := g) (f := I0)
    (bound := fun z => |I0 z| + |I1 z|) (fun n => (hfq n).1.aestronglyMeasurable)
    (hI0i.abs.add hfq1.1.abs) (fun n => hpt.mono fun z hz => by
      rw [Real.norm_eq_abs]
      rw [abs_le]
      constructor
      · linarith [hz.1 n, neg_abs_le (I0 z), abs_nonneg (I1 z)]
      · linarith [hz.2.1 n, le_abs_self (I1 z), abs_nonneg (I0 z)])
    (hpt.mono fun z hz => hz.2.2.2)
  exact ge_of_tendsto' hdom fun n => (hfq n).2

end Main

end

end Papers.GomesUcer2026
