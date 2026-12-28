/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.FifthLimit
import Papers.GomesUcer2026.StrongApprox

/-!
# Lemma `lem:mu-improved`, first half: the variational inequality for bounded Borel densities

Gomes and Üçer, proof of Lemma `lem:mu-improved` (`main.tex` 2178-2194). The finite-integral
variational inequality `FiniteVI` is tested against continuous densities `ρ`; here it is extended
to a bounded nonnegative Borel `μ̃` (the paper's eq. `weak-sol-mu-borel`).

* `viExpr`: the right-hand side of the variational inequality of `FiniteVI` for the pair `(ρ, φ)`.
* `tendsto_viExpr`: if `ρ_n → μ̃` almost everywhere for the three measures (Lebesgue on the
  cylinder, `|τ|`, and the terminal slice) with a uniform bound, then `viExpr ρ_n → viExpr μ̃`
  (dominated convergence, with the growth bounds of `H` and `D_pH`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section VI

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- The first integrand of `weak-sol`. -/
def viInt (m : Q d → ℝ) (gr : Q d → E d) (φ : C1PeriodicTest d) (ρ : Q d → ℝ) (z : Q d) : ℝ :=
  (ρ z - m z) * (φ.timeDeriv z - D.H z (testGradient φ z) (Real.toNNReal (ρ z))) +
    ρ z * inner ℝ (D.G z (testGradient φ z) (Real.toNNReal (ρ z))) (testGradient φ z - gr z)

/-- The expression of the variational inequality of `FiniteVI` for the test pair `(ρ, φ)`:
the integrals of `weak-sol` (`main.tex` 333-339). -/
def viExpr (m : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
    (a bT : UnitAddTorus (Fin d) → ℝ) (φ : C1PeriodicTest d) (ρ : Q d → ℝ) : ℝ :=
  (∫ z, viInt D m gr φ ρ z ∂cylinderMeasure d T) + (∫ᵛ z, ρ z ∂•τ) -
    (∫ z, ρ z * φ.timeDeriv z ∂cylinderMeasure d T) -
    (∫ x, D.m₀ x * (φ.toCylinder (0, x) - a x) ∂torusMeasure d) +
    (∫ x, ρ (T, x) * (terminalValue D x - bT x) ∂torusMeasure d)

/-- `FiniteVI` for a continuous `ρ` says `0 ≤ viExpr` (and the integrals are finite). -/
theorem viExpr_nonneg {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
    {a bT : UnitAddTorus (Fin d) → ℝ}
    (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT) {ρ : Q d → ℝ}
    (φ : C1PeriodicTest d) (hρc : Continuous ρ) (hρ0 : ∀ z, 0 ≤ ρ z)
    (hρ00 : ∀ x, ρ (0, x) = D.m₀ x) (hφT : ∀ x, φ.toCylinder (T, x) = terminalValue D x) :
    0 ≤ viExpr D m gr τ a bT φ ρ := by
  have := (hvi.2.2.2.2 ρ φ hρc.continuousOn (fun z _ => hρ0 z) hρ00 hφT).2.2.2.2.2
  exact this

section Dominated

variable {m : Q d → ℝ} {gr : Q d → E d} {φ : C1PeriodicTest d}

theorem aesm_viInt {ρ : Q d → ℝ} (hρ : Continuous ρ) (hm : AEStronglyMeasurable m (cylinderMeasure d T))
    (hg : AEStronglyMeasurable gr (cylinderMeasure d T)) :
    AEStronglyMeasurable (viInt D m gr φ ρ) (cylinderMeasure d T) := by
  have hρm : AEStronglyMeasurable ρ (cylinderMeasure d T) := hρ.aestronglyMeasurable
  have hnn : AEStronglyMeasurable (fun z => Real.toNNReal (ρ z)) (cylinderMeasure d T) :=
    continuous_real_toNNReal.comp_aestronglyMeasurable hρm
  have hφt : AEStronglyMeasurable φ.timeDeriv (cylinderMeasure d T) :=
    (φ.timeDeriv_memLp_top T).aestronglyMeasurable
  have hDφ := aesm_testGradient (d := d) (T := T) φ
  unfold viInt
  exact ((hρm.sub hm).mul (hφt.sub (aesm_H_comp D hDφ hnn))).add
    (hρm.mul ((aesm_G_comp D hDφ hnn).inner (hDφ.sub hg)))

/-- Uniform integrable majorant of `viInt` for densities in `[0,M]`. -/
theorem viInt_dominated (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hg : MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ Φ : Q d → ℝ, Integrable Φ (cylinderMeasure d T) ∧
      ∀ ρ : Q d → ℝ, (∀ z, 0 ≤ ρ z ∧ ρ z ≤ M) →
        ∀ᵐ z ∂cylinderMeasure d T, ‖viInt D m gr φ ρ z‖ ≤ Φ z := by
  obtain ⟨K, hK0, hK⟩ := exists_test_bound (T := T) (ρ := fun _ : Q d => (0 : ℝ))
    continuousOn_const φ
  obtain ⟨C', hC', hH⟩ := H_abs_le D
  obtain ⟨C'', hC'', hG⟩ := G_le_of_bound D (K := max K M) (le_max_of_le_left hK0)
  have hα0 : 0 < α := by linarith [D.hα]
  have hβ1 := D.hβ
  haveI hbc := holder_bp (β := β) D.hβ
  haveI hcj : (ENNReal.ofReal α.conjExponent).HolderConjugate (ENNReal.ofReal α) :=
    (Real.HolderConjugate.conjExponent D.hα).symm.ennrealOfReal
  set c0 : ℝ := K + C' * (K ^ α + M ^ (β - 1)) with hc0
  set θ : ℝ := (α - 1) / α with hθ
  refine ⟨fun z => (M + ‖m z‖) * (c0 + C' * D.V z) +
    (M * C'') * ((1 + D.V z ^ θ) * (K + ‖gr z‖)), ?_, fun ρ hρ => ?_⟩
  · have h1 : MemLp (fun z => M + ‖m z‖) (ENNReal.ofReal β) (cylinderMeasure d T) :=
      (memLp_const M).add hm.norm
    have h2 : MemLp (fun z => c0 + C' * D.V z) (ENNReal.ofReal (bp β)) (cylinderMeasure d T) :=
      (memLp_const c0).add (D.potential.const_mul C')
    have h3 : MemLp (fun z => 1 + D.V z ^ θ) (ENNReal.ofReal α.conjExponent)
        (cylinderMeasure d T) := (memLp_const 1).add (memLp_V_theta D)
    have h4 : MemLp (fun z => K + ‖gr z‖) (ENNReal.ofReal α) (cylinderMeasure d T) :=
      (memLp_const K).add hg.norm
    exact (h1.integrable_mul h2).add ((h3.integrable_mul h4).const_mul (M * C''))
  · filter_upwards [hH, hG, ae_mem_closedQ (d := d) (T := T), D.potential_one]
      with z hHz hGz hz hV1
    obtain ⟨hφt, hp⟩ := (hK z hz).2
    set p : E d := testGradient φ z with hpdef
    have hρ0 := (hρ z).1
    have hρM := (hρ z).2
    have hk : ((Real.toNNReal (ρ z) : ℝ≥0) : ℝ) = ρ z := Real.coe_toNNReal _ hρ0
    have hkM : ((Real.toNNReal (ρ z) : ℝ≥0) : ℝ) ≤ max K M := by rw [hk]; exact hρM.trans (le_max_right _ _)
    have hHb := hHz p (Real.toNNReal (ρ z))
    have hGb := hGz p (Real.toNNReal (ρ z)) (hp.trans (le_max_left _ _)) hkM
    have hpa : ‖p‖ ^ α ≤ K ^ α := Real.rpow_le_rpow (norm_nonneg _) hp hα0.le
    have hkb : ((Real.toNNReal (ρ z) : ℝ≥0) : ℝ) ^ (β - 1) ≤ M ^ (β - 1) := by
      rw [hk]; exact Real.rpow_le_rpow hρ0 hρM (by linarith)
    have hVz : 0 ≤ D.V z := by linarith
    have e1 : |φ.timeDeriv z - D.H z p (Real.toNNReal (ρ z))| ≤ c0 + C' * D.V z := by
      calc |φ.timeDeriv z - D.H z p (Real.toNNReal (ρ z))|
          ≤ |φ.timeDeriv z| + |D.H z p (Real.toNNReal (ρ z))| := abs_sub _ _
        _ ≤ K + C' * (‖p‖ ^ α + ((Real.toNNReal (ρ z) : ℝ≥0) : ℝ) ^ (β - 1) + D.V z) :=
            add_le_add hφt hHb
        _ ≤ c0 + C' * D.V z := by
            rw [hc0]; nlinarith
    have e2 : |ρ z - m z| ≤ M + ‖m z‖ := by
      calc |ρ z - m z| ≤ |ρ z| + |m z| := abs_sub _ _
        _ ≤ M + ‖m z‖ := by
          rw [abs_of_nonneg hρ0, ← Real.norm_eq_abs]; linarith
    have e3 : |inner ℝ (D.G z p (Real.toNNReal (ρ z))) (p - gr z)| ≤
        C'' * (1 + D.V z ^ θ) * (K + ‖gr z‖) := by
      calc |inner ℝ (D.G z p (Real.toNNReal (ρ z))) (p - gr z)|
          ≤ ‖D.G z p (Real.toNNReal (ρ z))‖ * ‖p - gr z‖ := abs_real_inner_le_norm _ _
        _ ≤ (C'' * (1 + D.V z ^ θ)) * (K + ‖gr z‖) := by
            refine mul_le_mul hGb ((norm_sub_le _ _).trans (add_le_add hp le_rfl)) (norm_nonneg _) ?_
            have : 0 ≤ D.V z ^ θ := Real.rpow_nonneg hVz _
            positivity
    unfold viInt
    rw [Real.norm_eq_abs]
    calc |(ρ z - m z) * (φ.timeDeriv z - D.H z p (Real.toNNReal (ρ z))) +
          ρ z * inner ℝ (D.G z p (Real.toNNReal (ρ z))) (p - gr z)|
        ≤ |(ρ z - m z) * (φ.timeDeriv z - D.H z p (Real.toNNReal (ρ z)))| +
          |ρ z * inner ℝ (D.G z p (Real.toNNReal (ρ z))) (p - gr z)| := abs_add_le _ _
      _ = |ρ z - m z| * |φ.timeDeriv z - D.H z p (Real.toNNReal (ρ z))| +
          |ρ z| * |inner ℝ (D.G z p (Real.toNNReal (ρ z))) (p - gr z)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (M + ‖m z‖) * (c0 + C' * D.V z) + M * (C'' * (1 + D.V z ^ θ) * (K + ‖gr z‖)) := by
          refine add_le_add (mul_le_mul e2 e1 (abs_nonneg _) (by positivity)) ?_
          rw [abs_of_nonneg hρ0]
          exact mul_le_mul hρM e3 (abs_nonneg _) hM
      _ = (M + ‖m z‖) * (c0 + C' * D.V z) + M * C'' * ((1 + D.V z ^ θ) * (K + ‖gr z‖)) := by ring

/-- Dominated convergence for the first integral of `weak-sol`. -/
theorem tendsto_viInt (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hg : MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T)) {M : ℝ} (hM : 0 ≤ M)
    {Fn : ℕ → Q d → ℝ} {μt : Q d → ℝ} (hFn : ∀ n, Continuous (Fn n))
    (hbd : ∀ n z, 0 ≤ Fn n z ∧ Fn n z ≤ M)
    (hlim : ∀ᵐ z ∂cylinderMeasure d T, Tendsto (fun n => Fn n z) atTop (𝓝 (μt z))) :
    Tendsto (fun n => ∫ z, viInt D m gr φ (Fn n) z ∂cylinderMeasure d T) atTop
      (𝓝 (∫ z, viInt D m gr φ μt z ∂cylinderMeasure d T)) := by
  obtain ⟨Φ, hΦ, hb⟩ := viInt_dominated (φ := φ) D hm hg hM
  refine tendsto_integral_of_dominated_convergence Φ
    (fun n => aesm_viInt D (hFn n) hm.aestronglyMeasurable hg.aestronglyMeasurable) hΦ
    (fun n => hb (Fn n) (hbd n)) ?_
  filter_upwards [D.continuous_HG, hlim] with z hc hl
  have hl' : Tendsto (fun n => Real.toNNReal (Fn n z)) atTop (𝓝 (Real.toNNReal (μt z))) :=
    (continuous_real_toNNReal.tendsto _).comp hl
  have hH : Tendsto (fun n => D.H z (testGradient φ z) (Real.toNNReal (Fn n z))) atTop
      (𝓝 (D.H z (testGradient φ z) (Real.toNNReal (μt z)))) :=
    ((hc.1.comp (continuous_const.prodMk continuous_id)).tendsto _).comp hl'
  have hG : Tendsto (fun n => D.G z (testGradient φ z) (Real.toNNReal (Fn n z))) atTop
      (𝓝 (D.G z (testGradient φ z) (Real.toNNReal (μt z)))) :=
    ((hc.2.comp (continuous_const.prodMk continuous_id)).tendsto _).comp hl'
  unfold viInt
  exact ((hl.sub tendsto_const_nhds).mul (tendsto_const_nhds.sub hH)).add
    (hl.mul (hG.inner tendsto_const_nhds))

/-- Dominated convergence for `∫ ρ φ_t`. -/
theorem tendsto_time_term {M : ℝ} (hM : 0 ≤ M) {Fn : ℕ → Q d → ℝ} {μt : Q d → ℝ}
    (hFn : ∀ n, Continuous (Fn n)) (hbd : ∀ n z, 0 ≤ Fn n z ∧ Fn n z ≤ M)
    (hlim : ∀ᵐ z ∂cylinderMeasure d T, Tendsto (fun n => Fn n z) atTop (𝓝 (μt z))) :
    Tendsto (fun n => ∫ z, Fn n z * φ.timeDeriv z ∂cylinderMeasure d T) atTop
      (𝓝 (∫ z, μt z * φ.timeDeriv z ∂cylinderMeasure d T)) := by
  obtain ⟨K, hK0, hK⟩ := exists_test_bound (T := T) (ρ := fun _ : Q d => (0 : ℝ))
    continuousOn_const φ
  refine tendsto_integral_of_dominated_convergence (fun _ => M * K)
    (fun n => (hFn n).aestronglyMeasurable.mul (φ.timeDeriv_memLp_top T).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbd n z).1]
    exact mul_le_mul (hbd n z).2 (hK z hz).2.1 (abs_nonneg _) hM
  · filter_upwards [hlim] with z hl
    exact hl.mul tendsto_const_nhds

/-- Dominated convergence for the terminal-slice term. -/
theorem tendsto_slice_term {bT : UnitAddTorus (Fin d) → ℝ} (hbT : Integrable bT (torusMeasure d))
    {M : ℝ} (hM : 0 ≤ M) {Fn : ℕ → Q d → ℝ} {μt : Q d → ℝ} (hFn : ∀ n, Continuous (Fn n))
    (hbd : ∀ n z, 0 ≤ Fn n z ∧ Fn n z ≤ M)
    (hlim : ∀ᵐ x ∂torusMeasure d, Tendsto (fun n => Fn n (T, x)) atTop (𝓝 (μt (T, x)))) :
    Tendsto (fun n => ∫ x, Fn n (T, x) * (terminalValue D x - bT x) ∂torusMeasure d) atTop
      (𝓝 (∫ x, μt (T, x) * (terminalValue D x - bT x) ∂torusMeasure d)) := by
  have hw : Integrable (fun x => terminalValue D x - bT x) (torusMeasure d) :=
    (integrable_test_face D.uT T).sub hbT
  refine tendsto_integral_of_dominated_convergence (fun x => M * ‖terminalValue D x - bT x‖)
    (fun n => (((hFn n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      hw.aestronglyMeasurable) (hw.norm.const_mul M) (fun n => ?_) ?_
  · refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hbd n _).1]
    exact mul_le_mul_of_nonneg_right (hbd n _).2 (norm_nonneg _)
  · filter_upwards [hlim] with x hl
    exact hl.mul tendsto_const_nhds

end Dominated

section Signed

/-- Dominated convergence for `∫ ρ dτ`. -/
theorem tendsto_signed_term {τ : SignedMeasure (Q d)} {M : ℝ} {Fn : ℕ → Q d → ℝ}
    {μt : Q d → ℝ} (hFn : ∀ n, τ.Integrable (Fn n)) (hμt : Measurable μt)
    (hbd : ∀ n z, 0 ≤ Fn n z ∧ Fn n z ≤ M) (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M)
    (hlim : ∀ᵐ z ∂τ.variation, Tendsto (fun n => Fn n z) atTop (𝓝 (μt z))) :
    Tendsto (fun n => ∫ᵛ z, Fn n z ∂•τ) atTop (𝓝 (∫ᵛ z, μt z ∂•τ)) := by
  haveI : IsFiniteMeasure τ.variation := by
    rw [← τ.totalVariation_eq_variation]; infer_instance
  have hμi : τ.Integrable μt :=
    Integrable.of_bound hμt.aestronglyMeasurable M (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hμM z).1]; exact (hμM z).2)
  have hdiff : ∀ n, |(∫ᵛ z, Fn n z ∂•τ) - ∫ᵛ z, μt z ∂•τ| ≤
      ∫ z, |Fn n z - μt z| ∂τ.variation := fun n => by
    rw [← VectorMeasure.integral_sub (hFn n) hμi]
    exact AnalysisBase.Lp.abs_signed_integral_le τ _
  have h0 : Tendsto (fun n => ∫ z, |Fn n z - μt z| ∂τ.variation) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := τ.variation) (fun _ => M)
      (F := fun n z => |Fn n z - μt z|) (f := fun _ => 0)
      (fun n => ((hFn n).1.sub hμt.aestronglyMeasurable).norm) (integrable_const _)
      (fun n => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        constructor <;> linarith [(hbd n z).1, (hbd n z).2, (hμM z).1, (hμM z).2])
      (by
        filter_upwards [hlim] with z hl
        have := (hl.sub_const (μt z)).abs
        simpa using this)
    simpa using this
  refine tendsto_sub_nhds_zero_iff.1 ?_
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hdiff n) h0

end Signed

section Borel

variable {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- The passage to the limit in the variational inequality. -/
theorem tendsto_viExpr (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T))
    (hg : MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T))
    (hbT : Integrable bT (torusMeasure d)) (φ : C1PeriodicTest d)
    {M : ℝ} (hM : 0 ≤ M) {Fn : ℕ → Q d → ℝ} {μt : Q d → ℝ} (hFn : ∀ n, Continuous (Fn n))
    (hFτ : ∀ n, τ.Integrable (Fn n)) (hμt : Measurable μt)
    (hbd : ∀ n z, 0 ≤ Fn n z ∧ Fn n z ≤ M) (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M)
    (h1 : ∀ᵐ z ∂cylinderMeasure d T, Tendsto (fun n => Fn n z) atTop (𝓝 (μt z)))
    (h2 : ∀ᵐ z ∂τ.variation, Tendsto (fun n => Fn n z) atTop (𝓝 (μt z)))
    (h3 : ∀ᵐ x ∂torusMeasure d, Tendsto (fun n => Fn n (T, x)) atTop (𝓝 (μt (T, x)))) :
    Tendsto (fun n => viExpr D m gr τ a bT φ (Fn n)) atTop
      (𝓝 (viExpr D m gr τ a bT φ μt)) := by
  unfold viExpr
  exact ((((tendsto_viInt D hm hg hM hFn hbd h1).add
    (tendsto_signed_term hFτ hμt hbd hμM h2)).sub (tendsto_time_term hM hFn hbd h1)).sub
    tendsto_const_nhds).add (tendsto_slice_term D hbT hM hFn hbd h3)

/-- The closed `ρ`-null set `{0} × 𝕋^d` and the measure of Lemma `lem:mu-improved`:
terminal slice, Lebesgue measure of the cylinder, and `|τ|`. -/
def approxMeasure (T : ℝ) (τ : SignedMeasure (Q d)) : Measure (Q d) :=
  ((Measure.dirac T).prod (torusMeasure d) + cylinderMeasure d T) + τ.variation

local instance (T : ℝ) (τ : SignedMeasure (Q d)) : IsFiniteMeasure (approxMeasure T τ) := by
  haveI : IsFiniteMeasure τ.variation := by
    rw [← τ.totalVariation_eq_variation]; infer_instance
  unfold approxMeasure
  infer_instance

/-- **Lemma `lem:mu-improved`, the inequality `weak-sol-mu-borel`** (`main.tex` 2186-2194): the
variational inequality of `FiniteVI` holds for every bounded nonnegative Borel density `μ̃`
(with the same `φ`, and the value of `μ̃` on the terminal slice entering `μ̃(T,·)`). -/
theorem vi_borel (hvi : FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) {μt : Q d → ℝ} (hμt : Measurable μt) {M : ℝ}
    (hμM : ∀ z, 0 ≤ μt z ∧ μt z ≤ M) (φ : C1PeriodicTest d)
    (hφT : ∀ x, φ.toCylinder (T, x) = terminalValue D x) :
    0 ≤ viExpr D m gr τ a bT φ μt := by
  obtain ⟨hmi, hmn, hBV, htr, hall⟩ := hvi
  have hT : 0 < T := hBV.1
  haveI : IsFiniteMeasure τ.variation := by
    rw [← τ.totalVariation_eq_variation]; infer_instance
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_m₀ D
  set K : Set (Q d) := ({0} : Set ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin d))) with hK
  have hKcl : IsClosed K := isClosed_singleton.prod isClosed_univ
  have hKne : K.Nonempty := ⟨(0, 0), rfl, mem_univ _⟩
  have hρK : approxMeasure T τ K = 0 := by
    unfold approxMeasure
    simp only [Measure.add_apply]
    have e1 : ((Measure.dirac T).prod (torusMeasure d)) K = 0 := by
      rw [hK, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton 0)]
      simp [hT.ne']
    have e2 : cylinderMeasure d T K = 0 := by
      unfold cylinderMeasure
      rw [hK, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton 0)]
      have : ({0} : Set ℝ) ∩ Ioo 0 T = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨hx, hx2⟩
        rw [mem_singleton_iff] at hx
        subst hx
        exact lt_irrefl _ hx2.1
      rw [this]; simp
    have e3 : τ.variation K = 0 :=
      measure_mono_null (fun z hz => by
        simp only [openCylinder, mem_compl_iff, mem_prod, mem_Ioo]
        rintro ⟨⟨h1, -⟩, -⟩
        rw [hK] at hz
        have : z.1 = 0 := hz.1
        linarith) hBV.2.2.2.1
    rw [e1, e2, e3]; simp
  obtain ⟨Fn, hFc, hF0, hFM, hFK, hae⟩ := exists_continuous_approx (approxMeasure T τ) hμt
    (fun z => (hμM z).1) (fun z => (hμM z).2) hKcl hKne hρK
    (G := fun z => D.m₀ z.2) (D.m₀_continuous.comp continuous_snd) (fun z => D.m₀_nonnegative _)
    (MG := M₀) (fun z => (le_abs_self _).trans (hM₀ _))
  set M' := max M M₀ with hM'
  have hM'0 : 0 ≤ M' := le_max_of_le_right hM₀0
  have hae' := hae
  unfold approxMeasure at hae'
  rw [ae_add_measure_iff, ae_add_measure_iff] at hae'
  obtain ⟨⟨hs, hc⟩, hv⟩ := hae'
  have hs' : ∀ᵐ x ∂torusMeasure d,
      Tendsto (fun n => Fn n (T, x)) atTop (𝓝 (μt (T, x))) := by
    have := Measure.ae_ae_of_ae_prod hs
    rw [ae_dirac_eq, eventually_pure] at this
    exact this
  have hlim := tendsto_viExpr D (m := m) (a := a) h4.1 h4.2.1 htr.2.2.2.1 φ hM'0 hFc
    (fun n => (hall (Fn n) φ (hFc n).continuousOn (fun z _ => hF0 n z)
      (fun x => hFK n (0, x) ⟨rfl, mem_univ _⟩) hφT).2.1) hμt
    (fun n z => ⟨hF0 n z, hFM n z⟩) (fun z => ⟨(hμM z).1, (hμM z).2.trans (le_max_left _ _)⟩)
    hc hv hs'
  exact ge_of_tendsto' hlim fun n =>
    viExpr_nonneg D ⟨hmi, hmn, hBV, htr, hall⟩ φ (hFc n) (hF0 n)
      (fun x => hFK n (0, x) ⟨rfl, mem_univ _⟩) hφT

end Borel

end VI

end

end Papers.GomesUcer2026
