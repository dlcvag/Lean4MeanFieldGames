/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MintyLimit
import Papers.GomesUcer2026.StrongDefs
import Papers.GomesUcer2026.MaximalInitial
import Papers.GomesUcer2026.BasicLift
import AnalysisBase.BoundedVariation.CylinderBVProduct

/-!
# Strong solutions are weak solutions (`FiniteVI`)

Gomes and Üçer, Lemma `strong.is.weak` (`main.tex` 563-598), on the cylinder model.

* `subTest`: the difference of two periodic `C¹` tests, with its derivatives.
* `pointwise_vi`: the pointwise identity behind the proof. With `F` the integrand of `weak-sol`,
  `F + ρ (n - φ_t) = (monotonicity expression) + (ρ - m)(n - H₁) + A₃ + A₄`, where `n = u_t^{ac}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderGreen AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section SubTest

variable {d : ℕ}

/-- The difference of two periodic `C¹` tests. -/
def subTest (φ ψ : C1PeriodicTest d) : C1PeriodicTest d where
  toFun p := φ p - ψ p
  contDiff := φ.contDiff.sub ψ.contDiff
  periodic t k x := by
    have h1 := φ.periodic t k x
    have h2 := ψ.periodic t k x
    simp only at h1 h2 ⊢
    rw [h1, h2]

theorem subTest_toCylinder (φ ψ : C1PeriodicTest d) (z : Q d) :
    (subTest φ ψ).toCylinder z = φ.toCylinder z - ψ.toCylinder z := rfl

theorem subTest_timeDeriv (φ ψ : C1PeriodicTest d) (z : Q d) :
    (subTest φ ψ).timeDeriv z = φ.timeDeriv z - ψ.timeDeriv z := by
  unfold C1PeriodicTest.timeDeriv
  have h1 : DifferentiableAt ℝ φ.toFun (cylinderSection d z) :=
    φ.contDiff.differentiable (by norm_num) _
  have h2 : DifferentiableAt ℝ ψ.toFun (cylinderSection d z) :=
    ψ.contDiff.differentiable (by norm_num) _
  change fderiv ℝ (φ.toFun - ψ.toFun) (cylinderSection d z) (1, 0) = _
  rw [fderiv_sub h1 h2]
  rfl

theorem subTest_spaceDeriv (φ ψ : C1PeriodicTest d) (i : Fin d) (z : Q d) :
    (subTest φ ψ).spaceDeriv i z = φ.spaceDeriv i z - ψ.spaceDeriv i z := by
  unfold C1PeriodicTest.spaceDeriv
  have h1 : DifferentiableAt ℝ φ.toFun (cylinderSection d z) :=
    φ.contDiff.differentiable (by norm_num) _
  have h2 : DifferentiableAt ℝ ψ.toFun (cylinderSection d z) :=
    ψ.contDiff.differentiable (by norm_num) _
  change fderiv ℝ (φ.toFun - ψ.toFun) (cylinderSection d z)
    (0, EuclideanSpace.single i 1) = _
  rw [fderiv_sub h1 h2]
  rfl

theorem testGradient_subTest (φ ψ : C1PeriodicTest d) (z : Q d) :
    testGradient (subTest φ ψ) z = testGradient φ z - testGradient ψ z := by
  ext i
  simp [testGradient, subTest_spaceDeriv]

end SubTest

section Pointwise

variable {d : ℕ}

/-- **The pointwise computation of `strong.is.weak`.** All data are real numbers and vectors; `H₁`,
`G₁` are `H`, `D_pH` at `(Du, m)`, `H₂`, `G₂` at `(Dφ, ρ)`; `n = u_t^{ac}`; `φt = φ_t`;
`p₁ = Du`, `p₂ = Dφ`, `q = Du_T`. -/
theorem pointwise_vi (m ρ n φt H₁ H₂ : ℝ) (G₁ G₂ p₁ p₂ q : E d) (hm : 0 ≤ m) (hρ : 0 ≤ ρ)
    (hle : -n + H₁ ≤ 0) (heq : 0 < m → -n + H₁ = 0)
    (hmon : 0 ≤ (-H₁ + H₂) * (m - ρ) + inner ℝ (m • G₁ - ρ • G₂) (p₁ - p₂)) :
    0 ≤ (((ρ - m) * (φt - H₂) + ρ * inner ℝ G₂ (p₂ - p₁)) + ρ * n - ρ * φt) -
      (m * (-φt + inner ℝ G₁ (p₂ - q))) - (m * (n + inner ℝ G₁ (q - p₁))) := by
  have key : (((ρ - m) * (φt - H₂) + ρ * inner ℝ G₂ (p₂ - p₁)) + ρ * n - ρ * φt) -
      (m * (-φt + inner ℝ G₁ (p₂ - q))) - (m * (n + inner ℝ G₁ (q - p₁))) =
      ((-H₁ + H₂) * (m - ρ) + inner ℝ (m • G₁ - ρ • G₂) (p₁ - p₂)) + (ρ - m) * (n - H₁) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, conj_trivial]
    ring
  rw [key]
  rcases hm.eq_or_lt with h0 | hpos
  · subst h0
    have : 0 ≤ (ρ - 0) * (n - H₁) := mul_nonneg (by linarith) (by linarith)
    linarith
  · have := heq hpos
    have : n - H₁ = 0 := by linarith
    rw [this, mul_zero, add_zero]
    exact hmon

end Pointwise

section Main

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
/-- `⟨f, w⟩` is integrable for `f ∈ L¹` and `w` essentially bounded. -/
theorem integrable_inner_bdd {f w : Q d → E d} (hf : Integrable f (cylinderMeasure d T))
    (hw : AEStronglyMeasurable w (cylinderMeasure d T)) {K : ℝ}
    (hK : ∀ᵐ z ∂cylinderMeasure d T, ‖w z‖ ≤ K) :
    Integrable (fun z => inner ℝ (f z) (w z)) (cylinderMeasure d T) := by
  refine (hf.norm.mul_const K).mono' (hf.1.inner hw) ?_
  filter_upwards [hK] with z hz
  calc ‖inner ℝ (f z) (w z)‖ ≤ ‖f z‖ * ‖w z‖ := norm_inner_le_norm _ _
    _ ≤ ‖f z‖ * K := mul_le_mul_of_nonneg_left hz (norm_nonneg _)

omit [Fact (1 ≤ b)] [Fact (1 ≤ g)] in
/-- For a continuous-on-the-closed-cylinder `ρ ≥ 0`, `∫ ρ n ≤ ∫ρ dτ` when the singular part of `τ`
is nonnegative and `τ` is carried by the open cylinder; `ρ` is `τ`-integrable. -/
theorem integral_rho_tau_ge (hT : 0 < T) {ρ : Q d → ℝ} (hρc : ContinuousOn ρ (closedQ d T))
    (hρ0 : ∀ z ∈ closedQ d T, 0 ≤ ρ z) (hτ0 : τ.variation (openCylinder d T)ᶜ = 0)
    (hs : ∀ A : Set (Q d), MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A) :
    τ.Integrable ρ ∧
    (∫ z, ρ z * τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T) ≤ ∫ᵛ z, ρ z ∂•τ := by
  set ρ' : Q d → ℝ := fun z => ρ (clampT T z.1, z.2) with hρ'
  have hmem : ∀ z : Q d, (clampT T z.1, z.2) ∈ closedQ d T := fun z =>
    ⟨clampT_mem hT.le z.1, mem_univ _⟩
  have hρ'c : Continuous ρ' :=
    hρc.comp_continuous (((continuous_clampT T).comp continuous_fst).prodMk continuous_snd) hmem
  obtain ⟨K, hK⟩ := isCompact_closedQ.exists_bound_of_continuousOn hρc
  have hρ'b : ∀ z, ρ' z ≤ K := fun z =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hK _ (hmem z))
  have hρ'0 : ∀ z, 0 ≤ ρ' z := fun z => hρ0 _ (hmem z)
  have hae1 : ∀ᵐ z ∂τ.variation, ρ' z = ρ z := by
    filter_upwards [ae_mem_Ioo_variation hτ0] with z hz
    simp only [hρ', clampT_of_mem (T := T) ⟨hz.1.le, hz.2.le⟩]
  have hae2 : ∀ᵐ z ∂cylinderMeasure d T, ρ' z = ρ z := by
    filter_upwards [ae_mem_Ioo_cyl d T] with z hz
    simp only [hρ', clampT_of_mem (T := T) ⟨hz.1.le, hz.2.le⟩]
  have hint' : τ.Integrable ρ' :=
    integrable_of_bounded_signed _ hρ'c.measurable.aestronglyMeasurable (M := max K 0)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hρ'0 z)]
        exact (hρ'b z).trans (le_max_left _ _))
  refine ⟨hint'.congr hae1, ?_⟩
  have h := integral_mul_rnDeriv_le (cylinderMeasure d T) τ hs hρ'c.measurable hρ'0 hρ'b
  rw [VectorMeasure.integral_congr_ae hae1] at h
  have e : ∫ z, ρ' z * τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T =
      ∫ z, ρ z * τ.rnDeriv (cylinderMeasure d T) z ∂cylinderMeasure d T :=
    integral_congr_ae (by filter_upwards [hae2] with z hz; rw [hz])
  rw [e] at h
  exact h

include D in
/-- **Lemma `strong.is.weak`** (`main.tex` 563-598): a strong solution with the integrability
bounds `FourBounds` is a weak solution, in the finite-integral form `FiniteVI` used by the
package. The proof is the paper's: the monotonicity of `(-H, m D_pH)` at `(Du, m)` and
`(Dφ, ρ)` (`pointwise_vi`), integrated with the transport equation for `φ - u_T` and the energy
inequality, then the sign of `u_t^s` and of `u_T - u(T)`. -/
theorem strong_is_weak_cyl (hsol : IsMFGSolutionCyl D m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) :
    FiniteVI T D.H D.G D.m₀ (terminalValue D) m u gr τ a bT := by
  refine ⟨hsol.density_integrable, hsol.density_nonneg, hsol.value_bv, hsol.traces, ?_⟩
  intro ρ φ hρc hρ0 hρm₀ hφT F
  have hT := D.hT
  have hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T) := h4.1
  have hgm : MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T) := h4.2.1
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact (bp_gt_one D.hβ).le
  haveI hcjb : (ENNReal.ofReal β).HolderConjugate (ENNReal.ofReal (bp β)) := holder_bp D.hβ
  have hm1 : Integrable m (cylinderMeasure d T) := hsol.density_integrable
  -- integrability of the pieces of `F`
  have hh : Integrable (hfun D ρ φ) (cylinderMeasure d T) := (memLp_hfun D hρc).integrable hq1
  have j1 : Integrable (fun z => ρ z * hfun D ρ φ z) (cylinderMeasure d T) :=
    integrable_rho_mul hρc hh
  have j2 : Integrable (fun z => m z * hfun D ρ φ z) (cylinderMeasure d T) :=
    hm.integrable_mul (memLp_hfun D hρc)
  have hkm := memLp_kfun D hρc (φ := φ)
  have i1 : Integrable (fun z => ρ z * φ.timeDeriv z) (cylinderMeasure d T) :=
    integrable_rho_mul hρc ((φ.timeDeriv_memLp_top T).integrable (by simp))
  have i3 : Integrable (fun z => inner ℝ (kfun D ρ φ z) (testGradient φ z))
      (cylinderMeasure d T) :=
    integrable_inner_of_memLp hkm ((memLp_top_testGradient φ).mono_exponent le_top) D.hα
  have i4 : Integrable (fun z => inner ℝ (kfun D ρ φ z) (gr z)) (cylinderMeasure d T) :=
    integrable_inner_of_memLp hkm hgm D.hα
  have hF : F = fun z => (ρ z * hfun D ρ φ z - m z * hfun D ρ φ z) +
      (inner ℝ (kfun D ρ φ z) (testGradient φ z) - inner ℝ (kfun D ρ φ z) (gr z)) := by
    funext z
    simp only [F, hfun, kfun, inner_smul_left, inner_sub_right, conj_trivial]
    ring
  have hFi : Integrable F (cylinderMeasure d T) := by
    rw [hF]; exact (j1.sub j2).add (i3.sub i4)
  -- the singular part and the absolutely continuous part of `τ`
  obtain ⟨-, -, -, hτ0, -, -⟩ := hsol.value_bv
  obtain ⟨hτint, hρτ⟩ := integral_rho_tau_ge (τ := τ) hT hρc hρ0 hτ0 hsol.hj_singular_nonneg
  have hrn : Integrable (τ.rnDeriv (cylinderMeasure d T)) (cylinderMeasure d T) :=
    SignedMeasure.integrable_rnDeriv τ _
  have hρn : Integrable (fun z => ρ z * τ.rnDeriv (cylinderMeasure d T) z)
      (cylinderMeasure d T) := integrable_rho_mul hρc hrn
  -- the initial and terminal terms
  have haI : Integrable a (torusMeasure d) := hsol.traces.2.2.1
  have hbI : Integrable bT (torusMeasure d) := hsol.traces.2.2.2.1
  have hface := integrable_test_face φ 0
  have hfaceT := integrable_test_face D.uT T
  have hm₀ : Integrable (fun x => D.m₀ x * (φ.toCylinder (0, x) - a x)) (torusMeasure d) :=
    integrable_m₀_mul D (hface.sub haI)
  have hρT : Continuous (fun x => ρ (T, x)) :=
    hρc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨⟨hT.le, le_rfl⟩, mem_univ x⟩)
  obtain ⟨KT, hKT⟩ := isCompact_univ.exists_bound_of_continuousOn hρT.continuousOn
  have hTint : Integrable (fun x => ρ (T, x) * (terminalValue D x - bT x)) (torusMeasure d) :=
    (hfaceT.sub hbI).bdd_mul hρT.aestronglyMeasurable
      (Eventually.of_forall fun x => hKT x (mem_univ x))
  -- bounds
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_test_bound (T := T) hρc φ
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_test_bound (T := T) (ρ := fun _ : Q d => (0 : ℝ))
    continuousOn_const D.uT
  have hDφb : ∀ᵐ z ∂cylinderMeasure d T, ‖testGradient φ z‖ ≤ K₁ := by
    filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz using (hK₁ z hz).2.2
  have hDuTb : ∀ᵐ z ∂cylinderMeasure d T, ‖testGradient D.uT z‖ ≤ K₂ := by
    filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz using (hK₂ z hz).2.2
  have hφtb : ∀ᵐ z ∂cylinderMeasure d T, ‖φ.timeDeriv z‖ ≤ K₁ := by
    filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz
    rw [Real.norm_eq_abs]; exact (hK₁ z hz).2.1
  -- the transport and energy integrands
  have hflux := hsol.flux_integrable
  have hinφ : Integrable (fun z => inner ℝ (m z • D.G z (gr z) (Real.toNNReal (m z)))
      (testGradient φ z)) (cylinderMeasure d T) :=
    integrable_inner_bdd hflux (aesm_testGradient φ) hDφb
  have hinT : Integrable (fun z => inner ℝ (m z • D.G z (gr z) (Real.toNNReal (m z)))
      (testGradient D.uT z)) (cylinderMeasure d T) :=
    integrable_inner_bdd hflux (aesm_testGradient D.uT) hDuTb
  have hmφt : Integrable (fun z => m z * φ.timeDeriv z) (cylinderMeasure d T) :=
    hm1.mul_bdd (φ.timeDeriv_memLp_top T).aestronglyMeasurable hφtb
  set A3 : Q d → ℝ := fun z => m z * (-φ.timeDeriv z + inner ℝ
    (D.G z (gr z) (Real.toNNReal (m z))) (testGradient φ z - testGradient D.uT z)) with hA3def
  set A4 : Q d → ℝ := fun z => m z * (τ.rnDeriv (cylinderMeasure d T) z + inner ℝ
    (D.G z (gr z) (Real.toNNReal (m z))) (testGradient D.uT z - gr z)) with hA4def
  have hA3 : Integrable A3 (cylinderMeasure d T) := by
    have : A3 = fun z => -(m z * φ.timeDeriv z) +
        inner ℝ (m z • D.G z (gr z) (Real.toNNReal (m z))) (testGradient φ z) -
          inner ℝ (m z • D.G z (gr z) (Real.toNNReal (m z))) (testGradient D.uT z) := by
      funext z
      simp only [hA3def, inner_sub_right, inner_smul_left, conj_trivial]
      ring
    rw [this]
    exact (hmφt.neg.add hinφ).sub hinT
  have hA4 : Integrable A4 (cylinderMeasure d T) := by
    have : A4 = fun z => m z * (τ.rnDeriv (cylinderMeasure d T) z -
        inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (gr z)) +
        inner ℝ (m z • D.G z (gr z) (Real.toNNReal (m z))) (testGradient D.uT z) := by
      funext z
      simp only [hA4def, inner_sub_right, inner_smul_left, conj_trivial]
      ring
    rw [this]
    exact hsol.energy_integrable.add hinT
  -- the pointwise inequality
  have hW : Integrable (fun z => F z + ρ z * τ.rnDeriv (cylinderMeasure d T) z -
      ρ z * φ.timeDeriv z) (cylinderMeasure d T) := (hFi.add hρn).sub i1
  have hU : Integrable (fun z => (F z + ρ z * τ.rnDeriv (cylinderMeasure d T) z -
      ρ z * φ.timeDeriv z) - A3 z - A4 z) (cylinderMeasure d T) := (hW.sub hA3).sub hA4
  have hU0 : 0 ≤ᵐ[cylinderMeasure d T] fun z => (F z + ρ z * τ.rnDeriv (cylinderMeasure d T) z -
      ρ z * φ.timeDeriv z) - A3 z - A4 z := by
    filter_upwards [D.monotone_HG, hsol.hj_le, hsol.hj_eq, hsol.density_nonneg,
      ae_mem_closedQ (d := d) (T := T)] with z hmon hle heq hm0 hzQ
    have hρz : 0 ≤ ρ z := hρ0 z hzQ
    have hmon' := hmon (gr z) (testGradient φ z) (Real.toNNReal (m z)) (Real.toNNReal (ρ z))
    rw [Real.coe_toNNReal _ hm0, Real.coe_toNNReal _ hρz] at hmon'
    exact pointwise_vi (m z) (ρ z) (τ.rnDeriv (cylinderMeasure d T) z) (φ.timeDeriv z)
      (D.H z (gr z) (Real.toNNReal (m z))) (D.H z (testGradient φ z) (Real.toNNReal (ρ z)))
      (D.G z (gr z) (Real.toNNReal (m z))) (D.G z (testGradient φ z) (Real.toNNReal (ρ z)))
      (gr z) (testGradient φ z) (testGradient D.uT z) hm0 hρz hle heq hmon'
  have hint0 := integral_nonneg_of_ae hU0
  have eU : ∫ z, ((F z + ρ z * τ.rnDeriv (cylinderMeasure d T) z - ρ z * φ.timeDeriv z) - A3 z -
      A4 z) ∂cylinderMeasure d T =
      ((∫ z, F z ∂cylinderMeasure d T) + (∫ z, ρ z * τ.rnDeriv (cylinderMeasure d T) z
        ∂cylinderMeasure d T) - (∫ z, ρ z * φ.timeDeriv z ∂cylinderMeasure d T)) -
        (∫ z, A3 z ∂cylinderMeasure d T) - ∫ z, A4 z ∂cylinderMeasure d T := by
    rw [integral_sub (f := fun z => (F z + ρ z * τ.rnDeriv (cylinderMeasure d T) z -
        ρ z * φ.timeDeriv z) - A3 z) (g := A4) (hW.sub hA3) hA4,
      integral_sub (f := fun z => F z + ρ z * τ.rnDeriv (cylinderMeasure d T) z -
        ρ z * φ.timeDeriv z) (g := A3) hW hA3,
      integral_sub (f := fun z => F z + ρ z * τ.rnDeriv (cylinderMeasure d T) z) (g := fun z =>
        ρ z * φ.timeDeriv z) (hFi.add hρn) i1,
      integral_add hFi hρn]
  rw [eU] at hint0
  -- the transport equation with `φ - u_T`
  have hφS : ∀ x, (subTest φ D.uT).toCylinder (T, x) = 0 := fun x => by
    rw [subTest_toCylinder, hφT x]; simp [terminalValue]
  have htr := hsol.transport (subTest φ D.uT) hφS
  have hA3val : ∫ z, A3 z ∂cylinderMeasure d T =
      ∫ x, D.m₀ x * (φ.toCylinder (0, x) - terminalValue D x) ∂torusMeasure d := by
    have e1 : (fun z => m z * (-(subTest φ D.uT).timeDeriv z + inner ℝ
        (D.G z (gr z) (Real.toNNReal (m z))) (testGradient (subTest φ D.uT) z))) = A3 := by
      funext z
      rw [subTest_timeDeriv, Papers.GomesUcer2026.timeDeriv_eq_zero D z, testGradient_subTest]
      simp only [hA3def, sub_zero]
    have hTI : ∀ x, terminalValue D x = D.uT.toCylinder (0, x) := fun x => by
      simp [terminalValue, C1PeriodicTest.toCylinder, cylinderSection, D.uT_timeIndependent]
    rw [← e1, htr]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show D.m₀ x * (subTest φ D.uT).toCylinder (0, x) =
      D.m₀ x * (φ.toCylinder (0, x) - terminalValue D x)
    rw [subTest_toCylinder, hTI x]
  -- the energy inequality
  have hen := hsol.energy_ineq
  have hm₀1 : Integrable (fun x => D.m₀ x * (φ.toCylinder (0, x) - terminalValue D x))
      (torusMeasure d) := integrable_m₀_mul D (hface.sub hfaceT)
  have hm₀2 : Integrable (fun x => D.m₀ x * (terminalValue D x - a x)) (torusMeasure d) :=
    integrable_m₀_mul D (hfaceT.sub haI)
  have hmsplit : (∫ x, D.m₀ x * (φ.toCylinder (0, x) - a x) ∂torusMeasure d) =
      (∫ x, D.m₀ x * (φ.toCylinder (0, x) - terminalValue D x) ∂torusMeasure d) +
        ∫ x, D.m₀ x * (terminalValue D x - a x) ∂torusMeasure d := by
    rw [← integral_add hm₀1 hm₀2]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hTnn : 0 ≤ ∫ x, ρ (T, x) * (terminalValue D x - bT x) ∂torusMeasure d := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hsol.terminal_le] with x hx
    exact mul_nonneg (hρ0 (T, x) ⟨⟨hT.le, le_rfl⟩, mem_univ _⟩) (sub_nonneg.mpr hx)
  refine ⟨hFi, hτint, i1, hm₀, hTint, ?_⟩
  rw [hA3val] at hint0
  have hA4val : (∫ x, D.m₀ x * (terminalValue D x - a x) ∂torusMeasure d) ≤
      ∫ z, A4 z ∂cylinderMeasure d T := hen
  linarith [hint0, hA4val, hmsplit, hρτ, hTnn]

end Main

end

end Papers.GomesUcer2026
