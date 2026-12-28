/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2Params
import Papers.GomesUcer2026.StrongUpsilon
import AnalysisBase.BoundedVariation.HalfMollifierAe
import AnalysisBase.BoundedVariation.HalfMollifierUniform

/-!
# Step 2: the sequence `υ_n` and the convergence `Dυ_n → Dυ` in `L^α`

Gomes and Üçer, Proposition `lem:trace-approx`, first half (`main.tex` 2296-2312,
`Dupsilon.limit-aux`):

* `upsilonTest`: `υ_n = υ_{ξ_n,τ_n} + u_T - ζ̄_{ξ_n} * u_T` as a periodic `C¹` test
  (`upsilon_n.defined`), with terminal value `u_T`;
* `testGradient_upsilonTest_apply`: the formula `Dupsilon_n.formula` (for `t > 0`);
* `tendsto_grad_upsilonTest`: `Dυ_n → Dυ` in `L^α(Q; ℝᵈ)`: the first term is the half mollification
  of `Dυ*` (`tendsto_eLpNorm_halfMollify_cylinder_aesm`), the others converge uniformly
  (`abs_torusMollify_sub_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Domains.Periodization
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Tools

/-- `‖v‖ ≤ ∑ᵢ |vᵢ|` in Euclidean space. -/
theorem norm_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ‖v‖ ≤ ∑ i, |v i| := by
  have h : v = ∑ i, EuclideanSpace.single i (v i) := by
    ext j
    simp [Finset.sum_apply]
  conv_lhs => rw [h]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  simp

/-- The `L^p` norm of a vector-valued function is at most the sum of those of its components. -/
theorem eLpNorm_euclid_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {f : X → EuclideanSpace ℝ (Fin d)} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ≤ ∑ i, eLpNorm (fun x => f x i) p μ := by
  have hfi : ∀ i, AEStronglyMeasurable (fun x => f x i) μ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hf
  have h1 : eLpNorm f p μ ≤ eLpNorm (∑ i, fun x => ‖f x i‖) p μ := by
    refine eLpNorm_mono hf fun x => ?_
    simp only [Finset.sum_apply, Real.norm_eq_abs]
    exact (norm_le_sum_abs (f x)).trans (le_abs_self _)
  refine h1.trans ((eLpNorm_sum_le hp1).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)))
  exact eLpNorm_norm _ (hfi i)

/-- Uniform convergence gives convergence in `L^p` for a finite measure. -/
theorem tendsto_eLpNorm_of_uniform {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} {f : ℕ → X → ℝ} (hm : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |f n x| ≤ ε) :
    Tendsto (fun n => eLpNorm (f n) p μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  set A : ℝ≥0∞ := μ Set.univ ^ p.toReal⁻¹ with hA
  have hAtop : A ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (measure_ne_top _ _)
  have hcont : ContinuousAt (fun e : ℝ => A * ENNReal.ofReal e) 0 :=
    ((ENNReal.continuous_const_mul hAtop).comp ENNReal.continuous_ofReal).continuousAt
  have hlt : ∀ᶠ e in 𝓝 (0 : ℝ), A * ENNReal.ofReal e < ε' := by
    exact hcont.eventually (Iio_mem_nhds (show A * ENNReal.ofReal 0 < ε' by simpa using hε'))
  obtain ⟨e, he1, he2⟩ := ((hlt.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  filter_upwards [h e he2] with n hn
  refine (eLpNorm_le_of_ae_bound (hm n) (Eventually.of_forall fun x => ?_)).trans he1.le
  rw [Real.norm_eq_abs]
  exact hn x

end Tools

section Grad

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

theorem integrable_terminalValue : Integrable (terminalValue D) (torusMeasure d) :=
  integrable_test_face D.uT T

/-- `∂ᵢ u_T` as a function on the torus. -/
def duT (i : Fin d) (x : UnitAddTorus (Fin d)) : ℝ := D.uT.spaceDeriv i (T, x)

/-- The Euclidean lift of `∂ᵢ u_T`: `z ↦ ∂ᵢ u_T(T, z)`. -/
def dTerm (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ D.uT.toFun (T, z) (0, EuclideanSpace.single i 1)

theorem continuous_dTerm (i : Fin d) : Continuous (dTerm D i) :=
  (((D.uT.contDiff.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const)

theorem dTerm_periodic (i : Fin d) (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    dTerm D i (x + PeriodicYoung.shift n) = dTerm D i x := by
  unfold dTerm
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => D.uT.toFun (p + (0, PeriodicYoung.shift n)))
      = D.uT.toFun := by
    funext p
    have e : p + ((0 : ℝ), PeriodicYoung.shift n) = (p.1, p.2 + PeriodicYoung.shift n) := by
      ext <;> simp
    rw [e]
    simpa [PeriodicYoung.shift] using D.uT.periodic p.1 n p.2
  have h := fderiv_comp_add_right (f := D.uT.toFun) (𝕜 := ℝ) (x := (T, x))
    ((0 : ℝ), PeriodicYoung.shift n)
  rw [hfun] at h
  have e : ((T, x) + ((0 : ℝ), PeriodicYoung.shift n) : ℝ × EuclideanSpace ℝ (Fin d)) =
      (T, x + PeriodicYoung.shift n) := by ext <;> simp
  rw [e] at h
  rw [← h]

theorem uniformContinuous_dTerm (i : Fin d) : UniformContinuous (dTerm D i) :=
  uniformContinuous_of_periodic (continuous_dTerm D i) (dTerm_periodic D i)

theorem duT_eq (i : Fin d) : duT D i = dTerm D i ∘ torusSection d := rfl

theorem duT_lift (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    duT D i (torusQuotient d z) = dTerm D i z :=
  AnalysisBase.Domains.PeriodicYoung.periodic_section_quotient (dTerm_periodic D i) z

theorem duT_memLp_top (i : Fin d) : MemLp (duT D i) ⊤ (torusMeasure d) := by
  rw [duT_eq]
  exact continuous_comp_torusSection_memLp_top (continuous_dTerm D i)

theorem integrable_duT (i : Fin d) : Integrable (duT D i) (torusMeasure d) :=
  (duT_memLp_top D i).integrable le_top

theorem terminalValue_lift (z : EuclideanSpace ℝ (Fin d)) :
    terminalValue D (torusQuotient d z) = D.uT (T, z) := by
  have hper : ∀ (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
      D.uT.toFun (T, x + PeriodicYoung.shift n) = D.uT.toFun (T, x) := fun n x => by
    simpa [PeriodicYoung.shift] using D.uT.periodic T n x
  have := AnalysisBase.Domains.PeriodicYoung.periodic_section_quotient
    (f := fun x => D.uT.toFun (T, x)) hper z
  simpa [terminalValue, C1PeriodicTest.toCylinder, cylinderSection] using this

/-- `Dυ*`, the `i`-th component: `gυ` on `(0,T)`, `∂ᵢ u_T` for `t ≥ T`, `0` for `t ≤ 0`. -/
def gradExt (gυ : Q d → E d) (i : Fin d) : Q d → ℝ :=
  extendTerminal T (fun z => gυ z i) (duT D i)

/-- **The corrected mollification `υ_n`** (`main.tex` 2281-2285, `upsilon_n.defined`):
`υ_n = υ_{ξ_n,τ_n} + u_T - ζ̄_{ξ_n} * u_T`, as a periodic `C¹` test. -/
def upsilonTest {τυ : SignedMeasure (Q d)} (M : Mollifiers d) (P : Step2Params d T τυ)
    (hT : 0 < T) {υ : Q d → ℝ} (hυ : Integrable υ (cylinderMeasure d T)) (n : ℕ) :
    C1PeriodicTest d :=
  correctedTest (contDiff_halfKernel (τ := P.τ n) (ξ := P.ξ n) M.smooth_t M.smooth_x)
    (hasCompactSupport_halfKernel M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n))
    (locallyIntegrable_extendTerminal hT hυ (integrable_terminalValue D)) D.uT T

theorem upsilonTest_terminal {τυ : SignedMeasure (Q d)} (M : Mollifiers d)
    (P : Step2Params d T τυ) (hT : 0 < T) {υ : Q d → ℝ}
    (hυ : Integrable υ (cylinderMeasure d T)) (n : ℕ) (x : UnitAddTorus (Fin d)) :
    (upsilonTest D M P hT hυ n).toCylinder (T, x) = terminalValue D x :=
  correctedTest_terminal _ _ _ D.uT T x

variable {m : Q d → ℝ} {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ}

theorem hasWeakSpaceDerivHalf_gradExt (hT : 0 < T) {υ : Q d → ℝ} {gυ : Q d → E d}
    {τυ : SignedMeasure (Q d)} (hbv : HasAnisotropicBV T υ gυ τυ) (i : Fin d) :
    HasWeakSpaceDerivHalf i (extendTerminal T υ (terminalValue D)) (gradExt D gυ i) :=
  hasWeakSpaceDerivHalf_extendTerminal hT (hbv.2.2.2.2.2 i) (integrable_terminalValue D)
    (integrable_duT D i) (fun c => hasWeakSpaceDeriv_terminal D i c)

/-- **The formula `Dupsilon_n.formula`** (`main.tex` 2300-2306) for `t > 0`. -/
theorem testGradient_upsilonTest_apply {τυ : SignedMeasure (Q d)} (M : Mollifiers d)
    (P : Step2Params d T τυ) (hT : 0 < T) {υ : Q d → ℝ} {gυ : Q d → E d}
    (hbv : HasAnisotropicBV T υ gυ τυ) (n : ℕ) (i : Fin d) (q : Q d) (hq : 0 < q.1) :
    testGradient (upsilonTest D M P hT hbv.2.1 n) q i =
      halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)) (gradExt D gυ i) (cylinderSection d q) +
        (duT D i q.2 - torusMollify M.ζx (P.ξ n) (duT D i) (torusSection d q.2)) := by
  have hτ := P.τ_pos n
  have key := spaceDeriv_correctedTest (K := halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
    (contDiff_halfKernel M.smooth_t M.smooth_x)
    (hasCompactSupport_halfKernel M.supp_t M.supp_x hτ (P.ξ_pos n))
    (fun v hv => halfKernel_eq_zero_of_not_mem M.supp_t hτ (Or.inl hv)) (τ := P.τ n)
    (fun v hv => halfKernel_eq_zero_of_not_mem M.supp_t hτ (Or.inr hv.le))
    (locallyIntegrable_extendTerminal hT hbv.2.1 (integrable_terminalValue D)) D.uT hT
    (hasWeakSpaceDerivHalf_gradExt D hT hbv i) q hq
  have hterm := halfMollify_halfKernel_terminal (ζx := M.ζx) (ξ := P.ξ n)
    (f := gradExt D gυ i) M.supp_t M.int_t hτ (duT D i)
    (fun q hq => extendTerminal_of_ge hT hq.le) (torusSection d q.2)
  have e1 : testGradient (upsilonTest D M P hT hbv.2.1 n) q i =
      (upsilonTest D M P hT hbv.2.1 n).spaceDeriv i q := rfl
  rw [e1]
  change (correctedTest _ _ _ D.uT T).spaceDeriv i q = _
  rw [key, hterm]
  rfl

theorem memLp_gradExt (hT : 0 < T) (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T))
    (i : Fin d) : MemLp (gradExt D gυ i) (ENNReal.ofReal α)
      ((volume.restrict (Ioo (-2) (T + 2))).prod (torusMeasure d)) := by
  have hi : MemLp (fun z => gυ z i) (ENNReal.ofReal α) (cylinderMeasure d T) := by
    refine hg.mono ?_ (Eventually.of_forall fun z => ?_)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        hg.aestronglyMeasurable)
    · simpa using PiLp.norm_apply_le (gυ z) i
  exact memLp_extendTerminal hT hi (duT_memLp_top D i)

/-- The first term of `Dupsilon_n.formula`: `halfMollify K (Dυ*) → Dυ` in `L^α` (`main.tex` 2330).
-/
theorem tendsto_halfMollify_gradExt {τυ : SignedMeasure (Q d)} (M : Mollifiers d)
    (P : Step2Params d T τυ) (hT : 0 < T)
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) (i : Fin d) :
    Tendsto (fun n => eLpNorm (fun q => halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
      (gradExt D gυ i) (cylinderSection d q) - gradExt D gυ i q) (ENNReal.ofReal α)
      (cylinderMeasure d T)) atTop (𝓝 0) :=
  tendsto_eLpNorm_halfMollify_cylinder_aesm (p := ENNReal.ofReal α)
    (ENNReal.one_le_ofReal.2 D.hα.le) ENNReal.ofReal_ne_top (memLp_gradExt D hT hg i)
    (k := fun n => halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
    (fun n v => halfKernel_nonneg M.nonneg_t M.nonneg_x (P.τ_pos n) (P.ξ_pos n) v)
    (fun n => (contDiff_halfKernel M.smooth_t M.smooth_x).continuous)
    (fun n => hasCompactSupport_halfKernel M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n))
    (fun n => integral_halfKernel M.int_t M.int_x (P.τ_pos n) (P.ξ_pos n))
    (r := fun n => P.τ n + P.ξ n) (by simpa using P.τ_tendsto.add P.ξ_tendsto)
    (fun n v hv => norm_le_of_halfKernel_ne_zero M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n) hv)

/-- The other terms of `Dupsilon_n.formula` converge uniformly (`main.tex` 2308-2310). -/
theorem uniform_duT_sub {τυ : SignedMeasure (Q d)} (M : Mollifiers d) (P : Step2Params d T τυ)
    (i : Fin d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : UnitAddTorus (Fin d),
      |duT D i x - torusMollify M.ζx (P.ξ n) (duT D i) (torusSection d x)| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := abs_torusMollify_sub_le (a := duT D i) (g := dTerm D i)
    (uniformContinuous_dTerm D i) (duT_lift D i) M.smooth_x.continuous M.supp_x M.nonneg_x
    M.int_x hε
  filter_upwards [P.ξ_tendsto.eventually (gt_mem_nhds hδ)] with n hn x
  have := h (P.ξ n) (P.ξ_pos n) hn (torusSection d x)
  rw [abs_sub_comm]
  exact this

/-- **`Dυ_n → Dυ` in `L^α(Q; ℝᵈ)`** (Proposition `lem:trace-approx`, `Dupsilon.limit-aux`,
`main.tex` 2296-2312). -/
theorem tendsto_grad_upsilonTest {τυ : SignedMeasure (Q d)} (M : Mollifiers d)
    (P : Step2Params d T τυ) (hT : 0 < T) (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) :
    Tendsto (fun n => eLpNorm (fun z => testGradient (upsilonTest D M P hT hυ.bv.2.1 n) z - gυ z)
      (ENNReal.ofReal α) (cylinderMeasure d T)) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := ENNReal.one_le_ofReal.2 D.hα.le
  set A : ℕ → Fin d → Q d → ℝ := fun n i q =>
    halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)) (gradExt D gυ i) (cylinderSection d q) -
      gradExt D gυ i q with hA
  set B : ℕ → Fin d → Q d → ℝ := fun n i q =>
    duT D i q.2 - torusMollify M.ζx (P.ξ n) (duT D i) (torusSection d q.2) with hB
  have ht : ∀ᵐ q ∂cylinderMeasure d T, q.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hae : ∀ n i, (fun z => (testGradient (upsilonTest D M P hT hυ.bv.2.1 n) z - gυ z) i) =ᵐ[
      cylinderMeasure d T] fun z => A n i z + B n i z := by
    intro n i
    filter_upwards [ht] with q hq
    simp only [PiLp.sub_apply]
    rw [testGradient_upsilonTest_apply D M P hT hυ.bv n i q hq.1]
    simp only [hA, hB, gradExt, extendTerminal_of_mem hq.1 hq.2]
    ring
  have hgi : ∀ i, AEStronglyMeasurable (fun z => gυ z i) (cylinderMeasure d T) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
      hυ.grad_memLp.aestronglyMeasurable
  have hmoll : ∀ n i, Continuous (fun x => torusMollify M.ζx (P.ξ n) (duT D i) x) := fun n i =>
    continuous_torusMollify (integrable_duT D i) M.smooth_t M.smooth_x M.supp_t M.supp_x M.int_t
      (P.ξ_pos n)
  have hAm : ∀ n i, AEStronglyMeasurable (A n i) (cylinderMeasure d T) := by
    intro n i
    have h1 : AEStronglyMeasurable (fun q : Q d =>
        halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)) (gradExt D gυ i) (cylinderSection d q) -
          gυ q i) (cylinderMeasure d T) := by
      refine AEStronglyMeasurable.sub ?_ (hgi i)
      have hc : Measurable (halfMollify (halfKernel M.ζt M.ζx (P.τ n) (P.ξ n))
          (gradExt D gυ i)) :=
        (contDiff_halfMollify (contDiff_halfKernel (τ := P.τ n) (ξ := P.ξ n)
          M.smooth_t M.smooth_x) (hasCompactSupport_halfKernel M.supp_t M.supp_x (P.τ_pos n)
          (P.ξ_pos n)) (locallyIntegrable_extendTerminal hT ((hυ.bv.2.2.2.2.2 i).2.1)
          (integrable_duT D i))).continuous.measurable
      exact (hc.comp (cylinderSection_measurable d)).aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [ht] with q hq
    simp only [hA, gradExt, extendTerminal_of_mem hq.1 hq.2]
  have hBm : ∀ n i, AEStronglyMeasurable (B n i) (cylinderMeasure d T) := by
    intro n i
    have : Measurable (fun x : UnitAddTorus (Fin d) =>
        duT D i x - torusMollify M.ζx (P.ξ n) (duT D i) (torusSection d x)) :=
      (((continuous_dTerm D i).measurable.comp (torusSection_measurable d))).sub
        ((hmoll n i).measurable.comp (torusSection_measurable d))
    exact (this.comp measurable_snd).aestronglyMeasurable
  have hcomp : ∀ n i, eLpNorm (fun z => (testGradient (upsilonTest D M P hT hυ.bv.2.1 n) z -
      gυ z) i) (ENNReal.ofReal α) (cylinderMeasure d T) ≤
      eLpNorm (A n i) (ENNReal.ofReal α) (cylinderMeasure d T) +
        eLpNorm (B n i) (ENNReal.ofReal α) (cylinderMeasure d T) := by
    intro n i
    rw [eLpNorm_congr_ae (hae n i)]
    exact eLpNorm_add_le hp1
  have hAlim : ∀ i, Tendsto (fun n => eLpNorm (A n i) (ENNReal.ofReal α) (cylinderMeasure d T))
      atTop (𝓝 0) := fun i => tendsto_halfMollify_gradExt D M P hT hυ.grad_memLp i
  have hBlim : ∀ i, Tendsto (fun n => eLpNorm (B n i) (ENNReal.ofReal α) (cylinderMeasure d T))
      atTop (𝓝 0) := by
    intro i
    refine tendsto_eLpNorm_of_uniform (fun n => hBm n i) fun ε hε => ?_
    filter_upwards [uniform_duT_sub D M P i ε hε] with n hn q using hn q.2
  have hsum : Tendsto (fun n => ∑ i, (eLpNorm (A n i) (ENNReal.ofReal α) (cylinderMeasure d T) +
      eLpNorm (B n i) (ENNReal.ofReal α) (cylinderMeasure d T))) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => (hAlim i).add (hBlim i))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => zero_le)
    fun n => ?_
  have hfm : AEStronglyMeasurable (fun z => testGradient (upsilonTest D M P hT hυ.bv.2.1 n) z -
      gυ z) (cylinderMeasure d T) :=
    (aesm_testGradient (d := d) (T := T) _).sub hυ.grad_memLp.aestronglyMeasurable
  exact (eLpNorm_euclid_le hp1 hfm).trans (Finset.sum_le_sum fun i _ => hcomp n i)

end Grad

end

end Papers.GomesUcer2026
