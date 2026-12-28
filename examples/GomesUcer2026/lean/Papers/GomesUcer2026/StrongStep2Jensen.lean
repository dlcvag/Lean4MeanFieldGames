/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongStep2HJB
import Papers.GomesUcer2026.StrongStep2Grad
import AnalysisBase.BoundedVariation.HalfMollifierShift
import AnalysisBase.BoundedVariation.HalfMollifierJensen

/-!
# Step 2: the vector form of `Dυ_n` and Jensen's inequality for `H`

Gomes and Üçer, proof of `lem:hjb-limsup` (`main.tex` 2413-2420):

* `Dupsilon_n.formula` as a vector identity,
  `Dυ_n(z) = ∫ (Dυ*(z + v) + Du_T(x) - Du_T(x + v₂)) K_n(v) dv`
  (`testGradient_upsilonTest_eq_integral`);
* Jensen's inequality for the convex function `H(z, ·, μ(z))` against the probability density
  `K_n` (`hjb-upsilon_n.cxty.upper-bound`, `hamiltonian_jensen`).

The point of the cylinder `z + v` is `shiftPt d z v`.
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

/-- A vector valued function with a.e. strongly measurable coordinates is a.e. strongly
measurable. -/
theorem aesm_euclid {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ}
    {f : X → EuclideanSpace ℝ (Fin d)} (h : ∀ i, AEStronglyMeasurable (fun x => f x i) μ) :
    AEStronglyMeasurable f μ := by
  have : AEStronglyMeasurable (fun x i => f x i) μ :=
    (aemeasurable_pi_iff.mpr fun i => (h i).aemeasurable).aestronglyMeasurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp_aestronglyMeasurable this

/-- A vector valued function with integrable coordinates is integrable. -/
theorem integrable_euclid {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ}
    {f : X → EuclideanSpace ℝ (Fin d)} (hm : ∀ i, AEStronglyMeasurable (fun x => f x i) μ)
    (hi : ∀ i, Integrable (fun x => f x i) μ) : Integrable f μ := by
  refine Integrable.mono' (g := fun x => ∑ i, ‖f x i‖)
    (integrable_finsetSum _ fun i _ => (hi i).norm) (aesm_euclid hm)
    (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs]
  exact norm_le_sum_abs (f x)

end Tools

section JensenPt

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

/-- `Du_T` as a vector on the torus. -/
def duTV (x : UnitAddTorus (Fin d)) : E d := WithLp.toLp 2 (fun i => duT D i x)

/-- `Dυ*` as a vector: `Dυ` on `(0,T)`, `Du_T` for `t ≥ T`, `0` for `t ≤ 0`. -/
def gradExtV (gυ : Q d → E d) (z : Q d) : E d := WithLp.toLp 2 (fun i => gradExt D gυ i z)

/-- The argument of `H` in `hjb-upsilon_n.cxty.upper-bound` (`main.tex` 2414-2420), at the point
`z + v`: `Dυ*(z + v) + Du_T(x) - Du_T(x + v₂)`. -/
def jensenPt (gυ : Q d → E d) (z : Q d) (v : ℝ × E d) : E d :=
  gradExtV D gυ (shiftPt d z v) + duTV D z.2 - duTV D (shiftPt d z v).2

theorem exists_bound_duTV : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖duTV D x‖ ≤ B := by
  have h : ∀ i, ∃ C : ℝ, ∀ x ∈ euclideanCell d, ‖dTerm D i x‖ ≤ C := fun i =>
    continuous_boundedOn_cell (continuous_dTerm D i)
  choose C hC using h
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun x => ?_⟩
  refine (norm_le_sum_abs (duTV D x)).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 : duT D i x = dTerm D i (torusSection d x) := congrFun (duT_eq D i) x
  have h2 : (duTV D x) i = duT D i x := rfl
  rw [h2, h1]
  have := hC i _ (torusSection_mem_cell d x)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_abs_self _)

theorem abs_duT_le (B : ℝ) (hB : ∀ x, ‖duTV D x‖ ≤ B) (i : Fin d) (x : UnitAddTorus (Fin d)) :
    |duT D i x| ≤ B := by
  have := (PiLp.norm_apply_le (duTV D x) i).trans (hB x)
  simpa [Real.norm_eq_abs, duTV] using this

theorem measurable_duT (i : Fin d) : Measurable (duT D i) := by
  rw [duT_eq]
  exact (continuous_dTerm D i).measurable.comp (torusSection_measurable d)

theorem aesm_gradExt (hT : 0 < T) {gυ : Q d → E d}
    (hg : AEStronglyMeasurable gυ (cylinderMeasure d T)) (i : Fin d) :
    AEStronglyMeasurable (gradExt D gυ i) (volume.prod (torusMeasure d)) :=
  aestronglyMeasurable_extendTerminal hT
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hg)
    (measurable_duT D i)

theorem aesm_jensenPt (hT : 0 < T) {gυ : Q d → E d}
    (hg : AEStronglyMeasurable gυ (cylinderMeasure d T)) (z : Q d) :
    AEStronglyMeasurable (jensenPt D gυ z) (volume : Measure (ℝ × E d)) := by
  refine aesm_euclid fun i => ?_
  have h1 : AEStronglyMeasurable (fun v : ℝ × E d => gradExt D gυ i (shiftPt d z v)) volume :=
    (aemeasurable_comp_shiftPt (aesm_gradExt D hT hg i).aemeasurable z).aestronglyMeasurable
  have h2 : Measurable (fun v : ℝ × E d => duT D i (shiftPt d z v).2) :=
    (measurable_duT D i).comp ((torusQuotient_continuous d).measurable.comp
      (measurable_const.add measurable_snd))
  exact (h1.add aestronglyMeasurable_const).sub h2.aestronglyMeasurable

variable {m : Q d → ℝ} {υ : Q d → ℝ} {gυ : Q d → E d} {τυ : SignedMeasure (Q d)}
  {aυ bυ : UnitAddTorus (Fin d) → ℝ}

/-- The half kernel `K_{ξ_n,τ_n}`. -/
def Kn (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ) : ℝ × E d → ℝ :=
  halfKernel M.ζt M.ζx (P.τ n) (P.ξ n)

theorem isHalfKernel_Kn (M : Mollifiers d) (P : Step2Params d T τυ) (n : ℕ) :
    IsHalfKernel T (Kn M P n) where
  nonneg v := halfKernel_nonneg M.nonneg_t M.nonneg_x (P.τ_pos n) (P.ξ_pos n) v
  continuous := (contDiff_halfKernel M.smooth_t M.smooth_x).continuous
  compact := hasCompactSupport_halfKernel M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n)
  integral_one := integral_halfKernel M.int_t M.int_x (P.τ_pos n) (P.ξ_pos n)
  supp_time v hv := by
    obtain ⟨h1, -⟩ := halfKernel_eq_zero M.supp_t M.supp_x (P.τ_pos n) (P.ξ_pos n) hv
    exact ⟨h1.1, h1.2.trans (P.τ_le n)⟩

theorem memLp_coord (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) (hα : 1 < α)
    (i : Fin d) : Integrable (fun z => gυ z i) (cylinderMeasure d T) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal α := ENNReal.one_le_ofReal.2 hα.le
  have hn : Integrable (fun z => ‖gυ z‖) (cylinderMeasure d T) :=
    ((hg.mono_exponent hp1).integrable le_rfl).norm
  refine hn.mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
      hg.aestronglyMeasurable)
  · simpa using PiLp.norm_apply_le (gυ z) i

theorem locallyIntegrable_gradExt (hT : 0 < T)
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) (i : Fin d) :
    LocallyIntegrable (periodicLift (gradExt D gυ i)) volume :=
  locallyIntegrable_extendTerminal hT (memLp_coord hg D.hα i) (integrable_duT D i)

/-- The coordinates of `K • jensenPt` are integrable. -/
theorem integrable_Kn_mul_jensenPt (hT : 0 < T)
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) {K : ℝ × E d → ℝ}
    (hK : IsHalfKernel T K) (z : Q d) (i : Fin d) :
    Integrable (fun v => K v * jensenPt D gυ z v i) (volume : Measure (ℝ × E d)) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_duTV D
  have h1 := integrable_halfMollify_integrand hK.continuous hK.compact
    (locallyIntegrable_gradExt D hT hg i) (cylinderSection d z)
  have h2 : Integrable (fun v => duT D i z.2 * K v) (volume : Measure (ℝ × E d)) :=
    hK.integrable.const_mul _
  have h3 : Integrable (fun v : ℝ × E d => duT D i (shiftPt d z v).2 * K v) volume := by
    refine hK.integrable.bdd_mul (c := B) ?_ ?_
    · exact ((measurable_duT D i).comp ((torusQuotient_continuous d).measurable.comp
        (measurable_const.add measurable_snd))).aestronglyMeasurable
    · exact Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs]
        exact abs_duT_le D B hB i _
  refine ((h1.add h2).sub h3).congr (Eventually.of_forall fun v => ?_)
  simp only [jensenPt, gradExtV, duTV, periodicLift, shiftPt, cylinderSection, Pi.add_apply,
    Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply, Prod.fst_add, Prod.snd_add]
  ring

theorem Kn_mul_jensenPt_coord {K : ℝ × E d → ℝ} (z : Q d) (i : Fin d) (v : ℝ × E d)
    (gυ : Q d → E d) :
    K v * jensenPt D gυ z v i = periodicLift (gradExt D gυ i) (cylinderSection d z + v) * K v +
      duT D i z.2 * K v - duT D i (shiftPt d z v).2 * K v := by
  simp only [jensenPt, gradExtV, duTV, periodicLift, shiftPt, cylinderSection, PiLp.add_apply,
    PiLp.sub_apply, Prod.fst_add, Prod.snd_add]
  ring

/-- **`Dupsilon_n.formula` as a vector identity** (`main.tex` 2300-2306): for `t > 0`,
`Dυ_n(z) = ∫ (Dυ*(z + v) + Du_T(x) - Du_T(x + v₂)) K_n(v) dv`. -/
theorem testGradient_upsilonTest_eq_integral (M : Mollifiers d) (P : Step2Params d T τυ)
    (hT : 0 < T) (hbv : HasAnisotropicBV T υ gυ τυ)
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) (n : ℕ) (q : Q d) (hq : 0 < q.1) :
    testGradient (upsilonTest D M P hT hbv.2.1 n) q =
      ∫ v, Kn M P n v • jensenPt D gυ q v := by
  have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
  ext i
  rw [testGradient_upsilonTest_apply D M P hT hbv n i q hq]
  have hcoord : ∀ i, AEStronglyMeasurable (fun v => (Kn M P n v • jensenPt D gυ q v) i)
      (volume : Measure (ℝ × E d)) := fun i => by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact hK.continuous.aestronglyMeasurable.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        (aesm_jensenPt D hT hg.aestronglyMeasurable q))
  have hint : Integrable (fun v => Kn M P n v • jensenPt D gυ q v) (volume : Measure (ℝ × E d)) :=
    integrable_euclid hcoord (fun i => by
      simpa [smul_eq_mul] using integrable_Kn_mul_jensenPt D hT hg hK q i)
  have hproj := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hint
  have hi : (∫ v, Kn M P n v • jensenPt D gυ q v) i =
      ∫ v, Kn M P n v * jensenPt D gυ q v i := by
    have := hproj.symm
    simpa [smul_eq_mul] using this
  rw [hi]
  have h1 := integrable_halfMollify_integrand hK.continuous hK.compact
    (locallyIntegrable_gradExt D hT hg i) (cylinderSection d q)
  have h2 : Integrable (fun v => duT D i q.2 * Kn M P n v) (volume : Measure (ℝ × E d)) :=
    hK.integrable.const_mul _
  obtain ⟨B, hB0, hB⟩ := exists_bound_duTV D
  have h3 : Integrable (fun v : ℝ × E d => duT D i (shiftPt d q v).2 * Kn M P n v) volume := by
    refine hK.integrable.bdd_mul (c := B) ?_ ?_
    · exact ((measurable_duT D i).comp ((torusQuotient_continuous d).measurable.comp
        (measurable_const.add measurable_snd))).aestronglyMeasurable
    · exact Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs]
        exact abs_duT_le D B hB i _
  have h12 : Integrable (fun v => periodicLift (gradExt D gυ i) (cylinderSection d q + v) *
      Kn M P n v + duT D i q.2 * Kn M P n v) (volume : Measure (ℝ × E d)) := h1.add h2
  simp_rw [Kn_mul_jensenPt_coord D q i _ gυ]
  rw [integral_sub h12 h3, integral_add h1 h2, integral_const_mul, hK.integral_one,
    mul_one]
  have hmoll := halfMollify_comp_snd (ζx := M.ζx) (ξ := P.ξ n) M.supp_t M.int_t (P.τ_pos n)
    (duT D i) q.1 (torusSection d q.2)
  unfold halfMollify at hmoll
  have e : (∫ v, duT D i (shiftPt d q v).2 * Kn M P n v) =
      torusMollify M.ζx (P.ξ n) (duT D i) (torusSection d q.2) := by
    rw [← hmoll]
    rfl
  rw [e]
  unfold halfMollify
  simp only [Kn]
  ring

/-- The vector `K • jensenPt` is integrable. -/
theorem integrable_Kn_smul_jensenPt (hT : 0 < T)
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) {K : ℝ × E d → ℝ}
    (hK : IsHalfKernel T K) (z : Q d) :
    Integrable (fun v => K v • jensenPt D gυ z v) (volume : Measure (ℝ × E d)) :=
  integrable_euclid (fun i => by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact hK.continuous.aestronglyMeasurable.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        (aesm_jensenPt D hT hg.aestronglyMeasurable z)))
    (fun i => by simpa [smul_eq_mul] using integrable_Kn_mul_jensenPt D hT hg hK z i)

theorem norm_rpow_gradExtV (hT : 0 < T) (hα : 0 < α) (gυ : Q d → E d) :
    (fun w => ‖gradExtV D gυ w‖ ^ α) =
      extendTerminal T (fun z => ‖gυ z‖ ^ α) (fun x => ‖duTV D x‖ ^ α) := by
  funext w
  by_cases h0 : w.1 ≤ 0
  · rw [extendTerminal_of_nonpos h0]
    have : gradExtV D gυ w = 0 := by
      ext i
      simp [gradExtV, gradExt, extendTerminal_of_nonpos h0]
    rw [this, norm_zero, Real.zero_rpow hα.ne']
  · by_cases h3 : w.1 < T
    · rw [extendTerminal_of_mem (not_le.1 h0) h3]
      have : gradExtV D gυ w = gυ w := by
        ext i
        simp [gradExtV, gradExt, extendTerminal_of_mem (not_le.1 h0) h3]
      rw [this]
    · rw [extendTerminal_of_ge hT (not_lt.1 h3)]
      have : gradExtV D gυ w = duTV D w.2 := by
        ext i
        simp [gradExtV, gradExt, duTV, extendTerminal_of_ge hT (not_lt.1 h3)]
      rw [this]

theorem locallyIntegrable_norm_rpow_gradExtV (hT : 0 < T)
    (hg : MemLp gυ (ENNReal.ofReal α) (cylinderMeasure d T)) :
    LocallyIntegrable (periodicLift (fun w => ‖gradExtV D gυ w‖ ^ α)) volume := by
  have hα : 0 < α := by linarith [D.hα]
  rw [norm_rpow_gradExtV D hT hα gυ]
  obtain ⟨B, hB0, hB⟩ := exists_bound_duTV D
  refine locallyIntegrable_extendTerminal hT ?_ ?_
  · have := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hα).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hα.le] using this
  · have hm : AEStronglyMeasurable (fun x => ‖duTV D x‖ ^ α) (torusMeasure d) :=
      ((aesm_euclid (μ := torusMeasure d) (f := duTV D) fun i => by
        exact (measurable_duT D i).aestronglyMeasurable).norm.aemeasurable.pow_const α
        ).aestronglyMeasurable
    refine Integrable.of_bound hm (B ^ α) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hB x) hα.le

theorem norm_jensenPt_le (B : ℝ) (hB : ∀ x, ‖duTV D x‖ ≤ B) (gυ : Q d → E d) (z : Q d)
    (v : ℝ × E d) : ‖jensenPt D gυ z v‖ ≤ ‖gradExtV D gυ (shiftPt d z v)‖ + (B + B) := by
  unfold jensenPt
  calc ‖gradExtV D gυ (shiftPt d z v) + duTV D z.2 - duTV D (shiftPt d z v).2‖
      ≤ ‖gradExtV D gυ (shiftPt d z v) + duTV D z.2‖ + ‖duTV D (shiftPt d z v).2‖ :=
        norm_sub_le _ _
    _ ≤ (‖gradExtV D gυ (shiftPt d z v)‖ + ‖duTV D z.2‖) + ‖duTV D (shiftPt d z v).2‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ _ := by
        have h1 := hB z.2
        have h2 := hB (shiftPt d z v).2
        linarith

/-- **Jensen's inequality for `H`** (`hjb-upsilon_n.cxty.upper-bound`, `main.tex` 2414-2420):
for a.e. `z ∈ Q`,
`H(z, Dυ_n(z), μ(z)) ≤ ∫ H(z, Dυ*(z+v) + Du_T(x) - Du_T(x+v₂), μ(z)) K_n(v) dv`. -/
theorem hamiltonian_jensen (M : Mollifiers d) (P : Step2Params d T τυ) (hT : 0 < T)
    (hυ : AdmissibleBV D m υ gυ τυ aυ bυ) (n : ℕ) (μt : Q d → ℝ) :
    ∀ᵐ z ∂cylinderMeasure d T,
      Integrable (fun v => Kn M P n v * D.H z (jensenPt D gυ z v) (Real.toNNReal (μt z)))
        (volume : Measure (ℝ × E d)) ∧
      D.H z (testGradient (upsilonTest D M P hT hυ.bv.2.1 n) z) (Real.toNNReal (μt z)) ≤
        ∫ v, Kn M P n v * D.H z (jensenPt D gυ z v) (Real.toNNReal (μt z)) := by
  have hK := isHalfKernel_Kn (T := T) (τυ := τυ) M P n
  have hα : 0 < α := by linarith [D.hα]
  obtain ⟨C', hC'0, hC'⟩ := H_abs_le D
  obtain ⟨B, hB0, hB⟩ := exists_bound_duTV D
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ht, D.continuous_HG, H_convexOn D, hC'] with z hz hcont hconv hbd
  set mm : ℝ≥0 := Real.toNNReal (μt z) with hmm
  have hΦc : Continuous (fun p : E d => D.H z p mm) :=
    hcont.1.comp (continuous_id.prodMk continuous_const)
  have hgm := aesm_jensenPt D hT hυ.grad_memLp.aestronglyMeasurable z
  have hgi := integrable_Kn_smul_jensenPt D hT hυ.grad_memLp hK z
  -- integrability of `K * H(z, jensenPt)`
  have hdom : Integrable (fun v : ℝ × E d => Kn M P n v * (C' * (2 ^ (α - 1) *
      (‖gradExtV D gυ (shiftPt d z v)‖ ^ α + (B + B) ^ α) + (mm : ℝ) ^ (β - 1) + D.V z)))
      (volume : Measure (ℝ × E d)) := by
    have h1 := integrable_halfMollify_integrand hK.continuous hK.compact
      (locallyIntegrable_norm_rpow_gradExtV D hT hυ.grad_memLp) (cylinderSection d z)
    have h2 : Integrable (fun v : ℝ × E d => Kn M P n v * (C' * (2 ^ (α - 1) * (B + B) ^ α +
        (mm : ℝ) ^ (β - 1) + D.V z))) volume := hK.integrable.mul_const _
    have h3 := (h1.const_mul (C' * 2 ^ (α - 1))).add h2
    refine h3.congr (Eventually.of_forall fun v => ?_)
    simp only [periodicLift, shiftPt, cylinderSection, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  have hΦi : Integrable (fun v => Kn M P n v * D.H z (jensenPt D gυ z v) mm)
      (volume : Measure (ℝ × E d)) := by
    refine hdom.mono' ?_ (Eventually.of_forall fun v => ?_)
    · exact hK.continuous.aestronglyMeasurable.mul (hΦc.comp_aestronglyMeasurable hgm)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg v)]
      refine mul_le_mul_of_nonneg_left ?_ (hK.nonneg v)
      refine (hbd _ mm).trans ?_
      have h1 := norm_jensenPt_le D B hB gυ z v
      have h2 : ‖jensenPt D gυ z v‖ ^ α ≤ (‖gradExtV D gυ (shiftPt d z v)‖ + (B + B)) ^ α :=
        Real.rpow_le_rpow (norm_nonneg _) h1 hα.le
      have h3 := rpow_add_le_two_pow (p := α) D.hα.le (norm_nonneg (gradExtV D gυ (shiftPt d z v)))
        (by linarith : 0 ≤ B + B)
      exact mul_le_mul_of_nonneg_left (by linarith [h2, h3]) hC'0.le
  have := jensen_weighted (hconv mm) hΦc hK.nonneg hK.continuous.measurable hK.integral_one
    hK.integrable hgm hgi hΦi
  exact ⟨hΦi, by rwa [← testGradient_upsilonTest_eq_integral D M P hT hυ.bv hυ.grad_memLp n z
    hz.1] at this⟩

end JensenPt

end

end Papers.GomesUcer2026
