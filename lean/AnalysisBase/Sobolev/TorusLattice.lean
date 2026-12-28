/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.BoundedMultiplier
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Sobolev.TorusW11

/-!
# Composition and lattice operations in torus Sobolev spaces

The composition argument uses smooth density and native `Lp` convergence.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff
open AnalysisBase.Domains AnalysisBase.Sobolev.Torus

namespace AnalysisBase.Sobolev.TorusLattice

noncomputable section

/-- Compose a smooth periodic function with a smooth scalar function. -/
def composeTest {d : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (φ : SmoothPeriodic d) : SmoothPeriodic d where
  toFun x := F (φ x)
  smooth := hF.comp φ.smooth
  periodic := fun k x => congrArg F (φ.periodic k x)

/-- Scalar composition has the usual classical coordinate derivative. -/
theorem composeTest_deriv {d : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (φ : SmoothPeriodic d) (i : Fin d) (x : UnitAddTorus (Fin d)) :
    (composeTest F hF φ).derivToTorus i x =
      deriv F (φ.toTorus x) * φ.derivToTorus i x := by
  have h := ((hF.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt
    (torusSection d x) (φ.smooth.differentiable (by simp) _).hasFDerivAt).fderiv
  exact congrArg (fun L => L (EuclideanSpace.single i 1)) h

/-- A bounded measurable multiplier keeps a function in `Lᵖ` of the torus. -/
theorem memLp_bounded_mul {d : ℕ} {p : ℝ≥0∞}
    {a : UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (ha : AEStronglyMeasurable a (torusMeasure d))
    (hC : ∀ᵐ x ∂torusMeasure d, ‖a x‖ ≤ C)
    (g : Lp ℝ p (torusMeasure d)) : MemLp (fun x => a x * g x) p (torusMeasure d) := by
  apply ((Lp.memLp g).const_mul C).mono (ha.mul (Lp.aestronglyMeasurable g))
  filter_upwards [hC] with x hx
  simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) (abs_nonneg _)

/-- Uniformly bounded multipliers converging almost everywhere still converge in `Lᵖ`
(`p ≠ ∞`) after multiplication by a fixed `Lᵖ` function. -/
theorem tendsto_bounded_mul_fixed {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {a : ℕ → UnitAddTorus (Fin d) → ℝ}
    {b : UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) (torusMeasure d))
    (hb : AEStronglyMeasurable b (torusMeasure d))
    (haC : ∀ n, ∀ᵐ x ∂torusMeasure d, ‖a n x‖ ≤ C)
    (hbC : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ C)
    (hab : ∀ᵐ x ∂torusMeasure d, Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    (g : Lp ℝ p (torusMeasure d)) :
    Tendsto (fun n => (memLp_bounded_mul (ha n) (haC n) g).toLp (fun x => a n x * g x))
      atTop (𝓝 ((memLp_bounded_mul hb hbC g).toLp (fun x => b x * g x))) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).mpr
  refine (AnalysisBase.Lp.tendsto_eLpNorm_mul_sub_of_bounded (Fact.out : 1 ≤ p) hp ha hb
    (Lp.memLp g) haC hbC hab).congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_bounded_mul (ha n) (haC n) g),
    MemLp.coeFn_toLp (memLp_bounded_mul hb hbC g)] with x hA hB
  simp [sub_mul]

/-- Products of uniformly bounded multipliers with an `Lᵖ`-convergent sequence converge in `Lᵖ`. -/
theorem tendsto_bounded_mul {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {a : ℕ → UnitAddTorus (Fin d) → ℝ}
    {b : UnitAddTorus (Fin d) → ℝ} {C : ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) (torusMeasure d))
    (hb : AEStronglyMeasurable b (torusMeasure d))
    (haC : ∀ n, ∀ᵐ x ∂torusMeasure d, ‖a n x‖ ≤ C)
    (hbC : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ C)
    (hab : ∀ᵐ x ∂torusMeasure d, Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    {g : ℕ → Lp ℝ p (torusMeasure d)} {v : Lp ℝ p (torusMeasure d)}
    (hg : Tendsto g atTop (𝓝 v)) :
    Tendsto (fun n => (memLp_bounded_mul (ha n) (haC n) (g n)).toLp
      (fun x => a n x * g n x))
      atTop (𝓝 ((memLp_bounded_mul hb hbC v).toLp (fun x => b x * v x))) := by
  let A n := (memLp_bounded_mul (ha n) (haC n) (g n)).toLp (fun x => a n x * g n x)
  let B n := (memLp_bounded_mul (ha n) (haC n) v).toLp (fun x => a n x * v x)
  have hnorm (n : ℕ) : ‖A n - B n‖ ≤ C * ‖g n - v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (A n) (B n),
      MemLp.coeFn_toLp (memLp_bounded_mul (ha n) (haC n) (g n)),
      MemLp.coeFn_toLp (memLp_bounded_mul (ha n) (haC n) v),
      Lp.coeFn_sub (g n) v, haC n] with x hs hA hB hg hx
    change A n x = a n x * g n x at hA
    change B n x = a n x * v x at hB
    simp only [hs, hA, hB, hg, Pi.sub_apply, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hzero : Tendsto (fun n => A n - B n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) hnorm
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul C)
  have hB : Tendsto B atTop (𝓝 _) := tendsto_bounded_mul_fixed hp ha hb haC hbC hab v
  simpa only [sub_add_cancel, zero_add] using hzero.add hB

private theorem hasWeakDeriv_comp_smooth_zero_finite {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF0 : F 0 = 0) {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) (i : Fin d) :
    HasWeakDeriv i (fun x => F (value u x))
      (fun x => deriv F (value u x) * Torus.gradient i u x) := by
  let φ n := TorusDensity.smoothConvolution (TorusDensity.torusSmoothKernel d n) (value u)
  let U n := ofSmooth p (φ n)
  have hU : Tendsto U atTop (𝓝 u) := TorusDensity.smoothApproximation_tendsto hp u
  have hV := value.continuous.tendsto u |>.comp hU
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae
  have hLip : LipschitzWith C F := lipschitzWith_of_nnnorm_deriv_le
    (hF.differentiable (by simp)) hC
  have hD : Continuous (deriv F) := hF.continuous_deriv (by simp)
  let b x := deriv F (value u x)
  let a n x := deriv F (value (U (ns n)) x)
  have hb : AEStronglyMeasurable b (torusMeasure d) :=
    hD.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (value u))
  have ha n : AEStronglyMeasurable (a n) (torusMeasure d) :=
    hD.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (value (U (ns n))))
  have hbC : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun x => hC (value u x)
  have haC n : ∀ᵐ x ∂torusMeasure d, ‖a n x‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun x => hC (value (U (ns n)) x)
  have hab : ∀ᵐ x ∂torusMeasure d, Tendsto (fun n => a n x) atTop (𝓝 (b x)) := by
    filter_upwards [hae] with x hx
    exact hD.continuousAt.tendsto.comp hx
  let v := hLip.compLp hF0 (value u)
  let g j := (memLp_bounded_mul hb hbC (Torus.gradient j u)).toLp
    (fun x => b x * Torus.gradient j u x)
  let V n := ofSmooth p (composeTest F hF (φ (ns n)))
  have hvalue n : value (V n) = hLip.compLp hF0 (value (U (ns n))) := by
    apply Lp.ext
    filter_upwards [value_ofSmooth p (composeTest F hF (φ (ns n))),
      hLip.coeFn_compLp hF0 (value (U (ns n))), value_ofSmooth p (φ (ns n))]
      with x hx hy hz
    change value (V n) x = F ((φ (ns n)).toTorus x) at hx
    change value (U (ns n)) x = (φ (ns n)).toTorus x at hz
    simp only [Function.comp_apply, hz] at hy
    exact hx.trans hy.symm
  have hgradient n j : Torus.gradient j (V n) =
      (memLp_bounded_mul (ha n) (haC n) (Torus.gradient j (U (ns n)))).toLp
        (fun x => a n x * Torus.gradient j (U (ns n)) x) := by
    apply Lp.ext
    filter_upwards [gradient_ofSmooth p (composeTest F hF (φ (ns n))) j,
      MemLp.coeFn_toLp (memLp_bounded_mul (ha n) (haC n) (Torus.gradient j (U (ns n)))),
      value_ofSmooth p (φ (ns n)), gradient_ofSmooth p (φ (ns n)) j]
      with x hx hy hv hg
    change value (U (ns n)) x = (φ (ns n)).toTorus x at hv
    change Torus.gradient j (U (ns n)) x = (φ (ns n)).derivToTorus j x at hg
    rw [hx, hy, composeTest_deriv]
    simp only [a, hv, hg]
  have hvlim : Tendsto (fun n => value (V n)) atTop (𝓝 v) := by
    simp_rw [hvalue]
    exact (hLip.continuous_compLp hF0).tendsto _ |>.comp (hV.comp hns.tendsto_atTop)
  have hglim j : Tendsto (fun n => Torus.gradient j (V n)) atTop (𝓝 (g j)) := by
    simp_rw [hgradient]
    exact tendsto_bounded_mul hp ha hb haC hbC hab
      ((Torus.gradient j).continuous.tendsto u |>.comp (hU.comp hns.tendsto_atTop))
  have hmem : (v, g) ∈ weakGradientGraph d p :=
    (weakGradientGraph_closed d p).mem_of_tendsto
      (hvlim.prodMk_nhds (tendsto_pi_nhds.mpr hglim)) (Eventually.of_forall fun n => (V n).property)
  have hw := (mem_weakGradientGraph_iff (v, g)).mp hmem i
  exact (hasWeakDeriv_congr (hLip.coeFn_compLp hF0 (value u))
    (MemLp.coeFn_toLp (memLp_bounded_mul hb hbC (Torus.gradient i u)))).mp hw

/-- The weak chain rule for smooth scalar functions with bounded derivative that vanish at zero.
This holds for every `1 ≤ p ≤ ∞`. -/
theorem hasWeakDeriv_comp_smooth_zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF0 : F 0 = 0) {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) (i : Fin d) :
    HasWeakDeriv i (fun x => F (value u x))
      (fun x => deriv F (value u x) * Torus.gradient i u x) := by
  have hw := hasWeakDeriv_comp_smooth_zero_finite ENNReal.one_ne_top (toW11 u) hF hF0 hC i
  have hv : (fun x => F (value (toW11 u) x)) =ᵐ[torusMeasure d] fun x => F (value u x) := by
    filter_upwards [value_toW11 u] with x hx
    exact congrArg F hx
  have hg : (fun x => deriv F (value (toW11 u) x) * Torus.gradient i (toW11 u) x) =ᵐ[torusMeasure d]
      fun x => deriv F (value u x) * Torus.gradient i u x := by
    filter_upwards [value_toW11 u, gradient_toW11 u i] with x hvu hgu
    simp only [hvu, hgu]
  exact (hasWeakDeriv_congr hv hg).mp hw

/-- The weak chain rule for every smooth scalar function with globally bounded derivative.
No condition at zero is needed on the finite-measure torus. The more general chain rule
for nonsmooth Lipschitz functions is not asserted here. -/
theorem hasWeakDeriv_comp_smooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) (i : Fin d) :
    HasWeakDeriv i (fun x => F (value u x))
      (fun x => deriv F (value u x) * Torus.gradient i u x) := by
  let G t := F t - F 0
  have hG : ContDiff ℝ ∞ G := hF.sub contDiff_const
  have hG0 : G 0 = 0 := sub_self _
  have hGD t : deriv G t = deriv F t := deriv_sub_const (F 0)
  have hGC t : ‖deriv G t‖₊ ≤ C := by rw [hGD]; exact hC t
  have hLip := lipschitzWith_of_nnnorm_deriv_le (hG.differentiable (by simp)) hGC
  have hf : MemLp (fun x => G (value u x)) p (torusMeasure d) :=
    hLip.comp_memLp hG0 (Lp.memLp (value u))
  have hb : AEStronglyMeasurable (fun x => deriv G (value u x)) (torusMeasure d) :=
    (hG.continuous_deriv (by simp)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (value u))
  have hbC : ∀ᵐ x ∂torusMeasure d, ‖deriv G (value u x)‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun x => hGC (value u x)
  let w := ofWeakGradient (fun x => G (value u x))
    (fun j x => deriv G (value u x) * Torus.gradient j u x) hf
    (fun j => memLp_bounded_mul hb hbC (Torus.gradient j u))
    (hasWeakDeriv_comp_smooth_zero u hG hG0 hGC)
  have hwv : value w =ᵐ[torusMeasure d] fun x => G (value u x) := MemLp.coeFn_toLp hf
  have hwg : Torus.gradient i w =ᵐ[torusMeasure d]
      fun x => deriv G (value u x) * Torus.gradient i u x :=
    MemLp.coeFn_toLp (memLp_bounded_mul hb hbC (Torus.gradient i u))
  have hzv : value (w + const d p (F 0)) =ᵐ[torusMeasure d] fun x => F (value u x) := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (value w) (value (const d p (F 0))),
      hwv, value_const d p (F 0)] with x hs hw hc
    simp only [Pi.add_apply] at hs
    rw [hs, hw, hc]
    exact sub_add_cancel _ _
  have hzg : Torus.gradient i (w + const d p (F 0)) =ᵐ[torusMeasure d]
      fun x => deriv F (value u x) * Torus.gradient i u x := by
    rw [map_add, gradient_const, add_zero]
    simpa only [hGD] using hwg
  exact (hasWeakDeriv_congr hzv hzg).mp (Torus.hasWeakDeriv (w + const d p (F 0)) i)

private theorem memLp_comp_smooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) :
    MemLp (fun x => F (value u x)) p (torusMeasure d) := by
  have hG : ContDiff ℝ ∞ (fun t => F t - F 0) := hF.sub contDiff_const
  have hLip := lipschitzWith_of_nnnorm_deriv_le (hG.differentiable (by simp))
    (show ∀ t, ‖deriv (fun s => F s - F 0) t‖₊ ≤ C from by
      simpa only [deriv_sub_const] using hC)
  have h := (hLip.comp_memLp (sub_self _) (Lp.memLp (value u))).add (memLp_const (F 0))
  convert h using 1
  ext x
  exact (sub_add_cancel _ _).symm

private theorem memLp_comp_smooth_gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) (i : Fin d) :
    MemLp (fun x => deriv F (value u x) * Torus.gradient i u x) p (torusMeasure d) :=
  memLp_bounded_mul ((hF.continuous_deriv (by simp)).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (value u)))
    (Eventually.of_forall fun x => (show ‖deriv F (value u x)‖ ≤ (C : ℝ) from hC _))
    (Torus.gradient i u)

/-- Compose a Sobolev element with any smooth scalar function with bounded derivative. -/
def compSmooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) : W1p d p :=
  ofWeakGradient (fun x => F (value u x))
    (fun i x => deriv F (value u x) * Torus.gradient i u x)
    (memLp_comp_smooth u hF hC) (memLp_comp_smooth_gradient u hF hC)
    (hasWeakDeriv_comp_smooth u hF hC)

/-- Smooth Sobolev composition has the stated pointwise representative. -/
theorem value_compSmooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) :
    value (compSmooth u hF hC) =ᵐ[torusMeasure d] fun x => F (value u x) :=
  MemLp.coeFn_toLp (memLp_comp_smooth u hF hC)

/-- Smooth Sobolev composition satisfies the usual coordinate chain rule. -/
theorem gradient_compSmooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) (i : Fin d) :
    Torus.gradient i (compSmooth u hF hC) =ᵐ[torusMeasure d]
      fun x => deriv F (value u x) * Torus.gradient i u x :=
  MemLp.coeFn_toLp (memLp_comp_smooth_gradient u hF hC i)

private theorem deriv_transition_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht with ht | ht
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le

private theorem transition_deriv_bound :
    ∃ C : ℝ≥0, ∀ t : ℝ, ‖t * deriv Real.smoothTransition t‖ ≤ C := by
  have hc : Continuous (fun t : ℝ => t * deriv Real.smoothTransition t) :=
    continuous_id.mul ((show ContDiff ℝ ∞ Real.smoothTransition from
      Real.smoothTransition.contDiff).continuous_deriv (by simp))
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (0 : ℝ) 1) hc.norm.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  · have ht' : t < 0 ∨ 1 < t := by simpa only [mem_Icc, not_and_or, not_le] using ht
    rw [deriv_transition_zero ht', mul_zero, norm_zero]
    exact le_max_right _ _

private def positiveApprox (n : ℕ) (t : ℝ) : ℝ :=
  t * Real.smoothTransition (((n : ℝ) + 1) * t)

private theorem positiveApprox_smooth (n : ℕ) : ContDiff ℝ ∞ (positiveApprox n) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

private theorem positiveApprox_deriv (n : ℕ) (t : ℝ) :
    deriv (positiveApprox n) t = Real.smoothTransition (((n : ℝ) + 1) * t) +
      (((n : ℝ) + 1) * t) * deriv Real.smoothTransition (((n : ℝ) + 1) * t) := by
  have h := (hasDerivAt_id t).mul
    (((show ContDiff ℝ ∞ Real.smoothTransition from
      Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul ((n : ℝ) + 1)))
  change HasDerivAt (positiveApprox n) _ t at h
  rw [h.deriv]
  simp only [Function.comp_apply, id_eq]
  ring

private theorem positiveApprox_deriv_bound :
    ∃ C : ℝ≥0, ∀ n t, ‖deriv (positiveApprox n) t‖₊ ≤ C := by
  obtain ⟨C, hC⟩ := transition_deriv_bound
  refine ⟨1 + C, fun n t => ?_⟩
  change ‖deriv (positiveApprox n) t‖ ≤ (1 + C : ℝ≥0)
  rw [positiveApprox_deriv]
  simp only [NNReal.coe_add, NNReal.coe_one]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hC _))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)] using
    Real.smoothTransition.le_one (((n : ℝ) + 1) * t)

private theorem positiveApprox_tendsto (t : ℝ) :
    Tendsto (fun n => positiveApprox n t) atTop (𝓝 (max t 0)) ∧
      Tendsto (fun n => deriv (positiveApprox n) t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  by_cases ht : 0 < t
  · have hnt : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * t) atTop atTop :=
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const ht
    have he : ∀ᶠ n : ℕ in atTop, 1 < ((n : ℝ) + 1) * t :=
      hnt.eventually (eventually_gt_atTop 1)
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      simp [positiveApprox, Real.smoothTransition.one_of_one_le hn.le, max_eq_left ht.le]
    · apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      simp [positiveApprox_deriv, Real.smoothTransition.one_of_one_le hn.le,
        deriv_transition_zero (Or.inr hn), ht]
  · have ht0 : t ≤ 0 := le_of_not_gt ht
    have hval (n : ℕ) : positiveApprox n t = 0 := by
      rw [positiveApprox, Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht0), mul_zero]
    have hd (n : ℕ) : deriv (positiveApprox n) t = 0 := by
      rw [positiveApprox_deriv, Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht0), zero_add]
      rcases ht0.eq_or_lt with rfl | ht'
      · simp
      · rw [deriv_transition_zero (Or.inl (mul_neg_of_pos_of_neg (by positivity) ht')),
          mul_zero]
    simp only [hval, hd, max_eq_right ht0, ite_eq_right_iff.mpr (fun h => (ht h).elim)]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

private theorem measurable_positiveMask {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) : Measurable (fun x => if 0 < value u x then (1 : ℝ) else 0) := by
  exact measurable_const.ite (measurableSet_lt measurable_const
    (Lp.stronglyMeasurable (value u)).measurable) measurable_const

private theorem hasWeakDeriv_posPart_finite {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : W1p d p) (i : Fin d) :
    HasWeakDeriv i (fun x => max (value u x) 0)
      (fun x => if 0 < value u x then Torus.gradient i u x else 0) := by
  obtain ⟨C, hC⟩ := positiveApprox_deriv_bound
  let a n x := deriv (positiveApprox n) (value u x)
  let b x := if 0 < value u x then (1 : ℝ) else 0
  have ha n : AEStronglyMeasurable (a n) (torusMeasure d) :=
    ((positiveApprox_smooth n).continuous_deriv (by simp)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (value u))
  have hb : AEStronglyMeasurable b (torusMeasure d) :=
    (measurable_positiveMask u).aestronglyMeasurable
  have haC n : ∀ᵐ x ∂torusMeasure d, ‖a n x‖ ≤ max (C : ℝ) 1 :=
    Eventually.of_forall fun x =>
      (show ‖a n x‖ ≤ (C : ℝ) from hC n (value u x)).trans (le_max_left _ _)
  have hbC : ∀ᵐ x ∂torusMeasure d, ‖b x‖ ≤ max (C : ℝ) 1 := by
    apply Eventually.of_forall
    intro x
    by_cases hx : 0 < value u x
    · simp [b, hx]
    · simp [b, hx]
  have hab : ∀ᵐ x ∂torusMeasure d, Tendsto (fun n => a n x) atTop (𝓝 (b x)) :=
    Eventually.of_forall fun x => (positiveApprox_tendsto (value u x)).2
  have hF n : MemLp (fun x => positiveApprox n (value u x)) p (torusMeasure d) :=
    (lipschitzWith_of_nnnorm_deriv_le ((positiveApprox_smooth n).differentiable (by simp))
      (hC n)).comp_memLp (by simp [positiveApprox]) (Lp.memLp (value u))
  have hpos : MemLp (fun x => max (value u x) 0) p (torusMeasure d) :=
    (Lp.memLp (value u)).sup MemLp.zero
  let v := hpos.toLp (fun x => max (value u x) 0)
  let g j := (memLp_bounded_mul hb hbC (Torus.gradient j u)).toLp
    (fun x => b x * Torus.gradient j u x)
  let U n : Ambient d p := ((hF n).toLp (fun x => positiveApprox n (value u x)),
    fun j => (memLp_bounded_mul (ha n) (haC n) (Torus.gradient j u)).toLp
      (fun x => a n x * Torus.gradient j u x))
  have hU n : U n ∈ weakGradientGraph d p := by
    apply (mem_weakGradientGraph_iff _).mpr
    intro j
    apply (hasWeakDeriv_congr (MemLp.coeFn_toLp (hF n))
      (MemLp.coeFn_toLp (memLp_bounded_mul (ha n) (haC n) (Torus.gradient j u)))).mpr
    exact hasWeakDeriv_comp_smooth_zero u (positiveApprox_smooth n)
      (by simp [positiveApprox]) (hC n) j
  have hvlim : Tendsto (fun n => (U n).1) atTop (𝓝 v) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hF _ hpos).mpr
    apply tendsto_Lp_finite_of_tendsto_ae (Fact.out : 1 ≤ p) hp
      (fun n => (hF n).aestronglyMeasurable) hpos
    · apply (unifIntegrable_const (Fact.out : 1 ≤ p) hp (Lp.memLp (value u))).ae_mono
        (fun n => (hF n).aestronglyMeasurable)
      intro n
      apply Eventually.of_forall
      intro x
      simp only [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      change ‖value u x * Real.smoothTransition (((n : ℝ) + 1) * value u x)‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (Real.smoothTransition _),
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.smoothTransition.le_one _)
    · exact Eventually.of_forall fun x => (positiveApprox_tendsto (value u x)).1
  have hglim j : Tendsto (fun n => (U n).2 j) atTop (𝓝 (g j)) :=
    tendsto_bounded_mul_fixed hp ha hb haC hbC hab (Torus.gradient j u)
  have hmem : (v, g) ∈ weakGradientGraph d p :=
    (weakGradientGraph_closed d p).mem_of_tendsto
      (hvlim.prodMk_nhds (tendsto_pi_nhds.mpr hglim)) (Eventually.of_forall hU)
  have hw := (mem_weakGradientGraph_iff (v, g)).mp hmem i
  have hw' := (hasWeakDeriv_congr (MemLp.coeFn_toLp hpos)
    (MemLp.coeFn_toLp (memLp_bounded_mul hb hbC (Torus.gradient i u)))).mp hw
  simpa only [b, ite_mul, one_mul, zero_mul] using hw'

/-- Positive parts have the standard weak derivative, with zero on the nonpositive set. -/
theorem hasWeakDeriv_posPart {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) (i : Fin d) :
    HasWeakDeriv i (fun x => max (value u x) 0)
      (fun x => if 0 < value u x then Torus.gradient i u x else 0) := by
  have hw := hasWeakDeriv_posPart_finite ENNReal.one_ne_top (toW11 u) i
  have hv : (fun x => max (value (toW11 u) x) 0) =ᵐ[torusMeasure d]
      fun x => max (value u x) 0 := by
    filter_upwards [value_toW11 u] with x hx
    simp only [hx]
  have hg : (fun x => if 0 < value (toW11 u) x then Torus.gradient i (toW11 u) x else 0) =ᵐ[
      torusMeasure d] fun x => if 0 < value u x then Torus.gradient i u x else 0 := by
    filter_upwards [value_toW11 u, gradient_toW11 u i] with x hvu hgu
    simp only [hvu, hgu]
  exact (hasWeakDeriv_congr hv hg).mp hw

/-- The positive part as a Sobolev element, for every exponent `1 ≤ p ≤ ∞`. -/
def posPart {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    W1p d p :=
  ofWeakGradient (fun x => max (value u x) 0)
    (fun i x => if 0 < value u x then Torus.gradient i u x else 0)
    ((Lp.memLp (value u)).sup MemLp.zero)
    (fun i => (Lp.memLp (Torus.gradient i u)).indicator
      ((measurableSet_lt measurable_const
        (Lp.stronglyMeasurable (value u)).measurable).nullMeasurableSet))
    (hasWeakDeriv_posPart u)

/-- The positive part has the expected representative. -/
theorem value_posPart {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    value (posPart u) =ᵐ[torusMeasure d] fun x => max (value u x) 0 :=
  MemLp.coeFn_toLp ((Lp.memLp (value u)).sup MemLp.zero)

/-- Coordinate gradients of the positive part vanish on the nonpositive set. -/
theorem gradient_posPart {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) (i : Fin d) :
    Torus.gradient i (posPart u) =ᵐ[torusMeasure d]
      fun x => if 0 < value u x then Torus.gradient i u x else 0 :=
  MemLp.coeFn_toLp ((Lp.memLp (Torus.gradient i u)).indicator
    (measurableSet_lt measurable_const
      (Lp.stronglyMeasurable (value u)).measurable).nullMeasurableSet)

/-- Absolute value as a Sobolev element, for every exponent `1 ≤ p ≤ ∞`. -/
def abs {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) : W1p d p :=
  posPart u + posPart (-u)

/-- The Sobolev absolute value has the pointwise absolute value representative. -/
theorem value_abs {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    value (abs u) =ᵐ[torusMeasure d] fun x => |value u x| := by
  simp only [abs, map_add]
  filter_upwards [Lp.coeFn_add (value (posPart u)) (value (posPart (-u))),
    value_posPart u, value_posPart (-u), Lp.coeFn_neg (value u)] with x hs hp hn hneg
  simp only [map_neg] at hn
  simp only [Pi.add_apply, Pi.neg_apply] at hs hneg
  rw [hs, hp, hn, hneg]
  by_cases hx : 0 ≤ value u x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · have hx' := le_of_not_ge hx
    rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), zero_add, abs_of_nonpos hx']

/-- Absolute value has the signed weak derivative, including zero on the zero level set. -/
theorem gradient_abs {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) (i : Fin d) :
    Torus.gradient i (abs u) =ᵐ[torusMeasure d] fun x =>
      if 0 < value u x then Torus.gradient i u x
      else if value u x < 0 then -Torus.gradient i u x else 0 := by
  simp only [abs, map_add]
  filter_upwards [Lp.coeFn_add (Torus.gradient i (posPart u))
      (Torus.gradient i (posPart (-u))),
    gradient_posPart u i, gradient_posPart (-u) i,
    Lp.coeFn_neg (value u), Lp.coeFn_neg (Torus.gradient i u)] with x hs hp hn hv hg
  simp only [map_neg] at hn
  simp only [Pi.add_apply, Pi.neg_apply] at hs hv hg
  rw [hs, hp, hn, hv, hg]
  by_cases hx : 0 < value u x
  · simp [hx, not_lt_of_ge hx.le]
  · simp [hx]

/-- Pointwise minimum as a Sobolev element, for every exponent `1 ≤ p ≤ ∞`. -/
def inf {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u v : W1p d p) : W1p d p :=
  u - posPart (u - v)

/-- The Sobolev minimum has the pointwise minimum representative. -/
theorem value_inf {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : W1p d p) :
    value (inf u v) =ᵐ[torusMeasure d] fun x => min (value u x) (value v x) := by
  simp only [inf, map_sub]
  filter_upwards [Lp.coeFn_sub (value u) (value (posPart (u - v))),
    value_posPart (u - v), Lp.coeFn_sub (value u) (value v)] with x hs hp hv
  simp only [map_sub] at hp
  simp only [Pi.sub_apply] at hs hv
  rw [hs, hp, hv]
  by_cases h : value u x ≤ value v x
  · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, min_eq_left h]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h)), min_eq_right (le_of_not_ge h)]
    ring

/-- The minimum uses Dv where v < u and Du where u ≤ v, including the tie set. -/
theorem gradient_inf {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : W1p d p) (i : Fin d) :
    Torus.gradient i (inf u v) =ᵐ[torusMeasure d] fun x =>
      if value v x < value u x then Torus.gradient i v x else Torus.gradient i u x := by
  simp only [inf, map_sub]
  filter_upwards [Lp.coeFn_sub (Torus.gradient i u) (Torus.gradient i (posPart (u - v))),
    gradient_posPart (u - v) i, Lp.coeFn_sub (value u) (value v),
    Lp.coeFn_sub (Torus.gradient i u) (Torus.gradient i v)] with x hs hp hv hg
  simp only [map_sub] at hp
  simp only [Pi.sub_apply] at hs hv hg
  rw [hs, hp, hv, hg]
  by_cases h : value v x < value u x <;> simp [h, sub_pos]

/-- Every Sobolev function is the difference of its two positive parts. -/
theorem posPart_sub_neg_posPart {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) : posPart u - posPart (-u) = u := by
  apply value_injective
  simp only [map_sub]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (value (posPart u)) (value (posPart (-u))),
    value_posPart u, value_posPart (-u), Lp.coeFn_neg (value u)] with x hs hp hn hv
  simp only [map_neg] at hn
  simp only [Pi.sub_apply, Pi.neg_apply] at hs hv
  rw [hs, hp, hn, hv]
  exact max_zero_sub_max_neg_zero_eq_self _

/-- Coordinate weak derivatives vanish almost everywhere on the zero level set. -/
theorem gradient_eq_zero_on_zero {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p d p) (i : Fin d) :
    ∀ᵐ x ∂torusMeasure d, value u x = 0 → Torus.gradient i u x = 0 := by
  have heq := congrArg (Torus.gradient i) (posPart_sub_neg_posPart u)
  rw [map_sub] at heq
  filter_upwards [Lp.coeFn_sub (Torus.gradient i (posPart u))
      (Torus.gradient i (posPart (-u))),
    gradient_posPart u i, gradient_posPart (-u) i,
    Lp.coeFn_neg (value u)] with x hs hpos hneg hv
  intro hx
  rw [heq] at hs
  simp only [map_neg] at hneg
  simp only [Pi.sub_apply, Pi.neg_apply] at hs hv
  rw [hpos, hneg, hv, hx] at hs
  simpa only [neg_zero, lt_self_iff_false, ite_false, sub_zero] using hs

end

end AnalysisBase.Sobolev.TorusLattice
