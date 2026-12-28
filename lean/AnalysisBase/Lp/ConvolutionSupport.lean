/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Young

/-!
# Convolution Adjoint Identity and Essential Support

This file formalizes Propositions 4.16, 4.17, and 4.18 (essential-support form) from Haim Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Chapter 4,
Section 4.4, pp. 105–106:

- `AnalysisBase.Lp.integral_convolution_mul` (Proposition 4.16, p. 105): for
  $f \in L^1(\mathbb{R}^d)$, $g \in L^p(\mathbb{R}^d)$, and $h \in L^q(\mathbb{R}^d)$ with
  $\frac{1}{p} + \frac{1}{q} = 1$, both $(f \star g) h$ and $g (\check{f} \star h)$ are integrable
  and $\int (f \star g) h = \int g (\check{f} \star h)$, where $\check{f}(x) = f(-x)$.
- `AnalysisBase.Lp.essential_support` (Proposition 4.17, p. 105): every function on $\mathbb{R}^d$
  vanishes almost everywhere on the union of all open sets on which it vanishes almost everywhere,
  and the complement of this union is the closed support of the measure restricted to
  `Function.support f`.
- `AnalysisBase.Lp.essential_support_convolution_subset` (Proposition 4.18, essential-support form,
  p. 106): for $f \in L^1(\mathbb{R}^d)$ and $g \in L^p(\mathbb{R}^d)$ ($1 \le p \le \infty$), the
  essential support of $f \star g$ is contained in the closure of the sum of the essential supports
  of $f$ and $g$.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology Convolution Pointwise

namespace AnalysisBase.Lp

/-! ### Proposition 4.16: Convolution adjoint identity -/

/-- **Convolution adjoint identity** (Brezis, Proposition 4.16, p. 105).
For $f \in L^1(\mathbb{R}^d)$, $g \in L^p(\mathbb{R}^d)$, and $h \in L^q(\mathbb{R}^d)$ with
conjugate exponents $1 \le p, q \le \infty$ ($\frac{1}{p} + \frac{1}{q} = 1$), the products
$(f \star g) h$ and $g (\check{f} \star h)$ (where $\check{f}(y) = f(-y)$) are integrable on
$\mathbb{R}^d$ and have equal integrals:
$$\int_{\mathbb{R}^d} (f \star g)(x) \, h(x) \, dx =
  \int_{\mathbb{R}^d} g(x) \, (\check{f} \star h)(x) \, dx.$$ -/
theorem integral_convolution_mul {d : ℕ} {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q]
    {f g h : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume)
    (hg : MemLp g p volume) (hh : MemLp h q volume) :
    Integrable (fun x => (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x * h x) volume ∧
      Integrable
        (fun x => g x * ((fun y => f (-y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x) volume ∧
      ∫ x, (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x * h x =
        ∫ x, g x * ((fun y => f (-y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let f_check : E → ℝ := fun y => f (-y)
  have hp : 1 ≤ p := hpq.le
  have hq : 1 ≤ q := hpq.symm.le
  have hf_lp : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  have hf_check : Integrable f_check volume := hf.comp_neg
  have hf_check_lp : MemLp f_check 1 volume := memLp_one_iff_integrable.mpr hf_check
  have h_young_fg := young_convolution_euclidean (r := p) le_rfl hp (by simp) hf_lp hg
  have h_young_fh := young_convolution_euclidean (r := q) le_rfl hq (by simp) hf_check_lp hh
  have hint_lhs : Integrable (fun x => (f ⋆[L, volume] g) x * h x) volume :=
    memLp_one_iff_integrable.mp (h_young_fg.2.1.mul hh)
  have hint_rhs : Integrable (fun x => g x * (f_check ⋆[L, volume] h) x) volume := by
    have hmul : MemLp (fun x => (f_check ⋆[L, volume] h) x * g x) 1 volume :=
      @MemLp.mul _ _ _ _ volume q p 1 _ _ h_young_fh.2.1 hg hpq.symm
    simpa [mul_comm] using memLp_one_iff_integrable.mp hmul
  -- Set up Fubini on `F (x, y) = f (x - y) * g y * h x`.
  let F : E × E → ℝ := fun z => f (z.1 - z.2) * g z.2 * h z.1
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun z : E × E => g z.2 * f (z.1 - z.2))
        (volume.prod volume) :=
      hg.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
        hf.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z : E × E => f (z.1 - z.2) * g z.2)
        (volume.prod volume) := by
      simpa [mul_comm] using h1
    exact h2.mul (hh.aestronglyMeasurable.comp_fst)
  -- Norm convolution `‖f‖ ⋆ ‖g‖` lies in `L^p`.
  have h_young_norm := young_convolution_euclidean (r := p) le_rfl hp (by simp)
    hf_lp.norm hg.norm
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [h_young_norm.1] with x hx
      have hx' : ConvolutionExistsAt (fun z => ‖f z‖) (fun y => ‖g y‖) x L volume := hx
      have hx_swap : Integrable (fun y => ‖f (x - y)‖ * ‖g y‖) volume := by
        simpa [L, ContinuousLinearMap.lsmul_apply] using hx'.integrable_swap
      have hx_mul : Integrable (fun y => ‖f (x - y)‖ * ‖g y‖ * ‖h x‖) volume :=
        hx_swap.mul_const ‖h x‖
      have h_meas_y : AEStronglyMeasurable (fun y => f (x - y) * g y * h x) volume := by
        have h_fg : AEStronglyMeasurable (fun y => g y * f (x - y)) volume :=
          hg.aestronglyMeasurable.convolution_integrand_snd L hf.aestronglyMeasurable x
        have h_fg' : AEStronglyMeasurable (fun y => f (x - y) * g y) volume := by
          simpa [L, mul_comm] using h_fg
        exact h_fg'.mul_const (h x)
      refine hx_mul.mono' h_meas_y (Eventually.of_forall fun y => ?_)
      simp only [F, norm_mul, le_rfl]
    · have h_prod_int : Integrable
          (fun x => ((fun z => ‖f z‖) ⋆[L, volume] (fun y => ‖g y‖)) x * ‖h x‖) volume :=
        memLp_one_iff_integrable.mp (h_young_norm.2.1.mul hh.norm)
      have h_eq : (fun x => ∫ y, ‖F (x, y)‖) =
          fun x => ((fun z => ‖f z‖) ⋆[L, volume] (fun y => ‖g y‖)) x * ‖h x‖ := by
        ext x
        simp only [F, norm_mul, integral_mul_const]
        congr 1
        simpa [L, ContinuousLinearMap.lsmul_apply] using
          (convolution_eq_swap (f := fun z => ‖f z‖) (g := fun y => ‖g y‖) L).symm
      rwa [h_eq]
  have h_lhs_eq : ∀ x, (f ⋆[L, volume] g) x * h x = ∫ y, F (x, y) := by
    intro x
    rw [convolution_lsmul_swap]
    simp only [F, smul_eq_mul, integral_mul_const]
    rfl
  have h_rhs_eq : ∀ y, g y * (f_check ⋆[L, volume] h) y = ∫ x, F (x, y) := by
    intro y
    rw [convolution_lsmul_swap]
    simp only [f_check, F, smul_eq_mul, neg_sub, ← integral_const_mul]
    congr 1 with x
    ring
  refine ⟨hint_lhs, hint_rhs, ?_⟩
  change ∫ x, (f ⋆[L, volume] g) x * h x = ∫ y, g y * (f_check ⋆[L, volume] h) y
  simp_rw [h_lhs_eq, h_rhs_eq]
  exact integral_integral_swap hF_int

/-! ### Proposition 4.17: Essential support -/

/-- A function vanishes almost everywhere on a measurable set `U` if and only if the restriction
of `volume` to `Function.support f` assigns measure zero to `U`. -/
private lemma restrict_support_apply_eq_zero_iff {d : ℕ} {E : Type*} [Zero E]
    (f : EuclideanSpace ℝ (Fin d) → E) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : MeasurableSet U) :
    (volume.restrict (Function.support f)) U = 0 ↔ f =ᵐ[volume.restrict U] 0 := by
  rw [Measure.restrict_apply hU, Set.inter_comm, ← Measure.restrict_apply' hU]
  exact ae_iff.symm

/-- **Existence and characterization of the essential support** (Brezis, Proposition 4.17, p. 105).
For any function $f : \mathbb{R}^d \to E$, let $\omega$ be the union of all open sets $U \subseteq
\mathbb{R}^d$ on which $f = 0$ almost everywhere. Then $f = 0$ almost everywhere on $\omega$, and
the complement $\omega^c$ coincides with the closed measure support
`(volume.restrict (Function.support f)).support`, on whose complement $f$ vanishes almost
everywhere. -/
theorem essential_support {d : ℕ} {E : Type*} [Zero E]
    (f : EuclideanSpace ℝ (Fin d) → E) :
    f =ᵐ[volume.restrict
      (⋃₀ {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ f =ᵐ[volume.restrict U] 0})] 0 ∧
      (volume.restrict (Function.support f)).support =
        (⋃₀ {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ f =ᵐ[volume.restrict U] 0})ᶜ ∧
      IsClosed (volume.restrict (Function.support f)).support ∧
      f =ᵐ[volume.restrict (volume.restrict (Function.support f)).supportᶜ] 0 := by
  let ν := volume.restrict (Function.support f)
  have h_set_eq : {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ ν U = 0} =
      {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ f =ᵐ[volume.restrict U] 0} := by
    ext U
    exact and_congr_right fun hU => restrict_support_apply_eq_zero_iff f hU.measurableSet
  have h_compl : ν.supportᶜ =
      ⋃₀ {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ f =ᵐ[volume.restrict U] 0} := by
    rw [Measure.compl_support_eq_sUnion, h_set_eq]
  have h_supp : ν.support =
      (⋃₀ {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ f =ᵐ[volume.restrict U] 0})ᶜ := by
    rw [← h_compl, compl_compl]
  have h_ae_compl : f =ᵐ[volume.restrict ν.supportᶜ] 0 := by
    rw [← restrict_support_apply_eq_zero_iff f Measure.isOpen_compl_support.measurableSet]
    exact Measure.measure_compl_support
  have h_ae_sUnion : f =ᵐ[volume.restrict
      (⋃₀ {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ f =ᵐ[volume.restrict U] 0})] 0 := by
    rwa [← h_compl]
  exact ⟨h_ae_sUnion, h_supp, Measure.isClosed_support, h_ae_compl⟩

/-! ### Proposition 4.18 (essential-support form): Support of a convolution -/

/-- **Essential support of a convolution** (Brezis, Proposition 4.18, p. 106).
For $f \in L^1(\mathbb{R}^d)$ and $g \in L^p(\mathbb{R}^d)$ with $1 \le p \le \infty$, the
essential support of $f \star g$ is contained in the closure of the sum of the essential supports
of $f$ and $g$:
$$\operatorname{supp}(f \star g) \subseteq
  \overline{\operatorname{supp} f + \operatorname{supp} g}.$$ -/
theorem essential_support_convolution_subset {d : ℕ} {p : ℝ≥0∞} (_hp : 1 ≤ p)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (_hf : Integrable f volume)
    (_hg : MemLp g p volume) :
    (volume.restrict
      (Function.support (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g))).support ⊆
      closure ((volume.restrict (Function.support f)).support +
        (volume.restrict (Function.support g)).support) := by
  let Sf := (volume.restrict (Function.support f)).support
  let Sg := (volume.restrict (Function.support g)).support
  have hf_ae : ∀ᵐ y ∂volume, y ∉ Sf → f y = 0 :=
    (ae_restrict_iff' Measure.isOpen_compl_support.measurableSet).mp (essential_support f).2.2.2
  have hg_ae : ∀ᵐ y ∂volume, y ∉ Sg → g y = 0 :=
    (ae_restrict_iff' Measure.isOpen_compl_support.measurableSet).mp (essential_support g).2.2.2
  have h_ptwise : Function.support (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆ Sf + Sg := by
    intro x hx
    by_contra hx_notMem
    apply hx
    rw [convolution_lsmul]
    have h_zero : ∀ᵐ y ∂volume, f y • g (x - y) = 0 := by
      have hg_shift : ∀ᵐ y ∂volume, x - y ∉ Sg → g (x - y) = 0 :=
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hg_ae
      filter_upwards [hf_ae, hg_shift] with y hyf hyg
      by_cases hy : y ∈ Sf
      · have hxy : x - y ∉ Sg := fun hxy =>
          hx_notMem (by simpa only [add_sub_cancel] using Set.add_mem_add hy hxy)
        simp [hyg hxy]
      · simp [hyf hy]
    exact integral_eq_zero_of_ae h_zero
  exact (Measure.support_restrict_subset.trans inter_subset_left).trans
    (closure_mono h_ptwise)

end AnalysisBase.Lp
