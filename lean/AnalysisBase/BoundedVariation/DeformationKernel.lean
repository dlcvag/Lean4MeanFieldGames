/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.Interface.NewtonianKernel

/-! # A fundamental solution of the Laplacian in every dimension `d ≥ 2`

Step 2 of the direct proof of compactness of `BD(Ω) ↪ L¹(Ω)`. A kernel `K` on a Euclidean space
is *fundamental* (`IsFundamental`) when its gradient is locally integrable and, for every smooth
compactly supported `ψ`, the potential `K ⋆ ψ` is smooth, satisfies `-Δ(K ⋆ ψ) = ψ` and has
derivative `∂ᵥ(K ⋆ ψ)(x) = ∫ ∂ᵥK(y) ψ(x - y) dy`, the derivative falling on the kernel.

* `IsFundamental`: the bundle of these facts, on any real finite-dimensional inner product space.
* `IsFundamental.comp`: transport along a linear isometry equivalence.
* `exists_isFundamental`: for `2 ≤ d` there is `K : E d → ℝ` with `IsFundamental K`, the Newtonian
  kernel for `d ≥ 3` and the logarithmic kernel moved to `E 2` by an isometry for `d = 2`.
* `IsFundamental.locallyIntegrable_coordDeriv`, `IsFundamental.coordDeriv_conv`,
  `IsFundamental.neg_sum_coordDeriv_coordDeriv`: the three facts in the coordinates of `E d`,
  with `coordDeriv`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal Topology ContDiff Convolution Laplacian

namespace AnalysisBase.BoundedVariation

/-- A *Laplace fundamental kernel* on a real finite-dimensional inner product space `V`:
`fderiv K` is locally integrable, and for `ψ` smooth with compact support the potential `K ⋆ ψ`
is smooth, its derivative falls on the kernel, and `-Δ (K ⋆ ψ) = ψ`. -/
structure IsFundamental {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : V → ℝ) : Prop where
  locInt : LocallyIntegrable (fun x => fderiv ℝ K x)
  contDiff : ∀ {ψ : V → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ContDiff ℝ ∞ (K ⋆ ψ)
  fderiv_conv : ∀ {ψ : V → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ (x v : V),
    fderiv ℝ (K ⋆ ψ) x v = ∫ y, fderiv ℝ K y v * ψ (x - y)
  laplacian : ∀ {ψ : V → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → Δ (K ⋆ ψ) = -ψ

section Generic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Build `IsFundamental` from the facts proved upstream: local integrability of `K` and `∇K`,
integration by parts across the pole, regularity and Poisson's equation. -/
theorem IsFundamental.of_upstream {K : V → ℝ} (hK : LocallyIntegrable K)
    (hK' : LocallyIntegrable (fun x => fderiv ℝ K x))
    (hibp : ∀ {g : V → ℝ}, ContDiff ℝ 1 g → HasCompactSupport g → ∀ v : V,
      ∫ x, K x * fderiv ℝ g x v = -∫ x, fderiv ℝ K x v * g x)
    (hcd : ∀ {ψ : V → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ContDiff ℝ ∞ (K ⋆ ψ))
    (hlap : ∀ {ψ : V → ℝ}, ContDiff ℝ 2 ψ → HasCompactSupport ψ → Δ (K ⋆ ψ) = -ψ) :
    IsFundamental K where
  locInt := hK'
  contDiff := hcd
  laplacian hψ hc := hlap (by simpa using contDiff_infty.1 hψ 2) hc
  fderiv_conv {ψ} hψ hc x v := by
    have h1 : ContDiff ℝ 1 ψ := by simpa using contDiff_infty.1 hψ 1
    have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hK h1 x
    rw [hd.fderiv]
    have hg : ContDiff ℝ 1 (fun y => ψ (x - y)) := h1.comp (contDiff_const.sub contDiff_id)
    have hgc : HasCompactSupport (fun y => ψ (x - y)) :=
      hc.comp_homeomorph (Homeomorph.subLeft x)
    have hgd : ∀ y, fderiv ℝ (fun y => ψ (x - y)) y v = -fderiv ℝ ψ (x - y) v := by
      intro y
      have h2 : HasFDerivAt (fun y => x - y) (-ContinuousLinearMap.id ℝ V) y :=
        (hasFDerivAt_id y).const_sub x
      have h3 := (h1.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y h2
      change fderiv ℝ (ψ ∘ fun y => x - y) y v = _
      rw [h3.fderiv]
      simp
    have := hibp hg hgc v
    simp only [hgd, mul_neg, integral_neg] at this
    rw [← neg_inj.1 this, convolution_def]
    have hcont : Continuous fun t => fderiv ℝ ψ (x - t) :=
      (h1.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)
    have hcs : HasCompactSupport fun t => fderiv ℝ ψ (x - t) :=
      (hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)
    have hint := hK.integrable_smul_right_of_hasCompactSupport hcont hcs
    change (∫ t, K t • fderiv ℝ ψ (x - t)) v = _
    rw [ContinuousLinearMap.integral_apply hint]
    simp

omit [MeasurableSpace V] [BorelSpace V] in
/-- The Laplacian commutes with a linear isometry equivalence, for `C²` functions. -/
theorem laplacian_comp_linearIsometryEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {f : V → ℝ} (hf : ContDiff ℝ 2 f)
    (e : W ≃ₗᵢ[ℝ] V) (x : W) : Δ (f ∘ e) x = Δ f (e x) := by
  let b := stdOrthonormalBasis ℝ W
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ e) b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map e)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (e.toContinuousLinearEquiv.toContinuousLinearMap).iteratedFDeriv_comp_right hf x
    (i := 2) le_rfl
  simp only [OrthonormalBasis.map_apply]
  have h' := congrArg (fun L => L ![b i, b i]) h
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h'
  refine h'.trans ?_
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Convolution with `K ∘ e` is convolution with `K` after a linear isometry. -/
theorem convolution_comp_linearIsometryEquiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (K : V → ℝ) (ψ : W → ℝ) (e : W ≃ₗᵢ[ℝ] V) :
    (K ∘ e) ⋆ ψ = (K ⋆ (ψ ∘ e.symm)) ∘ e := by
  funext x
  simp only [convolution_def, Function.comp_apply, ContinuousLinearMap.lsmul_apply]
  rw [← (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [← map_sub]

/-- Moving a fundamental kernel along a linear isometry equivalence. -/
theorem IsFundamental.comp {K : V → ℝ} (hK : IsFundamental K) {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W] (e : W ≃ₗᵢ[ℝ] V) : IsFundamental (K ∘ e) := by
  have hfd : ∀ y, fderiv ℝ (K ∘ e) y =
      (fderiv ℝ K (e y)).comp (e.toContinuousLinearEquiv : W →L[ℝ] V) := fun y =>
    e.toContinuousLinearEquiv.comp_right_fderiv
  have hψ : ∀ {ψ : W → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContDiff ℝ ∞ (ψ ∘ e.symm) ∧ HasCompactSupport (ψ ∘ e.symm) := fun {ψ} h hc =>
    ⟨h.comp e.symm.contDiff, hc.comp_homeomorph e.symm.toHomeomorph⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [locallyIntegrable_iff]
    intro k hk
    have h1 : IntegrableOn (fun z => fderiv ℝ K z) (e '' k) :=
      hK.locInt.integrableOn_isCompact (hk.image e.continuous)
    have h2 := (e.measurePreserving.integrableOn_comp_preimage
      e.toHomeomorph.measurableEmbedding).2 h1
    rw [e.injective.preimage_image] at h2
    have h3 := ContinuousLinearMap.integrable_comp
      (((ContinuousLinearMap.compL ℝ W V ℝ).flip
        (e.toContinuousLinearEquiv : W →L[ℝ] V))) h2
    simp only [hfd]
    exact h3
  · intro ψ h hc
    obtain ⟨h1, h2⟩ := hψ h hc
    rw [convolution_comp_linearIsometryEquiv]
    exact (hK.contDiff h1 h2).comp e.contDiff
  · intro ψ h hc x v
    obtain ⟨h1, h2⟩ := hψ h hc
    rw [convolution_comp_linearIsometryEquiv,
      show ((K ⋆ (ψ ∘ e.symm)) ∘ e) = (K ⋆ (ψ ∘ e.symm)) ∘ (e.toContinuousLinearEquiv) from rfl,
      e.toContinuousLinearEquiv.comp_right_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [hK.fderiv_conv h1 h2,
      ← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [hfd, ← map_sub]
  · intro ψ h hc
    obtain ⟨h1, h2⟩ := hψ h hc
    funext x
    have h3 : ContDiff ℝ 2 (K ⋆ (ψ ∘ e.symm)) := by
      simpa using contDiff_infty.1 (hK.contDiff h1 h2) 2
    rw [convolution_comp_linearIsometryEquiv, laplacian_comp_linearIsometryEquiv h3 e x,
      hK.laplacian h1 h2]
    simp

end Generic

/-- For `3 ≤ d`, the Newtonian kernel `newtonianKernel d` is fundamental. -/
theorem isFundamental_newtonianKernel {d : ℕ} (hd : 3 ≤ d) :
    IsFundamental (Newtonian.newtonianKernel d) :=
  IsFundamental.of_upstream (Newtonian.locallyIntegrable_newtonianKernel d)
    (Newtonian.locallyIntegrable_fderiv_newtonianKernel d)
    (fun hg hc v => Newtonian.integral_newtonianKernel_mul_fderiv_eq_neg_fderiv_mul hd hg hc v)
    (fun hψ hc => Newtonian.contDiff_newtonianKernel_convolution hψ hc)
    (fun hψ hc => Newtonian.laplacian_newtonianKernel_convolution hd hψ hc)

/-- The planar logarithmic kernel is fundamental on `ℂ`. -/
theorem isFundamental_planarNewtonianKernel :
    IsFundamental Newtonian.planarNewtonianKernel :=
  IsFundamental.of_upstream Newtonian.locallyIntegrable_planarNewtonianKernel
    Newtonian.locallyIntegrable_fderiv_planarNewtonianKernel
    (fun hg hc v => Newtonian.integral_planarNewtonianKernel_mul_fderiv_eq_neg_fderiv_mul hg hc v)
    (fun hψ hc => Newtonian.contDiff_planarNewtonianKernel_convolution hψ hc)
    (fun hψ hc => Newtonian.laplacian_planarNewtonianKernel_convolution hψ hc)

/-- The planar kernel moved to `E 2 = ℝ²` by the isometry `E 2 ≃ ℂ`. -/
noncomputable def planarKernelE2 : E 2 → ℝ :=
  Newtonian.planarNewtonianKernel ∘ (Complex.orthonormalBasisOneI.repr.symm)

/-- The planar kernel on `E 2` is fundamental. -/
theorem isFundamental_planarKernelE2 : IsFundamental planarKernelE2 :=
  isFundamental_planarNewtonianKernel.comp Complex.orthonormalBasisOneI.repr.symm

/-- The Laplacian of a `C²` function on `E d` is the sum of its pure second coordinate
derivatives. -/
theorem laplacian_eq_sum_coordDeriv {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ 2 f) (x : E d) :
    Δ f x = ∑ j, coordDeriv (fun z => coordDeriv f j z) j x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have h1 : fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single j 1) = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [coordDeriv]
  simp only [coordDeriv]
  rw [h1, iteratedFDeriv_two_apply]
  simp

/-- (a) The coordinate derivatives of a fundamental kernel on `E d` are locally integrable. -/
theorem IsFundamental.locallyIntegrable_coordDeriv {d : ℕ} {K : E d → ℝ} (hK : IsFundamental K)
    (j : Fin d) : LocallyIntegrable (fun x => coordDeriv K j x) := by
  rw [locallyIntegrable_iff]
  intro k hk
  exact (ContinuousLinearMap.integrable_comp
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ)))
    (hK.locInt.integrableOn_isCompact hk))

/-- (c) The derivative of `K ⋆ ψ` falls on the kernel. -/
theorem IsFundamental.coordDeriv_conv {d : ℕ} {K : E d → ℝ} (hK : IsFundamental K)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (j : Fin d) (x : E d) :
    coordDeriv (K ⋆ ψ) j x = ∫ y, coordDeriv K j y * ψ (x - y) :=
  hK.fderiv_conv hψ hc x _

/-- (b) `K ⋆ ψ` is smooth and `-Δ (K ⋆ ψ) = ψ`, with coordinate second derivatives. -/
theorem IsFundamental.neg_sum_coordDeriv_coordDeriv {d : ℕ} {K : E d → ℝ}
    (hK : IsFundamental K) {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (x : E d) :
    -∑ j, coordDeriv (fun z => coordDeriv (K ⋆ ψ) j z) j x = ψ x := by
  have h2 : ContDiff ℝ 2 (K ⋆ ψ) := by simpa using contDiff_infty.1 (hK.contDiff hψ hc) 2
  rw [← laplacian_eq_sum_coordDeriv h2, hK.laplacian hψ hc]
  simp

/-- **Existence of a fundamental kernel.** For every `d ≥ 2` there is a kernel `K` on `E d` with
`IsFundamental K`: the Newtonian kernel for `d ≥ 3`, the planar logarithmic kernel for `d = 2`. -/
theorem exists_isFundamental {d : ℕ} (hd : 2 ≤ d) : ∃ K : E d → ℝ, IsFundamental K := by
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    exact ⟨planarKernelE2, isFundamental_planarKernelE2⟩
  · exact ⟨Newtonian.newtonianKernel d, isFundamental_newtonianKernel h⟩

end AnalysisBase.BoundedVariation
