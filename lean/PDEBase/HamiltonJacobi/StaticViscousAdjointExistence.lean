/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StaticViscousAdjointDecay
import PDEBase.HamiltonJacobi.StaticViscousRateAux

/-!
# A weak probability solution of the static adjoint equation

For Tran's `eq: sig-ep convex` (`chapter1-HJ.tex`, lines 2431–2440), the maximum principle
makes integration of the preimage against the source a positive functional on the range
of the linearized operator. The Riesz extension and representation theorems give a finite
positive measure. Testing against cutoffs recovers its full mass and permits bounded
twice differentiable tests with bounded derivatives. The construction here gives a measure,
leaving the regularity of its density as a separate question.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open PDEBase.Parabolic PDEBase.Elliptic
open scoped BoundedContinuousFunction CompactlySupported

noncomputable section

namespace PDEBase.HamiltonJacobi

variable {n : ℕ} {b : Eucl n → Eucl n} {q : Eucl n → ℝ} {ε : ℝ}
  {f g : Eucl n →ᵇ ℝ} {s t : ℝ}

/-- The graph of the functional on the range of the linearization in Tran's
`eq: sig-ep convex`, lines 2431–2435. Its single-valuedness follows from comparison. -/
private def adjointPreimage (ε : ℝ) (b : Eucl n → Eucl n) (q : Eucl n → ℝ)
    (f : Eucl n →ᵇ ℝ) (t : ℝ) : Prop :=
  ∃ u : Eucl n → ℝ, ContDiff ℝ 2 u ∧ (∃ C, ∀ x, ‖u x‖ ≤ C) ∧
    (∀ x, u x + fderiv ℝ u x (b x) - ε * sbLap u x = f x) ∧ (∫ x, u x * q x) = t

private theorem adjointPreimage.const (hm : ∫ x, q x = 1) (c : ℝ) :
    adjointPreimage ε b q (BoundedContinuousFunction.const _ c) c := by
  refine ⟨fun _ => c, contDiff_const, ⟨‖c‖, fun _ => le_rfl⟩, ?_, ?_⟩
  · simp [sbLap]
  · rw [integral_const_mul, hm, mul_one]

private theorem adjointPreimage.combine (hf : adjointPreimage ε b q f s)
    (hg : adjointPreimage ε b q g t) (hq : Integrable q) (a c : ℝ) :
    adjointPreimage ε b q (a • f + c • g) (a * s + c * t) := by
  obtain ⟨u, hu, ⟨U, hU⟩, huf, rfl⟩ := hf
  obtain ⟨v, hv, ⟨V, hV⟩, hvg, rfl⟩ := hg
  refine ⟨fun x => a * u x + c * v x,
    (contDiff_const.mul hu).add (contDiff_const.mul hv), ⟨‖a‖ * U + ‖c‖ * V, ?_⟩, ?_, ?_⟩
  · intro x
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hU x) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hV x) (norm_nonneg _))
  · intro x
    have hL : sbLap (fun z => a * u z + c * v z) x = a * sbLap u x + c * sbLap v x := by
      simp only [sbLap, fderiv_fderiv_lincomb_apply hu hv, Finset.sum_add_distrib,
        Finset.mul_sum]
    change _ = a * f x + c * g x
    rw [hL, ← huf x, ← hvg x, fderiv_fun_add ((hu.differentiable (by simp) x).const_mul a)
      ((hv.differentiable (by simp) x).const_mul c), fderiv_const_mul (hu.differentiable
        (by simp) x), fderiv_const_mul (hv.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · have hiu := hq.bdd_mul hu.continuous.aestronglyMeasurable (ae_of_all _ hU)
    have hiv := hq.bdd_mul hv.continuous.aestronglyMeasurable (ae_of_all _ hV)
    simp only [add_mul, mul_assoc]
    rw [integral_add (hiu.const_mul a) (hiv.const_mul c), integral_const_mul,
      integral_const_mul]

private theorem adjointPreimage.nonneg (hf : adjointPreimage ε b q f s)
    (hε : 0 < ε) (hb : ∃ B, ∀ x, ‖b x‖ ≤ B) (hq : ∀ x, 0 ≤ q x) (h : 0 ≤ f) :
    0 ≤ s := by
  obtain ⟨u, hu, ⟨U, hU⟩, he, rfl⟩ := hf
  obtain ⟨B, hB⟩ := hb
  have hneg : BddAbove (range fun x => -u x) := by
    refine ⟨U, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hU x)
  have hmp := whole_space_maximum_principle hε zero_lt_one hB hu.neg hneg
    (f := fun _ => 0) (M := 0) (fun _ => le_rfl) (by
      intro x
      have hx : 0 ≤ f x := h x
      rw [← he] at hx
      unfold sbLap at hx
      change 1 * -u x + fderiv ℝ (fun z => -u z) x (b x) - ε *
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => -u z)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) ≤ 0
      simp only [fderiv_fderiv_neg_fun, fderiv_fun_neg, neg_apply,
        Finset.sum_neg_distrib]
      linarith)
  refine integral_nonneg fun x => mul_nonneg ?_ (hq x)
  simpa using hmp x

private theorem adjointPreimage.unique (hf : adjointPreimage ε b q f s)
    (hg : adjointPreimage ε b q f t) (hε : 0 < ε) (hb : ∃ B, ∀ x, ‖b x‖ ≤ B)
    (hq : Integrable q) (hqn : ∀ x, 0 ≤ q x) : s = t := by
  have h₁ := (hf.combine hg hq 1 (-1)).nonneg hε hb hqn (by simp)
  have h₂ := (hg.combine hf hq 1 (-1)).nonneg hε hb hqn (by simp)
  linarith

private theorem adjoint_positive_functional (hε : 0 < ε) (hb : ∃ B, ∀ x, ‖b x‖ ≤ B)
    (hq : Integrable q) (hqn : ∀ x, 0 ≤ q x) (hm : ∫ x, q x = 1) :
    ∃ P : (Eucl n →ᵇ ℝ) →ₚ[ℝ] ℝ, ∀ (f : Eucl n →ᵇ ℝ) (t : ℝ),
      adjointPreimage ε b q f t → P f = t := by
  let S : Submodule ℝ (Eucl n →ᵇ ℝ) :=
    { carrier := {f | ∃ t, adjointPreimage ε b q f t}
      zero_mem' := ⟨0, adjointPreimage.const hm 0⟩
      add_mem' := by
        rintro f g ⟨s, hs⟩ ⟨t, ht⟩
        exact ⟨s + t, by simpa using hs.combine ht hq 1 1⟩
      smul_mem' := by
        rintro a f ⟨s, hs⟩
        exact ⟨a * s, by simpa using hs.combine hs hq a 0⟩ }
  have hex (f : S) : ∃ t, adjointPreimage ε b q f t := f.property
  choose A hA using hex
  have hlin (f g : S) (a c : ℝ) : A (a • f + c • g) = a * A f + c * A g :=
    (hA _).unique ((hA f).combine (hA g) hq a c) hε hb hq hqn
  let F : (Eucl n →ᵇ ℝ) →ₗ.[ℝ] ℝ := ⟨S, {
    toFun := A
    map_add' := fun f g => by simpa using hlin f g 1 1
    map_smul' := fun a f => by simpa using hlin f f a 0 }⟩
  let K : PointedCone ℝ (Eucl n →ᵇ ℝ) :=
    { carrier := {f | 0 ≤ f}
      zero_mem' := by intro x; exact le_rfl
      add_mem' := fun hf hg x => add_nonneg (hf x) (hg x)
      smul_mem' := fun c _ hf x => mul_nonneg c.property (hf x) }
  obtain ⟨G, hext, hpos⟩ := riesz_extension K F (by
    intro f hf
    exact (hA f).nonneg hε hb hqn hf) (by
      intro y
      refine ⟨⟨BoundedContinuousFunction.const _ ‖y‖, ‖y‖, adjointPreimage.const hm _⟩, ?_⟩
      change 0 ≤ BoundedContinuousFunction.const _ ‖y‖ + y
      intro x
      change 0 ≤ ‖y‖ + y x
      exact neg_le_iff_add_nonneg'.mp (y.neg_norm_le_apply x))
  refine ⟨PositiveLinearMap.mk₀ G (fun f hf => hpos f hf), ?_⟩
  intro f t ht
  let z : S := ⟨f, t, ht⟩
  exact (hext z).trans ((hA z).unique ht hε hb hq hqn)

private theorem adjoint_finite_measure (P : (Eucl n →ᵇ ℝ) →ₚ[ℝ] ℝ)
    (hP : P (BoundedContinuousFunction.const _ 1) = 1) :
    ∃ μ : Measure (Eucl n), IsFiniteMeasure μ ∧
      ∀ f : C_c(Eucl n, ℝ), (∫ x, f x ∂μ) = P f.toBoundedContinuousFunction := by
  let L : C_c(Eucl n, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => P f.toBoundedContinuousFunction
      map_add' := by
        intro f g
        change P (f.toBoundedContinuousFunction + g.toBoundedContinuousFunction) = _
        exact map_add P _ _
      map_smul' := by
        intro c f
        change P (c • f.toBoundedContinuousFunction) = _
        exact map_smul P c _
      monotone' := fun _ _ h => P.monotone' h }
  let μ := RealRMK.rieszMeasure L
  refine ⟨μ, ⟨lt_of_le_of_lt (b := 1) ?_ (by simp)⟩, fun f => RealRMK.integral_rieszMeasure L f⟩
  rw [isOpen_univ.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
  obtain ⟨f, hfK, hfc, _, hf⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let fc : C_c(Eucl n, ℝ) := ⟨f, hfc⟩
  refine (RealRMK.rieszMeasure_le_of_eq_one L (f := fc) (fun z => (hf z).1) hK hfK).trans ?_
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← hP]
  exact P.monotone' (fun z => (hf z).2)

/-- A probability measure solving Tran's `eq: sig-ep convex` (lines 2431–2440) weakly.
The identity holds for both compactly supported tests and the bounded tests used in the
proof of Lemma 1.48 (lines 2462–2464). No density or density regularity is asserted. -/
theorem static_adjoint_weak_existence (hε : 0 < ε) (hb : Continuous b)
    (hbB : ∃ B, ∀ x, ‖b x‖ ≤ B) (hq : Integrable q)
    (hqn : ∀ x, 0 ≤ q x) (hm : ∫ x, q x = 1) :
    ∃ μ : Measure (Eucl n), IsProbabilityMeasure μ ∧
      (∀ φ : Eucl n → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x, φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x ∂μ) = ∫ x, φ x * q x) ∧
      ∀ φ : Eucl n → ℝ, ContDiff ℝ 2 φ → (∃ C, ∀ x, |φ x| ≤ C) →
        (∃ C, ∀ x, ‖fderiv ℝ φ x‖ ≤ C) → (∃ C, ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C) →
        Integrable (fun x => φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x) μ ∧
        (∫ x, φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x ∂μ) = ∫ x, φ x * q x := by
  obtain ⟨P, hP⟩ := adjoint_positive_functional hε hbB hq hqn hm
  obtain ⟨μ, hμ, hrepr⟩ := adjoint_finite_measure P (hP _ _ (adjointPreimage.const hm 1))
  have hw (φ : Eucl n → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
      (∫ x, φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x ∂μ) = ∫ x, φ x * q x := by
    let F (x : Eucl n) := φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x
    have hfc : Continuous F := by
      have hd := hφ.continuous_fderiv (by norm_num)
      have hdd := (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
      have hl : Continuous (sbLap φ) := by
        unfold sbLap
        exact continuous_finsetSum _ fun i _ =>
          (hdd.clm_apply continuous_const).clm_apply continuous_const
      exact (hφ.continuous.add (hd.clm_apply hb)).sub (continuous_const.mul hl)
    have hfs : HasCompactSupport F := by
      refine HasCompactSupport.of_support_subset_isCompact hc ?_
      intro x hx
      by_contra hxt
      have he : φ =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxt] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hd : fderiv ℝ φ =ᶠ[nhds x] fderiv ℝ (fun _ : Eucl n => (0 : ℝ)) := he.fderiv
      apply hx
      simp [F, sbLap, he.eq_of_nhds, hd.eq_of_nhds, hd.fderiv_eq]
    let fc : C_c(Eucl n, ℝ) := ⟨⟨F, hfc⟩, hfs⟩
    exact (hrepr fc).trans (hP _ _ ⟨φ, hφ, hφ.continuous.bounded_above_of_compact_support hc,
      fun _ => rfl, rfl⟩)
  have htest (φ : Eucl n → ℝ) (hφ : ContDiff ℝ 2 φ) (hφB : ∃ C, ∀ x, |φ x| ≤ C)
      (hD : ∃ C, ∀ x, ‖fderiv ℝ φ x‖ ≤ C) (hDD : ∃ C, ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C) :
      Integrable (fun x => φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x) μ ∧
      (∫ x, φ x + fderiv ℝ φ x (b x) - ε * sbLap φ x ∂μ) = ∫ x, φ x * q x := by
    have h := static_adjoint_pairing_of_compact (μ := μ) (σ := fun _ => 1) (ε := ε)
      hb hbB (integrable_const _) hq
      (fun ψ hψ hc => by simpa only [mul_one] using hw ψ hψ hc) hφ hφB hD hDD
    simpa only [mul_one] using h
  refine ⟨μ, isProbabilityMeasure_iff_real.mpr ?_, hw, htest⟩
  have h := (htest (fun _ => 1) contDiff_const ⟨1, by simp⟩ ⟨0, by simp⟩ ⟨0, by simp⟩).2
  simpa [sbLap, hm] using h

end PDEBase.HamiltonJacobi

end
