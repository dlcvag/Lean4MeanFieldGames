/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceInitial
import AnalysisBase.Sobolev.BoxSobolevEmbedding

/-!
# The Sobolev embedding `W^{1,1}(Q_T) → L^{1*}(Q_T)` for `C¹` pairs (packet P9, paper 1977–1982)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

The cylinder `Q_T = (0,T) × Ω` is the open box `(0,T) × ∏(aᵢ,bᵢ)` of `Fin (n + 2) → ℝ`
(`stSplit`, a measure-preserving measurable equivalence with `ℝ × (Fin (n + 1) → ℝ)`). A `C¹`
pair `v` has `(v, v_t, ∇v)` as weak derivatives on the open box (the tests vanish near the
boundary, so the Green identities for `C¹(Q̄_T)` have no boundary terms), hence defines an element
of `W^{1,1}(Q_T)` (`BoxW1p`), and the library's embedding `boxW1p_embedding_subcritical`
(`r = 1 < n + 2`, up to the critical exponent `(n+2)/(n+1)`) applies.

* `smooth_sobolev`: `‖v‖_{L^{(n+2)/(n+1)}(Q_T)} ≤ C_S (‖v‖_{L¹} + ‖v_t‖_{L¹} + ∑ᵢ ‖∂ᵢ v‖_{L¹})`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Sobolev

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ}

/-- The split of a point of `ℝ^{n+2}` into time and space. -/
def stSplit (n : ℕ) : (Fin (n + 2) → ℝ) ≃ᵐ ℝ × (Fin (n + 1) → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0

theorem stSplit_apply (y : Fin (n + 2) → ℝ) :
    stSplit n y = (y 0, fun i => y i.succ) := by
  simp [stSplit]
  rfl

/-- The space-time box `(0,T) × ∏ (aᵢ,bᵢ)` of `ℝ^{n+2}`: lower corner. -/
def stLow (a : Point (n + 1)) : Fin (n + 2) → ℝ := Fin.cons 0 a

/-- The space-time box: upper corner. -/
def stUp (b : Point (n + 1)) (T : ℝ) : Fin (n + 2) → ℝ := Fin.cons T b

theorem stSplit_preimage_cylinder :
    stSplit n ⁻¹' cylinder a b T = AnalysisBase.Domains.boxOpen (stLow a)
      (stUp b T) := by
  ext y
  simp only [mem_preimage, stSplit_apply, cylinder, boxOpen, Set.mem_prod, Set.mem_pi,
    mem_univ, forall_true_left, AnalysisBase.Domains.boxOpen, stLow, stUp, mem_Ioo]
  rw [Fin.forall_fin_succ (P := fun i : Fin (n + 2) =>
    (Fin.cons 0 a : Fin (n + 2) → ℝ) i < y i ∧ y i < (Fin.cons T b : Fin (n + 2) → ℝ) i)]
  simp

theorem stSplit_measurePreserving :
    MeasurePreserving (stSplit n)
      (AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) (cylMeasure a b T) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).restrict_preimage
    (measurableSet_cylinder a b T)
  have h' : MeasurePreserving (stSplit n) (volume.restrict (stSplit n ⁻¹' cylinder a b T))
      (volume.restrict (cylinder a b T)) := h
  rw [stSplit_preimage_cylinder] at h'
  exact h'

/-- The join `(t, x) ↦ (t, x₁, …, x_{n+1})`, a continuous linear map. -/
def stJoin (n : ℕ) : ℝ × (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Fin.cons p.1 p.2
      map_add' := by
        intro p q; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := by
        intro c p; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }

theorem stJoin_apply (p : ℝ × (Fin (n + 1) → ℝ)) :
    stJoin n p = (Fin.cons p.1 p.2 : Fin (n + 2) → ℝ) := rfl

theorem stJoin_stSplit (y : Fin (n + 2) → ℝ) : stJoin n (stSplit n y) = y := by
  rw [stSplit_apply, stJoin_apply]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem stSplit_stJoin (p : ℝ × (Fin (n + 1) → ℝ)) : stSplit n (stJoin n p) = p := by
  rw [stJoin_apply, stSplit_apply]
  ext <;> simp

/-- The direction `k_i` of the space-time coordinate `i`: time for `i = 0`, space `e_j` for
`i = j + 1`. -/
theorem stJoin_dir (i : Fin (n + 2)) :
    stJoin n (Fin.cases ((1 : ℝ), (0 : Fin (n + 1) → ℝ))
      (fun j => ((0 : ℝ), (Pi.single j 1 : Fin (n + 1) → ℝ))) i) = Pi.single i 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · ext l
    refine Fin.cases ?_ (fun m => ?_) l <;> simp [stJoin_apply]
  · ext l
    refine Fin.cases ?_ (fun m => ?_) l <;> simp [stJoin_apply, Pi.single_apply,
      Fin.succ_inj]

/-- A `C¹` pair as a function on the space-time box of `ℝ^{n+2}`. -/
def stFun (v : C1Cyl a b T) : (Fin (n + 2) → ℝ) → ℝ := fun y => v.val (stSplit n y)

/-- Its classical derivatives on the space-time box: `v_t` for `i = 0`, `∂_j v` for `i = j + 1`. -/
def stDer (v : C1Cyl a b T) : Fin (n + 2) → (Fin (n + 2) → ℝ) → ℝ := fun i y =>
  Fin.cases (motive := fun _ => ℝ) (v.dt (stSplit n y)) (fun j => v.grad (stSplit n y) j) i

theorem fderiv_comp_stJoin {φ : (Fin (n + 2) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (z k : ℝ × (Fin (n + 1) → ℝ)) :
    fderiv ℝ (fun w => φ (stJoin n w)) z k = fderiv ℝ φ (stJoin n z) (stJoin n k) := by
  have h := (hφ.differentiable one_ne_zero (stJoin n z)).hasFDerivAt.comp z
    (stJoin n).hasFDerivAt
  rw [show (fun w => φ (stJoin n w)) = φ ∘ (stJoin n) from rfl, h.fderiv]
  rfl

section WeakDeriv

open AnalysisBase.Sobolev.BoxSobolev

variable (hab : ∀ i, a i < b i) (hT : 0 < T)

include hT

/-- A test of the space-time box vanishes at the time faces. -/
theorem boxTest_time_zero (φ : BoxTest (stLow a) (stUp b T)) {t : ℝ} (ht : t = 0 ∨ t = T)
    (x : Fin (n + 1) → ℝ) : φ.toFun (stJoin n (t, x)) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have hmem := φ.support_subset h
  have h0 := hmem 0 (mem_univ _)
  simp only [stJoin_apply, stLow, stUp, Fin.cons_zero, mem_Ioo] at h0
  rcases ht with rfl | rfl <;> linarith [h0.1, h0.2]

omit hT in
/-- A test of the space-time box vanishes on the lateral faces. -/
theorem boxTest_face_zero (φ : BoxTest (stLow a) (stUp b T)) (j : Fin (n + 1)) {c : ℝ}
    (hc : c ∉ Ioo (a j) (b j)) (t : ℝ) (x : Fin (n + 1) → ℝ) (hx : x j = c) :
    φ.toFun (stJoin n (t, x)) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have hmem := φ.support_subset h
  have h0 := hmem j.succ (mem_univ _)
  simp only [stJoin_apply, stLow, stUp, Fin.cons_succ, mem_Ioo, hx] at h0
  exact hc h0

omit hT in
theorem fderiv_stJoin_pderiv (φ : BoxTest (stLow a) (stUp b T)) (i : Fin (n + 2))
    (y : Fin (n + 2) → ℝ) :
    fderiv ℝ (fun w => φ.toFun (stJoin n w)) (stSplit n y)
      (Fin.cases (motive := fun _ => ℝ × (Fin (n + 1) → ℝ)) ((1 : ℝ), (0 : Fin (n + 1) → ℝ))
        (fun j => ((0 : ℝ), (Pi.single j 1 : Fin (n + 1) → ℝ))) i) = φ.pderiv i y := by
  rw [fderiv_comp_stJoin (φ.smooth.of_le (by simp)), stJoin_stSplit, stJoin_dir]
  rfl

omit hT in
theorem contDiff_boxTest_comp (φ : BoxTest (stLow a) (stUp b T)) :
    ContDiff ℝ 1 (fun w : ℝ × (Fin (n + 1) → ℝ) => φ.toFun (stJoin n w)) :=
  (φ.smooth.of_le (by simp)).comp (stJoin n).contDiff

/-- The time weak derivative on the space-time box. -/
theorem stWeak_time (v : C1Cyl a b T) (φ : BoxTest (stLow a) (stUp b T)) :
    ∫ y, stDer v 0 y * φ.toFun y ∂(AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) =
      -∫ y, stFun v y * φ.pderiv 0 y ∂(AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) := by
  have hmp := stSplit_measurePreserving (a := a) (b := b) (T := T)
  have hφ1 := contDiff_boxTest_comp (a := a) (b := b) (T := T) φ
  set φt : SpaceTime (n + 1) → ℝ := fun z => φ.toFun (stJoin n z) with hφt
  have e1 : ∫ y, stDer v 0 y * φ.toFun y ∂(AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) =
      ∫ z, v.dt z * φt z ∂(cylMeasure a b T) := by
    have := hmp.integral_comp' (fun z => v.dt z * φt z)
    simpa [stDer, hφt, stJoin_stSplit] using this
  have e2 : ∫ y, stFun v y * φ.pderiv 0 y ∂(AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) =
      ∫ z, v.val z * fderiv ℝ φt z (1, 0) ∂(cylMeasure a b T) := by
    have := hmp.integral_comp' (fun z => v.val z * fderiv ℝ φt z (1, 0))
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h := fderiv_stJoin_pderiv (a := a) (b := b) (T := T) φ 0 y
    simp only [Fin.cases_zero] at h
    simp only [stFun]
    exact congrArg (fun t => v.val (stSplit n y) * t) h.symm
  rw [e1, e2]
  have hdφ : Continuous fun z : SpaceTime (n + 1) => fderiv ℝ φt z (1, 0) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hibp := v.time_ibp_general hT hφ1.continuous hdφ (fun t x => by
    have h := (hφ1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact h)
  have hz1 : ∫ x, v.val (T, x) * φt (T, x) ∂(boxMeasure a b) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    simp [hφt, boxTest_time_zero hT φ (Or.inr rfl) x]
  have hz0 : ∫ x, v.val (0, x) * φt (0, x) ∂(boxMeasure a b) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    simp [hφt, boxTest_time_zero hT φ (Or.inl rfl) x]
  rw [hz1, hz0] at hibp
  linarith

/-- The space weak derivatives on the space-time box. -/
theorem stWeak_space (hab : ∀ i, a i < b i) (v : C1Cyl a b T) (j : Fin (n + 1))
    (φ : BoxTest (stLow a) (stUp b T)) :
    ∫ y, stDer v j.succ y * φ.toFun y ∂(AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) =
      -∫ y, stFun v y * φ.pderiv j.succ y
        ∂(AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) := by
  have hmp := stSplit_measurePreserving (a := a) (b := b) (T := T)
  have hφ1 := contDiff_boxTest_comp (a := a) (b := b) (T := T) φ
  set φt : SpaceTime (n + 1) → ℝ := fun z => φ.toFun (stJoin n z) with hφt
  have e1 : ∫ y, stDer v j.succ y * φ.toFun y
      ∂(AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) =
      ∫ z, v.grad z j * φt z ∂(cylMeasure a b T) := by
    have := hmp.integral_comp' (fun z => v.grad z j * φt z)
    simpa [stDer, hφt, stJoin_stSplit] using this
  have e2 : ∫ y, stFun v y * φ.pderiv j.succ y
      ∂(AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) =
      ∫ z, v.val z * fderiv ℝ φt z (0, Pi.single j 1) ∂(cylMeasure a b T) := by
    have := hmp.integral_comp' (fun z => v.val z * fderiv ℝ φt z (0, Pi.single j 1))
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h := fderiv_stJoin_pderiv (a := a) (b := b) (T := T) φ j.succ y
    simp only [Fin.cases_succ] at h
    simp only [stFun]
    exact congrArg (fun t => v.val (stSplit n y) * t) h.symm
  rw [e1, e2]
  have hdφ : Continuous fun z : SpaceTime (n + 1) => fderiv ℝ φt z (0, Pi.single j 1) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgs := v.green_space hab hT hφ1 j
  have hface : ∀ upper : Bool, ∫ z, v.val z * φt z ∂(lateralFaceMeasure a b T j upper) = 0 := by
    intro upper
    refine integral_eq_zero_of_ae ?_
    have hae : ∀ᵐ z ∂(lateralFaceMeasure a b T j upper),
        z.2 j = (if upper then b j else a j) := by
      unfold lateralFaceMeasure
      exact Measure.quasiMeasurePreserving_snd.ae
        ((AnalysisBase.Domains.faceMeasure_ae_mem a b j _).mono fun x hx => hx.1)
    filter_upwards [hae] with z hz
    have hc : (if upper then b j else a j) ∉ Ioo (a j) (b j) := by
      cases upper
      · simp
      · simp
    simp [hφt, boxTest_face_zero φ j hc z.1 z.2 hz]
  rw [hface true, hface false, sub_zero] at hgs
  have hA : Integrable (fun z => v.val z * fderiv ℝ φt z (0, Pi.single j 1)) (cylMeasure a b T) :=
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      (v.continuousOn_val_Icc.mul hdφ.continuousOn)
  have hB : Integrable (fun z => v.grad z j * φt z) (cylMeasure a b T) :=
    AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
      ((v.continuousOn_grad_Icc j).mul hφ1.continuous.continuousOn)
  rw [integral_add hA hB] at hgs
  linarith

end WeakDeriv

section Embed

open AnalysisBase.Sobolev.BoxSobolev

variable (hab : ∀ i, a i < b i) (hT : 0 < T)

include hab hT

/-- The `L¹` integrability of the pieces on the space-time box. -/
theorem stDer_integrable (v : C1Cyl a b T) (i : Fin (n + 2)) :
    Integrable (stDer v i) (AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) := by
  have hmp := stSplit_measurePreserving (a := a) (b := b) (T := T)
  have hemb := (stSplit n).measurableEmbedding
  have hBV := (v.isAnisoBV hab hT).toHasBoxBV
  refine Fin.cases ?_ (fun j => ?_) i
  · have : Integrable v.dt (cylMeasure a b T) :=
      AnalysisBase.BoundedVariation.boxBV_integrable_cylinder_of_continuousOn a b T
        v.continuousOn_dt_Icc
    have h := (hmp.integrable_comp_emb hemb).2 this
    exact h.congr (Eventually.of_forall fun y => by simp [stDer])
  · have h := (hmp.integrable_comp_emb hemb).2 (hBV.integrable_g j)
    exact h.congr (Eventually.of_forall fun y => by simp [stDer])

theorem stFun_integrable (v : C1Cyl a b T) :
    Integrable (stFun v) (AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) := by
  have hmp := stSplit_measurePreserving (a := a) (b := b) (T := T)
  exact (hmp.integrable_comp_emb (stSplit n).measurableEmbedding).2
    (v.isAnisoBV hab hT).toHasBoxBV.integrable_u

theorem stDer_weak (v : C1Cyl a b T) (i : Fin (n + 2)) :
    HasBoxWeakDeriv (stLow a) (stUp b T) i (stFun v) (stDer v i) := by
  refine ⟨stFun_integrable hab hT v, stDer_integrable hab hT v i, fun φ => ?_⟩
  induction i using Fin.cases with
  | zero => exact stWeak_time hT v φ
  | succ j => exact stWeak_space hT hab v j φ

/-- **A `C¹` pair is an element of `W^{1,1}` of the space-time box.** -/
theorem exists_stElem (v : C1Cyl a b T) :
    ∃ u : BoxW1p (stLow a) (stUp b T) 1,
      (value u =ᵐ[AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)] stFun v) ∧
      ∀ i, gradient i u =ᵐ[AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)] stDer v i := by
  have h1 := memLp_one_iff_integrable.2 (stFun_integrable hab hT v)
  have h2 := fun i => memLp_one_iff_integrable.2 (stDer_integrable hab hT v i)
  exact ⟨ofWeakGradient (stFun v) (stDer v) h1 h2 (stDer_weak hab hT v),
    value_ofWeakGradient h1 h2 _, gradient_ofWeakGradient h1 h2 _⟩

omit hab hT in
/-- The critical exponent `1* = (n+2)/(n+1)` of the space-time box, as an extended exponent. -/
theorem sobolevExp_eq (n : ℕ) :
    ((n + 1 + 1 : ℕ) : ENNReal) * 1 / (((n + 1 + 1 : ℕ) : ENNReal) - 1) =
      ENNReal.ofReal (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
  have h1 : ((n + 1 + 1 : ℕ) : ENNReal) - 1 = ((n + 1 : ℕ) : ENNReal) := by
    push_cast
    exact ENNReal.add_sub_cancel_right ENNReal.one_ne_top
  rw [h1, mul_one, ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  · rw [show ((n : ℝ) + 2) = ((n + 1 + 1 : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
  · rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]

/-- **Sobolev embedding for `C¹` pairs** (1977–1982): `‖v‖_{L^{1*}(Q_T)} ≤ C_S ‖v‖_{W^{1,1}(Q_T)}`
with `1* = (n+2)/(n+1)`, the norm being `max` of the `L¹` norms of `v`, `v_t`, `∂ᵢv` (here bounded
by their sum). -/
theorem smooth_sobolev : ∃ CS : ℝ, 0 < CS ∧ ∀ v : C1Cyl a b T,
    eLpNorm v.val (ENNReal.ofReal (((n : ℝ) + 2) / ((n : ℝ) + 1))) (cylMeasure a b T) ≤
      ENNReal.ofReal CS * ENNReal.ofReal ((∫ z, |v.val z| ∂(cylMeasure a b T)) +
        (∫ z, |v.dt z| ∂(cylMeasure a b T)) +
        ∑ j : Fin (n + 1), ∫ z, |v.grad z j| ∂(cylMeasure a b T)) := by
  have hlt : ∀ i, stLow a i < stUp b T i := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [stLow, stUp] using hT
    · simpa [stLow, stUp] using hab j
  have hr : (1 : ENNReal) < ((n + 1 + 1 : ℕ) : ENNReal) := by
    exact_mod_cast (by omega : 1 < n + 1 + 1)
  have hq1 : (1 : ENNReal) ≤ ENNReal.ofReal (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    refine ENNReal.one_le_ofReal.2 ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨C, hC, hEmb⟩ := boxW1p_embedding_subcritical (a := stLow a) (b := stUp b T)
    (n := n + 1) hlt (r := 1) (q := ENNReal.ofReal (((n : ℝ) + 2) / ((n : ℝ) + 1))) hr hq1
    (by rw [sobolevExp_eq])
  refine ⟨C, hC, fun v => ?_⟩
  have hmp := stSplit_measurePreserving (a := a) (b := b) (T := T)
  obtain ⟨u, hu1, hu2⟩ := exists_stElem hab hT v
  have hBV := (v.isAnisoBV hab hT).toHasBoxBV
  set ρ : ℝ := (∫ z, |v.val z| ∂(cylMeasure a b T)) + (∫ z, |v.dt z| ∂(cylMeasure a b T)) +
    ∑ j : Fin (n + 1), ∫ z, |v.grad z j| ∂(cylMeasure a b T) with hρ
  have hI0 : 0 ≤ ∫ z, |v.val z| ∂(cylMeasure a b T) := integral_nonneg fun _ => abs_nonneg _
  have hI1 : 0 ≤ ∫ z, |v.dt z| ∂(cylMeasure a b T) := integral_nonneg fun _ => abs_nonneg _
  have hI2 : ∀ j : Fin (n + 1), 0 ≤ ∫ z, |v.grad z j| ∂(cylMeasure a b T) := fun j =>
    integral_nonneg fun _ => abs_nonneg _
  have hS0 : 0 ≤ ∑ j : Fin (n + 1), ∫ z, |v.grad z j| ∂(cylMeasure a b T) :=
    Finset.sum_nonneg fun j _ => hI2 j
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  -- `‖u‖ ≤ ρ`
  have hnorm1 : ∀ (F : Lp ℝ 1 (AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)))
      (g : (Fin (n + 2) → ℝ) → ℝ),
      F =ᵐ[AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)] g →
      ‖F‖ = ∫ y, |g y| ∂(AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) :=
    fun F g hF => by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae (hF.mono fun y hy => by simp [hy])
  have hnu : ‖u‖ ≤ ρ := by
    rw [norm_boxW1p_le_iff u hρ0]
    refine ⟨?_, fun i => ?_⟩
    · rw [hnorm1 _ _ hu1]
      have := hmp.integral_comp' (fun z => |v.val z|)
      change ∫ y, |v.val (stSplit n y)| ∂(AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) ≤ ρ
      rw [this, hρ]; linarith
    · rw [hnorm1 _ _ (hu2 i)]
      refine Fin.cases ?_ (fun j => ?_) i
      · have := hmp.integral_comp' (fun z => |v.dt z|)
        simp only [stDer, Fin.cases_zero]
        rw [this, hρ]; linarith
      · have := hmp.integral_comp' (fun z => |v.grad z j|)
        simp only [stDer, Fin.cases_succ]
        rw [this, hρ]
        have := Finset.single_le_sum (f := fun j : Fin (n + 1) => ∫ z, |v.grad z j|
          ∂(cylMeasure a b T)) (fun j _ => hI2 j) (Finset.mem_univ j)
        linarith
  -- the embedding
  obtain ⟨-, hbd⟩ := hEmb u
  have hLp : eLpNorm v.val (ENNReal.ofReal (((n : ℝ) + 2) / ((n : ℝ) + 1))) (cylMeasure a b T) =
      eLpNorm (⇑(value u)) (ENNReal.ofReal (((n : ℝ) + 2) / ((n : ℝ) + 1)))
        (AnalysisBase.Domains.boxMeasure (stLow a) (stUp b T)) := by
    rw [eLpNorm_congr_ae hu1]
    exact (eLpNorm_comp_measurePreserving v.measurable_val.aestronglyMeasurable hmp).symm
  rw [hLp]
  refine hbd.trans ?_
  gcongr

end Embed

end Sobolev

end GomesRicciardiChallenge
end
