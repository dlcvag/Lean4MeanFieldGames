/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryExtension

/-!
# The folded gradient is the weak gradient of the extension (packet P6, `gap:BV-reflection`)

Record: `docs/proposals/GR-RECOVERY-1.md`. Every definition is new and
internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28).

"The spatial reflection preserves weak differentiability" (paper 2387): the extended pair
`(v̄, ḡ)` of `recovery_extension` satisfies, for every smooth test `ψ` with compact support whose
space slices lie in the open expanded box `U`,
`∫_{(0,T+δ) × U} (v̄ ∂ᵢψ + ḡᵢ ψ) = 0`. This is what lets P7 differentiate the mollification:
`∇(v̄ * η) = ḡ * η`.

* `foldTestST ψ i`: the folded test `(t,y) ↦ ∑ₛ σᵢˢ ψ(t, Φₛ y)`: smooth, with
  `∂ᵢ (foldTestST ψ i) = ∑ₛ (∂ᵢψ)(t, Φₛ y)` (`fderiv_foldTestST`), and vanishing on the faces
  `yᵢ = aᵢ`, `yᵢ = bᵢ` (`foldTestST_eq_zero`, the cancellation of the two reflected copies at an
  interface, with `ψ = 0` on the outer faces of `U`).
* `fold_weak_cells`: the integral over `(0,T') × U` of `v̄ ∂ᵢψ + ḡᵢ ψ` is the integral over
  `(0,T') × Ω` of `w ∂ᵢ(foldTestST ψ i) + hᵢ foldTestST ψ i` (cell sum, `3^N` cells).
* The vanishing of the latter for the glued pair is the Green identity in space, for a test
  vanishing
  on the faces `xᵢ = aᵢ, bᵢ` (so the lateral traces drop out): on `(0,T)` from the BV structure of
  `v` (`IsAnisoBV.green_space`), and on the strip from the fundamental theorem of calculus in `xᵢ`
  for `u_T ∈ C¹(Ω̄)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff
open AnalysisBase.Domains (boxFold boxFoldSign boxCellMap boxCellSign expandedBox)
open AnalysisBase.Sobolev.BoxFoldSobolev (foldedTest contDiff_boxCellMap contDiff_foldedTest
  fderiv_foldedTest_single foldedTest_eq_zero)

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N}

/-- The folded test `(t,y) ↦ ∑ₛ σᵢˢ ψ(t, Φₛ y)`. -/
def foldTestST (a b : Point N) (ψ : SpaceTime N → ℝ) (i : Fin N) (z : SpaceTime N) : ℝ :=
  foldedTest a b (fun y => ψ (z.1, y)) i z.2

theorem contDiff_slice {ψ : SpaceTime N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : Point N => ψ (t, y)) :=
  hψ.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_foldTestST {ψ : SpaceTime N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin N) :
    ContDiff ℝ ∞ (foldTestST a b ψ i) := by
  unfold foldTestST foldedTest
  exact ContDiff.sum fun s _ => contDiff_const.mul
    (hψ.comp (contDiff_fst.prodMk ((contDiff_boxCellMap s).comp contDiff_snd)))

/-- The derivative of a slice is the derivative of the function in the space directions. -/
theorem fderiv_slice {F : SpaceTime N → ℝ} {z : SpaceTime N} (hF : DifferentiableAt ℝ F z)
    (v : Point N) : fderiv ℝ (fun y : Point N => F (z.1, y)) z.2 v = fderiv ℝ F z (0, v) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) (E := Point N) z.1 z.2).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) z.2)
  have hF' : DifferentiableAt ℝ F (z.1, z.2) := hF
  have := hF'.hasFDerivAt.comp z.2 h
  have e : fderiv ℝ (fun y : Point N => F (z.1, y)) z.2 = _ := this.fderiv
  rw [e]
  simp

/-- **The derivative of the folded test**: `∂ᵢ (foldTestST ψ i) = ∑ₛ (∂ᵢψ)(t, Φₛ y)`. -/
theorem fderiv_foldTestST {ψ : SpaceTime N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin N)
    (z : SpaceTime N) :
    fderiv ℝ (foldTestST a b ψ i) z (0, Pi.single i 1) =
      ∑ s : Fin N → SignType, fderiv ℝ ψ (z.1, boxCellMap a b s z.2) (0, Pi.single i 1) := by
  have hd : DifferentiableAt ℝ (foldTestST a b ψ i) z :=
    (contDiff_foldTestST hψ i).differentiable (by simp) z
  rw [← fderiv_slice hd]
  have e : (fun y : Point N => foldTestST a b ψ i (z.1, y)) =
      foldedTest a b (fun y => ψ (z.1, y)) i := rfl
  rw [e, fderiv_foldedTest_single (contDiff_slice hψ z.1)]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact fderiv_slice (z := (z.1, boxCellMap a b s z.2)) (hψ.differentiable (by simp) _) _

/-- **The folded test vanishes on the faces `yᵢ = aᵢ`, `yᵢ = bᵢ`**, if the slices of `ψ` have
compact support in the open expanded box. -/
theorem foldTestST_eq_zero (hab : ∀ i, a i < b i) {ψ : SpaceTime N → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : ∀ z ∈ tsupport ψ, z.2 ∈ boxOpen (expLo a b) (expHi a b))
    (i : Fin N) {z : SpaceTime N} (hz : z.2 i = a i ∨ z.2 i = b i) :
    foldTestST a b ψ i z = 0 := by
  have hab' : a ≤ b := fun k => (hab k).le
  have hsub : tsupport (fun y : Point N => ψ (z.1, y)) ⊆
      (fun y : Point N => ((z.1, y) : SpaceTime N)) ⁻¹' tsupport ψ := by
    have hcont : Continuous fun y : Point N => ((z.1, y) : SpaceTime N) :=
      continuous_const.prodMk continuous_id
    have h1 : Function.support (fun y : Point N => ψ (z.1, y)) ⊆
        (fun y : Point N => ((z.1, y) : SpaceTime N)) ⁻¹' Function.support ψ := fun y hy => hy
    refine (closure_mono h1).trans ?_
    refine (hcont.closure_preimage_subset _).trans ?_
    exact fun y hy => hy
  have hcs : HasCompactSupport (fun y : Point N => ψ (z.1, y)) := by
    refine IsCompact.of_isClosed_subset (hc.image continuous_snd) (isClosed_tsupport _) ?_
    intro y hy
    exact ⟨(z.1, y), hsub hy, rfl⟩
  let φ : AnalysisBase.Sobolev.BoxSobolev.BoxTest (fun k => 2 * a k - b k)
      (fun k => 2 * b k - a k) :=
    ⟨fun y => ψ (z.1, y), contDiff_slice hψ _, hcs, fun y hy => hs _ (hsub hy)⟩
  exact foldedTest_eq_zero (φ := φ) hab' i hz

/-! ### The cell sum -/

theorem integrable_mul_continuous {T' : ℝ} {f : SpaceTime N → ℝ}
    (hf : Integrable f (cylMeasure a b T')) {D : SpaceTime N → ℝ} (hD : Continuous D) :
    Integrable (fun z => f z * D z) (cylMeasure a b T') := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) T' ×ˢ Icc a b)).exists_bound_of_continuousOn hD.continuousOn
  refine hf.mul_bdd (c := C) hD.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T')] with z hz
  exact hC z (cylinder_subset_Icc_prod a b T' hz)

/-- **The cell sum for the weak gradient**: for the folded pair `(w ∘ fold, σ · h ∘ fold)`,
`∫_{(0,T') × U} (w̄ ∂ᵢψ + h̄ᵢ ψ) = ∫_{(0,T') × Ω} (w ∂ᵢF + hᵢ F)` with `F = foldTestST ψ i`. -/
theorem fold_weak_cells (hab : ∀ i, a i < b i) {T' : ℝ} {w : SpaceTime N → ℝ}
    {h : SpaceTime N → Point N} (i : Fin N) (hw : Integrable w (cylMeasure a b T'))
    (hh : Integrable (fun z => h z i) (cylMeasure a b T')) {ψ : SpaceTime N → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) :
    ∫ z, (foldFun a b w z * fderiv ℝ ψ z (0, Pi.single i 1) + foldGrad a b h z i * ψ z)
        ∂(cylMeasure (expLo a b) (expHi a b) T') =
      ∫ z, (w z * fderiv ℝ (foldTestST a b ψ i) z (0, Pi.single i 1)
        + h z i * foldTestST a b ψ i z) ∂(cylMeasure a b T') := by
  classical
  have hab' : a ≤ b := fun k => (hab k).le
  set μ : Measure ℝ := volume.restrict (Ioo 0 T') with hμ
  have hcylU : cylMeasure (expLo a b) (expHi a b) T' =
      μ.prod (volume.restrict (expandedBox a b)) := cylMeasure_eq_timeProd _ _ _
  have hcyl : cylMeasure a b T' = μ.prod (boxMeasure a b) := cylMeasure_eq_timeProd _ _ _
  have hae : ∀ᵐ z ∂(cylMeasure a b T'), z.2 ∈ boxOpen a b := by
    rw [hcyl]; exact AnalysisBase.Domains.ae_prod_snd_mem_boxOpen μ
  have hDc : Continuous fun z : SpaceTime N => fderiv ℝ ψ z (0, Pi.single i 1) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcellD : ∀ s : Fin N → SignType, Continuous fun z : SpaceTime N =>
      fderiv ℝ ψ (z.1, boxCellMap a b s z.2) (0, Pi.single i 1) := fun s =>
    hDc.comp (continuous_fst.prodMk ((contDiff_boxCellMap s).continuous.comp continuous_snd))
  have hcellψ : ∀ s : Fin N → SignType, Continuous fun z : SpaceTime N =>
      ψ (z.1, boxCellMap a b s z.2) := fun s =>
    hψ.continuous.comp (continuous_fst.prodMk ((contDiff_boxCellMap s).continuous.comp
      continuous_snd))
  let cell : (Fin N → SignType) → SpaceTime N → ℝ := fun s z =>
    w z * fderiv ℝ ψ (z.1, boxCellMap a b s z.2) (0, Pi.single i 1) +
      boxCellSign s i * (h z i * ψ (z.1, boxCellMap a b s z.2))
  have hcellint : ∀ s, Integrable (cell s) (cylMeasure a b T') := fun s =>
    (integrable_mul_continuous hw (hcellD s)).add
      ((integrable_mul_continuous hh (hcellψ s)).const_mul (boxCellSign s i))
  -- the integrand on `U` along a cell
  have hpt : ∀ s : Fin N → SignType, ∀ᵐ z ∂(cylMeasure a b T'),
      foldFun a b w (z.1, boxCellMap a b s z.2) *
          fderiv ℝ ψ (z.1, boxCellMap a b s z.2) (0, Pi.single i 1) +
        foldGrad a b h (z.1, boxCellMap a b s z.2) i * ψ (z.1, boxCellMap a b s z.2) =
      cell s z := fun s => by
    filter_upwards [hae] with z hz
    have h1 := AnalysisBase.Domains.boxCellMap_comp_boxFold hab' s
      (AnalysisBase.Domains.boxOpen_subset_Icc a b hz)
    have h2 := AnalysisBase.Domains.boxFoldSign_eq_boxCellSign hab'
      (AnalysisBase.Domains.boxCellMap_mem_boxCell (s := s) hz)
    simp only [cell, foldFun, foldGrad, h1, h2]
    ring
  have hI : Integrable (fun z => foldFun a b w z * fderiv ℝ ψ z (0, Pi.single i 1) +
      foldGrad a b h z i * ψ z) (cylMeasure (expLo a b) (expHi a b) T') := by
    rw [hcylU, AnalysisBase.Domains.integrable_prod_expandedBox_iff hab' μ]
    intro s
    have h' := (hcellint s).congr (by filter_upwards [hpt s] with z hz; exact hz.symm)
    rw [hcyl] at h'
    exact h'
  have hS : ∫ z, (foldFun a b w z * fderiv ℝ ψ z (0, Pi.single i 1) + foldGrad a b h z i * ψ z)
        ∂(cylMeasure (expLo a b) (expHi a b) T') =
      ∑ s : Fin N → SignType, ∫ z, (foldFun a b w (z.1, boxCellMap a b s z.2) *
          fderiv ℝ ψ (z.1, boxCellMap a b s z.2) (0, Pi.single i 1) +
        foldGrad a b h (z.1, boxCellMap a b s z.2) i * ψ (z.1, boxCellMap a b s z.2))
          ∂(cylMeasure a b T') := by
    rw [hcylU] at hI ⊢
    rw [hcyl]
    exact AnalysisBase.Domains.integral_prod_expandedBox_eq_sum hab' μ hI
  rw [hS, Finset.sum_congr rfl fun s _ => integral_congr_ae (hpt s),
    ← integral_finsetSum _ fun s _ => hcellint s]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [cell]
  rw [fderiv_foldTestST hψ i z, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold foldTestST foldedTest
  beta_reduce
  rw [add_right_inj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-! ### The Green identity in space on the strip, for a test vanishing on the faces -/

/-- The lateral face measures live on the faces. -/
theorem ae_boxLateralFace_coord (a b : Point N) (T : ℝ) (i : Fin N) (upper : Bool) :
    ∀ᵐ z ∂(AnalysisBase.Domains.boxLateralFaceMeasure a b T i upper),
      z.2 i = if upper then b i else a i := by
  unfold AnalysisBase.Domains.boxLateralFaceMeasure
  have hm : MeasurableSet {z : SpaceTime N | z.2 i = if upper then b i else a i} :=
    (measurableSet_singleton (if upper then b i else a i)).preimage
      ((measurable_pi_apply i).comp measurable_snd)
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hm).2 ?_
  filter_upwards with t
  exact (AnalysisBase.Domains.faceMeasure_ae_mem a b i _).mono fun x hx => hx.1

section Strip

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C : ℝ}

/-- The integrand `(u_T + λ(T-s)) ∂ᵢF + ∂ᵢu_T F` of the Green identity on the strip is
integrable. -/
theorem strip_green_integrable (hp : Hypothesis a b T H Hp f m0 j uT q r C) {δ lam : ℝ}
    {F : SpaceTime (n + 1) → ℝ} (hF : ContDiff ℝ 1 F) (i : Fin (n + 1)) :
    Integrable (fun z : SpaceTime (n + 1) => (uT z.2 + lam * (T - z.1)) *
      fderiv ℝ F z (0, Pi.single i 1) + gradField uT z.2 i * F z) (stripMeasure a b T δ) := by
  have huT := uT_integrable hp
  obtain ⟨M, hM⟩ := uT_gradient_bound hp
  have hDF : Continuous fun z : SpaceTime (n + 1) => fderiv ℝ F z (0, Pi.single i 1) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨CD, hCD⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc T (T + δ) ×ˢ Icc a b)).exists_bound_of_continuousOn hDF.continuousOn
  obtain ⟨CF, hCF⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc T (T + δ) ×ˢ Icc a b)).exists_bound_of_continuousOn hF.continuous.continuousOn
  have hK : ∀ᵐ z ∂(stripMeasure a b T δ), z ∈ Icc T (T + δ) ×ˢ Icc a b := by
    filter_upwards [ae_mem_strip a b T δ] with z hz
    exact ⟨⟨hz.1.1, hz.1.2.le⟩, AnalysisBase.Domains.boxOpen_subset_Icc a b hz.2⟩
  have h1 : Integrable (fun z : SpaceTime (n + 1) => uT z.2) (stripMeasure a b T δ) :=
    huT.comp_snd _
  have h2 : Integrable (fun z : SpaceTime (n + 1) => lam * (T - z.1)) (stripMeasure a b T δ) := by
    refine Integrable.mono' (integrable_const (|lam| * |δ|)) ?_ ?_
    · exact (continuous_const.mul (continuous_const.sub continuous_fst)).aestronglyMeasurable
    · filter_upwards [ae_mem_strip a b T δ] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg lam)
      rw [abs_le]
      constructor <;> linarith [hz.1.1, hz.1.2, neg_abs_le δ, le_abs_self δ]
  refine ((h1.add h2).mul_bdd (c := CD) hDF.aestronglyMeasurable
    (by filter_upwards [hK] with z hz; exact hCD z hz)).add ?_
  have hm : AEStronglyMeasurable (fun y : Point (n + 1) => gradField uT y i) (boxMeasure a b) :=
    (uT_gradient_continuousOn hp i).aestronglyMeasurable
      (AnalysisBase.Domains.measurableSet_boxOpen a b)
  have hm' : AEStronglyMeasurable (fun z : SpaceTime (n + 1) => gradField uT z.2 i)
      (stripMeasure a b T δ) :=
    hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine (Integrable.mono' (integrable_const M) hm' (by
    filter_upwards [ae_mem_strip a b T δ] with z hz
    rw [Real.norm_eq_abs]; exact hM _ hz.2 i)).mul_bdd (c := CF)
    hF.continuous.aestronglyMeasurable
    (by filter_upwards [hK] with z hz; exact hCF z hz)

/-- **The Green identity in space on the strip**, for a `C¹` function `F` vanishing on the faces
`xᵢ = aᵢ`, `xᵢ = bᵢ`: `∬_{strip} ((u_T + λ(T-s)) ∂ᵢF + ∂ᵢu_T F) = 0`, by the fundamental theorem of
calculus in `xᵢ` for `(u_T + λ(T-s)) F(s, ·) ∈ C¹(Ω̄)` on each slice. -/
theorem strip_green_zero (hp : Hypothesis a b T H Hp f m0 j uT q r C) {δ lam : ℝ}
    {F : SpaceTime (n + 1) → ℝ} (hF : ContDiff ℝ 1 F) (i : Fin (n + 1))
    (hF0 : ∀ z : SpaceTime (n + 1), z.2 i = a i ∨ z.2 i = b i → F z = 0) :
    ∫ z, ((uT z.2 + lam * (T - z.1)) * fderiv ℝ F z (0, Pi.single i 1) +
        gradField uT z.2 i * F z) ∂(stripMeasure a b T δ) = 0 := by
  have hab := hp.box_nondeg
  have hle : a ≤ b := fun k => (hab k).le
  have hint := strip_green_integrable (lam := lam) (δ := δ) hp hF i
  unfold stripMeasure at hint ⊢
  rw [integral_prod _ hint]
  have hUD : UniqueDiffOn ℝ (boxClosed a b) := uniqueDiffOn_boxClosed hab
  set D : Point (n + 1) → (Point (n + 1) →L[ℝ] ℝ) := fderivWithin ℝ uT (boxClosed a b) with hD
  have hDc : ContinuousOn D (boxClosed a b) := hp.uT_c1.continuousOn_fderivWithin hUD le_rfl
  have hcu : ContinuousOn uT (Icc a b) := by
    have := hp.uT_c1.continuousOn; rwa [boxClosed_eq_Icc] at this
  have hDc' : ContinuousOn (fun y => D y (Pi.single i 1)) (Icc a b) := by
    have := hDc; rw [boxClosed_eq_Icc] at this
    exact this.clm_apply continuousOn_const
  have hgf : ∀ y ∈ boxOpen a b, gradField uT y i = D y (Pi.single i 1) := fun y hy => by
    have hnhB : boxClosed a b ∈ 𝓝 y :=
      mem_of_superset ((isOpen_boxOpen a b).mem_nhds hy) (boxOpen_subset a b)
    simp [gradField, hD, fderivWithin_of_mem_nhds hnhB]
  have hinner : ∀ s : ℝ, ∫ y, ((uT y + lam * (T - s)) * fderiv ℝ F (s, y) (0, Pi.single i 1) +
      gradField uT y i * F (s, y)) ∂(boxMeasure a b) = 0 := by
    intro s
    have e1 : ∫ y, ((uT y + lam * (T - s)) * fderiv ℝ F (s, y) (0, Pi.single i 1) +
        gradField uT y i * F (s, y)) ∂(boxMeasure a b) =
        ∫ y, ((uT y + lam * (T - s)) * fderiv ℝ F (s, y) (0, Pi.single i 1) +
          D y (Pi.single i 1) * F (s, y)) ∂(boxMeasure a b) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (AnalysisBase.Domains.measurableSet_boxOpen a b)] with y hy
      rw [hgf y hy]
    rw [e1]
    refine (AnalysisBase.Domains.integral_boxMeasure_eq_Icc a b _).trans ?_
    have hFs : Continuous fun y : Point (n + 1) => F (s, y) :=
      hF.continuous.comp (continuous_const.prodMk continuous_id)
    have hDs : Continuous fun y : Point (n + 1) => fderiv ℝ F (s, y) (0, Pi.single i 1) :=
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
        (continuous_const.prodMk continuous_id)
    have hFc : ContinuousOn (fun y => (uT y + lam * (T - s)) * F (s, y)) (Icc a b) :=
      (hcu.add continuousOn_const).mul hFs.continuousOn
    have hDcont : ContinuousOn (fun y => (uT y + lam * (T - s)) *
        fderiv ℝ F (s, y) (0, Pi.single i 1) + D y (Pi.single i 1) * F (s, y)) (Icc a b) :=
      ((hcu.add continuousOn_const).mul hDs.continuousOn).add (hDc'.mul hFs.continuousOn)
    have hder : ∀ y ∈ pi univ (fun k => Ioo ((a ∘ i.succAbove) k) ((b ∘ i.succAbove) k)),
        ∀ s' ∈ Ioo (a i) (b i), HasDerivAt
          (fun s'' => (uT (i.insertNth s'' y) + lam * (T - s)) * F (s, i.insertNth s'' y))
          ((uT (i.insertNth s' y) + lam * (T - s)) *
              fderiv ℝ F (s, i.insertNth s' y) (0, Pi.single i 1) +
            D (i.insertNth s' y) (Pi.single i 1) * F (s, i.insertNth s' y)) s' := by
      intro y hy s' hs'
      have hx : (i.insertNth s' y : Point (n + 1)) ∈ boxOpen a b := insertNth_mem_boxOpen i hy hs'
      have hnhB : boxClosed a b ∈ 𝓝 (i.insertNth s' y : Point (n + 1)) :=
        mem_of_superset ((isOpen_boxOpen a b).mem_nhds hx) (boxOpen_subset a b)
      have hdiff : HasFDerivAt uT (D (i.insertNth s' y)) (i.insertNth s' y) :=
        ((hp.uT_c1.differentiableOn (by norm_num)) _
          (boxOpen_subset a b hx)).hasFDerivWithinAt.hasFDerivAt hnhB
      have hsnd : HasFDerivAt (fun z : SpaceTime (n + 1) => z.2)
          (ContinuousLinearMap.snd ℝ ℝ (Point (n + 1))) (s, i.insertNth s' y) :=
        hasFDerivAt_snd
      have hcomp : HasFDerivAt (fun z : SpaceTime (n + 1) => uT z.2)
          ((D (i.insertNth s' y)).comp (ContinuousLinearMap.snd ℝ ℝ (Point (n + 1))))
          (s, i.insertNth s' y) :=
        HasFDerivAt.comp (g := uT) (g' := D (i.insertNth s' y))
          (f := fun z : SpaceTime (n + 1) => z.2)
          (f' := ContinuousLinearMap.snd ℝ ℝ (Point (n + 1))) (s, i.insertNth s' y) hdiff hsnd
      have h1 : HasDerivAt (fun s'' => uT (i.insertNth s'' y))
          (D (i.insertNth s' y) (Pi.single i 1)) s' := by
        have := hasDerivAt_slice (t := s) i s' y hcomp
        simpa using this
      have h2 : HasDerivAt (fun s'' => F (s, i.insertNth s'' y))
          (fderiv ℝ F (s, i.insertNth s' y) (0, Pi.single i 1)) s' :=
        hasDerivAt_slice (t := s) i s' y
          (hF.differentiable one_ne_zero (s, i.insertNth s' y)).hasFDerivAt
      refine ((h1.add_const (lam * (T - s))).mul h2).congr_deriv ?_
      ring
    rw [AnalysisBase.Domains.integral_Icc_partial hle i (F := fun y => (uT y + lam * (T - s)) *
      F (s, y)) hFc hDcont hder]
    have hb : ∀ y : Fin n → ℝ, F (s, i.insertNth (b i) y) = 0 := fun y =>
      hF0 _ (Or.inr (by simp))
    have ha : ∀ y : Fin n → ℝ, F (s, i.insertNth (a i) y) = 0 := fun y =>
      hF0 _ (Or.inl (by simp))
    simp [hb, ha]
  simp [hinner]

end Strip

/-! ### The weak gradient of the extension -/

section Main

variable {H : Point N → Point N → ℝ} {Hp : Point N → Point N → Point N}
  {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ} {uT : Point N → ℝ}
  {q r C : ℝ} {T : ℝ}

/-- **The folded gradient is the weak spatial gradient of the extension** (`gap:BV-reflection`,
paper 2387: "the space reflection preserves weak differentiability"). For `(v, α) ∈ 𝒦`, `δ > 0`,
`λ ∈ ℝ`, and a smooth test `ψ` with compact support whose space slices lie in the open expanded box,
`∫_{(0,T+δ) × U} (v̄ ∂ᵢψ + ḡᵢ ψ) = 0`, with `v̄`, `ḡ` of `recovery_extension`. There is no
interface term: the folded test vanishes on the faces, so the lateral trace of `v` drops out
(`foldTestST_eq_zero`). -/
theorem extension_weak_gradient (hp : Hypothesis a b T H Hp f m0 j uT q r C) {d : RelaxedData N}
    (hd : d.IsAdmissible a b T H uT q r) {δ lam : ℝ} (hδ : 0 < δ) {ψ : SpaceTime N → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : ∀ z ∈ tsupport ψ, z.2 ∈ boxOpen (expLo a b) (expHi a b)) (i : Fin N) :
    ∫ z, (foldFun a b (glueFun T lam uT d.v) z * fderiv ℝ ψ z (0, Pi.single i 1) +
        foldGrad a b (glueGrad T uT d.g) z i * ψ z)
      ∂(cylMeasure (expLo a b) (expHi a b) (T + δ)) = 0 := by
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  have hv : Integrable d.v (cylMeasure a b T) := hd.bv.integrable_u
  have huT := uT_integrable hp
  have hvg : Integrable (glueFun T lam uT d.v) (cylMeasure a b (T + δ)) :=
    glueFun_integrable hT hδ.le huT hv
  have hgg : Integrable (fun z => glueGrad T uT d.g z i) (cylMeasure a b (T + δ)) :=
    (glueGrad_memLp hp hδ.le i (hd.grad_mem i)).integrable
      (ENNReal.one_le_ofReal.mpr (hp.r_gt.le))
  rw [fold_weak_cells hab i hvg hgg hψ]
  set F := foldTestST a b ψ i with hFdef
  have hF1 : ContDiff ℝ 1 F :=
    (contDiff_foldTestST hψ i).of_le (by exact_mod_cast le_top)
  have hF0 : ∀ z : SpaceTime N, z.2 i = a i ∨ z.2 i = b i → F z = 0 := fun z hz =>
    foldTestST_eq_zero hab hψ hc hs i hz
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero hp.dim_pos.ne'
  have hDF : Continuous fun z : SpaceTime (n + 1) => fderiv ℝ F z (0, Pi.single i 1) :=
    (hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [cylMeasure_add_strip hT hδ.le]
  have hI1 : Integrable (fun z => glueFun T lam uT d.v z * fderiv ℝ F z (0, Pi.single i 1) +
      glueGrad T uT d.g z i * F z) (cylMeasure a b T) := by
    refine ((integrable_mul_continuous hv hDF).add
      (integrable_mul_continuous (hd.bv.integrable_g i) hF1.continuous)).congr ?_
    filter_upwards [ae_lt_cyl a b T] with z hz
    simp [glueFun, glueGrad, hz]
  have hI2 : Integrable (fun z => glueFun T lam uT d.v z * fderiv ℝ F z (0, Pi.single i 1) +
      glueGrad T uT d.g z i * F z) (stripMeasure a b T δ) :=
    (strip_green_integrable (lam := lam) (δ := δ) hp hF1 i).congr (by
      filter_upwards [ae_mem_strip a b T δ] with z hz
      simp [glueFun, glueGrad, not_lt.2 hz.1.1])
  rw [integral_add_measure hI1 hI2]
  -- on `(0,T)`: the Green identity of the BV class; the lateral terms vanish
  have e1 : ∫ z, (glueFun T lam uT d.v z * fderiv ℝ F z (0, Pi.single i 1) +
        glueGrad T uT d.g z i * F z) ∂(cylMeasure a b T) =
      ∫ z, (d.v z * fderiv ℝ F z (0, Pi.single i 1) + d.g z i * F z) ∂(cylMeasure a b T) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_lt_cyl a b T] with z hz
    simp [glueFun, glueGrad, hz]
  have g1 := hd.bv.green_space ⟨F, hF1⟩ i
  have hfb : ∫ z, d.uLat z * F z ∂(lateralFaceMeasure a b T i true) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(ae_boxLateralFace_coord a b T i true :
      ∀ᵐ z ∂(lateralFaceMeasure a b T i true), _)] with z hz
    simp [hF0 z (Or.inr hz)]
  have hfa : ∫ z, d.uLat z * F z ∂(lateralFaceMeasure a b T i false) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(ae_boxLateralFace_coord a b T i false :
      ∀ᵐ z ∂(lateralFaceMeasure a b T i false), _)] with z hz
    simp [hF0 z (Or.inl hz)]
  have g1' : ∫ z, (d.v z * fderiv ℝ F z (0, Pi.single i 1) + d.g z i * F z)
      ∂(cylMeasure a b T) = 0 := by
    have := g1
    simp only [TestC1.spaceDeriv] at this
    rw [hfb, hfa] at this
    simpa using this
  -- on the strip: the fundamental theorem of calculus in `xᵢ`
  have e2 : ∫ z, (glueFun T lam uT d.v z * fderiv ℝ F z (0, Pi.single i 1) +
        glueGrad T uT d.g z i * F z) ∂(stripMeasure a b T δ) =
      ∫ z, ((uT z.2 + lam * (T - z.1)) * fderiv ℝ F z (0, Pi.single i 1) +
        gradField uT z.2 i * F z) ∂(stripMeasure a b T δ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_strip a b T δ] with z hz
    simp [glueFun, glueGrad, not_lt.2 hz.1.1]
  rw [e1, e2, g1', strip_green_zero hp hF1 i hF0, add_zero]

/-! ### Everything P7 uses, in one statement -/

/-- **The extended pair of `lem:regularization2`, step 1, as P7 uses it.** In the shifted time
`s = t + 2ε ∈ (0, T+δ)`, `δ = 4ε`, on the expanded box `U`, with `λ + H(y,∇u_T(y)) ≤ 0` on `Ω`:
`v̄ = foldFun a b (glueFun T λ u_T v)`, `ᾱ = foldFun a b (glueAlpha T α)`,
`ḡ = foldGrad a b (glueGrad T u_T g)`, `H̄ = foldHam a b H`, terminal datum
`(u_T - δλ) ∘ fold`. -/
structure RecoveryExtended (a b : Point N) (T δ lam : ℝ) (H : Point N → Point N → ℝ)
    (uT : Point N → ℝ) (q r : ℝ) (d : RelaxedData N) : Prop where
  /-- `eq:distrib`: the inequality for every nonnegative test (none has to vanish on `∂U`). -/
  hj : HJIneq (expLo a b) (expHi a b) (T + δ) (foldHam a b H)
    (foldFun a b (glueFun T lam uT d.v)) (foldFun a b (glueAlpha T d.α))
    (foldGrad a b (glueGrad T uT d.g)) (foldTerm a b (fun y => uT y - δ * lam))
  /-- `v̄ ∈ L¹`. -/
  integrable_v : Integrable (foldFun a b (glueFun T lam uT d.v))
    (cylMeasure (expLo a b) (expHi a b) (T + δ))
  /-- `ᾱ ∈ L^{q'}`. -/
  alpha_mem : MemLp (foldFun a b (glueAlpha T d.α)) (ENNReal.ofReal (conjExp q))
    (cylMeasure (expLo a b) (expHi a b) (T + δ))
  /-- `ḡᵢ ∈ L^r`. -/
  grad_mem : ∀ i, MemLp (fun z => foldGrad a b (glueGrad T uT d.g) z i) (ENNReal.ofReal r)
    (cylMeasure (expLo a b) (expHi a b) (T + δ))
  /-- On `Q_T` the extended pair is the original pair. -/
  agrees : ∀ z ∈ cylinder a b T, foldFun a b (glueFun T lam uT d.v) z = d.v z ∧
    foldFun a b (glueAlpha T d.α) z = d.α z ∧ foldGrad a b (glueGrad T uT d.g) z = d.g z
  /-- The norms: `∫ |v̄|^p = 3^N ∫ |glued v|^p`. -/
  norm_pow : ∀ p : ℝ, ∫ z, |foldFun a b (glueFun T lam uT d.v) z| ^ p
      ∂(cylMeasure (expLo a b) (expHi a b) (T + δ)) =
    (3 : ℝ) ^ N * ∫ z, |glueFun T lam uT d.v z| ^ p ∂(cylMeasure a b (T + δ))
  /-- `ḡ` is the weak spatial gradient of `v̄` on the open expanded box. -/
  weak_grad : ∀ ψ : SpaceTime N → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∀ z ∈ tsupport ψ, z.2 ∈ boxOpen (expLo a b) (expHi a b)) → ∀ i : Fin N,
    ∫ z, (foldFun a b (glueFun T lam uT d.v) z * fderiv ℝ ψ z (0, Pi.single i 1) +
        foldGrad a b (glueGrad T uT d.g) z i * ψ z)
      ∂(cylMeasure (expLo a b) (expHi a b) (T + δ)) = 0

/-- **Packet P6: the extension step of the recovery lemma, rectangular case.** -/
theorem recovery_step_one (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hHe : HypothesisEven a b H) {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0) :
    RecoveryExtended a b T δ lam H uT q r d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := recovery_extension hp hHe hd hδ hlam
  exact ⟨h1, h2, h3, h4, h5, h6, fun ψ hψ hc hs i => extension_weak_gradient hp hd hδ hψ hc hs i⟩

end Main

end GomesRicciardiChallenge

end
