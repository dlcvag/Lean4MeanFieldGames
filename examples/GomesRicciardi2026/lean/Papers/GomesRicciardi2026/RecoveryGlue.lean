/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryReflect
import Papers.GomesRicciardi2026.Instances

/-!
# The terminal gluing (packet P6, `est_L1` and `est_L3` of `lem:regularization`, 1433-1514)

Record: `docs/proposals/GR-RECOVERY-1.md`. Every definition is new and
internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28).

In the shifted time `s = t + 2ε` (the paper's `t ∈ [-2ε, T+2ε]` is `s ∈ [0, T+4ε]`) the extended
pair of the paper is the glued pair on `(0, T + δ)`, `δ = 4ε`:
`v̂ = v` for `s < T`, `v̂ = u_T(y) + λ (T - s)` for `s ≥ T` (the paper's
`u_T(y) + λ(T - 2ε - t)`); `α̂ = α` for `s < T` and `0` after; `ĝ = g` for `s < T` and `∇u_T`
after. (The paper writes `≤ T - 2ε` for the first piece; the slice `s = T` is a null set.)

* `glueFun`, `glueAlpha`, `glueGrad`: the glued pair.
* `strip_inequality`: **`est_L3`** (1500-1514): the strip contributes
  `∬_{T<s<T+δ} [(u_T + λ(T-s)) φ_s + H(y,∇u_T) φ] ≤ ∫ (u_T - δλ) φ(T+δ) - ∫ u_T φ(T)`,
  by the fundamental theorem of calculus in `s` and `λ + H(y,∇u_T(y)) ≤ 0` (`lambdachoice`, 1514).
* `glue_hjIneq`: **`est_L1` plus `est_L3`**: if `(v, α)` satisfies `HJIneq` on `(0,T)`
  with terminal datum `u_T`, then the glued pair satisfies `HJIneq` on `(0, T + δ)` with terminal
  datum `u_T - δλ`. The `-∫ u_T φ(T)` of the strip cancels the `+∫ u_T φ(T)` of the original
  inequality: this is the "sign of the jump at the gluing time" (it is where `v(T) ≤ u_T` enters,
  in the form it has inside `eq:distribution`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {H : Point N → Point N → ℝ} {uT : Point N → ℝ}

/-- The glued function: `v` for `s < T`, `u_T(y) + λ (T - s)` for `s ≥ T`. -/
def glueFun (T lam : ℝ) (uT : Point N → ℝ) (v : SpaceTime N → ℝ) : SpaceTime N → ℝ :=
  fun z => if z.1 < T then v z else uT z.2 + lam * (T - z.1)

/-- The glued source: `α` for `s < T`, `0` after. -/
def glueAlpha (T : ℝ) (α : SpaceTime N → ℝ) : SpaceTime N → ℝ :=
  fun z => if z.1 < T then α z else 0

/-- The glued gradient: `g` for `s < T`, `∇u_T` after. -/
def glueGrad (T : ℝ) (uT : Point N → ℝ) (g : SpaceTime N → Point N) : SpaceTime N → Point N :=
  fun z => if z.1 < T then g z else gradField uT z.2

/-- The integrand on the strip. -/
def stripIntegrand (H : Point N → Point N → ℝ) (uT : Point N → ℝ) (T lam : ℝ) (φ : TestTimeC1 N)
    (z : SpaceTime N) : ℝ :=
  (uT z.2 + lam * (T - z.1)) * φ.dt z + H z.2 (gradField uT z.2) * φ.toFun z

/-- **The inner computation of `est_L3`**: for fixed `y`, the time integral over the strip. -/
theorem strip_inner {T δ lam : ℝ} (hδ : 0 < δ) (φ : TestTimeC1 N) (hφ : ∀ z, 0 ≤ φ.toFun z)
    (y : Point N) (hy : lam + H y (gradField uT y) ≤ 0) :
    ∫ s in Ico T (T + δ), stripIntegrand H uT T lam φ (s, y) ≤
      (uT y - δ * lam) * φ.toFun (T + δ, y) - uT y * φ.toFun (T, y) := by
  have hle : T ≤ T + δ := by linarith
  set h : ℝ := H y (gradField uT y) with hh
  have hcont : Continuous fun s : ℝ => φ.toFun (s, y) :=
    φ.continuous.comp (Continuous.prodMk_left y)
  have hcont' : Continuous fun s : ℝ => φ.dt (s, y) :=
    φ.continuous_dt.comp (Continuous.prodMk_left y)
  have hderiv : ∀ s ∈ uIcc T (T + δ), HasDerivAt
      (fun s : ℝ => (uT y + lam * (T - s)) * φ.toFun (s, y))
      ((uT y + lam * (T - s)) * φ.dt (s, y) - lam * φ.toFun (s, y)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => uT y + lam * (T - s)) (-lam) s := by
      have := (((hasDerivAt_id s).const_sub T).const_mul lam).const_add (uT y)
      simpa using this
    have := h1.mul (φ.hasDerivAt s y)
    convert this using 1
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).mul
      hcont').sub (continuous_const.mul hcont)).intervalIntegrable T (T + δ))
  have hint1 : IntervalIntegrable (fun s : ℝ =>
      (uT y + lam * (T - s)) * φ.dt (s, y) - lam * φ.toFun (s, y)) volume T (T + δ) :=
    (((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).mul
      hcont').sub (continuous_const.mul hcont)).intervalIntegrable T (T + δ)
  have hint2 : IntervalIntegrable (fun s : ℝ => (lam + h) * φ.toFun (s, y)) volume T (T + δ) :=
    (continuous_const.mul hcont).intervalIntegrable T (T + δ)
  have hrw : ∫ s in Ico T (T + δ), stripIntegrand H uT T lam φ (s, y) =
      ∫ s in T..(T + δ), ((uT y + lam * (T - s)) * φ.dt (s, y) - lam * φ.toFun (s, y)
        + (lam + h) * φ.toFun (s, y)) := by
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
    simp only [stripIntegrand, hh]
    ring
  rw [hrw, intervalIntegral.integral_add hint1 hint2, hFTC, intervalIntegral.integral_const_mul]
  have hnn : 0 ≤ ∫ s in T..(T + δ), φ.toFun (s, y) :=
    intervalIntegral.integral_nonneg hle fun s _ => hφ _
  have : (lam + h) * ∫ s in T..(T + δ), φ.toFun (s, y) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hy hnn
  have e : (uT y + lam * (T - (T + δ))) * φ.toFun (T + δ, y) - (uT y + lam * (T - T)) *
      φ.toFun (T, y) = (uT y - δ * lam) * φ.toFun (T + δ, y) - uT y * φ.toFun (T, y) := by
    ring
  linarith

/-! ### The strip, and the glued pair -/

/-- Lebesgue measure on the strip `[T, T+δ) × Ω`. -/
abbrev stripMeasure (a b : Point N) (T δ : ℝ) : Measure (SpaceTime N) :=
  (volume.restrict (Ico T (T + δ))).prod (boxMeasure a b)

theorem stripMeasure_eq (a b : Point N) (T δ : ℝ) :
    stripMeasure a b T δ = volume.restrict (Ico T (T + δ) ×ˢ boxOpen a b) := by
  change (volume.restrict (Ico T (T + δ))).prod (volume.restrict (boxOpen a b)) = _
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- **`est_L3` for the strip** (1500-1514), with the integrability of its two terms. -/
theorem strip_inequality {T δ lam : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T)
    (huT : Integrable uT (boxMeasure a b))
    (hHm : AEStronglyMeasurable (fun y => H y (gradField uT y)) (boxMeasure a b))
    (hHb : ∃ B : ℝ, ∀ y ∈ boxOpen a b, |H y (gradField uT y)| ≤ B)
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0)
    (φ : TestTimeC1 N) (hφ : ∀ z, 0 ≤ φ.toFun z) :
    Integrable (fun z => (uT z.2 + lam * (T - z.1)) * φ.dt z) (stripMeasure a b T δ) ∧
    Integrable (fun z => H z.2 (gradField uT z.2) * φ.toFun z) (stripMeasure a b T δ) ∧
    ∫ z, stripIntegrand H uT T lam φ z ∂(stripMeasure a b T δ) ≤
      (∫ y, (uT y - δ * lam) * φ.toFun (T + δ, y) ∂(boxMeasure a b))
        - ∫ y, uT y * φ.toFun (T, y) ∂(boxMeasure a b) := by
  obtain ⟨B, hB⟩ := hHb
  obtain ⟨C, hC⟩ := φ.exists_bound (K := Icc T (T + δ) ×ˢ Icc a b)
    (isCompact_Icc.prod isCompact_Icc)
  have hae : ∀ᵐ z ∂(stripMeasure a b T δ),
      z ∈ Ico T (T + δ) ×ˢ boxOpen a b := by
    rw [stripMeasure_eq]
    exact ae_restrict_mem (measurableSet_Ico.prod (AnalysisBase.Domains.measurableSet_boxOpen a b))
  have hK : ∀ᵐ z ∂(stripMeasure a b T δ), z ∈ Icc T (T + δ) ×ˢ Icc a b := by
    filter_upwards [hae] with z hz
    exact ⟨⟨hz.1.1, hz.1.2.le⟩, AnalysisBase.Domains.boxOpen_subset_Icc a b hz.2⟩
  have hA : Integrable (fun z : SpaceTime N => (uT z.2 + lam * (T - z.1)) * φ.dt z)
      (stripMeasure a b T δ) := by
    have h1 : Integrable (fun z : SpaceTime N => uT z.2) (stripMeasure a b T δ) :=
      huT.comp_snd _
    have h2 : Integrable (fun z : SpaceTime N => lam * (T - z.1)) (stripMeasure a b T δ) := by
      refine Integrable.mono' (integrable_const (|lam| * δ)) ?_ ?_
      · exact (continuous_const.mul (continuous_const.sub continuous_fst)).aestronglyMeasurable
      · filter_upwards [hae] with z hz
        rw [Real.norm_eq_abs, abs_mul]
        gcongr
        rw [abs_le]
        constructor <;> linarith [hz.1.1, hz.1.2]
    exact (h1.add h2).mul_bdd (c := C) φ.continuous_dt.aestronglyMeasurable
      (by filter_upwards [hK] with z hz; exact (hC z hz).2)
  have hCint : Integrable (fun z : SpaceTime N => H z.2 (gradField uT z.2) * φ.toFun z)
      (stripMeasure a b T δ) := by
    have hm : AEStronglyMeasurable (fun z : SpaceTime N => H z.2 (gradField uT z.2))
        (stripMeasure a b T δ) :=
      hHm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (Integrable.mono' (integrable_const B) hm
      (by filter_upwards [hae] with z hz; rw [Real.norm_eq_abs]; exact hB _ hz.2)).mul_bdd
      (c := C) φ.continuous.aestronglyMeasurable
      (by filter_upwards [hK] with z hz; exact (hC z hz).1)
  have hG : Integrable (stripIntegrand H uT T lam φ) (stripMeasure a b T δ) := hA.add hCint
  refine ⟨hA, hCint, ?_⟩
  have hw1 : Integrable (fun x => (uT x - δ * lam) * φ.toFun (T + δ, x)) (boxMeasure a b) :=
    integrable_mul_terminal (a := a) (b := b) (T := T + δ) (by linarith)
      (w := fun y => uT y - δ * lam) (huT.sub (integrable_const (δ * lam))) φ
  have hw2 := integrable_mul_terminal (a := a) (b := b) (T := T) hT huT φ
  rw [integral_prod_symm _ hG, ← integral_sub hw1 hw2]
  refine integral_mono_ae hG.integral_prod_right (hw1.sub hw2) ?_
  filter_upwards [ae_restrict_mem (AnalysisBase.Domains.measurableSet_boxOpen a b)] with y hy
  exact strip_inner hδ φ hφ y (hlam y hy)

/-- The cylinder of height `T + δ` is the cylinder of height `T` plus the strip. -/
theorem cylMeasure_add_strip {T δ : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ) :
    cylMeasure a b (T + δ) = cylMeasure a b T + stripMeasure a b T δ := by
  have hle : T ≤ T + δ := by linarith
  have hdisj : Disjoint (Ioo 0 T) (Ico T (T + δ)) := by
    rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_lt.2 hx'.1)
  have hμ : (volume.restrict (Ioo (0 : ℝ) (T + δ))) =
      volume.restrict (Ioo 0 T) + volume.restrict (Ico T (T + δ)) := by
    rw [← Ioo_union_Ico_eq_Ioo hT hle, Measure.restrict_union hdisj measurableSet_Ico]
  rw [cylMeasure_eq_timeProd, cylMeasure_eq_timeProd, hμ, Measure.add_prod]

/-- **The glued pair satisfies the inequality on `(0, T + δ)`** (`est_L1` plus `est_L3`,
1433-1514, and the sum of the two in 1560): if `(v, α, g)` satisfies `HJIneq` on `(0,T)` with
terminal datum `u_T`, `u_T ∈ L¹` and `λ + H(y,∇u_T(y)) ≤ 0` on `Ω` (`lambdachoice`, with
`H(·,∇u_T)` bounded and measurable), then the glued pair satisfies `HJIneq` on `(0,T+δ)` with
terminal datum `u_T - δλ` (for the paper `δ = 4ε`, datum `u_T - 4ελ` at `t = T + 2ε`). -/
theorem glue_hjIneq {T δ lam : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    {v α : SpaceTime N → ℝ} {g : SpaceTime N → Point N}
    (hv : Integrable v (cylMeasure a b T)) (hα : Integrable α (cylMeasure a b T))
    (huT : Integrable uT (boxMeasure a b))
    (hHm : AEStronglyMeasurable (fun y => H y (gradField uT y)) (boxMeasure a b))
    (hHb : ∃ B : ℝ, ∀ y ∈ boxOpen a b, |H y (gradField uT y)| ≤ B)
    (hlam : ∀ y ∈ boxOpen a b, lam + H y (gradField uT y) ≤ 0)
    (h : HJIneq a b T H v α g uT) :
    HJIneq a b (T + δ) H (glueFun T lam uT v) (glueAlpha T α) (glueGrad T uT g)
      (fun y => uT y - δ * lam) := by
  intro φ hφ
  have hcyl := cylMeasure_add_strip (a := a) (b := b) hT hδ.le
  have haeT : ∀ᵐ z ∂(cylMeasure a b T), z.1 < T := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact hz.1.2
  have haeS : ∀ᵐ z ∂(stripMeasure a b T δ), T ≤ z.1 := by
    rw [stripMeasure_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod
      (AnalysisBase.Domains.measurableSet_boxOpen a b))] with z hz
    exact hz.1.1
  obtain ⟨hA, hC, hineq⟩ := strip_inequality hδ hT.le huT hHm hHb hlam φ hφ
  have hh := h φ hφ
  -- the pieces of the integrand on the two parts
  have hF1 : Integrable (fun z => glueFun T lam uT v z * φ.dt z) (cylMeasure a b T) :=
    (integrable_mul_dt hv φ).congr (by
      filter_upwards [haeT] with z hz; simp [glueFun, hz])
  have hH1 : Integrable (fun z => H z.2 (glueGrad T uT g z) * φ.toFun z) (cylMeasure a b T) :=
    hh.1.congr (by filter_upwards [haeT] with z hz; simp [glueGrad, hz])
  have hF2 : Integrable (fun z => glueFun T lam uT v z * φ.dt z) (stripMeasure a b T δ) :=
    hA.congr (by
      filter_upwards [haeS] with z hz; simp [glueFun, not_lt.2 hz])
  have hH2 : Integrable (fun z => H z.2 (glueGrad T uT g z) * φ.toFun z)
      (stripMeasure a b T δ) :=
    hC.congr (by filter_upwards [haeS] with z hz; simp [glueGrad, not_lt.2 hz])
  refine ⟨?_, ?_⟩
  · rw [hcyl, integrable_add_measure]
    exact ⟨hH1, hH2⟩
  · have hα1 : Integrable (fun z => glueAlpha T α z * φ.toFun z) (cylMeasure a b T) :=
      (integrable_mul_toFun hα φ).congr (by
        filter_upwards [haeT] with z hz; simp [glueAlpha, hz])
    have hα2 : Integrable (fun z => glueAlpha T α z * φ.toFun z) (stripMeasure a b T δ) :=
      (integrable_zero _ _ _).congr (by
        filter_upwards [haeS] with z hz; simp [glueAlpha, not_lt.2 hz])
    rw [hcyl, integral_add_measure (f := fun z => glueFun T lam uT v z * φ.dt z +
      H z.2 (glueGrad T uT g z) * φ.toFun z) (hF1.add hH1) (hF2.add hH2),
      integral_add_measure hα1 hα2]
    have e1 : ∫ z, (glueFun T lam uT v z * φ.dt z + H z.2 (glueGrad T uT g z) * φ.toFun z)
        ∂(cylMeasure a b T) = ∫ z, (v z * φ.dt z + H z.2 (g z) * φ.toFun z) ∂(cylMeasure a b T) :=
      integral_congr_ae (by filter_upwards [haeT] with z hz; simp [glueFun, glueGrad, hz])
    have e2 : ∫ z, (glueFun T lam uT v z * φ.dt z + H z.2 (glueGrad T uT g z) * φ.toFun z)
        ∂(stripMeasure a b T δ) = ∫ z, stripIntegrand H uT T lam φ z ∂(stripMeasure a b T δ) :=
      integral_congr_ae (by
        filter_upwards [haeS] with z hz
        simp [glueFun, glueGrad, stripIntegrand, not_lt.2 hz])
    have e3 : ∫ z, glueAlpha T α z * φ.toFun z ∂(cylMeasure a b T) =
        ∫ z, α z * φ.toFun z ∂(cylMeasure a b T) :=
      integral_congr_ae (by filter_upwards [haeT] with z hz; simp [glueAlpha, hz])
    have e4 : ∫ z, glueAlpha T α z * φ.toFun z ∂(stripMeasure a b T δ) = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
        filter_upwards [haeS] with z hz; simp [glueAlpha, not_lt.2 hz])]
      simp
    rw [e1, e2, e3, e4]
    linarith [hh.2, hineq]

end GomesRicciardiChallenge

end
