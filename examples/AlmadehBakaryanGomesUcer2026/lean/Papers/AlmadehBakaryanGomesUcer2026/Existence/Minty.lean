/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Perspective
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Operator
import Papers.AlmadehBakaryanGomesUcer2026.Existence.OperatorBounds
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Monotone
import Papers.AlmadehBakaryanGomesUcer2026.Existence.Compactness
import Papers.AlmadehBakaryanGomesUcer2026.Existence.TraceLateral
import Papers.AlmadehBakaryanGomesUcer2026.Existence.TraceTemporal
import Papers.AlmadehBakaryanGomesUcer2026.Existence.MintyLimits

/-!
# The limiting variational inequality (Minty's method)

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Proposition 3.22
(`existence of psi`, lines 1384-1467).

Let `L : CompactnessLimit T hT q m₀ mT ε ψ κ` be the compactness limit of Corollary 3.20, whose
sequence `ψ^{ε_k}` solves the regularized variational inequalities, and let `η̃ ∈ S⁺`. Then the
limit `ψ = L.lim`, with derivative measures `L.νt`, `L.νx` and lateral traces `φL`, `φR`,
satisfies `⟨A η̃, η̃ - ψ⟩ ≥ 0` (`minty_inequality`).

The proof follows the paper, one lemma for each step:

1. (`minty_step1`) `0 ≤ ⟨A_ε ψ_k, η̃ - ψ_k⟩` and the monotonicity of `A_ε` (Proposition 3.14)
   give `0 ≤ ⟨A_ε η̃, η̃ - ψ_k⟩`;
2. (`minty_formula`) the split `⟨A_ε η̃, η̃ - ψ_k⟩ = ⟨A_ε η̃, η̃⟩ - ⟨A_ε η̃, ψ_k⟩`;
3.-4. (`MintyLimits.minty_bulk_tendsto`) the bulk terms;
5. (`MintyLimits.minty_pairing_t`, `minty_pairing_x`) the pairings with `Dψ_k`, with the boundary
   terms simplified by the vanishing temporal traces (`traceTemp_traces_zero`), by `η̃ = η̃_t = 0`
   on the lateral sides (`minty_partialT_boundary`) and by `φ⁰(t,0) = 0`, `φ⁰(t,1) = 1`;
6. (`MintyLimits.minty_reg_tendsto`) the `ε`-terms;
7. (`minty_inequality`) the conclusion.

The statement is the paper's, with `F̃_m(t, 0, 0, η̃_x) = L(0,0)` and `F̃_m(t, 1, 0, η̃_x) = L(1,0)`
already substituted (the remark after Definition 1.4), so that the last packet only has to put
`η̃ = η - φ⁰`, `ψ = φ - φ⁰`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev AnalysisBase.BoundedVariation
open scoped ENNReal

namespace RankingMFPChallenge.Existence

section Minty

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T : ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

/-! ## 1. Trace data -/

/-- The Gauss-Green identities of `IsBVRect` for the limit, with the two boundary integrals
combined, as the library's limit lemma needs them. -/
theorem minty_green_of_isBVRect {hT : 0 < T} {ψ : ℕ → W hT (ENNReal.ofReal q)} {κ : ℝ}
    {ε : ℕ → ℝ} (L : CompactnessLimit T hT q m₀ mT ε ψ κ) {φ0 φT φL φR : ℝ → ℝ}
    (hbv : IsBVRect T L.lim L.νt L.νx φ0 φT φL φR) :
    ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, L.lim z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂L.νt.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂L.νt.toJordanDecomposition.negPart) +
          ∫ x in (0 : ℝ)..1, (φT x * ζ (T, x) - φ0 x * ζ (0, x)) ∧
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, L.lim z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂L.νx.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂L.νx.toJordanDecomposition.negPart) +
          ∫ t in (0 : ℝ)..T, (φR t * ζ (t, 1) - φL t * ζ (t, 0)) := by
  intro ζ hζ
  have hc := hζ.continuous
  have h1 : IntervalIntegrable (fun x => φT x * ζ (T, x)) volume 0 1 :=
    traceLat_intervalIntegrable zero_lt_one hbv.integrable_terminal (by fun_prop)
  have h2 : IntervalIntegrable (fun x => φ0 x * ζ (0, x)) volume 0 1 :=
    traceLat_intervalIntegrable zero_lt_one hbv.integrable_initial (by fun_prop)
  have h3 : IntervalIntegrable (fun t => φR t * ζ (t, 1)) volume 0 T :=
    traceLat_intervalIntegrable hT hbv.integrable_right (by fun_prop)
  have h4 : IntervalIntegrable (fun t => φL t * ζ (t, 0)) volume 0 T :=
    traceLat_intervalIntegrable hT hbv.integrable_left (by fun_prop)
  refine ⟨?_, ?_⟩
  · have := hbv.green_t ζ hζ
    rw [intervalIntegral.integral_sub h1 h2]
    refine this.trans ?_
    unfold integralSigned
    ring
  · have := hbv.green_x ζ hζ
    rw [intervalIntegral.integral_sub h3 h4]
    refine this.trans ?_
    unfold integralSigned
    ring

/-- `η̃ = 0` on the lateral sides gives `η̃_t = 0` there (the derivative along the side, within
the closed rectangle; `secondterm`, line 1450 and the paragraph after it). -/
theorem minty_partialT_boundary (hT : 0 < T) {η : SpaceTime → ℝ}
    (hη : ContDiffOn ℝ 1 η (closedRect T)) (hb : ∀ z ∈ boundaryRect T, η z = 0)
    {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hx : x = 0 ∨ x = 1) :
    partialT T η (t, x) = 0 := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := by
    rcases hx with h | h <;> rw [h] <;> simp
  have hz0 : ((t, x) : SpaceTime) ∈ closedRect T := ⟨ht, hx'⟩
  have hd : HasFDerivWithinAt η (fderivWithin ℝ η (closedRect T) (t, x)) (closedRect T) (t, x) :=
    ((hη.differentiableOn one_ne_zero) (t, x) hz0).hasFDerivWithinAt
  have hg : HasDerivWithinAt (fun s : ℝ => ((s, x) : SpaceTime)) ((1 : ℝ), (0 : ℝ))
      (Icc (0 : ℝ) T) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ x)
  have hmaps : MapsTo (fun s : ℝ => ((s, x) : SpaceTime)) (Icc (0 : ℝ) T) (closedRect T) :=
    fun s hs => ⟨hs, hx'⟩
  have hcomp := hd.comp_hasDerivWithinAt t hg hmaps
  have hzero : ∀ s ∈ Icc (0 : ℝ) T, η (s, x) = 0 := fun s hs =>
    hb (s, x) ((mem_boundaryRect_iff ⟨hs, hx'⟩).2
      (Or.inr (Or.inr (by rcases hx with h | h; exacts [Or.inl h, Or.inr h]))))
  have h0 : HasDerivWithinAt (η ∘ fun s : ℝ => ((s, x) : SpaceTime)) 0 (Icc (0 : ℝ) T) t :=
    (hasDerivWithinAt_const t (Icc (0 : ℝ) T) (0 : ℝ)).congr (fun s hs => hzero s hs)
      (hzero t ht)
  exact (uniqueDiffOn_Icc hT t ht).eq_deriv _ hcomp h0

/-- The coefficient `mintyC 0` on the side `x = 1`: `F̃_m(t,1,0,η̃_x) + η̃ + φ⁰ = L(1,0) + 1`. -/
theorem minty_C_one (hT : 0 < T) (hdata : HypothesisData m₀ mT) {η : SpaceTime → ℝ}
    (hη : ContDiffOn ℝ 1 η (closedRect T)) (hb : ∀ z ∈ boundaryRect T, η z = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    mintyC H T m₀ mT η 0 (t, 1) = lagrangian H 1 0 + 1 := by
  have h1 : partialT T η (t, 1) = 0 := minty_partialT_boundary hT hη hb ht (Or.inr rfl)
  have h2 : η (t, 1) = 0 :=
    hb (t, 1) ((mem_boundaryRect_iff ⟨ht, ⟨zero_le_one, le_refl _⟩⟩).2
      (Or.inr (Or.inr (Or.inr rfl))))
  have h3 : partialT T (phi0 T m₀ mT) (t, 1) = 0 := partialT_phi0_at_one_x hT hdata ht
  have h4 : phi0 T m₀ mT (t, 1) = 1 := phi0_at_one_x hT hdata t
  simp [mintyC, mintyB, Ftm, h1, h2, h3, h4, Fm_zero_j]

/-- The coefficient `mintyC 0` on the side `x = 0`: `F̃_m(t,0,0,η̃_x) + η̃ + φ⁰ = L(0,0)`. -/
theorem minty_C_zero (hT : 0 < T) (hdata : HypothesisData m₀ mT) {η : SpaceTime → ℝ}
    (hη : ContDiffOn ℝ 1 η (closedRect T)) (hb : ∀ z ∈ boundaryRect T, η z = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    mintyC H T m₀ mT η 0 (t, 0) = lagrangian H 0 0 := by
  have h1 : partialT T η (t, 0) = 0 := minty_partialT_boundary hT hη hb ht (Or.inl rfl)
  have h2 : η (t, 0) = 0 :=
    hb (t, 0) ((mem_boundaryRect_iff ⟨ht, ⟨le_refl _, zero_le_one⟩⟩).2
      (Or.inr (Or.inr (Or.inl rfl))))
  have h3 : partialT T (phi0 T m₀ mT) (t, 0) = 0 := partialT_phi0_at_zero_x hT hdata ht
  have h4 : phi0 T m₀ mT (t, 0) = 0 := phi0_at_zero_x T m₀ mT t
  simp [mintyC, mintyB, Ftm, h1, h2, h3, h4, Fm_zero_j]

/-! ## 2. Steps 1 and 2 -/

/-- **Step 1** (lines 1389-1394): from `0 ≤ ⟨A_ε v, w - v⟩` and monotonicity on `M₀⁺`,
`0 ≤ ⟨A_ε w, w - v⟩`. -/
theorem minty_step1 (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) {e : ℝ} (he : 0 < e)
    {w v : W hT (ENNReal.ofReal q)} (hw : w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
    (hv : v ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT)
    (hvi : 0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) e v (w - v)) :
    0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) e w (w - v) := by
  have h := regOperator_isMonotone hH hdata hg hT hq he hw hv
  rw [ContinuousLinearMap.sub_apply] at h
  linarith

/-- **Step 2** (lines 1395-1426 and `secondterm`): for `η̃ ∈ S⁺` (as an element of `W`) and `v ∈ W`,
`⟨A_ε η̃, η̃ - v⟩ = bulk - (∫ F̃_j v_t + ∫ (F̃_m + η̃ + φ⁰) v_x) + ε (R(η̃)(η̃) - R(η̃)(v))`. -/
theorem minty_formula (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) {η : SpaceTime → ℝ} (hη : η ∈ SPlus T m₀ mT) (v : W hT (ENNReal.ofReal q)) :
    regOperator H hT m₀ mT (one_lt_of_growth hg hq) e (SPlus.toW hT (ENNReal.ofReal q) hη)
        (SPlus.toW hT (ENNReal.ofReal q) hη - v) =
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyBulk H T m₀ mT η e z) -
        ((∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyA H T m₀ mT η e z * Wt hT q v z) +
          ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyC H T m₀ mT η e z * Wx hT q v z) +
      e * (RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1))
          (one_lt_of_growth hg hq) (SPlus.toW hT (ENNReal.ofReal q) hη)
          (SPlus.toW hT (ENNReal.ofReal q) hη) -
        RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1))
          (one_lt_of_growth hg hq) (SPlus.toW hT (ENNReal.ofReal q) hη) v) := by
  have hwmem := SPlus.toW_mem_admissibleSet hT (ENNReal.ofReal q) hη
  have hcl := hη.1
  have hpos := hη.2.2
  have hs : e ∈ Icc (0 : ℝ) 1 := ⟨he.le, he1⟩
  have hηt : ContinuousOn (partialT T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hcl).1
  have hηx : ContinuousOn (partialX T η) (closedRect T) :=
    (AnalysisBase.Domains.rect_continuousOn_partials hT (zero_lt_one : (0 : ℝ) < 1) hcl).2
  have cA := continuousOn_mintyA hH hT hdata hcl hpos hs
  have cB := continuousOn_mintyB hH hT hdata hcl hpos hs
  have cG := continuousOn_phi0_add hdata hcl
  obtain ⟨-, hvt, hvx⟩ := compact_integrableOn hT v
  have iA1 : IntegrableOn (fun z => mintyA H T m₀ mT η e z * partialT T η z)
      (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume := minty_integrableOn_cont (cA.mul hηt)
  have iB1 : IntegrableOn (fun z => mintyB H T m₀ mT η e z * partialX T η z)
      (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume := minty_integrableOn_cont (cB.mul hηx)
  have iG1 : IntegrableOn (fun z => (η z + phi0 T m₀ mT z) * partialX T η z)
      (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume := minty_integrableOn_cont (cG.mul hηx)
  have iA2 := minty_integrableOn_mul cA hvt
  have iB2 := minty_integrableOn_mul cB hvx
  have iG2 := minty_integrableOn_mul cG hvx
  rw [regOperator_apply_of_mem hH hdata hg hT hq he hwmem]
  have hA : (∫ z, Ftj H T m₀ mT z.1 z.2 (Wt hT q (SPlus.toW hT (ENNReal.ofReal q) hη) z)
        (Wx hT q (SPlus.toW hT (ENNReal.ofReal q) hη) z + e) *
        Wt hT q (SPlus.toW hT (ENNReal.ofReal q) hη - v) z ∂(rectMeasure 0 T 0 1)) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        mintyA H T m₀ mT η e z * (partialT T η z - Wt hT q v z) := by
    refine integral_congr_ae ?_
    filter_upwards [minty_toW_ae_t (q := q) hT hη, minty_toW_ae_x (q := q) hT hη,
      Wt_sub_ae hT (SPlus.toW hT (ENNReal.ofReal q) hη) v] with z h1 h2 h3
    rw [h3, h1, h2]
    try rfl
  have hB : (∫ z, Ftm H T m₀ mT z.1 z.2 (Wt hT q (SPlus.toW hT (ENNReal.ofReal q) hη) z)
        (Wx hT q (SPlus.toW hT (ENNReal.ofReal q) hη) z + e) *
        Wx hT q (SPlus.toW hT (ENNReal.ofReal q) hη - v) z ∂(rectMeasure 0 T 0 1)) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        mintyB H T m₀ mT η e z * (partialX T η z - Wx hT q v z) := by
    refine integral_congr_ae ?_
    filter_upwards [minty_toW_ae_t (q := q) hT hη, minty_toW_ae_x (q := q) hT hη,
      Wx_sub_ae hT (SPlus.toW hT (ENNReal.ofReal q) hη) v] with z h1 h2 h3
    rw [h3, h1, h2]
    try rfl
  have hG : (∫ z, (Wv hT q (SPlus.toW hT (ENNReal.ofReal q) hη) z + phi0 T m₀ mT z) *
        Wx hT q (SPlus.toW hT (ENNReal.ofReal q) hη - v) z ∂(rectMeasure 0 T 0 1)) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        (η z + phi0 T m₀ mT z) * (partialX T η z - Wx hT q v z) := by
    refine integral_congr_ae ?_
    filter_upwards [minty_toW_ae_v (q := q) hT hη, minty_toW_ae_x (q := q) hT hη,
      Wx_sub_ae hT (SPlus.toW hT (ENNReal.ofReal q) hη) v] with z h1 h2 h3
    rw [h3, h1, h2]
  have hA' : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        mintyA H T m₀ mT η e z * (partialT T η z - Wt hT q v z)) =
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyA H T m₀ mT η e z * partialT T η z) -
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyA H T m₀ mT η e z * Wt hT q v z := by
    simp only [mul_sub]; exact integral_sub iA1 iA2
  have hB' : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        mintyB H T m₀ mT η e z * (partialX T η z - Wx hT q v z)) =
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyB H T m₀ mT η e z * partialX T η z) -
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyB H T m₀ mT η e z * Wx hT q v z := by
    simp only [mul_sub]; exact integral_sub iB1 iB2
  have hG' : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        (η z + phi0 T m₀ mT z) * (partialX T η z - Wx hT q v z)) =
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, (η z + phi0 T m₀ mT z) * partialX T η z) -
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, (η z + phi0 T m₀ mT z) * Wx hT q v z := by
    simp only [mul_sub]; exact integral_sub iG1 iG2
  have hbulk : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyBulk H T m₀ mT η e z) =
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyA H T m₀ mT η e z * partialT T η z) +
        (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyB H T m₀ mT η e z * partialX T η z) +
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, (η z + phi0 T m₀ mT z) * partialX T η z := by
    have hAB : IntegrableOn (fun z => mintyA H T m₀ mT η e z * partialT T η z +
        mintyB H T m₀ mT η e z * partialX T η z) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume :=
      iA1.add iB1
    have e0 : ∀ z, mintyBulk H T m₀ mT η e z = mintyA H T m₀ mT η e z * partialT T η z +
        mintyB H T m₀ mT η e z * partialX T η z + (η z + phi0 T m₀ mT z) * partialX T η z :=
      fun z => rfl
    rw [integral_congr_ae (Eventually.of_forall e0), integral_add hAB iG1, integral_add iA1 iB1]
  have hC : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyC H T m₀ mT η e z * Wx hT q v z) =
      (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyB H T m₀ mT η e z * Wx hT q v z) +
        ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, (η z + phi0 T m₀ mT z) * Wx hT q v z := by
    have e0 : ∀ z, mintyC H T m₀ mT η e z * Wx hT q v z =
        mintyB H T m₀ mT η e z * Wx hT q v z + (η z + phi0 T m₀ mT z) * Wx hT q v z :=
      fun z => by simp only [mintyC]; ring
    rw [integral_congr_ae (Eventually.of_forall e0)]
    exact integral_add iB2 iG2
  have hR : RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1))
        (one_lt_of_growth hg hq) (SPlus.toW hT (ENNReal.ofReal q) hη)
        (SPlus.toW hT (ENNReal.ofReal q) hη - v) =
      RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1))
          (one_lt_of_growth hg hq) (SPlus.toW hT (ENNReal.ofReal q) hη)
          (SPlus.toW hT (ENNReal.ofReal q) hη) -
        RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1))
          (one_lt_of_growth hg hq) (SPlus.toW hT (ENNReal.ofReal q) hη) v :=
    map_sub _ _ _
  rw [hA, hB, hG, hA', hB', hG', hbulk, hC, hR]
  ring

/-! ## 3. The main theorem -/

/-- **Proposition 3.22** (`existence of psi`, lines 1384-1467): Minty's limiting variational
inequality. Let `L` be the compactness limit of Corollary 3.20 of a sequence `ψ^{ε_k}` solving the
regularized variational inequalities `hvi`, with `φ0, φT, φL, φR` the traces of the limit
`L.lim` (as in `IsBVRect`, Theorem 3.5), and `η̃ ∈ S⁺`. Then
`⟨A η̃, η̃ - ψ⟩ ≥ 0`, that is, with `F̃_j = Ftj`, `F̃_m = Ftm` and `ψ(t,0) = φL`, `ψ(t,1) = φR`,

`∫_Ω [F̃_j η̃_t + F̃_m η̃_x + (η̃ + φ⁰) η̃_x] - [∫ F̃_j dD_tψ + ∫ F̃_m dD_xψ + ∫ (η̃ + φ⁰) dD_xψ
 + L(0,0) ∫ ψ(t,0) - (L(1,0) + 1) ∫ ψ(t,1)] ≥ 0`.

The paper's boundary terms `F̃_m(t,0,0,η̃_x) ψ(t,0)` and `(F̃_m(t,1,0,η̃_x) + 1) ψ(t,1)` are written
with `F̃_m(t,0,0,·) = L(0,0)`, `F̃_m(t,1,0,·) = L(1,0)` already substituted
(`Fm_zero_j`; the remark after Definition 1.4). -/
theorem minty_inequality (hH : HypothesisH H DpH) (hdata : HypothesisData m₀ mT)
    (hg : HypothesisLGrowth H) (hT : 0 < T) (hq : hg.l + 1 ≤ q) {κ : ℝ} (hκ : 1 < κ)
    {ε : ℕ → ℝ} {ψ : ℕ → W hT (ENNReal.ofReal q)}
    (hvi : ∀ k, ∀ w ∈ admissibleSet T hT (ENNReal.ofReal q) m₀ mT,
      0 ≤ regOperator H hT m₀ mT (one_lt_of_growth hg hq) (ε k) (ψ k) (w - ψ k))
    (L : CompactnessLimit T hT q m₀ mT ε ψ κ) {φ0 φT φL φR : ℝ → ℝ}
    (hbv : IsBVRect T L.lim L.νt L.νx φ0 φT φL φR) {η : SpaceTime → ℝ}
    (hη : η ∈ SPlus T m₀ mT) :
    0 ≤ (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
          (Ftj H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z) * partialT T η z +
            Ftm H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z) * partialX T η z +
            (η z + phi0 T m₀ mT z) * partialX T η z)) -
        (integralSigned L.νt
            (fun z => Ftj H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z)) +
          integralSigned L.νx
            (fun z => Ftm H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z)) +
          integralSigned L.νx (fun z => η z + phi0 T m₀ mT z) +
          lagrangian H 0 0 * (∫ t in (0 : ℝ)..T, φL t) -
          (lagrangian H 1 0 + 1) * ∫ t in (0 : ℝ)..T, φR t) := by
  have hq1 : 1 < q := one_lt_of_growth hg hq
  have hq2 : 2 ≤ q := two_le_of_growth hg hq
  have hcl := hη.1
  have hbd := hη.2.1
  have hpos := hη.2.2
  have hcomp : IsCompact (closedRect T) := isCompact_Icc.prod isCompact_Icc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have he0 : ∀ k, 0 ≤ ε (L.phi k) := fun k => (L.eps_pos k).le
  have he1 := L.eps_le_one
  have he := L.eps_tendsto
  obtain ⟨hφ0z, hφTz⟩ := traceTemp_traces_zero hT hdata hκ L hbv
  have hgr := minty_green_of_isBVRect L hbv
  have hwmem := SPlus.toW_mem_admissibleSet hT (ENNReal.ofReal q) hη
  -- Step 1
  have hQ : ∀ k, 0 ≤ regOperator H hT m₀ mT hq1 (ε (L.phi k)) (SPlus.toW hT (ENNReal.ofReal q) hη)
      (SPlus.toW hT (ENNReal.ofReal q) hη - ψ (L.phi k)) := fun k =>
    minty_step1 hH hdata hg hT hq (L.eps_pos k) hwmem (L.mem_admissible k)
      (hvi (L.phi k) _ hwmem)
  -- Steps 3-4
  have hP := minty_bulk_tendsto hH hT hdata hcl hpos he0 he1 he
  -- Step 5
  have unifA : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ z ∈ closedRect T,
      |mintyA H T m₀ mT η (ε (L.phi k)) z - mintyA H T m₀ mT η 0 z| ≤ δ := fun δ hδ =>
    minty_unif_seq hcomp (continuousOn_mintyA_joint hH hT hdata hcl hpos) he0 he hδ
  have unifB : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ z ∈ closedRect T,
      |mintyB H T m₀ mT η (ε (L.phi k)) z - mintyB H T m₀ mT η 0 z| ≤ δ := fun δ hδ =>
    minty_unif_seq hcomp (continuousOn_mintyB_joint hH hT hdata hcl hpos) he0 he hδ
  have unifC : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ z ∈ closedRect T,
      |mintyC H T m₀ mT η (ε (L.phi k)) z - mintyC H T m₀ mT η 0 z| ≤ δ := by
    intro δ hδ
    filter_upwards [unifB δ hδ] with k hk z hz
    have e1 : mintyC H T m₀ mT η (ε (L.phi k)) z - mintyC H T m₀ mT η 0 z =
        mintyB H T m₀ mT η (ε (L.phi k)) z - mintyB H T m₀ mT η 0 z := by
      simp only [mintyC]; ring
    rw [e1]
    exact hk z hz
  have cA : ∀ k, ContinuousOn (mintyA H T m₀ mT η (ε (L.phi k))) (closedRect T) := fun k =>
    continuousOn_mintyA hH hT hdata hcl hpos ⟨he0 k, he1 k⟩
  have cC : ∀ k, ContinuousOn (mintyC H T m₀ mT η (ε (L.phi k))) (closedRect T) := fun k =>
    continuousOn_mintyC hH hT hdata hcl hpos ⟨he0 k, he1 k⟩
  have cA0 := continuousOn_mintyA hH hT hdata hcl hpos h0
  have cB0 := continuousOn_mintyB hH hT hdata hcl hpos h0
  have cC0 := continuousOn_mintyC hH hT hdata hcl hpos h0
  have cG0 := continuousOn_phi0_add hdata hcl
  obtain ⟨-, -, hSt⟩ := minty_pairing_t L hbv.integrable_initial hbv.integrable_terminal
    (fun ζ hζ => (hgr ζ hζ).1) cA cA0 unifA
  obtain ⟨-, -, hSx⟩ := minty_pairing_x L hbv.integrable_left hbv.integrable_right
    (fun ζ hζ => (hgr ζ hζ).2) cC cC0 unifC
  have triv : ∀ f : SpaceTime → ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ z ∈ closedRect T,
      |(fun _ : ℕ => f) k z - f z| ≤ δ := fun f δ hδ =>
    Eventually.of_forall fun k z _ => by
      change |f z - f z| ≤ δ
      rw [sub_self, abs_zero]; exact hδ.le
  obtain ⟨hBp, hBn, -⟩ := minty_pairing_x L hbv.integrable_left hbv.integrable_right
    (fun ζ hζ => (hgr ζ hζ).2) (φ_k := fun _ => mintyB H T m₀ mT η 0)
    (fun _ => cB0) cB0 (triv _)
  obtain ⟨hGp, hGn, -⟩ := minty_pairing_x L hbv.integrable_left hbv.integrable_right
    (fun ζ hζ => (hgr ζ hζ).2) (φ_k := fun _ => fun z => η z + phi0 T m₀ mT z)
    (fun _ => cG0) cG0 (triv _)
  -- Step 6
  have hR1 : Tendsto (fun k => ε (L.phi k) *
      RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq1
        (SPlus.toW hT (ENNReal.ofReal q) hη) (SPlus.toW hT (ENNReal.ofReal q) hη))
      atTop (𝓝 0) := by
    simpa using he.mul_const (RectW1p0.regularizer (hab := hT)
      (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq1 (SPlus.toW hT (ENNReal.ofReal q) hη)
      (SPlus.toW hT (ENNReal.ofReal q) hη))
  have hR2 := minty_reg_tendsto hT hq1 hq2 L hη
  -- Step 7: the limit of `⟨A_ε η̃, η̃ - ψ_k⟩`
  have hlim := (hP.sub (hSt.add hSx)).add (hR1.sub hR2)
  have hform : ∀ k, regOperator H hT m₀ mT hq1 (ε (L.phi k))
      (SPlus.toW hT (ENNReal.ofReal q) hη) (SPlus.toW hT (ENNReal.ofReal q) hη - ψ (L.phi k)) =
      ((∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyBulk H T m₀ mT η (ε (L.phi k)) z) -
        ((∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
            mintyA H T m₀ mT η (ε (L.phi k)) z * Wt hT q (ψ (L.phi k)) z) +
          ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
            mintyC H T m₀ mT η (ε (L.phi k)) z * Wx hT q (ψ (L.phi k)) z)) +
      (ε (L.phi k) * RectW1p0.regularizer (hab := hT) (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq1
          (SPlus.toW hT (ENNReal.ofReal q) hη) (SPlus.toW hT (ENNReal.ofReal q) hη) -
        ε (L.phi k) * RectW1p0.regularizer (hab := hT)
          (hcd := (zero_lt_one : (0 : ℝ) < 1)) hq1 (SPlus.toW hT (ENNReal.ofReal q) hη)
          (ψ (L.phi k))) := fun k => by
    rw [minty_formula hH hdata hg hT hq (L.eps_pos k) (he1 k) hη, mul_sub]
  have hnn := ge_of_tendsto' hlim (fun k => by rw [← hform k]; exact hQ k)
  -- the temporal boundary terms vanish
  have hbt : (∫ x in (0 : ℝ)..1, (φT x * mintyA H T m₀ mT η 0 (T, x) -
      φ0 x * mintyA H T m₀ mT η 0 (0, x))) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hφ0z, hφTz] with x h1 h2
    simp [h1, h2]
  -- the lateral boundary terms
  have hiL : IntervalIntegrable φL volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hbv.integrable_left
  have hiR : IntervalIntegrable φR volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hbv.integrable_right
  have hbx : (∫ t in (0 : ℝ)..T, (φR t * mintyC H T m₀ mT η 0 (t, 1) -
      φL t * mintyC H T m₀ mT η 0 (t, 0))) =
      (lagrangian H 1 0 + 1) * (∫ t in (0 : ℝ)..T, φR t) -
        lagrangian H 0 0 * ∫ t in (0 : ℝ)..T, φL t := by
    have e1 : (∫ t in (0 : ℝ)..T, (φR t * mintyC H T m₀ mT η 0 (t, 1) -
        φL t * mintyC H T m₀ mT η 0 (t, 0))) =
        ∫ t in (0 : ℝ)..T, (φR t * (lagrangian H 1 0 + 1) - φL t * lagrangian H 0 0) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Icc (0 : ℝ) T := by rwa [Set.uIcc_of_le hT.le] at ht
      change φR t * mintyC H T m₀ mT η 0 (t, 1) - φL t * mintyC H T m₀ mT η 0 (t, 0) =
        φR t * (lagrangian H 1 0 + 1) - φL t * lagrangian H 0 0
      rw [minty_C_one hT hdata hcl hbd ht', minty_C_zero hT hdata hcl hbd ht']
    rw [e1, intervalIntegral.integral_sub (hiR.mul_const _) (hiL.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    ring
  -- identify the limit
  have hCsplit : integralSigned L.νx (mintyC H T m₀ mT η 0) =
      integralSigned L.νx (mintyB H T m₀ mT η 0) +
        integralSigned L.νx (fun z => η z + phi0 T m₀ mT z) := by
    unfold integralSigned
    simp only [mintyC]
    rw [integral_add hBp hGp, integral_add hBn hGn]
    ring
  have hA0 : mintyA H T m₀ mT η 0 =
      fun z => Ftj H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z) :=
    funext (mintyA_zero H T m₀ mT η)
  have hB0 : mintyB H T m₀ mT η 0 =
      fun z => Ftm H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z) :=
    funext (mintyB_zero H T m₀ mT η)
  have hP0 : (∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1, mintyBulk H T m₀ mT η 0 z) =
      ∫ z in Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1,
        (Ftj H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z) * partialT T η z +
          Ftm H T m₀ mT z.1 z.2 (partialT T η z) (partialX T η z) * partialX T η z +
          (η z + phi0 T m₀ mT z) * partialX T η z) :=
    integral_congr_ae (Eventually.of_forall fun z => by
      simp only [mintyBulk, mintyA_zero, mintyB_zero])
  rw [hbt, hbx, hCsplit, hA0, hB0, hP0] at hnn
  simp only [zero_sub, sub_zero, add_zero, sub_self] at hnn
  linarith

end Minty

end RankingMFPChallenge.Existence
end
