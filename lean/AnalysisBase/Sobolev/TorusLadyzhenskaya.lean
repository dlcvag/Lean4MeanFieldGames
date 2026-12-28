/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusCellCalculus

/-!
# Low-dimensional Sobolev inequalities on the unit cell

Two interpolation inequalities on the unit cell, for `C¹` functions (in particular for the
`ℤ^d`-periodic functions of the torus model):

* `AnalysisBase.Sobolev.integral_abs_pow_six_le`: for `g : ℝ → ℝ` of class `C¹`,
  `∫₀¹ |g|⁶ ≤ 2 (∫₀¹ g²)² (∫₀¹ g² + 4 ∫₀¹ |g'|²)` (an Agmon-type bound);
* `AnalysisBase.Sobolev.integral_abs_pow_four_le_euclideanCell`: Ladyzhenskaya's inequality on the
  unit cell `euclideanCell 2` of the torus model,
  `∫ |v|⁴ ≤ 4 (∫ v² · ∫ (∂₀v)² + (∂₁v)² + (∫ v²)²)`.

Both rest on the one-dimensional bound `g(a)² ≤ ∫₀¹ g² + 2 ∫₀¹ |g| |g'|` on `[0, 1]`. Periodicity
is not needed: the `‖v‖²`-terms already absorb boundary effects, so the inequalities hold for every
`C¹` function and in particular for periodic ones. For the two-dimensional bound the sup bound is
applied in each variable, multiplied, integrated, and closed with the Cauchy–Schwarz inequality.
-/

open MeasureTheory Set
open AnalysisBase.Domains

noncomputable section

namespace AnalysisBase.Sobolev

section OneDim

/-- Cauchy–Schwarz for integrals over `Ioc`-type sets, in the form needed below. -/
private lemma sq_setIntegral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g : α → ℝ} (hfm : MeasurableSet s)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) s μ) (hg2 : IntegrableOn (fun x ↦ g x ^ 2) s μ)
    (hfg : IntegrableOn (fun x ↦ f x * g x) s μ) :
    (∫ x in s, f x * g x ∂μ) ^ 2 ≤
      (∫ x in s, f x ^ 2 ∂μ) * (∫ x in s, g x ^ 2 ∂μ) := by
  let A : ℝ := ∫ x in s, f x ^ 2 ∂μ
  let B : ℝ := ∫ x in s, f x * g x ∂μ
  let C : ℝ := ∫ x in s, g x ^ 2 ∂μ
  have hA : 0 ≤ A := setIntegral_nonneg hfm fun x _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t ↦ by
    have hsub : (fun x ↦ (t * f x - g x) ^ 2) =
        fun x ↦ t ^ 2 * f x ^ 2 + (-(2 * t) * (f x * g x) + g x ^ 2) := by
      ext x; ring
    have hnn : 0 ≤ ∫ x in s, (t * f x - g x) ^ 2 ∂μ :=
      setIntegral_nonneg hfm fun x _ ↦ sq_nonneg _
    have h2 : IntegrableOn (fun x ↦ -(2 * t) * (f x * g x) + g x ^ 2) s μ :=
      (hfg.const_mul _).add hg2
    have heq : ∫ x in s, (t * f x - g x) ^ 2 ∂μ = A * t ^ 2 - 2 * B * t + C := by
      rw [hsub, integral_add (hf2.const_mul _) h2, integral_add (hfg.const_mul _) hg2,
        integral_const_mul, integral_const_mul]
      dsimp only [A, B, C]
      ring
    linarith
  rcases hA.eq_or_lt with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hBne
      have ht := hquad ((C + 1) / (2 * B))
      rw [← hA0, zero_mul, zero_sub] at ht
      have hmul : 2 * B * ((C + 1) / (2 * B)) = C + 1 := by field_simp [hBne]
      linarith
    dsimp only [A, B] at hA0 hB0 ⊢
    have hA0' : ∫ x in s, f x ^ 2 ∂μ = 0 := hA0.symm
    rw [hB0, hA0', zero_mul]
    norm_num
  · have ht := hquad (B / A)
    have hmul : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hmul] at ht
    exact (div_le_iff₀' hA_pos).mp (by linarith)

/-- Cauchy–Schwarz on `[0, 1]` for continuous functions. -/
private lemma interval_cs {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) :
    (∫ x in (0 : ℝ)..1, f x * h x) ^ 2 ≤
      (∫ x in (0 : ℝ)..1, f x ^ 2) * (∫ x in (0 : ℝ)..1, h x ^ 2) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact sq_setIntegral_mul_le measurableSet_Ioc (hf.pow 2).integrableOn_Ioc
    (hh.pow 2).integrableOn_Ioc (hf.mul hh).integrableOn_Ioc

/-- The pointwise sup bound on `[0, 1]`: `g(a)² ≤ ∫₀¹ g² + 2 ∫₀¹ |g| |g'|`. -/
theorem sq_le_integral_add_two_integral {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : Continuous g') {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    g a ^ 2 ≤ (∫ b in (0 : ℝ)..1, g b ^ 2) + 2 * ∫ s in (0 : ℝ)..1, |g s| * |g' s| := by
  have hg_c : Continuous g := continuous_iff_continuousAt.2 fun s ↦ (hg s).continuousAt
  have h2g_c : Continuous fun s ↦ 2 * g s * g' s := (continuous_const.mul hg_c).mul hg'
  have hpt : ∀ b ∈ Icc (0 : ℝ) 1,
      g a ^ 2 ≤ g b ^ 2 + 2 * ∫ s in (0 : ℝ)..1, |g s| * |g' s| := fun b hb ↦ by
    have hftc : g a ^ 2 - g b ^ 2 = ∫ s in b..a, 2 * g s * g' s := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ g s ^ 2)
        (f' := fun s ↦ 2 * g s * g' s) (fun s _ ↦ ?_) (h2g_c.intervalIntegrable b a)
      convert (hg s).pow 2 using 1
      ring
    have hint_bd : |∫ s in b..a, 2 * g s * g' s| ≤
        2 * ∫ s in (0 : ℝ)..1, |g s| * |g' s| := by
      have h_sub : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
          |∫ s in u..v, 2 * g s * g' s| ≤ 2 * ∫ s in (0 : ℝ)..1, |g s| * |g' s| := by
        intro u v hu hv huv
        have h1 : |∫ s in u..v, 2 * g s * g' s| ≤ ∫ s in u..v, |2 * g s * g' s| :=
          intervalIntegral.abs_integral_le_integral_abs huv
        have h2 :
            ∫ s in u..v, |2 * g s * g' s| ≤ ∫ s in (0 : ℝ)..1, |2 * g s * g' s| := by
          rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le zero_le_one]
          have hsub : Ioc u v ⊆ Ioc (0 : ℝ) 1 := fun _ h ↦ ⟨hu.1.trans_lt h.1, h.2.trans hv.2⟩
          exact setIntegral_mono_set
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
              (h2g_c.abs.intervalIntegrable 0 1))
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (Filter.Eventually.of_forall hsub)
        have h3 : ∫ s in (0 : ℝ)..1, |2 * g s * g' s| =
            2 * ∫ s in (0 : ℝ)..1, |g s| * |g' s| := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          ring
        exact h1.trans (h2.trans_eq h3)
      rcases le_total b a with hba | hab
      · exact h_sub hb ha hba
      · rw [intervalIntegral.integral_symm, abs_neg]
        exact h_sub ha hb hab
    rw [← hftc] at hint_bd
    linarith [le_abs_self (g a ^ 2 - g b ^ 2)]
  have hg2_int : IntervalIntegrable (fun b ↦ g b ^ 2) volume 0 1 :=
    (hg_c.pow 2).intervalIntegrable 0 1
  have h1 : ∫ _b in (0 : ℝ)..1, g a ^ 2 = g a ^ 2 := by
    simp [intervalIntegral.integral_const]
  have h2 : ∫ b in (0 : ℝ)..1, (g b ^ 2 + 2 * ∫ s in (0 : ℝ)..1, |g s| * |g' s|) =
      (∫ b in (0 : ℝ)..1, g b ^ 2) + 2 * ∫ s in (0 : ℝ)..1, |g s| * |g' s| := by
    rw [intervalIntegral.integral_add hg2_int intervalIntegrable_const]
    simp [intervalIntegral.integral_const]
  rw [← h1, ← h2]
  exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (hg2_int.add intervalIntegrable_const) hpt

/-- The `L⁶` bound on `[0, 1]` for a function with a continuous derivative `g'`. -/
theorem integral_abs_pow_six_le_of_hasDerivAt {g g' : ℝ → ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g') :
    ∫ x in (0 : ℝ)..1, |g x| ^ 6 ≤
      2 * (∫ x in (0 : ℝ)..1, g x ^ 2) ^ 2 *
        ((∫ x in (0 : ℝ)..1, g x ^ 2) + 4 * ∫ x in (0 : ℝ)..1, g' x ^ 2) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s ↦ (hg s).continuousAt
  set I2 := ∫ x in (0 : ℝ)..1, g x ^ 2 with hI2
  set ID := ∫ x in (0 : ℝ)..1, g' x ^ 2 with hID
  set J := ∫ x in (0 : ℝ)..1, |g x| * |g' x| with hJ
  have hI2nn : 0 ≤ I2 := intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  have hCS : J ^ 2 ≤ I2 * ID := by
    simpa only [sq_abs] using interval_cs hgc.abs hg'.abs
  have hsup : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ^ 6 ≤ (I2 + 2 * J) ^ 2 * g x ^ 2 := fun x hx ↦ by
    have h2 : g x ^ 2 = |g x| ^ 2 := (sq_abs _).symm
    have h6 : |g x| ^ 6 = (g x ^ 2) ^ 2 * g x ^ 2 := by rw [h2]; ring
    rw [h6]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) (sq_le_integral_add_two_integral hg hg' hx) 2)
      (sq_nonneg _)
  have hint6 : IntervalIntegrable (fun x ↦ |g x| ^ 6) volume 0 1 :=
    (hgc.abs.pow 6).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun x ↦ (I2 + 2 * J) ^ 2 * g x ^ 2) volume 0 1 :=
    (continuous_const.mul (hgc.pow 2)).intervalIntegrable 0 1
  have hle := intervalIntegral.integral_mono_on zero_le_one hint6 hint2 hsup
  rw [intervalIntegral.integral_const_mul] at hle
  refine hle.trans ?_
  nlinarith [mul_nonneg hI2nn (sub_nonneg.2 hCS), mul_nonneg hI2nn (sq_nonneg (I2 - 2 * J))]

/-- **One-dimensional `L⁶` bound** (Agmon type): for `g : ℝ → ℝ` of class `C¹`,
`∫₀¹ |g|⁶ ≤ 2 (∫₀¹ g²)² (∫₀¹ g² + 4 ∫₀¹ |g'|²)`. No periodicity is needed. -/
theorem integral_abs_pow_six_le {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∫ x in (0 : ℝ)..1, |g x| ^ 6 ≤
      2 * (∫ x in (0 : ℝ)..1, g x ^ 2) ^ 2 *
        ((∫ x in (0 : ℝ)..1, g x ^ 2) + 4 * ∫ x in (0 : ℝ)..1, |deriv g x| ^ 2) := by
  have h := integral_abs_pow_six_le_of_hasDerivAt (g := g) (g' := deriv g)
    (fun s ↦ ((hg.differentiable one_ne_zero) s).hasDerivAt) (hg.continuous_deriv le_rfl)
  simpa only [sq_abs] using h

end OneDim

section TwoDim

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The point `(s, t)` of the plane, as an element of `EuclideanSpace ℝ (Fin 2)`. -/
private def pt (s t : ℝ) : E2 :=
  s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma pt_zero (s t : ℝ) : pt s t 0 = s := by simp [pt]

private lemma pt_one (s t : ℝ) : pt s t 1 = t := by simp [pt]

private lemma continuous_pt : Continuous fun p : ℝ × ℝ ↦ pt p.1 p.2 := by
  unfold pt; fun_prop

/-- The measurable equivalence `ℝ × ℝ ≃ᵐ ℝ²` preserving Lebesgue measure. -/
private def cellEquiv : ℝ × ℝ ≃ᵐ E2 :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma cellEquiv_measurePreserving : MeasurePreserving cellEquiv volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm).comp
    (volume_preserving_finTwoArrow ℝ).symm

private lemma cellEquiv_apply (p : ℝ × ℝ) : cellEquiv p = pt p.1 p.2 := by
  ext i
  fin_cases i
  · simp [cellEquiv, pt]
  · simp [cellEquiv, pt]

private lemma cellEquiv_preimage : cellEquiv ⁻¹' euclideanCell 2 =
    Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
  ext ⟨s, t⟩
  simp only [mem_preimage, euclideanCell, mem_setOf_eq, Fin.forall_fin_two, cellEquiv_apply,
    pt_zero, pt_one, mem_prod]

/-- Integrals of a continuous function over the unit cell of the plane, as iterated integrals
over `[0, 1]²` in either order. -/
private theorem integral_cell_eq {F : E2 → ℝ} (hF : Continuous F) :
    (∫ x in euclideanCell 2, F x) = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F (pt s t) := by
  have h0 := cellEquiv_measurePreserving.setIntegral_preimage_emb cellEquiv.measurableEmbedding F
    (euclideanCell 2)
  rw [cellEquiv_preimage] at h0
  simp only [cellEquiv_apply] at h0
  have hG : Continuous fun p : ℝ × ℝ ↦ F (pt p.1 p.2) := hF.comp continuous_pt
  have hint : Integrable (fun p : ℝ × ℝ ↦ F (pt p.1 p.2))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [← h0]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  change ∫ p, F (pt p.1 p.2) ∂(((volume : Measure ℝ).prod volume).restrict
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) = _
  rw [← Measure.prod_restrict]
  exact integral_prod _ hint

private theorem integral_cell_eq_swap {F : E2 → ℝ} (hF : Continuous F) :
    (∫ x in euclideanCell 2, F x) = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F (pt s t) := by
  have h0 := cellEquiv_measurePreserving.setIntegral_preimage_emb cellEquiv.measurableEmbedding F
    (euclideanCell 2)
  rw [cellEquiv_preimage] at h0
  simp only [cellEquiv_apply] at h0
  have hG : Continuous fun p : ℝ × ℝ ↦ F (pt p.1 p.2) := hF.comp continuous_pt
  have hint : Integrable (fun p : ℝ × ℝ ↦ F (pt p.1 p.2))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [← h0]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  change ∫ p, F (pt p.1 p.2) ∂(((volume : Measure ℝ).prod volume).restrict
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) = _
  rw [← Measure.prod_restrict]
  exact integral_prod_symm _ hint

private lemma hasDerivAt_fst {v : E2 → ℝ} (hv : ContDiff ℝ 1 v) (s t : ℝ) :
    HasDerivAt (fun r ↦ v (pt r t)) (partialDeriv 0 v (pt s t)) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ pt r t) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) s := by
    have := ((hasDerivAt_id' s).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
      (t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    simpa [pt] using this
  exact (hv.differentiable one_ne_zero (pt s t)).hasFDerivAt.comp_hasDerivAt s h1

private lemma hasDerivAt_snd {v : E2 → ℝ} (hv : ContDiff ℝ 1 v) (s t : ℝ) :
    HasDerivAt (fun r ↦ v (pt s r)) (partialDeriv 1 v (pt s t)) t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ pt s r) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
    have := ((hasDerivAt_id' t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
      (s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simpa [pt] using this
  exact (hv.differentiable one_ne_zero (pt s t)).hasFDerivAt.comp_hasDerivAt t h1

private lemma continuous_partialDeriv {v : E2 → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin 2) :
    Continuous (partialDeriv i v) :=
  (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma cont_slice_fst {G : ℝ → ℝ → ℝ} (hG : Continuous fun p : ℝ × ℝ ↦ G p.1 p.2) :
    Continuous fun t ↦ ∫ b in (0 : ℝ)..1, G b t :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t b ↦ G b t) (hG.comp continuous_swap) 0 1

private lemma cont_slice_snd {G : ℝ → ℝ → ℝ} (hG : Continuous fun p : ℝ × ℝ ↦ G p.1 p.2) :
    Continuous fun s ↦ ∫ b in (0 : ℝ)..1, G s b :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s b ↦ G s b) hG 0 1

private lemma integrableOn_cell {F : E2 → ℝ} (hF : Continuous F) :
    IntegrableOn F (euclideanCell 2) volume :=
  (hF.continuousOn.integrableOn_compact (CellCalculus.isCompact_closedCell 2)).mono_set
    fun x hx i ↦ Ioc_subset_Icc_self (hx i)

private lemma cell_cs {f h : E2 → ℝ} (hf : Continuous f) (hh : Continuous h) :
    (∫ x in euclideanCell 2, f x * h x) ^ 2 ≤
      (∫ x in euclideanCell 2, f x ^ 2) * (∫ x in euclideanCell 2, h x ^ 2) :=
  sq_setIntegral_mul_le (CellCalculus.measurableSet_euclideanCell 2)
    (integrableOn_cell (hf.pow 2)) (integrableOn_cell (hh.pow 2)) (integrableOn_cell (hf.mul hh))

private lemma alg_ineq {Q N K0 K1 D0 D1 : ℝ} (hQ : Q ≤ (N + 2 * K0) * (N + 2 * K1))
    (h0 : K0 ^ 2 ≤ N * D0) (h1 : K1 ^ 2 ≤ N * D1) (hN : 0 ≤ N) :
    Q ≤ 4 * (N * (D0 + D1) + N ^ 2) := by
  nlinarith [sq_nonneg (N - K0 - K1), sq_nonneg (K0 - K1), sq_nonneg N]

/-- **Ladyzhenskaya's inequality on the unit cell of the torus model.** For `v` of class `C¹` on
`ℝ²` (in particular for `ℤ²`-periodic `v`),
`∫_{(0,1]²} |v|⁴ ≤ 4 (∫ v² · ∫ ((∂₀v)² + (∂₁v)²) + (∫ v²)²)`. -/
theorem integral_abs_pow_four_le_euclideanCell {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv : ContDiff ℝ 1 v) :
    ∫ x in euclideanCell 2, |v x| ^ 4 ≤
      4 * ((∫ x in euclideanCell 2, v x ^ 2) *
            (∫ x in euclideanCell 2, (partialDeriv 0 v x ^ 2 + partialDeriv 1 v x ^ 2)) +
          (∫ x in euclideanCell 2, v x ^ 2) ^ 2) := by
  have hvc : Continuous v := hv.continuous
  have hp0 := continuous_partialDeriv hv 0
  have hp1 := continuous_partialDeriv hv 1
  -- the two sup bounds
  let A : ℝ → ℝ := fun t ↦ (∫ b in (0 : ℝ)..1, v (pt b t) ^ 2) +
    2 * ∫ b in (0 : ℝ)..1, |v (pt b t)| * |partialDeriv 0 v (pt b t)|
  let B : ℝ → ℝ := fun s ↦ (∫ b in (0 : ℝ)..1, v (pt s b) ^ 2) +
    2 * ∫ b in (0 : ℝ)..1, |v (pt s b)| * |partialDeriv 1 v (pt s b)|
  have hc1 : Continuous fun p : ℝ × ℝ ↦ v (pt p.1 p.2) ^ 2 := (hvc.comp continuous_pt).pow 2
  have hc2 : Continuous fun p : ℝ × ℝ ↦ |v (pt p.1 p.2)| * |partialDeriv 0 v (pt p.1 p.2)| :=
    (hvc.comp continuous_pt).abs.mul (hp0.comp continuous_pt).abs
  have hc3 : Continuous fun p : ℝ × ℝ ↦ |v (pt p.1 p.2)| * |partialDeriv 1 v (pt p.1 p.2)| :=
    (hvc.comp continuous_pt).abs.mul (hp1.comp continuous_pt).abs
  have hc4 : Continuous fun p : ℝ × ℝ ↦ |v (pt p.1 p.2)| ^ 4 := (hvc.comp continuous_pt).abs.pow 4
  have hcA1 : Continuous fun t ↦ ∫ b in (0 : ℝ)..1, v (pt b t) ^ 2 :=
    cont_slice_fst (G := fun s t ↦ v (pt s t) ^ 2) hc1
  have hcA2 : Continuous fun t ↦
      ∫ b in (0 : ℝ)..1, |v (pt b t)| * |partialDeriv 0 v (pt b t)| :=
    cont_slice_fst (G := fun s t ↦ |v (pt s t)| * |partialDeriv 0 v (pt s t)|) hc2
  have hcA3 : Continuous fun t ↦
      2 * ∫ b in (0 : ℝ)..1, |v (pt b t)| * |partialDeriv 0 v (pt b t)| :=
    continuous_const.mul hcA2
  have hcB1 : Continuous fun s ↦ ∫ b in (0 : ℝ)..1, v (pt s b) ^ 2 :=
    cont_slice_snd (G := fun s t ↦ v (pt s t) ^ 2) hc1
  have hcB2 : Continuous fun s ↦
      ∫ b in (0 : ℝ)..1, |v (pt s b)| * |partialDeriv 1 v (pt s b)| :=
    cont_slice_snd (G := fun s t ↦ |v (pt s t)| * |partialDeriv 1 v (pt s t)|) hc3
  have hcB3 : Continuous fun s ↦
      2 * ∫ b in (0 : ℝ)..1, |v (pt s b)| * |partialDeriv 1 v (pt s b)| :=
    continuous_const.mul hcB2
  have hAc : Continuous A := hcA1.add hcA3
  have hBc : Continuous B := hcB1.add hcB3
  have hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, v (pt s t) ^ 2 ≤ A t := fun s hs t ↦
    sq_le_integral_add_two_integral (g := fun r ↦ v (pt r t))
      (g' := fun r ↦ partialDeriv 0 v (pt r t)) (fun r ↦ hasDerivAt_fst hv r t)
      (hp0.comp (continuous_pt.comp (continuous_id.prodMk continuous_const))) hs
  have hB : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, v (pt s t) ^ 2 ≤ B s := fun s t ht ↦
    sq_le_integral_add_two_integral (g := fun r ↦ v (pt s r))
      (g' := fun r ↦ partialDeriv 1 v (pt s r)) (fun r ↦ hasDerivAt_snd hv s r)
      (hp1.comp (continuous_pt.comp (continuous_const.prodMk continuous_id))) ht
  have hmain : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |v (pt s t)| ^ 4 ≤ A t * B s := fun s hs t ht ↦ by
    have h4 : |v (pt s t)| ^ 4 = v (pt s t) ^ 2 * v (pt s t) ^ 2 := by
      rw [show |v (pt s t)| ^ 4 = (|v (pt s t)| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [h4]
    exact mul_le_mul (hA s hs t) (hB s t ht) (sq_nonneg _) ((sq_nonneg _).trans (hA s hs t))
  -- integrate
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1, |v (pt s t)| ^ 4 ≤
      (∫ t in (0 : ℝ)..1, A t) * B s := fun s hs ↦ by
    have hi1 : IntervalIntegrable (fun t ↦ |v (pt s t)| ^ 4) volume 0 1 :=
      (hc4.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t ↦ A t * B s) volume 0 1 :=
      (hAc.mul continuous_const).intervalIntegrable 0 1
    have := intervalIntegral.integral_mono_on zero_le_one hi1 hi2 (fun t ht ↦ hmain s hs t ht)
    rwa [intervalIntegral.integral_mul_const] at this
  have houter : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, |v (pt s t)| ^ 4 ≤
      (∫ t in (0 : ℝ)..1, A t) * ∫ s in (0 : ℝ)..1, B s := by
    have hc5 : Continuous fun s ↦ ∫ t in (0 : ℝ)..1, |v (pt s t)| ^ 4 :=
      cont_slice_snd (G := fun s t ↦ |v (pt s t)| ^ 4) hc4
    have hi1 : IntervalIntegrable (fun s ↦ ∫ t in (0 : ℝ)..1, |v (pt s t)| ^ 4) volume 0 1 :=
      hc5.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun s ↦ (∫ t in (0 : ℝ)..1, A t) * B s) volume 0 1 :=
      (continuous_const.mul hBc).intervalIntegrable 0 1
    have := intervalIntegral.integral_mono_on zero_le_one hi1 hi2 hinner
    rwa [intervalIntegral.integral_const_mul] at this
  -- evaluate the integrals of `A` and `B`
  have e1 : (∫ x in euclideanCell 2, v x ^ 2) =
      ∫ t in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, v (pt b t) ^ 2 :=
    integral_cell_eq_swap (hvc.pow 2)
  have e2 : (∫ x in euclideanCell 2, |v x| * |partialDeriv 0 v x|) =
      ∫ t in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, |v (pt b t)| * |partialDeriv 0 v (pt b t)| :=
    integral_cell_eq_swap (hvc.abs.mul hp0.abs)
  have e3 : (∫ x in euclideanCell 2, v x ^ 2) =
      ∫ s in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, v (pt s b) ^ 2 :=
    integral_cell_eq (hvc.pow 2)
  have e4 : (∫ x in euclideanCell 2, |v x| * |partialDeriv 1 v x|) =
      ∫ s in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, |v (pt s b)| * |partialDeriv 1 v (pt s b)| :=
    integral_cell_eq (hvc.abs.mul hp1.abs)
  have e5 : (∫ x in euclideanCell 2, |v x| ^ 4) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, |v (pt s t)| ^ 4 :=
    integral_cell_eq (hvc.abs.pow 4)
  have hintA : ∫ t in (0 : ℝ)..1, A t =
      (∫ x in euclideanCell 2, v x ^ 2) +
        2 * ∫ x in euclideanCell 2, |v x| * |partialDeriv 0 v x| := by
    change ∫ t in (0 : ℝ)..1, ((∫ b in (0 : ℝ)..1, v (pt b t) ^ 2) +
      2 * ∫ b in (0 : ℝ)..1, |v (pt b t)| * |partialDeriv 0 v (pt b t)|) = _
    rw [intervalIntegral.integral_add (hcA1.intervalIntegrable 0 1) (hcA3.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, e1, e2]
  have hintB : ∫ s in (0 : ℝ)..1, B s =
      (∫ x in euclideanCell 2, v x ^ 2) +
        2 * ∫ x in euclideanCell 2, |v x| * |partialDeriv 1 v x| := by
    change ∫ s in (0 : ℝ)..1, ((∫ b in (0 : ℝ)..1, v (pt s b) ^ 2) +
      2 * ∫ b in (0 : ℝ)..1, |v (pt s b)| * |partialDeriv 1 v (pt s b)|) = _
    rw [intervalIntegral.integral_add (hcB1.intervalIntegrable 0 1) (hcB3.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, e3, e4]
  have hQ : ∫ x in euclideanCell 2, |v x| ^ 4 ≤
      ((∫ x in euclideanCell 2, v x ^ 2) +
          2 * ∫ x in euclideanCell 2, |v x| * |partialDeriv 0 v x|) *
        ((∫ x in euclideanCell 2, v x ^ 2) +
          2 * ∫ x in euclideanCell 2, |v x| * |partialDeriv 1 v x|) := by
    rw [e5, ← hintA, ← hintB]
    exact houter
  -- Cauchy–Schwarz and algebra
  have hNnn : 0 ≤ ∫ x in euclideanCell 2, v x ^ 2 :=
    setIntegral_nonneg (CellCalculus.measurableSet_euclideanCell 2) fun x _ ↦ sq_nonneg _
  have hD0 : (∫ x in euclideanCell 2, |v x| * |partialDeriv 0 v x|) ^ 2 ≤
      (∫ x in euclideanCell 2, v x ^ 2) * ∫ x in euclideanCell 2, partialDeriv 0 v x ^ 2 := by
    simpa only [sq_abs] using cell_cs hvc.abs hp0.abs
  have hD1 : (∫ x in euclideanCell 2, |v x| * |partialDeriv 1 v x|) ^ 2 ≤
      (∫ x in euclideanCell 2, v x ^ 2) * ∫ x in euclideanCell 2, partialDeriv 1 v x ^ 2 := by
    simpa only [sq_abs] using cell_cs hvc.abs hp1.abs
  have hsplit : (∫ x in euclideanCell 2, (partialDeriv 0 v x ^ 2 + partialDeriv 1 v x ^ 2)) =
      (∫ x in euclideanCell 2, partialDeriv 0 v x ^ 2) +
        ∫ x in euclideanCell 2, partialDeriv 1 v x ^ 2 :=
    integral_add (integrableOn_cell (hp0.pow 2)) (integrableOn_cell (hp1.pow 2))
  rw [hsplit]
  exact alg_ineq hQ hD0 hD1 hNnn

end TwoDim

end AnalysisBase.Sobolev
