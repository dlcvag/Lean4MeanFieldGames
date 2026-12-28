/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceWeights
import Papers.GomesRicciardi2026.DualityMain

/-!
# The bound on the source and on the boundary values (packet P9, paper 1862–1906)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition. The
only extra hypothesis is `LateralHolder` (`RelaxedExistenceBounds`, proved by `lateralHolder`),
used for the lateral positive part.

`smooth_bounds`: for `E ∈ ℝ` there is `K` such that every `v ∈ C¹(Q̄_T)` with `v(T) = u_T` and
`𝓘(v) ≤ E` satisfies, for `α = clipSrc v`:

* `‖α‖_{L^{q'}} ≤ K` (1901–1906),
* `∫∫ F*(α) ≤ K`,
* `∫ |v(0)| dx + ∬_{lateral} |v| ≤ K` (`boundary`, 1889–1900).

The constants depend on `E` and on the data only (`C`, `Cd`, `T`, `|Ω|`, `∫|u_T|`, the constant of
`LateralHolder`). The mass factor of `GR-MASS-FACTOR` does not appear.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Alpha

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C Cd : ℝ}

/-- The values of a `C¹` pair on the lateral boundary are integrable. -/
theorem C1Cyl.integrable_lateral (v : C1Cyl a b T) (hab : ∀ i, a i ≤ b i)
    {g : SpaceTime (n + 1) → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ z ∈ lateralSet a b T, |g z| ≤ B) :
    Integrable g (lateralMeasure a b T) := by
  refine Integrable.of_bound hg.aestronglyMeasurable B ?_
  filter_upwards [ae_lateralSet a b T hab] with z hz
  rw [Real.norm_eq_abs]; exact hB z hz

theorem smooth_bounds (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hLH : LateralHolder a b T H uT q) (E : ℝ) :
    ∃ K : ℝ, ∀ v : C1Cyl a b T, v ∈ termSet a b T uT → primalI f H m0 j v ≤ E →
      (eLpNorm (clipSrc f H v) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)).toReal ≤ K ∧
      (∫ z, Fstar f z.1 z.2 (clipSrc f H v z) ∂(cylMeasure a b T)) ≤ K ∧
      (∫ x, |v.val (0, x)| ∂(boxMeasure a b)) + ∫ z, |v.val z| ∂(lateralMeasure a b T) ≤ K := by
  classical
  have hT := hp.time_pos
  have hab := hp.box_nondeg
  have hab' : ∀ i, a i ≤ b i := fun i => (hab i).le
  have hq := hp.q_gt
  have he1 : 1 ≤ conjExp q := (one_lt_conjExp hq).le
  have he := conjExp_pos hq
  have hCd := hpos.C_pos
  obtain ⟨CL, hCL⟩ := hLH
  obtain ⟨c, c2, hc, hc2, hcoer⟩ := Fstar_coercive hp
  set μ := cylMeasure a b T with hμ
  set ν := boxMeasure a b with hν
  set σ := lateralMeasure a b T with hσ
  set cu : ℝ := (∫ x, |uT x| ∂ν) + C * μ.real univ with hcu
  set a1 : ℝ := μ.real univ ^ (1 - 1 / conjExp q) with ha1
  have ha10 : 0 ≤ a1 := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hμr : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hcu0 : 0 ≤ cu := by
    have : 0 ≤ ∫ x, |uT x| ∂ν := integral_nonneg fun x => abs_nonneg _
    have := hp.C_pos
    positivity
  set CL' : ℝ := |CL| with hCL'
  set L : ℝ := E + Cd * (cu + CL') + c2 * μ.real univ with hL
  set c3 : ℝ := Cd * (a1 + CL') with hc3
  have hc30 : 0 ≤ c3 := by positivity
  set K0 : ℝ := max 1 (((|L| + 2 * c3) / c) ^ (conjExp q - 1)⁻¹) with hK0
  -- the bounds of the weights
  have hm0w : ∀ᵐ x ∂ν, Cd⁻¹ ≤ m0 x ∧ m0 x ≤ Cd := by
    filter_upwards [ae_boxOpen a b] with x hx using hpos.m0_bounds x hx
  have hjw : ∀ᵐ z ∂σ, Cd⁻¹ ≤ j z ∧ j z ≤ Cd := by
    filter_upwards [ae_lateralSet a b T hab'] with z hz using hpos.j_bounds z hz
  have hm0I : Integrable m0 ν := integrable_m0 hp hpos
  have hjI : Integrable j σ := integrable_j hp hpos
  -- the bound `K` of the first two claims
  refine ⟨max K0 (max (E + Cd * (cu + a1 * K0 + CL' * (K0 + 1)))
      (((1 + Cd ^ 2) * (cu + a1 * K0 + CL' * (K0 + 1)) + Cd * E))), ?_⟩
  intro v hv hE
  set S := clipSrc f H v with hSdef
  have hS : MemLp S (ENNReal.ofReal (conjExp q)) μ := clipSrc_memLp hp v
  have hAS : ∀ z ∈ cylinder a b T, -(v.dt z) + H z.2 (v.grad z) ≤ S z := fun z _ => le_clipSrc v z
  set M : ℝ := (eLpNorm S (ENNReal.ofReal (conjExp q)) μ).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  -- the functional
  have hX : (∫ z, Fstar f z.1 z.2 (S z) ∂μ) - (∫ x, v.val (0, x) * m0 x ∂ν) -
      (∫ z, j z * v.val z ∂σ) ≤ E := by
    have := hE
    unfold primalI at this
    rw [hSdef, integral_Fstar_clip hp v]
    exact this
  have hX0 : 0 ≤ ∫ z, Fstar f z.1 z.2 (S z) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact Fstar_nonneg hp ⟨hz.1.1.le, hz.1.2.le⟩ hz.2 _
  -- positive parts
  have hP0 := v0_pos_bound hp v hv hS hAS
  have hSabs := integral_abs_le_eLpNorm he1 hS
  have hPl := hCL v S hv hS hAS
  have hPl0 : 0 ≤ ∫ z, max (v.val z) 0 ∂σ := integral_nonneg fun z => le_max_right _ _
  have hP00 : 0 ≤ ∫ x, max (v.val (0, x)) 0 ∂ν := integral_nonneg fun z => le_max_right _ _
  have hCLM : CL * (M + 1) ≤ CL' * (M + 1) := by
    have : CL ≤ CL' := le_abs_self CL
    nlinarith
  -- integrability for the weighted splits
  have hv0m : Measurable fun x => v.val (0, x) := v.measurable_val.comp measurable_prodMk_left
  have hv0b : ∀ x ∈ boxOpen a b, |v.val (0, x)| ≤ ‖v‖ := fun x hx =>
    v.abs_val_le ⟨⟨le_rfl, hT.le⟩, boxOpen_subset a b hx⟩
  have hv0I : Integrable (fun x => v.val (0, x)) ν := by
    refine Integrable.of_bound hv0m.aestronglyMeasurable ‖v‖ ?_
    filter_upwards [ae_boxOpen a b] with x hx
    rw [Real.norm_eq_abs]; exact hv0b x hx
  have hv0mI : Integrable (fun x => v.val (0, x) * m0 x) ν := by
    refine (hm0I.norm.const_mul ‖v‖).mono' (hv0m.aestronglyMeasurable.mul hm0I.aestronglyMeasurable)
      ?_
    filter_upwards [ae_boxOpen a b] with x hx
    rw [norm_mul]
    have h1 : ‖v.val (0, x)‖ ≤ ‖v‖ := by rw [Real.norm_eq_abs]; exact hv0b x hx
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hvlb : ∀ z ∈ lateralSet a b T, |v.val z| ≤ ‖v‖ := fun z hz =>
    v.abs_val_le (lateralSet_subset a b T hz)
  have hvlI : Integrable v.val σ := v.integrable_lateral hab' v.measurable_val hvlb
  have hjvI : Integrable (fun z => v.val z * j z) σ := by
    refine (hjI.norm.const_mul ‖v‖).mono' (v.measurable_val.aestronglyMeasurable.mul
      hjI.aestronglyMeasurable) ?_
    filter_upwards [ae_lateralSet a b T hab'] with z hz
    rw [norm_mul]
    have h1 : ‖v.val z‖ ≤ ‖v‖ := by rw [Real.norm_eq_abs]; exact hvlb z hz
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  obtain ⟨hs1, hs2⟩ := weighted_split hCd hm0w hv0I hv0mI
  obtain ⟨hs3, hs4⟩ := weighted_split hCd hjw hvlI hjvI
  have hjv : (∫ z, j z * v.val z ∂σ) = ∫ z, v.val z * j z ∂σ :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [hjv] at hX
  -- coercivity
  have hcoerI : c * M ^ conjExp q - c2 * μ.real univ ≤ ∫ z, Fstar f z.1 z.2 (S z) ∂μ := by
    have hSn := hS.integrable_norm_rpow (ENNReal.ofReal_pos.2 he).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal he.le] at hSn
    have hF := integrable_Fstar_comp hp hS
    have hle : (∫ z, (c * ‖S z‖ ^ conjExp q - c2) ∂μ) ≤ ∫ z, Fstar f z.1 z.2 (S z) ∂μ := by
      refine integral_mono_ae ((hSn.const_mul c).sub (integrable_const c2)) hF ?_
      filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
      have := hcoer z.1 ⟨hz.1.1.le, hz.1.2.le⟩ z.2 hz.2 (S z) (clipSrc_ge_neg hp v hz)
      rw [Real.norm_eq_abs]; exact this
    have heq : (∫ z, (c * ‖S z‖ ^ conjExp q - c2) ∂μ) =
        c * M ^ conjExp q - c2 * μ.real univ := by
      rw [integral_sub (hSn.const_mul c) (integrable_const c2), integral_const_mul,
        integral_norm_rpow_eq he1 hS.aestronglyMeasurable, integral_const]
      simp only [smul_eq_mul]
      rw [← hM]
      ring
    linarith
  -- upper bound of the functional by the positive parts
  have hXle : ∫ z, Fstar f z.1 z.2 (S z) ∂μ ≤ E + Cd * ((∫ x, max (v.val (0, x)) 0 ∂ν) +
      ∫ z, max (v.val z) 0 ∂σ) := by
    have : (∫ x, v.val (0, x) * m0 x ∂ν) + ∫ z, v.val z * j z ∂σ ≤
        Cd * ((∫ x, max (v.val (0, x)) 0 ∂ν) + ∫ z, max (v.val z) 0 ∂σ) := by
      linarith
    linarith
  have hPle : (∫ x, max (v.val (0, x)) 0 ∂ν) + ∫ z, max (v.val z) 0 ∂σ ≤
      cu + a1 * M + CL' * (M + 1) := by
    have h1 : ∫ z, |S z| ∂μ ≤ a1 * M := by rw [mul_comm]; exact hSabs
    have : ∫ x, max (v.val (0, x)) 0 ∂ν ≤ cu + a1 * M := by
      have := hP0; rw [hcu]; linarith
    linarith
  -- the bound on `M`
  have hq' : 1 < conjExp q := one_lt_conjExp hq
  have hPbd : (∫ x, max (v.val (0, x)) 0 ∂ν) + (∫ z, max (v.val z) 0 ∂σ) ≤
      cu + a1 * M + CL' * (M + 1) := by
    have h1 : ∫ z, |S z| ∂μ ≤ a1 * M := by rw [mul_comm]; exact hSabs
    have h2 : ∫ x, max (v.val (0, x)) 0 ∂ν ≤ cu + a1 * M := by
      have := hP0; rw [hcu]; linarith
    linarith
  have hMb : M ≤ K0 := by
    refine norm_le_of_rpow_le hq' hc hc30 hM0 ?_
    have h5 : Cd * (cu + a1 * M + CL' * (M + 1)) ≤
        Cd * (cu + CL') + Cd * (a1 + CL') * (M + 1) := by
      nlinarith [mul_nonneg hCd.le ha10, mul_nonneg hCd.le (abs_nonneg CL)]
    have h6 := mul_le_mul_of_nonneg_left hPbd hCd.le
    rw [hL, hc3]
    linarith
  have hmono : cu + a1 * M + CL' * (M + 1) ≤ cu + a1 * K0 + CL' * (K0 + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hMb ha10
    have h2 := mul_le_mul_of_nonneg_left (by linarith : M + 1 ≤ K0 + 1) (abs_nonneg CL)
    linarith
  have hK1 : (E + Cd * (cu + a1 * K0 + CL' * (K0 + 1))) ≤ max K0 (max (E + Cd * (cu + a1 * K0 +
      CL' * (K0 + 1))) (((1 + Cd ^ 2) * (cu + a1 * K0 + CL' * (K0 + 1)) + Cd * E))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hK2 : ((1 + Cd ^ 2) * (cu + a1 * K0 + CL' * (K0 + 1)) + Cd * E) ≤ max K0 (max (E + Cd *
      (cu + a1 * K0 + CL' * (K0 + 1))) (((1 + Cd ^ 2) * (cu + a1 * K0 + CL' * (K0 + 1)) +
      Cd * E))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨le_trans hMb (le_max_left _ _), ?_, ?_⟩
  · have h6 := mul_le_mul_of_nonneg_left (hPbd.trans hmono) hCd.le
    exact le_trans (by linarith) hK1
  · have hsum : (∫ x, |v.val (0, x)| ∂ν) + ∫ z, |v.val z| ∂σ ≤
        (1 + Cd ^ 2) * ((∫ x, max (v.val (0, x)) 0 ∂ν) + ∫ z, max (v.val z) 0 ∂σ) + Cd * E := by
      have hA : -((∫ x, v.val (0, x) * m0 x ∂ν) + ∫ z, v.val z * j z ∂σ) ≤ E := by
        linarith
      have := mul_le_mul_of_nonneg_left hA hCd.le
      linarith
    have h7 := mul_le_mul_of_nonneg_left (hPbd.trans hmono) (by positivity : 0 ≤ 1 + Cd ^ 2)
    exact le_trans (by linarith) hK2

end Alpha

end GomesRicciardiChallenge
end
