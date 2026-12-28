/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.RectangleTrace

/-! # Limits of pairings with derivatives of zero-trace approximations on a rectangle

This module proves Lemma 3.8 (`lem:limit_bv`, `main.tex` lines 943–957, proof in Appendix A,
lines 1502–1538) of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, on an
open planar rectangle `Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`).

## Main declarations

* `AnalysisBase.BoundedVariation.tendsto_integral_mul_deriv_t_of_zero_trace`: coordinate limit in
  the first (`t`) variable for `L¹` approximations with zero trace on the sides `t = a` and `t = b`,
  uniformly `L¹`-bounded `t`-derivatives and uniformly converging continuous test functions on
  `Icc a b ×ˢ Icc c d`.
* `AnalysisBase.BoundedVariation.tendsto_integral_mul_deriv_x_of_zero_trace`: coordinate limit in
  the second (`x`) variable.
* `AnalysisBase.BoundedVariation.exists_traces_and_tendsto_integral_mul_deriv_of_memBV`: combined
  statement for `f` in `MemBV` on `Ω`, obtaining the four traces from
  `AnalysisBase.BoundedVariation.exists_rectangle_bv_traces` and proving both coordinate limits.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-! ### Private helpers: Stone–Weierstrass approximation and a Jordan-integral bound -/

/-- Every function continuous on a compact rectangle `K = Icc a b ×ˢ Icc c d` can be approximated
uniformly on `K` by globally `C¹` functions on `ℝ × ℝ`. -/
private theorem exists_contDiff_one_uniform_approx_rect {a b c d : ℝ}
    {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b ×ˢ Icc c d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 Φ ∧
      ∀ z ∈ Icc a b ×ˢ Icc c d, |Φ z - φ z| < ε := by
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := {g : C(K, ℝ) | ∃ Φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 Φ ∧ ∀ z : K, g z = Φ z}
      mul_mem' := by
        rintro g₁ g₂ ⟨Φ₁, h₁, rfl_1⟩ ⟨Φ₂, h₂, rfl_2⟩
        exact ⟨fun z => Φ₁ z * Φ₂ z, h₁.mul h₂, fun z => by simp [rfl_1 z, rfl_2 z]⟩
      one_mem' := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
      add_mem' := by
        rintro g₁ g₂ ⟨Φ₁, h₁, rfl_1⟩ ⟨Φ₂, h₂, rfl_2⟩
        exact ⟨fun z => Φ₁ z + Φ₂ z, h₁.add h₂, fun z => by simp [rfl_1 z, rfl_2 z]⟩
      zero_mem' := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩ }
  have hsep : A.SeparatesPoints := by
    intro z₁ z₂ hne
    have hval : (z₁ : ℝ × ℝ) ≠ (z₂ : ℝ × ℝ) := fun h => hne (Subtype.ext h)
    by_cases h1 : (z₁ : ℝ × ℝ).1 ≠ (z₂ : ℝ × ℝ).1
    · refine ⟨fun z : K => (z : ℝ × ℝ).1, ?_, h1⟩
      exact ⟨⟨fun z : K => (z : ℝ × ℝ).1, continuous_fst.comp continuous_subtype_val⟩,
        ⟨Prod.fst, contDiff_fst, fun _ => rfl⟩, rfl⟩
    · push Not at h1
      have h2 : (z₁ : ℝ × ℝ).2 ≠ (z₂ : ℝ × ℝ).2 := fun h2 => hval (Prod.ext h1 h2)
      refine ⟨fun z : K => (z : ℝ × ℝ).2, ?_, h2⟩
      exact ⟨⟨fun z : K => (z : ℝ × ℝ).2, continuous_snd.comp continuous_subtype_val⟩,
        ⟨Prod.snd, contDiff_snd, fun _ => rfl⟩, rfl⟩
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let φK : C(K, ℝ) := ⟨fun z : K => φ z, hφ.domRestrict⟩
  have hcl : φK ∈ closure (A : Set C(K, ℝ)) := by
    change φK ∈ A.topologicalClosure
    rw [hdense]
    trivial
  obtain ⟨g, hgA, hgdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
  obtain ⟨Φ, hΦ_cd, hgΦ⟩ := hgA
  refine ⟨Φ, hΦ_cd, fun z hz => ?_⟩
  have hdist_le : dist (φK ⟨z, hz⟩) (g ⟨z, hz⟩) ≤ dist φK g :=
    ContinuousMap.dist_apply_le_dist (f := φK) (g := g) ⟨z, hz⟩
  have hlt : dist (φK ⟨z, hz⟩) (g ⟨z, hz⟩) < ε := lt_of_le_of_lt hdist_le hgdist
  rw [Real.dist_eq, abs_sub_comm] at hlt
  rw [hgΦ ⟨z, hz⟩] at hlt
  exact hlt

/-- Bound on the Jordan integral of `ψ` against a signed measure supported on `Ioo a b ×ˢ Ioo c d`
in terms of its supremum on `Icc a b ×ˢ Icc c d`. -/
private theorem abs_jordanInt_le_of_bound_rect {a b c d : ℝ}
    {μ : SignedMeasure (ℝ × ℝ)}
    (hdisj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ A = 0)
    {ψ : ℝ × ℝ → ℝ}
    {ε : ℝ} (hbound : ∀ z ∈ Icc a b ×ˢ Icc c d, |ψ z| ≤ ε) :
    |(∫ z, ψ z ∂μ.toJordanDecomposition.posPart) -
        ∫ z, ψ z ∂μ.toJordanDecomposition.negPart| ≤
      ((μ.toJordanDecomposition.posPart univ).toReal +
        (μ.toJordanDecomposition.negPart univ).toReal) * ε := by
  have hΩ_meas : MeasurableSet (Ioo a b ×ˢ Ioo c d) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  obtain ⟨hpos0, hneg0⟩ := jordan_compl_eq_zero hΩ_meas hdisj
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ Icc a b ×ˢ Icc c d :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have bound_part : ∀ (ν : Measure (ℝ × ℝ)), IsFiniteMeasure ν →
      ν (Ioo a b ×ˢ Ioo c d)ᶜ = 0 →
      |∫ z, ψ z ∂ν| ≤ (ν univ).toReal * ε := by
    intro ν hfin hν0
    have hae : ∀ᵐ z ∂ν, ‖ψ z‖ ≤ ε := by
      have hmem : ∀ᵐ z ∂ν, z ∈ Ioo a b ×ˢ Ioo c d := by rw [ae_iff]; exact hν0
      exact hmem.mono fun z hz => by simpa [Real.norm_eq_abs] using hbound z (hsub hz)
    have hle := norm_integral_le_of_norm_le_const hae
    simpa [Real.norm_eq_abs, Measure.real, mul_comm] using hle
  have h1 := bound_part _ inferInstance hpos0
  have h2 := bound_part _ inferInstance hneg0
  calc
    |(∫ z, ψ z ∂μ.toJordanDecomposition.posPart) -
        ∫ z, ψ z ∂μ.toJordanDecomposition.negPart|
      ≤ |∫ z, ψ z ∂μ.toJordanDecomposition.posPart| +
        |∫ z, ψ z ∂μ.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ (μ.toJordanDecomposition.posPart univ).toReal * ε +
        (μ.toJordanDecomposition.negPart univ).toReal * ε := add_le_add h1 h2
    _ = ((μ.toJordanDecomposition.posPart univ).toReal +
        (μ.toJordanDecomposition.negPart univ).toReal) * ε := by ring

/-- Helper: integrability of a product of an `L¹` function on `Ω` with a function continuous on
the compact closure `K = Icc a b ×ˢ Icc c d`. -/
private theorem integrableOn_mul_continuousOn_rect {a b c d : ℝ}
    {g ψ : ℝ × ℝ → ℝ} (hg : IntegrableOn g (Ioo a b ×ˢ Ioo c d) volume)
    (hψ : ContinuousOn ψ (Icc a b ×ˢ Icc c d)) :
    IntegrableOn (fun z => ψ z * g z) (Ioo a b ×ˢ Ioo c d) volume := by
  have hK_cpt : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn hψ
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ Icc a b ×ˢ Icc c d :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hΩ_meas : MeasurableSet (Ioo a b ×ˢ Ioo c d) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  refine hg.bdd_mul (c := C) ((hψ.mono hsub).aestronglyMeasurable hΩ_meas) ?_
  filter_upwards [ae_restrict_mem hΩ_meas] with z hz
  exact hC z (hsub hz)

/-- Helper: interval integrability of `f_side * ψ(side, ·)` on `c..d` for `f_side ∈ L¹(Ioo c d)`
and `ψ` continuous on `Icc a b ×ˢ Icc c d`. -/
private theorem intervalIntegrable_side_t {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f_a f_b : ℝ → ℝ} (hfa : IntegrableOn f_a (Ioo c d) volume)
    (hfb : IntegrableOn f_b (Ioo c d) volume)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun x => f_b x * ψ (b, x) - f_a x * ψ (a, x)) volume c d := by
  have hK_cpt : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn hψ
  have side_int : ∀ {s : ℝ} (hs : s ∈ Icc a b) {g : ℝ → ℝ},
      IntegrableOn g (Ioo c d) volume →
      IntervalIntegrable (fun x => g x * ψ (s, x)) volume c d := by
    intro s hs g hg
    have hcont : ContinuousOn (fun x => ψ (s, x)) (Ioo c d) :=
      hψ.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs, Ioo_subset_Icc_self hx⟩
    have hgψ : IntegrableOn (fun x => g x * ψ (s, x)) (Ioo c d) volume := by
      refine (hg.bdd_mul (c := C) (hcont.aestronglyMeasurable measurableSet_Ioo) ?_).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hC (s, x) ⟨hs, Ioo_subset_Icc_self hx⟩
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le]
    exact hgψ
  exact (side_int (right_mem_Icc.mpr hab.le) hfb).sub (side_int (left_mem_Icc.mpr hab.le) hfa)

/-- Helper: interval integrability of `f_side * ψ(·, side)` on `a..b` for `f_side ∈ L¹(Ioo a b)`
and `ψ` continuous on `Icc a b ×ˢ Icc c d`. -/
private theorem intervalIntegrable_side_x {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f_c f_d : ℝ → ℝ} (hfc : IntegrableOn f_c (Ioo a b) volume)
    (hfd : IntegrableOn f_d (Ioo a b) volume)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun t => f_d t * ψ (t, d) - f_c t * ψ (t, c)) volume a b := by
  have hK_cpt : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn hψ
  have side_int : ∀ {s : ℝ} (hs : s ∈ Icc c d) {g : ℝ → ℝ},
      IntegrableOn g (Ioo a b) volume →
      IntervalIntegrable (fun t => g t * ψ (t, s)) volume a b := by
    intro s hs g hg
    have hcont : ContinuousOn (fun t => ψ (t, s)) (Ioo a b) :=
      hψ.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨Ioo_subset_Icc_self ht, hs⟩
    have hgψ : IntegrableOn (fun t => g t * ψ (t, s)) (Ioo a b) volume := by
      refine (hg.bdd_mul (c := C) (hcont.aestronglyMeasurable measurableSet_Ioo) ?_).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hC (t, s) ⟨Ioo_subset_Icc_self ht, hs⟩
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    exact hgψ
  exact (side_int (right_mem_Icc.mpr hcd.le) hfd).sub (side_int (left_mem_Icc.mpr hcd.le) hfc)

/-! ### Public theorems -/

/-- **BV pairing limit lemma on a rectangle, first (`t`) coordinate** (Lemma 3.8, `lem:limit_bv`,
`main.tex` lines 943–957 and Appendix A, lines 1502–1538 of Almadeh, Bakaryan, Gomes and Üçer,
*Ranking Mean-Field Planning Games*).

Let `Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`) and `K = Icc a b ×ˢ Icc c d`. Suppose `f ∈ L¹(Ω)`
admits a signed derivative measure `μ_t` supported on `Ω` and integrable traces
`f_a, f_b ∈ L¹(Ioo c d)` satisfying the Gauss–Green formula against all `ζ ∈ C¹(ℝ × ℝ)`. Suppose
`f_k ∈ L¹(Ω)` have `L¹(Ω)` weak `t`-derivatives `g_k` satisfying the integration-by-parts
identity without boundary term `∫_Ω ζ g_k = -∫_Ω f_k ∂_t ζ` for all `ζ ∈ C¹(ℝ × ℝ)` (zero trace
on the sides `t = a` and `t = b` only; nothing is assumed in `x`), with `f_k → f` in `L¹(Ω)` and
`∫_Ω |g_k| ≤ M` uniformly in `k`. If `φ_k, φ` are continuous on `K` and `φ_k → φ` uniformly on `K`,
then all pairings are integrable and
`∫_Ω φ_k g_k → ∫ φ dμ_t - ∫_c^d (f_b(x) φ(b, x) - f_a(x) φ(a, x)) dx`. -/
theorem tendsto_integral_mul_deriv_t_of_zero_trace {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_t : SignedMeasure (ℝ × ℝ)}
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    {f_a f_b : ℝ → ℝ}
    (hfa : IntegrableOn f_a (Ioo c d) volume)
    (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)))
    {f_k g_k : ℕ → ℝ × ℝ → ℝ}
    (hf_k : ∀ k, IntegrableOn (f_k k) (Ioo a b ×ˢ Ioo c d) volume)
    (hg_k : ∀ k, IntegrableOn (g_k k) (Ioo a b ×ˢ Ioo c d) volume)
    (hzero_k : ∀ k, ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, ζ z * g_k k z) =
        -∫ z in Ioo a b ×ˢ Ioo c d, f_k k z * fderiv ℝ ζ z (1, 0))
    (hf_tendsto : Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, |f_k k z - f z|) atTop (𝓝 0))
    {M : ℝ} (hM : ∀ k, ∫ z in Ioo a b ×ˢ Ioo c d, |g_k k z| ≤ M)
    {φ_k : ℕ → ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ_k_cont : ∀ k, ContinuousOn (φ_k k) (Icc a b ×ˢ Icc c d))
    (hφ_cont : ContinuousOn φ (Icc a b ×ˢ Icc c d))
    (hφ_unif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ Icc a b ×ˢ Icc c d, |φ_k k z - φ z| ≤ ε) :
    (∀ k, IntegrableOn (fun z => φ_k k z * g_k k z) (Ioo a b ×ˢ Ioo c d) volume) ∧
      Integrable φ μ_t.toJordanDecomposition.posPart ∧
      Integrable φ μ_t.toJordanDecomposition.negPart ∧
      IntervalIntegrable (fun x => f_b x * φ (b, x) - f_a x * φ (a, x)) volume c d ∧
      Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, φ_k k z * g_k k z) atTop
        (𝓝 (((∫ z, φ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, φ z ∂μ_t.toJordanDecomposition.negPart) -
          ∫ x in c..d, (f_b x * φ (b, x) - f_a x * φ (a, x)))) := by
  set Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hΩ_meas : MeasurableSet Ω := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : Ω ⊆ K := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hφ_int_k : ∀ k, IntegrableOn (fun z => φ_k k z * g_k k z) Ω volume :=
    fun k => integrableOn_mul_continuousOn_rect (hg_k k) (hφ_k_cont k)
  obtain ⟨hφ_pos, hφ_neg⟩ := integrable_jordan_of_continuousOn_rect hμ_t_disj hφ_cont
  have hφ_bdry : IntervalIntegrable (fun x => f_b x * φ (b, x) - f_a x * φ (a, x)) volume c d :=
    intervalIntegrable_side_t hab hcd hfa hfb hφ_cont
  refine ⟨hφ_int_k, hφ_pos, hφ_neg, hφ_bdry, ?_⟩
  -- Define the limit functional `Λ(η) = ∫ η dμ_t - ∫_c^d (f_b η(b, ·) - f_a η(a, ·))`.
  let Λ : (ℝ × ℝ → ℝ) → ℝ := fun η =>
    ((∫ z, η z ∂μ_t.toJordanDecomposition.posPart) -
      ∫ z, η z ∂μ_t.toJordanDecomposition.negPart) -
      ∫ x in c..d, (f_b x * η (b, x) - f_a x * η (a, x))
  -- Nonnegative total bound constant `M' ≥ M` and `C_Λ` for `|Λ(η₁) - Λ(η₂)|`.
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right _ _
  have hM' : ∀ k, ∫ z in Ω, |g_k k z| ≤ M' := fun k => (hM k).trans (le_max_left _ _)
  let C_μ : ℝ := (μ_t.toJordanDecomposition.posPart univ).toReal +
    (μ_t.toJordanDecomposition.negPart univ).toReal
  have hC_μ : 0 ≤ C_μ := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  let C_tr : ℝ := (∫ x in Ioo c d, |f_b x|) + ∫ x in Ioo c d, |f_a x|
  have hC_tr : 0 ≤ C_tr := add_nonneg
    (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
  let C_tot : ℝ := 2 * M' + C_μ + C_tr + 1
  have hC_tot : 0 < C_tot := by linarith
  -- ε-N proof of convergence to `Λ φ`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * C_tot) with hδ_def
  have hδ : 0 < δ := div_pos hε (by linarith)
  -- Step 1: Uniformly approximate `φ` on `K` by `Φ ∈ C¹(ℝ × ℝ)`.
  obtain ⟨Φ, hΦ_cd, hΦ_approx⟩ := exists_contDiff_one_uniform_approx_rect hφ_cont hδ
  have hΦ_cont : ContinuousOn Φ K := hΦ_cd.continuous.continuousOn
  obtain ⟨hΦ_pos, hΦ_neg⟩ := integrable_jordan_of_continuousOn_rect hμ_t_disj hΦ_cont
  have hΦ_bdry : IntervalIntegrable (fun x => f_b x * Φ (b, x) - f_a x * Φ (a, x)) volume c d :=
    intervalIntegrable_side_t hab hcd hfa hfb hΦ_cont
  -- Step 2: Estimate `|Λ Φ - Λ φ| ≤ (C_μ + C_tr) * δ`.
  have hΛ_diff : |Λ Φ - Λ φ| ≤ (C_μ + C_tr) * δ := by
    have h1 : |((∫ z, Φ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, Φ z ∂μ_t.toJordanDecomposition.negPart) -
        ((∫ z, φ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, φ z ∂μ_t.toJordanDecomposition.negPart)| ≤ C_μ * δ := by
      have heq :
          ((∫ z, Φ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, Φ z ∂μ_t.toJordanDecomposition.negPart) -
          ((∫ z, φ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, φ z ∂μ_t.toJordanDecomposition.negPart) =
          (∫ z, (Φ z - φ z) ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, (Φ z - φ z) ∂μ_t.toJordanDecomposition.negPart := by
        rw [integral_sub hΦ_pos hφ_pos, integral_sub hΦ_neg hφ_neg]
        ring
      rw [heq]
      exact abs_jordanInt_le_of_bound_rect hμ_t_disj
        fun z hz => (hΦ_approx z hz).le
    have h2 : |(∫ x in c..d, (f_b x * Φ (b, x) - f_a x * Φ (a, x))) -
        ∫ x in c..d, (f_b x * φ (b, x) - f_a x * φ (a, x))| ≤ C_tr * δ := by
      rw [← intervalIntegral.integral_sub hΦ_bdry hφ_bdry,
        intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo]
      have hpoint : ∀ x ∈ Ioo c d,
          ‖(f_b x * Φ (b, x) - f_a x * Φ (a, x)) -
            (f_b x * φ (b, x) - f_a x * φ (a, x))‖ ≤
          (|f_b x| + |f_a x|) * δ := by
        intro x hx
        have hbx : (b, x) ∈ K := ⟨right_mem_Icc.mpr hab.le, Ioo_subset_Icc_self hx⟩
        have hax : (a, x) ∈ K := ⟨left_mem_Icc.mpr hab.le, Ioo_subset_Icc_self hx⟩
        rw [Real.norm_eq_abs]
        have hrew : (f_b x * Φ (b, x) - f_a x * Φ (a, x)) -
            (f_b x * φ (b, x) - f_a x * φ (a, x)) =
            f_b x * (Φ (b, x) - φ (b, x)) - f_a x * (Φ (a, x) - φ (a, x)) := by ring
        rw [hrew]
        calc
          |f_b x * (Φ (b, x) - φ (b, x)) - f_a x * (Φ (a, x) - φ (a, x))|
            ≤ |f_b x * (Φ (b, x) - φ (b, x))| + |f_a x * (Φ (a, x) - φ (a, x))| := abs_sub _ _
          _ = |f_b x| * |Φ (b, x) - φ (b, x)| + |f_a x| * |Φ (a, x) - φ (a, x)| := by
              rw [abs_mul, abs_mul]
          _ ≤ |f_b x| * δ + |f_a x| * δ := add_le_add
              (mul_le_mul_of_nonneg_left (hΦ_approx (b, x) hbx).le (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (hΦ_approx (a, x) hax).le (abs_nonneg _))
          _ = (|f_b x| + |f_a x|) * δ := by ring
      have hdom_int : IntegrableOn (fun x => (|f_b x| + |f_a x|) * δ) (Ioo c d) volume :=
        (hfb.abs.add hfa.abs).mul_const δ
      have hle := norm_integral_le_of_norm_le hdom_int
        ((ae_restrict_mem measurableSet_Ioo).mono hpoint)
      rw [Real.norm_eq_abs] at hle
      refine hle.trans_eq ?_
      rw [integral_mul_const, integral_add hfb.abs hfa.abs]
    have htri : |Λ Φ - Λ φ| ≤
        |((∫ z, Φ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, Φ z ∂μ_t.toJordanDecomposition.negPart) -
        ((∫ z, φ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, φ z ∂μ_t.toJordanDecomposition.negPart)| +
        |(∫ x in c..d, (f_b x * Φ (b, x) - f_a x * Φ (a, x))) -
          ∫ x in c..d, (f_b x * φ (b, x) - f_a x * φ (a, x))| := by
      have hrew : Λ Φ - Λ φ =
          (((∫ z, Φ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, Φ z ∂μ_t.toJordanDecomposition.negPart) -
          ((∫ z, φ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, φ z ∂μ_t.toJordanDecomposition.negPart)) -
          ((∫ x in c..d, (f_b x * Φ (b, x) - f_a x * Φ (a, x))) -
            ∫ x in c..d, (f_b x * φ (b, x) - f_a x * φ (a, x))) := by
        dsimp [Λ]; ring
      rw [hrew]
      exact abs_sub _ _
    linarith
  -- Step 3: For smooth `Φ`, `∫_Ω Φ g_k → Λ Φ` as `k → ∞`.
  have hΦ_tendsto : Tendsto (fun k => ∫ z in Ω, Φ z * g_k k z) atTop (𝓝 (Λ Φ)) := by
    have hDΦ_cont : Continuous (fun z : ℝ × ℝ => fderiv ℝ Φ z (1, 0)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous).comp
        (hΦ_cd.continuous_fderiv one_ne_zero)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
      hDΦ_cont.continuousOn
    have hB_nonneg : 0 ≤ B := (norm_nonneg _).trans (hB (a, c)
      ⟨left_mem_Icc.mpr hab.le, left_mem_Icc.mpr hcd.le⟩)
    rw [Metric.tendsto_atTop]
    intro η hη
    have hB1 : 0 < B + 1 := by linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hf_tendsto) (η / (B + 1)) (div_pos hη hB1)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hstep1 : (∫ z in Ω, Φ z * g_k k z) = -∫ z in Ω, f_k k z * fderiv ℝ Φ z (1, 0) :=
      hzero_k k Φ hΦ_cd
    have hstep2 : Λ Φ = -∫ z in Ω, f z * fderiv ℝ Φ z (1, 0) := by
      have hg := hgreen Φ hΦ_cd
      dsimp [Λ]
      linarith
    rw [hstep1, hstep2]
    have hfk_int : IntegrableOn (fun z => f_k k z * fderiv ℝ Φ z (1, 0)) Ω volume :=
      (integrableOn_mul_continuousOn_rect (hf_k k) hDΦ_cont.continuousOn).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
    have hf_int : IntegrableOn (fun z => f z * fderiv ℝ Φ z (1, 0)) Ω volume :=
      (integrableOn_mul_continuousOn_rect hf hDΦ_cont.continuousOn).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
    have hdiff_eq : (-∫ z in Ω, f_k k z * fderiv ℝ Φ z (1, 0)) -
        (-∫ z in Ω, f z * fderiv ℝ Φ z (1, 0)) =
        -(∫ z in Ω, (f_k k z - f z) * fderiv ℝ Φ z (1, 0)) := by
      have hsub_int := integral_sub hfk_int hf_int
      have : (fun z => f_k k z * fderiv ℝ Φ z (1, 0) - f z * fderiv ℝ Φ z (1, 0)) =
          (fun z => (f_k k z - f z) * fderiv ℝ Φ z (1, 0)) := by
        ext z; ring
      rw [this] at hsub_int
      linarith
    rw [hdiff_eq, abs_neg]
    have hle : |∫ z in Ω, (f_k k z - f z) * fderiv ℝ Φ z (1, 0)| ≤
        B * ∫ z in Ω, |f_k k z - f z| := by
      have hdom : IntegrableOn (fun z => B * |f_k k z - f z|) Ω volume :=
        ((hf_k k).sub hf).abs.const_mul B
      have hpt : ∀ᵐ z ∂volume.restrict Ω,
          ‖(f_k k z - f z) * fderiv ℝ Φ z (1, 0)‖ ≤ B * |f_k k z - f z| := by
        filter_upwards [ae_restrict_mem hΩ_meas] with z hz
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hB z (hsub hz)) (abs_nonneg _)
      have hnorm := norm_integral_le_of_norm_le hdom hpt
      rw [Real.norm_eq_abs, integral_const_mul] at hnorm
      exact hnorm
    have hsmall : ∫ z in Ω, |f_k k z - f z| < η / (B + 1) := by
      have hk' := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hk'
      exact hk'
    calc
      |∫ z in Ω, (f_k k z - f z) * fderiv ℝ Φ z (1, 0)|
        ≤ B * ∫ z in Ω, |f_k k z - f z| := hle
      _ ≤ (B + 1) * ∫ z in Ω, |f_k k z - f z| :=
          mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => abs_nonneg _)
      _ < (B + 1) * (η / (B + 1)) := mul_lt_mul_of_pos_left hsmall hB1
      _ = η := mul_div_cancel₀ η hB1.ne'
  -- Step 4: Combine all three terms for large `k`.
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hφ_unif δ hδ)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hΦ_tendsto) δ hδ
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  have hk₁ : N₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk₂ : N₂ ≤ k := le_trans (le_max_right _ _) hk
  have hterm1 : |(∫ z in Ω, φ_k k z * g_k k z) - ∫ z in Ω, Φ z * g_k k z| ≤ 2 * M' * δ := by
    have hΦ_gk_int : IntegrableOn (fun z => Φ z * g_k k z) Ω volume :=
      integrableOn_mul_continuousOn_rect (hg_k k) hΦ_cont
    rw [← integral_sub (hφ_int_k k) hΦ_gk_int]
    have hdom : IntegrableOn (fun z => (2 * δ) * |g_k k z|) Ω volume :=
      (hg_k k).abs.const_mul (2 * δ)
    have hpt : ∀ᵐ z ∂volume.restrict Ω,
        ‖φ_k k z * g_k k z - Φ z * g_k k z‖ ≤ (2 * δ) * |g_k k z| := by
      filter_upwards [ae_restrict_mem hΩ_meas] with z hz
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      have h1 : |φ_k k z - φ z| ≤ δ := hN₁ k hk₁ z (hsub hz)
      have h2 : |Φ z - φ z| ≤ δ := (hΦ_approx z (hsub hz)).le
      have h3 : |φ_k k z - Φ z| ≤ 2 * δ := by
        have : φ_k k z - Φ z = (φ_k k z - φ z) - (Φ z - φ z) := by ring
        rw [this]
        linarith [abs_sub (φ_k k z - φ z) (Φ z - φ z)]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have hnorm := norm_integral_le_of_norm_le hdom hpt
    rw [Real.norm_eq_abs, integral_const_mul] at hnorm
    calc
      |∫ z in Ω, (φ_k k z * g_k k z - Φ z * g_k k z)|
        ≤ (2 * δ) * ∫ z in Ω, |g_k k z| := hnorm
      _ ≤ (2 * δ) * M' := mul_le_mul_of_nonneg_left (hM' k) (by linarith)
      _ = 2 * M' * δ := by ring
  have hterm2 : |(∫ z in Ω, Φ z * g_k k z) - Λ Φ| < δ := by
    simpa [Real.dist_eq] using hN₂ k hk₂
  rw [Real.dist_eq]
  have htri : |(∫ z in Ω, φ_k k z * g_k k z) - Λ φ| ≤
      |(∫ z in Ω, φ_k k z * g_k k z) - ∫ z in Ω, Φ z * g_k k z| +
      |(∫ z in Ω, Φ z * g_k k z) - Λ Φ| + |Λ Φ - Λ φ| := by
    have h1 := abs_sub_le (∫ z in Ω, φ_k k z * g_k k z) (∫ z in Ω, Φ z * g_k k z) (Λ φ)
    have h2 := abs_sub_le (∫ z in Ω, Φ z * g_k k z) (Λ Φ) (Λ φ)
    linarith
  have hsum : 2 * M' * δ + δ + (C_μ + C_tr) * δ = C_tot * δ := by
    dsimp [C_tot]; ring
  have hCδ : C_tot * δ = ε / 2 := by
    rw [hδ_def]
    field_simp [hC_tot.ne']
  linarith

/-- **BV pairing limit lemma on a rectangle, second (`x`) coordinate** (Lemma 3.8, `lem:limit_bv`,
`main.tex` lines 943–957 and Appendix A, lines 1502–1538 of Almadeh, Bakaryan, Gomes and Üçer,
*Ranking Mean-Field Planning Games*).

Symmetric counterpart to `tendsto_integral_mul_deriv_t_of_zero_trace` in the second coordinate `x`:
`∫_Ω φ_k h_k → ∫ φ dμ_x - ∫_a^b (f_d(t) φ(t, d) - f_c(t) φ(t, c)) dt`. -/
theorem tendsto_integral_mul_deriv_x_of_zero_trace {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_x : SignedMeasure (ℝ × ℝ)}
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    {f_c f_d : ℝ → ℝ}
    (hfc : IntegrableOn f_c (Ioo a b) volume)
    (hfd : IntegrableOn f_d (Ioo a b) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c)))
    {f_k h_k : ℕ → ℝ × ℝ → ℝ}
    (hf_k : ∀ k, IntegrableOn (f_k k) (Ioo a b ×ˢ Ioo c d) volume)
    (hh_k : ∀ k, IntegrableOn (h_k k) (Ioo a b ×ˢ Ioo c d) volume)
    (hzero_k : ∀ k, ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, ζ z * h_k k z) =
        -∫ z in Ioo a b ×ˢ Ioo c d, f_k k z * fderiv ℝ ζ z (0, 1))
    (hf_tendsto : Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, |f_k k z - f z|) atTop (𝓝 0))
    {M : ℝ} (hM : ∀ k, ∫ z in Ioo a b ×ˢ Ioo c d, |h_k k z| ≤ M)
    {φ_k : ℕ → ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ_k_cont : ∀ k, ContinuousOn (φ_k k) (Icc a b ×ˢ Icc c d))
    (hφ_cont : ContinuousOn φ (Icc a b ×ˢ Icc c d))
    (hφ_unif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ Icc a b ×ˢ Icc c d, |φ_k k z - φ z| ≤ ε) :
    (∀ k, IntegrableOn (fun z => φ_k k z * h_k k z) (Ioo a b ×ˢ Ioo c d) volume) ∧
      Integrable φ μ_x.toJordanDecomposition.posPart ∧
      Integrable φ μ_x.toJordanDecomposition.negPart ∧
      IntervalIntegrable (fun t => f_d t * φ (t, d) - f_c t * φ (t, c)) volume a b ∧
      Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, φ_k k z * h_k k z) atTop
        (𝓝 (((∫ z, φ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, φ z ∂μ_x.toJordanDecomposition.negPart) -
          ∫ t in a..b, (f_d t * φ (t, d) - f_c t * φ (t, c)))) := by
  set Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hΩ_meas : MeasurableSet Ω := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : Ω ⊆ K := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hφ_int_k : ∀ k, IntegrableOn (fun z => φ_k k z * h_k k z) Ω volume :=
    fun k => integrableOn_mul_continuousOn_rect (hh_k k) (hφ_k_cont k)
  obtain ⟨hφ_pos, hφ_neg⟩ := integrable_jordan_of_continuousOn_rect hμ_x_disj hφ_cont
  have hφ_bdry : IntervalIntegrable (fun t => f_d t * φ (t, d) - f_c t * φ (t, c)) volume a b :=
    intervalIntegrable_side_x hab hcd hfc hfd hφ_cont
  refine ⟨hφ_int_k, hφ_pos, hφ_neg, hφ_bdry, ?_⟩
  let Λ : (ℝ × ℝ → ℝ) → ℝ := fun η =>
    ((∫ z, η z ∂μ_x.toJordanDecomposition.posPart) -
      ∫ z, η z ∂μ_x.toJordanDecomposition.negPart) -
      ∫ t in a..b, (f_d t * η (t, d) - f_c t * η (t, c))
  let M' : ℝ := max M 0
  have hM' : ∀ k, ∫ z in Ω, |h_k k z| ≤ M' := fun k => (hM k).trans (le_max_left _ _)
  let C_μ : ℝ := (μ_x.toJordanDecomposition.posPart univ).toReal +
    (μ_x.toJordanDecomposition.negPart univ).toReal
  have hC_μ : 0 ≤ C_μ := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  let C_tr : ℝ := (∫ t in Ioo a b, |f_d t|) + ∫ t in Ioo a b, |f_c t|
  have hC_tr : 0 ≤ C_tr := add_nonneg
    (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
  let C_tot : ℝ := 2 * M' + C_μ + C_tr + 1
  have hC_tot : 0 < C_tot := by linarith [le_max_right M 0]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * C_tot) with hδ_def
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨Φ, hΦ_cd, hΦ_approx⟩ := exists_contDiff_one_uniform_approx_rect hφ_cont hδ
  have hΦ_cont : ContinuousOn Φ K := hΦ_cd.continuous.continuousOn
  obtain ⟨hΦ_pos, hΦ_neg⟩ := integrable_jordan_of_continuousOn_rect hμ_x_disj hΦ_cont
  have hΦ_bdry : IntervalIntegrable (fun t => f_d t * Φ (t, d) - f_c t * Φ (t, c)) volume a b :=
    intervalIntegrable_side_x hab hcd hfc hfd hΦ_cont
  have hΛ_diff : |Λ Φ - Λ φ| ≤ (C_μ + C_tr) * δ := by
    have h1 : |((∫ z, Φ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, Φ z ∂μ_x.toJordanDecomposition.negPart) -
        ((∫ z, φ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, φ z ∂μ_x.toJordanDecomposition.negPart)| ≤ C_μ * δ := by
      have heq :
          ((∫ z, Φ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, Φ z ∂μ_x.toJordanDecomposition.negPart) -
          ((∫ z, φ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, φ z ∂μ_x.toJordanDecomposition.negPart) =
          (∫ z, (Φ z - φ z) ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, (Φ z - φ z) ∂μ_x.toJordanDecomposition.negPart := by
        rw [integral_sub hΦ_pos hφ_pos, integral_sub hΦ_neg hφ_neg]
        ring
      rw [heq]
      exact abs_jordanInt_le_of_bound_rect hμ_x_disj
        fun z hz => (hΦ_approx z hz).le
    have h2 : |(∫ t in a..b, (f_d t * Φ (t, d) - f_c t * Φ (t, c))) -
        ∫ t in a..b, (f_d t * φ (t, d) - f_c t * φ (t, c))| ≤ C_tr * δ := by
      rw [← intervalIntegral.integral_sub hΦ_bdry hφ_bdry,
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      have hpoint : ∀ t ∈ Ioo a b,
          ‖(f_d t * Φ (t, d) - f_c t * Φ (t, c)) -
            (f_d t * φ (t, d) - f_c t * φ (t, c))‖ ≤
          (|f_d t| + |f_c t|) * δ := by
        intro t ht
        have htd : (t, d) ∈ K := ⟨Ioo_subset_Icc_self ht, right_mem_Icc.mpr hcd.le⟩
        have htc : (t, c) ∈ K := ⟨Ioo_subset_Icc_self ht, left_mem_Icc.mpr hcd.le⟩
        rw [Real.norm_eq_abs]
        have hrew : (f_d t * Φ (t, d) - f_c t * Φ (t, c)) -
            (f_d t * φ (t, d) - f_c t * φ (t, c)) =
            f_d t * (Φ (t, d) - φ (t, d)) - f_c t * (Φ (t, c) - φ (t, c)) := by ring
        rw [hrew]
        calc
          |f_d t * (Φ (t, d) - φ (t, d)) - f_c t * (Φ (t, c) - φ (t, c))|
            ≤ |f_d t * (Φ (t, d) - φ (t, d))| + |f_c t * (Φ (t, c) - φ (t, c))| := abs_sub _ _
          _ = |f_d t| * |Φ (t, d) - φ (t, d)| + |f_c t| * |Φ (t, c) - φ (t, c)| := by
              rw [abs_mul, abs_mul]
          _ ≤ |f_d t| * δ + |f_c t| * δ := add_le_add
              (mul_le_mul_of_nonneg_left (hΦ_approx (t, d) htd).le (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (hΦ_approx (t, c) htc).le (abs_nonneg _))
          _ = (|f_d t| + |f_c t|) * δ := by ring
      have hdom_int : IntegrableOn (fun t => (|f_d t| + |f_c t|) * δ) (Ioo a b) volume :=
        (hfd.abs.add hfc.abs).mul_const δ
      have hle := norm_integral_le_of_norm_le hdom_int
        ((ae_restrict_mem measurableSet_Ioo).mono hpoint)
      rw [Real.norm_eq_abs] at hle
      refine hle.trans_eq ?_
      rw [integral_mul_const, integral_add hfd.abs hfc.abs]
    have htri : |Λ Φ - Λ φ| ≤
        |((∫ z, Φ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, Φ z ∂μ_x.toJordanDecomposition.negPart) -
        ((∫ z, φ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, φ z ∂μ_x.toJordanDecomposition.negPart)| +
        |(∫ t in a..b, (f_d t * Φ (t, d) - f_c t * Φ (t, c))) -
          ∫ t in a..b, (f_d t * φ (t, d) - f_c t * φ (t, c))| := by
      have hrew : Λ Φ - Λ φ =
          (((∫ z, Φ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, Φ z ∂μ_x.toJordanDecomposition.negPart) -
          ((∫ z, φ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, φ z ∂μ_x.toJordanDecomposition.negPart)) -
          ((∫ t in a..b, (f_d t * Φ (t, d) - f_c t * Φ (t, c))) -
            ∫ t in a..b, (f_d t * φ (t, d) - f_c t * φ (t, c))) := by
        dsimp [Λ]; ring
      rw [hrew]
      exact abs_sub _ _
    linarith
  have hΦ_tendsto : Tendsto (fun k => ∫ z in Ω, Φ z * h_k k z) atTop (𝓝 (Λ Φ)) := by
    have hDΦ_cont : Continuous (fun z : ℝ × ℝ => fderiv ℝ Φ z (0, 1)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous).comp
        (hΦ_cd.continuous_fderiv one_ne_zero)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
      hDΦ_cont.continuousOn
    have hB_nonneg : 0 ≤ B := (norm_nonneg _).trans (hB (a, c)
      ⟨left_mem_Icc.mpr hab.le, left_mem_Icc.mpr hcd.le⟩)
    rw [Metric.tendsto_atTop]
    intro η hη
    have hB1 : 0 < B + 1 := by linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hf_tendsto) (η / (B + 1)) (div_pos hη hB1)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hstep1 : (∫ z in Ω, Φ z * h_k k z) = -∫ z in Ω, f_k k z * fderiv ℝ Φ z (0, 1) :=
      hzero_k k Φ hΦ_cd
    have hstep2 : Λ Φ = -∫ z in Ω, f z * fderiv ℝ Φ z (0, 1) := by
      have hg := hgreen Φ hΦ_cd
      dsimp [Λ]
      linarith
    rw [hstep1, hstep2]
    have hfk_int : IntegrableOn (fun z => f_k k z * fderiv ℝ Φ z (0, 1)) Ω volume :=
      (integrableOn_mul_continuousOn_rect (hf_k k) hDΦ_cont.continuousOn).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
    have hf_int : IntegrableOn (fun z => f z * fderiv ℝ Φ z (0, 1)) Ω volume :=
      (integrableOn_mul_continuousOn_rect hf hDΦ_cont.continuousOn).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
    have hdiff_eq : (-∫ z in Ω, f_k k z * fderiv ℝ Φ z (0, 1)) -
        (-∫ z in Ω, f z * fderiv ℝ Φ z (0, 1)) =
        -(∫ z in Ω, (f_k k z - f z) * fderiv ℝ Φ z (0, 1)) := by
      have hsub_int := integral_sub hfk_int hf_int
      have : (fun z => f_k k z * fderiv ℝ Φ z (0, 1) - f z * fderiv ℝ Φ z (0, 1)) =
          (fun z => (f_k k z - f z) * fderiv ℝ Φ z (0, 1)) := by
        ext z; ring
      rw [this] at hsub_int
      linarith
    rw [hdiff_eq, abs_neg]
    have hle : |∫ z in Ω, (f_k k z - f z) * fderiv ℝ Φ z (0, 1)| ≤
        B * ∫ z in Ω, |f_k k z - f z| := by
      have hdom : IntegrableOn (fun z => B * |f_k k z - f z|) Ω volume :=
        ((hf_k k).sub hf).abs.const_mul B
      have hpt : ∀ᵐ z ∂volume.restrict Ω,
          ‖(f_k k z - f z) * fderiv ℝ Φ z (0, 1)‖ ≤ B * |f_k k z - f z| := by
        filter_upwards [ae_restrict_mem hΩ_meas] with z hz
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hB z (hsub hz)) (abs_nonneg _)
      have hnorm := norm_integral_le_of_norm_le hdom hpt
      rw [Real.norm_eq_abs, integral_const_mul] at hnorm
      exact hnorm
    have hsmall : ∫ z in Ω, |f_k k z - f z| < η / (B + 1) := by
      have hk' := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hk'
      exact hk'
    calc
      |∫ z in Ω, (f_k k z - f z) * fderiv ℝ Φ z (0, 1)|
        ≤ B * ∫ z in Ω, |f_k k z - f z| := hle
      _ ≤ (B + 1) * ∫ z in Ω, |f_k k z - f z| :=
          mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => abs_nonneg _)
      _ < (B + 1) * (η / (B + 1)) := mul_lt_mul_of_pos_left hsmall hB1
      _ = η := mul_div_cancel₀ η hB1.ne'
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hφ_unif δ hδ)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hΦ_tendsto) δ hδ
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  have hk₁ : N₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk₂ : N₂ ≤ k := le_trans (le_max_right _ _) hk
  have hterm1 : |(∫ z in Ω, φ_k k z * h_k k z) - ∫ z in Ω, Φ z * h_k k z| ≤ 2 * M' * δ := by
    have hΦ_hk_int : IntegrableOn (fun z => Φ z * h_k k z) Ω volume :=
      integrableOn_mul_continuousOn_rect (hh_k k) hΦ_cont
    rw [← integral_sub (hφ_int_k k) hΦ_hk_int]
    have hdom : IntegrableOn (fun z => (2 * δ) * |h_k k z|) Ω volume :=
      (hh_k k).abs.const_mul (2 * δ)
    have hpt : ∀ᵐ z ∂volume.restrict Ω,
        ‖φ_k k z * h_k k z - Φ z * h_k k z‖ ≤ (2 * δ) * |h_k k z| := by
      filter_upwards [ae_restrict_mem hΩ_meas] with z hz
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      have h1 : |φ_k k z - φ z| ≤ δ := hN₁ k hk₁ z (hsub hz)
      have h2 : |Φ z - φ z| ≤ δ := (hΦ_approx z (hsub hz)).le
      have h3 : |φ_k k z - Φ z| ≤ 2 * δ := by
        have : φ_k k z - Φ z = (φ_k k z - φ z) - (Φ z - φ z) := by ring
        rw [this]
        linarith [abs_sub (φ_k k z - φ z) (Φ z - φ z)]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have hnorm := norm_integral_le_of_norm_le hdom hpt
    rw [Real.norm_eq_abs, integral_const_mul] at hnorm
    calc
      |∫ z in Ω, (φ_k k z * h_k k z - Φ z * h_k k z)|
        ≤ (2 * δ) * ∫ z in Ω, |h_k k z| := hnorm
      _ ≤ (2 * δ) * M' := mul_le_mul_of_nonneg_left (hM' k) (by linarith)
      _ = 2 * M' * δ := by ring
  have hterm2 : |(∫ z in Ω, Φ z * h_k k z) - Λ Φ| < δ := by
    simpa [Real.dist_eq] using hN₂ k hk₂
  rw [Real.dist_eq]
  have htri : |(∫ z in Ω, φ_k k z * h_k k z) - Λ φ| ≤
      |(∫ z in Ω, φ_k k z * h_k k z) - ∫ z in Ω, Φ z * h_k k z| +
      |(∫ z in Ω, Φ z * h_k k z) - Λ Φ| + |Λ Φ - Λ φ| := by
    have h1 := abs_sub_le (∫ z in Ω, φ_k k z * h_k k z) (∫ z in Ω, Φ z * h_k k z) (Λ φ)
    have h2 := abs_sub_le (∫ z in Ω, Φ z * h_k k z) (Λ Φ) (Λ φ)
    linarith
  have hsum : 2 * M' * δ + δ + (C_μ + C_tr) * δ = C_tot * δ := by
    dsimp [C_tot]; ring
  have hCδ : C_tot * δ = ε / 2 := by
    rw [hδ_def]
    field_simp [hC_tot.ne']
  linarith

/-- **BV pairing limit lemma on a rectangle (combined `MemBV` statement)** (Lemma 3.8,
`lem:limit_bv`, `main.tex` lines 943–957 and Appendix A, lines 1502–1538 of Almadeh, Bakaryan,
Gomes and Üçer, *Ranking Mean-Field Planning Games*).

Given `f` in `MemBV` on `Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`) with derivative signed measures
`μ_t, μ_x` vanishing outside `Ω`, there exist integrable boundary traces `f_a, f_b ∈ L¹(Ioo c d)`
and `f_c, f_d ∈ L¹(Ioo a b)` (from `exists_rectangle_bv_traces`) such that for every sequence of
zero-trace `L¹` approximations `(f_k, g_k, h_k)` with `f_k → f` in `L¹(Ω)` and uniformly
`L¹`-bounded derivatives, and every sequence of continuous functions `φ_k → φ` uniformly on
`Icc a b ×ˢ Icc c d`, both coordinate pairings converge to the corresponding `BV` derivative
pairing minus the boundary trace integral. -/
theorem exists_traces_and_tendsto_integral_mul_deriv_of_memBV {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ}
    (hf : MemBV ((fun x : E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
      (fun x => f (x 0, x 1)))
    {μ_t μ_x : SignedMeasure (ℝ × ℝ)}
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hμ_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart)) :
    ∃ f_a f_b f_c f_d : ℝ → ℝ,
      IntegrableOn f_a (Ioo c d) volume ∧
      IntegrableOn f_b (Ioo c d) volume ∧
      IntegrableOn f_c (Ioo a b) volume ∧
      IntegrableOn f_d (Ioo a b) volume ∧
      ∀ (f_k g_k h_k : ℕ → ℝ × ℝ → ℝ) (M : ℝ)
        (φ_k : ℕ → ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℝ),
        (∀ k, IntegrableOn (f_k k) (Ioo a b ×ˢ Ioo c d) volume) →
        (∀ k, IntegrableOn (g_k k) (Ioo a b ×ˢ Ioo c d) volume) →
        (∀ k, IntegrableOn (h_k k) (Ioo a b ×ˢ Ioo c d) volume) →
        (∀ k, ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
          (∫ z in Ioo a b ×ˢ Ioo c d, ζ z * g_k k z) =
            -∫ z in Ioo a b ×ˢ Ioo c d, f_k k z * fderiv ℝ ζ z (1, 0)) →
        (∀ k, ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
          (∫ z in Ioo a b ×ˢ Ioo c d, ζ z * h_k k z) =
            -∫ z in Ioo a b ×ˢ Ioo c d, f_k k z * fderiv ℝ ζ z (0, 1)) →
        Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, |f_k k z - f z|) atTop (𝓝 0) →
        (∀ k, ∫ z in Ioo a b ×ˢ Ioo c d, |g_k k z| ≤ M) →
        (∀ k, ∫ z in Ioo a b ×ˢ Ioo c d, |h_k k z| ≤ M) →
        (∀ k, ContinuousOn (φ_k k) (Icc a b ×ˢ Icc c d)) →
        ContinuousOn φ (Icc a b ×ˢ Icc c d) →
        (∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ Icc a b ×ˢ Icc c d, |φ_k k z - φ z| ≤ ε) →
        Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, φ_k k z * g_k k z) atTop
          (𝓝 (((∫ z, φ z ∂μ_t.toJordanDecomposition.posPart) -
            ∫ z, φ z ∂μ_t.toJordanDecomposition.negPart) -
            ∫ x in c..d, (f_b x * φ (b, x) - f_a x * φ (a, x)))) ∧
        Tendsto (fun k => ∫ z in Ioo a b ×ˢ Ioo c d, φ_k k z * h_k k z) atTop
          (𝓝 (((∫ z, φ z ∂μ_x.toJordanDecomposition.posPart) -
            ∫ z, φ z ∂μ_x.toJordanDecomposition.negPart) -
            ∫ t in a..b, (f_d t * φ (t, d) - f_c t * φ (t, c)))) := by
  obtain ⟨f_a, f_b, f_c, f_d, hfa, hfb, hfc, hfd, hgreen⟩ :=
    exists_rectangle_bv_traces hab hcd hf hμ_t_disj hμ_x_disj hμ_ibp
  -- Extract `IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume` via `ζ(t, x) = t` (`fderiv = (1, 0)`).
  have hf_int : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume := by
    have h1 := (hgreen Prod.fst contDiff_fst).1
    refine h1.congr_fun (fun z _ => ?_) (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    simp [fderiv_fst]
  refine ⟨f_a, f_b, f_c, f_d, hfa, hfb, hfc, hfd,
    fun f_k g_k h_k M φ_k φ hfk hgk hhk hzt hzx hft hMg hMh hφk hφ hφu => ?_⟩
  exact ⟨(tendsto_integral_mul_deriv_t_of_zero_trace hab hcd hf_int hμ_t_disj hfa hfb
      (fun ζ hζ => (hgreen ζ hζ).2.2.2.2.2.2.2.2.1) hfk hgk hzt hft hMg hφk hφ hφu).2.2.2.2,
    (tendsto_integral_mul_deriv_x_of_zero_trace hab hcd hf_int hμ_x_disj hfc hfd
      (fun ζ hζ => (hgreen ζ hζ).2.2.2.2.2.2.2.2.2) hfk hhk hzx hft hMh hφk hφ hφu).2.2.2.2⟩

end

end AnalysisBase.BoundedVariation
