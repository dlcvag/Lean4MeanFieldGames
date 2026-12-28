/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Lp.Young

/-!
# Convolution with a periodic function

Young's inequality for a Euclidean kernel and a lattice-periodic Banach-valued function.
The kernel is controlled by the sum of its norms on translated unit cells. The proof
periodizes its absolute value on `UnitAddTorus`, applies Young's inequality there, and
uses Tonelli to establish existence and domination of the original convolution.
All endpoint exponents and dimension zero are included.

The cell section and quotient bridge follow the earlier `TORUS-MODEL` experiment;
Mathlib supplies the measure-preserving equivalences and the infinite-series machinery.
-/

open MeasureTheory Set
open scoped ENNReal Convolution

namespace AnalysisBase.Domains.PeriodicYoung
noncomputable section

/-- The Euclidean half-open fundamental cell. -/
abbrev cell (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := euclideanCell d
/-- The Euclidean vector associated with an integer lattice point. -/
def shift {d : ℕ} (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (n i : ℝ))
/-- An integer translate of the fundamental cell. -/
def translate {d : ℕ} (n : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun x => x + shift n) '' cell d

theorem cell_measurable (d : ℕ) : MeasurableSet (cell d) :=
  (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc).preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous.measurable

theorem translate_measurePreserving {d : ℕ} (n : Fin d → ℤ) :
    MeasurePreserving (fun x => x + shift n) (volume.restrict (cell d))
      (volume.restrict (translate n)) :=
  (measurePreserving_add_right volume (shift n)).restrict_image_emb
    (Homeomorph.addRight (shift n)).measurableEmbedding (cell d)

theorem translate_measurable {d : ℕ} (n : Fin d → ℤ) : MeasurableSet (translate n) :=
  (Homeomorph.addRight (shift n)).measurableEmbedding.measurableSet_image.mpr (cell_measurable d)

theorem mem_translate_iff {d : ℕ} (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ translate n ↔ ∀ i, (n i : ℝ) < x i ∧ x i ≤ (n i : ℝ) + 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    have hi := hy i
    change (n i : ℝ) < y i + (n i : ℝ) ∧ y i + (n i : ℝ) ≤ (n i : ℝ) + 1
    constructor <;> linarith [hi.1, hi.2]
  · intro hx
    refine ⟨x - shift n, ?_, sub_add_cancel _ _⟩
    intro i
    change 0 < x i - (n i : ℝ) ∧ x i - (n i : ℝ) ≤ 1
    constructor <;> linarith [(hx i).1, (hx i).2]

theorem mem_translate_iff_ceil {d : ℕ} (n : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ translate n ↔ ∀ i, ⌈x i⌉ = n i + 1 := by
  rw [mem_translate_iff]
  simp only [Int.ceil_eq_iff, Int.cast_add, Int.cast_one, add_sub_cancel_right]

theorem translate_pairwise_disjoint (d : ℕ) :
    Pairwise (fun n m : Fin d → ℤ => Disjoint (translate n) (translate m)) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro x hn hm
  apply hnm
  funext i
  have hn' := (mem_translate_iff_ceil n x).mp hn i
  have hm' := (mem_translate_iff_ceil m x).mp hm i
  omega

theorem iUnion_translate (d : ℕ) : ⋃ n : Fin d → ℤ, translate n = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine mem_iUnion.mpr ⟨fun i => ⌈x i⌉ - 1, ?_⟩
  rw [mem_translate_iff_ceil]
  intro i
  omega

theorem sum_restrict_cell (d : ℕ) :
    Measure.sum (fun n : Fin d → ℤ => volume.restrict (translate n)) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [← Measure.restrict_iUnion (translate_pairwise_disjoint d) translate_measurable,
    iUnion_translate, Measure.restrict_univ]

/-- The coordinate cell used by Mathlib’s torus section. -/
abbrev cellSubtype (d : ℕ) := Cell d
/-- The measurable equivalence between the torus and its half-open cell. -/
abbrev cellEquiv (d : ℕ) : UnitAddTorus (Fin d) ≃ᵐ cellSubtype d :=
  AnalysisBase.Domains.cellEquiv d
/-- The chosen Euclidean representative of a torus point. -/
abbrev sectionMap (d : ℕ) (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  torusSection d x
/-- The coordinatewise quotient from Euclidean space to the unit torus. -/
abbrev quotient (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  torusQuotient d x

theorem section_measurePreserving (d : ℕ) :
    MeasurePreserving (sectionMap d) (torusMeasure d) (volume.restrict (cell d)) := by
  have hsub : MeasurableSet {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)} :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hs := measurePreserving_subtype_coe (μa := (volume : Measure (Fin d → ℝ))) hsub
  have he : MeasurePreserving (cellEquiv d) (torusMeasure d)
      (Measure.comap Subtype.val (volume : Measure (Fin d → ℝ))) :=
    UnitAddTorus.measurePreserving_equivPiIoc (0 : Fin d → ℝ)
  have ht := (PiLp.volume_preserving_toLp (Fin d)).restrict_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (cell d)
  have hm : MeasurePreserving (fun x => (cellEquiv d x).val) (torusMeasure d)
      (volume.restrict (WithLp.toLp 2 ⁻¹' cell d)) := by
    simpa only [cell, euclideanCell, Set.preimage_ofPred_eq, WithLp.ofLp_toLp, zero_add,
      Function.comp_def] using hs.comp he
  exact ht.comp hm

theorem section_measurableEmbedding (d : ℕ) : MeasurableEmbedding (sectionMap d) := by
  have hsub : MeasurableSet {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)} :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe hsub).comp (cellEquiv d).measurableEmbedding)

theorem quotient_section (d : ℕ) (x : UnitAddTorus (Fin d)) :
    quotient d (sectionMap d x) = x :=
  (cellEquiv d).symm_apply_apply x

theorem periodic_eq_of_quotient_eq {d : ℕ} {E : Type*}
    {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : ∀ (n : Fin d → ℤ) x, f (x + shift n) = f x)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : quotient d x = quotient d y) :
    f x = f y := by
  have hk : ∀ i : Fin d, ∃ k : ℤ, (k : ℝ) = x i - y i := by
    intro i
    have hi : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun hxy i
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
  choose k hk using hk
  have h : x = y + shift k := by
    ext i
    change x i = y i + (k i : ℝ)
    linarith [hk i]
  rw [h, hf k y]

theorem periodic_section_quotient {d : ℕ} {E : Type*}
    {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : ∀ (n : Fin d → ℤ) x, f (x + shift n) = f x)
    (x : EuclideanSpace ℝ (Fin d)) :
    f (sectionMap d (quotient d x)) = f x :=
  periodic_eq_of_quotient_eq hf (quotient_section d (quotient d x))

theorem quotient_measurable (d : ℕ) : Measurable (quotient d) := by
  apply Measurable.of_eval
  intro i
  exact AddCircle.measurable_mk'.comp
    ((measurable_pi_apply i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous.measurable)

theorem quotient_integer {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    quotient d (x + shift n) = quotient d x := by
  funext i
  change ((x i + (n i : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add]
  have hn : ((n i : ℝ) : UnitAddCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨n i, by simp⟩
  rw [hn, add_zero]

theorem quotient_cell_measurePreserving (d : ℕ) :
    MeasurePreserving (quotient d) (volume.restrict (cell d)) (torusMeasure d) := by
  refine ⟨quotient_measurable d, ?_⟩
  rw [← (section_measurePreserving d).map_eq,
    Measure.map_map (quotient_measurable d) (section_measurePreserving d).measurable]
  have hcomp : quotient d ∘ sectionMap d = id := funext (quotient_section d)
  rw [hcomp, Measure.map_id]

theorem quotient_translate_measurePreserving {d : ℕ} (n : Fin d → ℤ) :
    MeasurePreserving (quotient d) (volume.restrict (translate n)) (torusMeasure d) := by
  refine ⟨quotient_measurable d, ?_⟩
  rw [← (translate_measurePreserving n).map_eq,
    Measure.map_map (quotient_measurable d) (translate_measurePreserving n).measurable]
  have hcomp : quotient d ∘ (fun x => x + shift n) = quotient d :=
    funext fun x => quotient_integer x n
  rw [hcomp, (quotient_cell_measurePreserving d).map_eq]

theorem quotient_quasiMeasurePreserving (d : ℕ) :
    QuasiMeasurePreserving (quotient d) volume (torusMeasure d) := by
  refine ⟨quotient_measurable d, ?_⟩
  rw [← sum_restrict_cell d, Measure.map_sum (quotient_measurable d).aemeasurable]
  apply Measure.absolutelyContinuous_sum_left
  intro n
  rw [(quotient_translate_measurePreserving n).map_eq]

theorem eLpNorm_section {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin d) → F) (p : ℝ≥0∞) :
    eLpNorm (f ∘ sectionMap d) p (torusMeasure d) =
      eLpNorm f p (volume.restrict (cell d)) := by
  rw [← (section_measurePreserving d).map_eq]
  exact (section_measurableEmbedding d).eLpNorm_map_measure.symm

theorem memLp_section_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin d) → F) (p : ℝ≥0∞) :
    MemLp (f ∘ sectionMap d) p (torusMeasure d) ↔
      MemLp f p (volume.restrict (cell d)) := by
  rw [← (section_measurePreserving d).map_eq]
  exact (section_measurableEmbedding d).memLp_map_measure_iff.symm

private instance torusNegInvariant (d : ℕ) : (torusMeasure d).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin d => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle)
    (fun _ => Measure.measurePreserving_neg AddCircle.haarAddCircle)).map_eq

theorem tsum_eLpNorm_one {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : AEStronglyMeasurable f volume) :
    ∑' n : Fin d → ℤ, eLpNorm f 1 (volume.restrict (translate n)) =
      eLpNorm f 1 volume := by
  simp_rw [eLpNorm_one_eq_lintegral_enorm hf.restrict]
  rw [← lintegral_sum_measure, sum_restrict_cell, eLpNorm_one_eq_lintegral_enorm hf]

end

/-- A series with summable `Lp` norms has its pointwise sum in the same space,
including the essential-supremum endpoint. -/
private theorem memLp_tsum_of_tsum_eLpNorm_ne_top
    {ι X E : Type*} [Countable ι] [MeasurableSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] {μ : Measure X}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ι → X → E}
    (h : ∑' i, eLpNorm (f i) p μ ≠ ⊤) :
    MemLp (fun x => ∑' i, f i x) p μ ∧
      eLpNorm (fun x => ∑' i, f i x) p μ ≤ ∑' i, eLpNorm (f i) p μ := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hf (i : ι) : MemLp (f i) p μ :=
    (ENNReal.le_tsum i).trans_lt h.lt_top
  let g : ι → Lp E p μ := fun i => (hf i).toLp (f i)
  have hg : ∑' i, ‖g i‖ₑ ≠ ⊤ := by simpa [g] using h
  have hgf : ∀ᵐ x ∂μ, ∀ i, g i x = f i x :=
    ae_all_iff.mpr fun i => (hf i).coeFn_toLp
  have heq : (fun x => (∑' i, g i) x) =ᵐ[μ] fun x => ∑' i, f i x := by
    filter_upwards [Lp.coeFn_tsum hg, hgf] with x hx hx'
    exact hx.trans (tsum_congr fun i => hx' i)
  refine ⟨(memLp_congr_ae heq).mp (Lp.memLp _), ?_⟩
  rw [← eLpNorm_congr_ae heq, ← Lp.enorm_def]
  simpa [g] using (enorm_tsum_le_tsum_enorm (f := g))

/-- Unfold a nonnegative integral over a countable measurable partition and move the sum
inside the integral on the common parameter space. -/
private lemma norm_periodized {ι X Y : Type*} [Countable ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {μi : ι → Measure X}
    (hμ : Measure.sum μi = μ) (s : ι → Y → X)
    (hs : ∀ i, MeasurePreserving (s i) ν (μi i))
    (he : ∀ i, MeasurableEmbedding (s i))
    {k : X → ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hkq : ∑' i, eLpNorm k q (μi i) ≠ ⊤)
    (hks : ∀ i, AEStronglyMeasurable (fun y => k (s i y)) ν)
    (g : Y → ℝ≥0∞) (hg : AEMeasurable g ν)
    (h : X → ℝ≥0∞) (hh : ∀ i y, h (s i y) = ‖k (s i y)‖ₑ * g y) :
    ∫⁻ x, h x ∂μ =
      ∫⁻ y, ‖∑' i, ‖k (s i y)‖‖ₑ * g y ∂ν := by
  have hn (i) : eLpNorm (fun y => ‖k (s i y)‖) q ν = eLpNorm k q (μi i) := by
    rw [eLpNorm_norm _ (hks i)]
    rw [← (hs i).map_eq, (he i).eLpNorm_map_measure]
    rfl
  have hsum := summable_norm_of_tsum_eLpNorm_ne_top hq
    (f := fun i y => ‖k (s i y)‖) (μ := ν) (by simpa only [hn] using hkq)
  rw [← hμ, lintegral_sum_measure]
  simp_rw [← (hs _).lintegral_comp_emb (he _) h, hh]
  rw [← lintegral_tsum (f := fun i y => ‖k (s i y)‖ₑ * g y)
    (fun i => (hks i).enorm.mul hg)]
  apply lintegral_congr_ae
  filter_upwards [hsum] with y hy
  simp only [norm_norm] at hy
  rw [ENNReal.tsum_mul_right]
  congr 1
  rw [Real.enorm_eq_ofReal (tsum_nonneg (fun _ => norm_nonneg _)),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hy]
  simp only [ofReal_norm]

/-- Transfer Young's inequality through a quotient with countably many measure-preserving
sections. The periodization of the absolute kernel supplies both existence and a norm bound. -/
private lemma young_lift {ι X Y : Type*} [Countable ι]
    [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X]
    [AddCommGroup Y] [MeasurableSpace Y] [MeasurableAdd₂ Y] [MeasurableNeg Y]
    {μ ρ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [ν.IsAddLeftInvariant] [ν.IsNegInvariant]
    {μi : ι → Measure X} (hμ : Measure.sum μi = μ)
    (s : ι → Y → X) (hs : ∀ i, MeasurePreserving (s i) ν (μi i))
    (he : ∀ i, MeasurableEmbedding (s i)) (π : X →+ Y)
    (hπ : QuasiMeasurePreserving π μ ν) (hπs : ∀ i y, π (s i y) = y)
    (hρ : ρ ≤ μ) (hπρ : MeasurePreserving π ρ ν)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)
    {k : X → ℝ} {g : Y → F} (hk : AEStronglyMeasurable k μ)
    (hkq : ∑' i, eLpNorm k q (μi i) ≠ ⊤) (hg : MemLp g p ν) :
    (∀ᵐ x ∂μ, ConvolutionExistsAt k (g ∘ π) x (ContinuousLinearMap.lsmul ℝ ℝ) μ) ∧
      MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (g ∘ π)) r ρ ∧
      eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (g ∘ π)) r ρ ≤
        (∑' i, eLpNorm k q (μi i)) * eLpNorm g p ν := by
  let a : ι → Y → ℝ := fun i y => ‖k (s i y)‖
  let K : Y → ℝ := fun y => ∑' i, a i y
  let G : Y → ℝ := fun y => ‖g y‖
  let H := K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] G
  have hks (i) : AEStronglyMeasurable (fun y => k (s i y)) ν :=
    (hk.mono_measure (hμ ▸ Measure.le_sum μi i)).comp_measurePreserving (hs i)
  have hn (i) : eLpNorm (a i) q ν = eLpNorm k q (μi i) := by
    rw [eLpNorm_norm _ (hks i)]
    rw [← (hs i).map_eq, (he i).eLpNorm_map_measure]
    rfl
  have ha : ∑' i, eLpNorm (a i) q ν ≠ ⊤ := by simpa only [hn] using hkq
  obtain ⟨hK, hKnorm⟩ := memLp_tsum_of_tsum_eLpNorm_ne_top hq ha
  have hKpos (y) : 0 ≤ K y := tsum_nonneg (fun _ => norm_nonneg _)
  have hGpos (y) : 0 ≤ G y := norm_nonneg _
  have hG : MemLp G p ν := hg.norm
  obtain ⟨hHex, hH, hHnorm⟩ :=
    AnalysisBase.Lp.young_convolution hq hp (by simpa [add_comm] using hpqr) hK hG
  have hfg : AEStronglyMeasurable (g ∘ π) μ :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving hπ
  have hc : AEStronglyMeasurable
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (g ∘ π)) μ :=
    hk.convolution _ hfg
  have heq (x : X) :
      ∫⁻ y, ‖k y‖ₑ * ‖g (π x - π y)‖ₑ ∂μ =
        ∫⁻ z, ‖K z‖ₑ * ‖g (π x - z)‖ₑ ∂ν := by
    apply norm_periodized hμ s hs he hq hkq hks
      (fun z => ‖g (π x - z)‖ₑ)
      ((hg.aestronglyMeasurable.comp_measurePreserving
        (ν.measurePreserving_sub_left (π x))).enorm)
    intro i y
    rw [hπs]
  have hmajor : ∀ᵐ x ∂μ,
      ConvolutionExistsAt k (g ∘ π) x (ContinuousLinearMap.lsmul ℝ ℝ) μ ∧
      ‖(k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (g ∘ π)) x‖ₑ ≤ ‖H (π x)‖ₑ := by
    filter_upwards [hπ.ae hHex] with x hx
    have hid : (∫⁻ z, ‖K z‖ₑ * ‖g (π x - z)‖ₑ ∂ν) = ‖H (π x)‖ₑ := by
      have hnonneg (z) : 0 ≤ K z * G (π x - z) := mul_nonneg (hKpos _) (hGpos _)
      have hxi : Integrable (fun z => K z * G (π x - z)) ν := hx.integrable
      change _ = ‖∫ z, K z * G (π x - z) ∂ν‖ₑ
      rw [Real.enorm_eq_ofReal (integral_nonneg hnonneg),
        ofReal_integral_eq_lintegral_ofReal hxi (ae_of_all _ hnonneg)]
      apply lintegral_congr
      intro z
      rw [ENNReal.ofReal_mul (hKpos z), ← Real.enorm_eq_ofReal (hKpos z)]
      simp only [G, ofReal_norm]
    have hfinite : (∫⁻ y, ‖k y‖ₑ * ‖g (π x - π y)‖ₑ ∂μ) < ⊤ := by
      rw [heq, hid]
      exact enorm_lt_top
    have hi : ConvolutionExistsAt k (g ∘ π) x (ContinuousLinearMap.lsmul ℝ ℝ) μ := by
      refine ⟨hk.convolution_integrand_snd _ hfg x, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      simpa only [ContinuousLinearMap.lsmul_apply, Function.comp_apply, map_sub,
        enorm_smul] using hfinite
    refine ⟨hi, ?_⟩
    calc
      _ ≤ ∫⁻ y, ‖(ContinuousLinearMap.lsmul ℝ ℝ) (k y) ((g ∘ π) (x - y))‖ₑ ∂μ :=
        enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y, ‖k y‖ₑ * ‖g (π x - π y)‖ₑ ∂μ := by
        simp only [ContinuousLinearMap.lsmul_apply, enorm_smul, Function.comp_apply, map_sub]
      _ = ‖H (π x)‖ₑ := (heq x).trans hid
  have hbd : eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (g ∘ π)) r ρ ≤
      eLpNorm H r ν := by
    calc
      _ ≤ eLpNorm (H ∘ π) r ρ :=
        eLpNorm_mono_enorm_ae (hc.mono_measure hρ)
          (Filter.Eventually.mono (ae_mono hρ hmajor) (fun _ hx => hx.2))
      _ = eLpNorm H r ν := eLpNorm_comp_measurePreserving hH.aestronglyMeasurable hπρ
  refine ⟨hmajor.mono (fun _ hx => hx.1), hbd.trans_lt hH.eLpNorm_lt_top, ?_⟩
  refine hbd.trans (hHnorm.trans ?_)
  rw [eLpNorm_norm _ hg.aestronglyMeasurable]
  gcongr
  simpa only [hn] using hKnorm

end AnalysisBase.Domains.PeriodicYoung

namespace AnalysisBase.Domains
open PeriodicYoung
set_option quotPrecheck false in
local notation "cell[" d "]" =>
  {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}

/-- **Young's inequality for a kernel on `ℝᵈ` and a periodic function.** The kernel's norm
is the sum over integer translates of the cell of its `L^q` norms, because the plain
`L^q(ℝᵈ)` norm isn't enough when `q > 1`: for `f = 1` and a nonnegative `k` outside `L¹`,
the convolution diverges. -/
theorem young_periodic {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)
    {k : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hk : AEStronglyMeasurable k volume)
    (hkq : ∑' n : Fin d → ℤ, eLpNorm k q (volume.restrict
      ((fun x => x + WithLp.toLp 2 (fun i => (n i : ℝ))) '' cell[d])) ≠ ⊤)
    (hper : ∀ (n : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (n i : ℝ))) = f x)
    (hf : MemLp f p (volume.restrict cell[d])) :
    (∀ᵐ x, ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
      (∀ (n : Fin d → ℤ) x,
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (x + WithLp.toLp 2 (fun i => (n i : ℝ))) =
          (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x) ∧
      MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) r (volume.restrict cell[d]) ∧
      eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) r (volume.restrict cell[d]) ≤
        (∑' n : Fin d → ℤ, eLpNorm k q (volume.restrict
          ((fun x => x + WithLp.toLp 2 (fun i => (n i : ℝ))) '' cell[d]))) *
          eLpNorm f p (volume.restrict cell[d]) := by
  let π : EuclideanSpace ℝ (Fin d) →+ UnitAddTorus (Fin d) :=
    { toFun := quotient d
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let g := f ∘ sectionMap d
  have hg : MemLp g p (torusMeasure d) := (memLp_section_iff f p).mpr hf
  have hf_eq : g ∘ π = f := funext (periodic_section_quotient hper)
  have hs (n : Fin d → ℤ) :
      MeasurePreserving (fun z => sectionMap d z + shift n) (torusMeasure d)
        (volume.restrict (translate n)) :=
    (translate_measurePreserving n).comp (section_measurePreserving d)
  have he (n : Fin d → ℤ) : MeasurableEmbedding (fun z => sectionMap d z + shift n) :=
    (Homeomorph.addRight (shift n)).measurableEmbedding.comp (section_measurableEmbedding d)
  obtain ⟨hex, hmem, hbound⟩ := young_lift (sum_restrict_cell d)
    (fun n z => sectionMap d z + shift n) hs he π (quotient_quasiMeasurePreserving d)
    (fun n z => (quotient_integer _ n).trans (quotient_section d z))
    Measure.restrict_le_self (quotient_cell_measurePreserving d) hp hq hpqr hk hkq hg
  rw [hf_eq] at hex hmem hbound
  refine ⟨hex, ?_, hmem, ?_⟩
  · intro n x
    simp only [convolution_def]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    dsimp only
    rw [show x + WithLp.toLp 2 (fun i => (n i : ℝ)) - y =
      (x - y) + WithLp.toLp 2 (fun i => (n i : ℝ)) by abel, hper n]
  · simpa only [g, eLpNorm_section, cell, euclideanCell, PeriodicYoung.translate, shift]
      using hbound

/-- **The `L¹` kernel case.** For `k ∈ L¹(ℝᵈ)` and a periodic `f`, the bound on the cell is
`‖k * f‖_p ≤ ‖k‖₁ ‖f‖_p`. -/
theorem young_periodic_L1 {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {k : EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hk : MemLp k 1 volume)
    (hper : ∀ (n : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (n i : ℝ))) = f x)
    (hf : MemLp f p (volume.restrict cell[d])) :
    (∀ᵐ x, ConvolutionExistsAt k f x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
      MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p (volume.restrict cell[d]) ∧
      eLpNorm (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p (volume.restrict cell[d]) ≤
        eLpNorm k 1 volume * eLpNorm f p (volume.restrict cell[d]) := by
  have hsum := tsum_eLpNorm_one hk.aestronglyMeasurable
  have hsum_fin : ∑' n : Fin d → ℤ, eLpNorm k 1 (volume.restrict (translate n)) ≠ ⊤ := by
    rw [hsum]
    exact hk.eLpNorm_ne_top
  obtain ⟨hex, _, hmem, hbound⟩ := young_periodic (q := 1) (r := p) hp le_rfl
    (by simp [add_comm]) hk.aestronglyMeasurable hsum_fin hper hf
  refine ⟨hex, hmem, ?_⟩
  simp only [PeriodicYoung.translate, shift, cell, euclideanCell] at hsum
  rwa [hsum] at hbound

end AnalysisBase.Domains
