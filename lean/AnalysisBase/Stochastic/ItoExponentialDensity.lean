/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoIsometry
import AnalysisBase.Stochastic.CylinderDensity

/-! # Exponentials of Brownian cylinder sums are dense in `L²(ℱ_T, P)` (Øksendal, Lemma 4.3.2)

Øksendal, *Stochastic Differential Equations*, Lemma 4.3.2, says that the linear span of the
random variables `exp(∫_0^T h dB - ½ ∫_0^T h² dt)`, for deterministic `h ∈ L²[0, T]`, is dense in
`L²(ℱ_T, P)`, for the filtration `ℱ` of Definition 3.1.2. For the step function
`h = ∑ᵢ aᵢ 1_{[0, tᵢ)}` the Itô integral is `∑ᵢ aᵢ B_{tᵢ}`, so it suffices that the exponentials
`exp(∑ᵢ aᵢ B_{tᵢ})`, with `tᵢ ≤ T`, span a dense subspace. This file proves that, following the
book: an `ℱ_T`-measurable `g ∈ L²` orthogonal to all of them is orthogonal to
`cos(∑ᵢ yᵢ B_{tᵢ})` and `sin(∑ᵢ yᵢ B_{tᵢ})` by analytic continuation of the moment-generating
function, so its integral over every cylinder event vanishes, so `g = 0`.

## Main results

* `AnalysisBase.Stochastic.integral_mul_cos_sin_eq_zero_of_integral_mul_exp_eq_zero`: if a square
  integrable `g` is orthogonal to every `exp (∑ᵢ yᵢ Xᵢ)`, it is orthogonal to every
  `cos (∑ᵢ yᵢ Xᵢ)` and `sin (∑ᵢ yᵢ Xᵢ)`.
* `AnalysisBase.Stochastic.itoIntegral_sum_mul_indicator_Ico_ae_eq`: the Itô integral of the
  deterministic step function `∑ᵢ aᵢ 1_{[0, tᵢ)}` is `∑ᵢ aᵢ B_{tᵢ}`.
* `AnalysisBase.Stochastic.memLp_exp_sum_mul_of_isPreBrownianReal`: `exp (∑ᵢ aᵢ B_{tᵢ})` is
  square integrable.
* `AnalysisBase.Stochastic.exists_sum_exp_cylinder_eLpNorm_sub_lt`: the linear combinations of the
  `exp (∑ᵢ aᵢ B_{tᵢ})`, with `tᵢ ≤ T`, are dense in `L²(ℱ_T, P)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-! ### From exponential moments to the characteristic function -/

/-- The one-dimensional case of
`AnalysisBase.Stochastic.integral_mul_cos_sin_eq_zero_of_integral_mul_exp_eq_zero`: the laws of
`Z` under the densities `g⁺` and `g⁻` have the same moment-generating function, finite everywhere,
so they have the same complex moment-generating function, and in particular the same
characteristic function. -/
private lemma integral_mul_cos_sin_eq_zero_of_integral_mul_exp_eq_zero_real {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    {g : Ω → ℝ} (hgm : Measurable g) (hg : Integrable g P)
    (hint : ∀ s : ℝ, Integrable (fun ω ↦ g ω * Real.exp (s * Z ω)) P)
    (h : ∀ s : ℝ, ∫ ω, g ω * Real.exp (s * Z ω) ∂P = 0) :
    ∫ ω, g ω * Real.cos (Z ω) ∂P = 0 ∧ ∫ ω, g ω * Real.sin (Z ω) ∂P = 0 := by
  have hlt : ∀ f : Ω → ℝ, ∀ᵐ ω ∂P, ENNReal.ofReal (f ω) < ∞ :=
    fun f ↦ ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  -- the positive and negative parts of `g`, times `exp (s Z)`, are integrable
  have hintp : ∀ s, Integrable (fun ω ↦ max (g ω) 0 * Real.exp (s * Z ω)) P := by
    intro s
    refine (hint s).mono ((hgm.max measurable_const).mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ _)]
    gcongr
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hintn : ∀ s, Integrable (fun ω ↦ max (-g ω) 0 * Real.exp (s * Z ω)) P := by
    intro s
    refine (hint s).mono ((hgm.neg.max measurable_const).mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ _)]
    gcongr
    exact max_le (neg_le_abs _) (abs_nonneg _)
  -- the moment-generating functions of `Z` under the densities `g⁺` and `g⁻`
  have hmgf_eq : ∀ f : Ω → ℝ, Measurable f → ∀ s,
      mgf Z (P.withDensity fun ω ↦ ENNReal.ofReal (f ω)) s =
        ∫ ω, max (f ω) 0 * Real.exp (s * Z ω) ∂P := by
    intro f hfm s
    rw [mgf, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal (hlt f)]
    simp_rw [ENNReal.toReal_ofReal', smul_eq_mul]
  have hmgf : mgf Z (P.withDensity fun ω ↦ ENNReal.ofReal (g ω)) =
      mgf Z (P.withDensity fun ω ↦ ENNReal.ofReal ((fun ω ↦ -g ω) ω)) := by
    funext s
    rw [hmgf_eq g hgm s, hmgf_eq (fun ω ↦ -g ω) hgm.neg s, ← sub_eq_zero,
      ← integral_sub (hintp s) (hintn s)]
    simp_rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
    exact h s
  have : IsFiniteMeasure (P.withDensity fun ω ↦ ENNReal.ofReal (g ω)) :=
    isFiniteMeasure_withDensity_ofReal hg.2
  have : IsFiniteMeasure (P.withDensity fun ω ↦ ENNReal.ofReal ((fun ω ↦ -g ω) ω)) :=
    isFiniteMeasure_withDensity_ofReal hg.neg.2
  have hreal : ∀ (μ : Measure Ω) [IsFiniteMeasure μ], μ = 0 ↔ μ.real Set.univ = 0 := by
    intro μ _
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff, Measure.measure_univ_eq_zero]
    simp [measure_ne_top]
  have hzero_iff : (P.withDensity fun ω ↦ ENNReal.ofReal (g ω)) = 0 ↔
      (P.withDensity fun ω ↦ ENNReal.ofReal ((fun ω ↦ -g ω) ω)) = 0 := by
    rw [hreal, hreal, ← mgf_zero', ← mgf_zero', hmgf]
  -- every exponential moment is finite under the density `g⁺`
  have hset : integrableExpSet Z (P.withDensity fun ω ↦ ENNReal.ofReal (g ω)) = Set.univ := by
    ext s
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [integrable_withDensity_iff hgm.ennreal_ofReal (hlt g)]
    simp_rw [ENNReal.toReal_ofReal']
    exact (hintp s).congr (ae_of_all _ fun ω ↦ mul_comm _ _)
  have hc := eqOn_complexMGF_of_mgf' hmgf hzero_iff
    (show Complex.I ∈ {z : ℂ | z.re ∈ interior (integrableExpSet Z
      (P.withDensity fun ω ↦ ENNReal.ofReal (g ω)))} by simp [hset])
  -- the complex moment-generating functions at `i`
  have hcm : ∀ f : Ω → ℝ, Measurable f →
      complexMGF Z (P.withDensity fun ω ↦ ENNReal.ofReal (f ω)) Complex.I =
        ∫ ω, ((max (f ω) 0 : ℝ) : ℂ) * Complex.exp (↑(Z ω) * Complex.I) ∂P := by
    intro f hfm
    rw [complexMGF, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal (hlt f)]
    simp_rw [ENNReal.toReal_ofReal', Complex.real_smul, mul_comm Complex.I]
  have hintc : ∀ {f : Ω → ℝ}, Integrable f P → Measurable f →
      Integrable (fun ω ↦ (f ω : ℂ) * Complex.exp (↑(Z ω) * Complex.I)) P := by
    intro f hf hfm
    refine hf.ofReal.mul_bdd (c := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hzero : ∫ ω, (g ω : ℂ) * Complex.exp (↑(Z ω) * Complex.I) ∂P = 0 := by
    have hc' := hc
    rw [hcm g hgm, hcm (fun ω ↦ -g ω) hgm.neg, ← sub_eq_zero,
      ← integral_sub (hintc (f := fun ω ↦ max (g ω) 0) hg.pos_part (hgm.max measurable_const))
        (hintc (f := fun ω ↦ max (-g ω) 0) hg.neg.pos_part
          (hgm.neg.max measurable_const))] at hc'
    simp_rw [← sub_mul, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self] at hc'
    exact hc'
  have hi := hintc hg hgm
  constructor
  · have hre := integral_re hi
    simp only [RCLike.re_to_complex] at hre
    rw [hzero, Complex.zero_re] at hre
    rw [← hre]
    simp_rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · have him := integral_im hi
    simp only [RCLike.im_to_complex] at him
    rw [hzero, Complex.zero_im] at him
    rw [← him]
    simp_rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- **Exponential moments determine the trigonometric ones** (Øksendal, proof of Lemma 4.3.2):
if a square integrable `g` satisfies `E[g exp (∑ᵢ yᵢ Xᵢ)] = 0` for every `y`, and these
exponentials are square integrable, then `E[g cos (∑ᵢ yᵢ Xᵢ)] = 0` and
`E[g sin (∑ᵢ yᵢ Xᵢ)] = 0` for every `y`. -/
theorem integral_mul_cos_sin_eq_zero_of_integral_mul_exp_eq_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {k : ℕ}
    {X : Ω → Fin k → ℝ} (hX : Measurable X)
    (hexp : ∀ y : Fin k → ℝ, MemLp (fun ω ↦ Real.exp (∑ i, y i * X ω i)) 2 P)
    {g : Ω → ℝ} (hgm : Measurable g) (hg : MemLp g 2 P)
    (h : ∀ y : Fin k → ℝ, ∫ ω, g ω * Real.exp (∑ i, y i * X ω i) ∂P = 0) (y : Fin k → ℝ) :
    ∫ ω, g ω * Real.cos (∑ i, y i * X ω i) ∂P = 0 ∧
      ∫ ω, g ω * Real.sin (∑ i, y i * X ω i) ∂P = 0 := by
  have hZ : Measurable fun ω ↦ ∑ i, y i * X ω i :=
    Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hX).const_mul (y i)
  have hsy : ∀ (s : ℝ) (ω : Ω), s * ∑ i, y i * X ω i = ∑ i, (s • y) i * X ω i := by
    intro s ω
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine integral_mul_cos_sin_eq_zero_of_integral_mul_exp_eq_zero_real hZ hgm
    (hg.integrable one_le_two) (fun s ↦ ?_) (fun s ↦ ?_)
  · simp_rw [hsy s]
    exact hg.integrable_mul (hexp (s • y))
  · simp_rw [hsy s]
    exact h (s • y)

/-! ### The Itô integral of a deterministic step function -/

/-- **The Itô integral of a deterministic step function**: for a Brownian motion `B` for `ℱ` and
times `tᵢ ≤ T`, `∫_0^T ∑ᵢ aᵢ 1_{[0, tᵢ)}(s) dB_s = ∑ᵢ aᵢ B_{tᵢ}` almost surely. -/
theorem itoIntegral_sum_mul_indicator_Ico_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {T : ℝ≥0} {k : ℕ} (a : Fin k → ℝ)
    (t : Fin k → ℝ≥0) (ht : ∀ i, t i ≤ T) :
    itoIntegral B ℱ P 0 T (fun s _ ↦ ∑ i, a i * (Set.Ico 0 (t i)).indicator 1 s) =ᵐ[P]
      fun ω ↦ ∑ i, a i * B (t i) ω := by
  -- the generators `1_{[0, tᵢ)}`, with the constant coefficient `1`
  let gen : Fin k → ElementaryGen ℱ 0 T := fun i ↦
    { a := 0, b := t i, e := fun _ ↦ 1, le_a := le_rfl, a_le_b := zero_le, b_le := ht i,
      measurable_e := measurable_const, bounded_e := ⟨1, fun _ ↦ by simp⟩ }
  let φ : ElementaryGen ℱ 0 T →₀ ℝ := ∑ i, Finsupp.single (gen i) (a i)
  have hsum : ∀ x : ElementaryGen ℱ 0 T → ℝ,
      (φ.sum fun g c ↦ c * x g) = ∑ i, a i * x (gen i) := by
    intro x
    rw [← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_single_index (zero_mul _)
  have hproc : (fun s ω ↦ φ.sum fun g c ↦ c * g.process s ω) =
      fun s _ ↦ ∑ i, a i * (Set.Ico 0 (t i)).indicator 1 s := by
    funext s ω
    rw [hsum fun g ↦ g.process s ω]
    simp [gen, ElementaryGen.process]
  have hI := itoIntegral_elementary hB φ
  rw [hproc] at hI
  filter_upwards [hI, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω h0
  rw [hω, hsum fun g ↦ g.e ω * (B g.b ω - B g.a ω)]
  simp [gen, h0]

/-! ### Exponentials of Brownian cylinder sums -/

/-- **Exponentials of Brownian cylinder sums are square integrable**: for a pre-Brownian motion
`B`, `exp (∑ᵢ aᵢ B_{tᵢ})` is in `L²(P)`, since `∑ᵢ aᵢ B_{tᵢ}` is Gaussian. -/
theorem memLp_exp_sum_mul_of_isPreBrownianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P) {k : ℕ}
    (a : Fin k → ℝ) (t : Fin k → ℝ≥0) :
    MemLp (fun ω ↦ Real.exp (∑ i, a i * B (t i) ω)) 2 P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  -- `Z = ∑ᵢ aᵢ B_{tᵢ}` is Gaussian
  have hG : HasGaussianLaw (fun ω ↦ ∑ i, a i * B (t i) ω) P := by
    have h := ((hB.isGaussianProcess.comp_right t).smul a).hasGaussianLaw_fun_sum
      (I := Finset.univ)
    simpa only [Function.comp_apply, smul_eq_mul] using h
  have hlaw : HasLaw (fun ω ↦ ∑ i, a i * B (t i) ω)
      (gaussianReal (P[fun ω ↦ ∑ i, a i * B (t i) ω])
        (Var[fun ω ↦ ∑ i, a i * B (t i) ω; P].toNNReal)) P :=
    ⟨hG.aemeasurable, hG.map_eq_gaussianReal⟩
  -- `exp (2 Z)` is integrable
  have hint : Integrable (fun ω ↦ Real.exp (2 * ∑ i, a i * B (t i) ω)) P := by
    rw [← mgf_pos_iff, mgf_gaussianReal hlaw]
    exact Real.exp_pos _
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (∑ i, a i * B (t i) ω)) P :=
    (Real.measurable_exp.comp_aemeasurable hG.aemeasurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine hint.congr (ae_of_all _ fun ω ↦ ?_)
  simp only
  rw [sq, ← Real.exp_add, two_mul]

/-! ### Density -/

/-- **The exponentials of Brownian cylinder sums are dense in `L²(ℱ_T, P)`** (Øksendal, proof of
Lemma 4.3.2): for a real pre-Brownian motion `B` and the filtration `ℱ` of Definition 3.1.2,
generated by `B` and the measurable `P`-null sets, every `ℱ_T`-measurable `F` with `E[F²] < ∞` is
within `ε` in `L²(P)` of a finite linear combination of random variables
`exp (∑ᵢ aᵢ B_{tᵢ})`, with times `tᵢ ≤ T`, for every `ε > 0`. -/
theorem exists_sum_exp_cylinder_eLpNorm_sub_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, StronglyMeasurable (B t)) {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ : ∀ t, ℱ t = Filtration.natural B hBm t ⊔
      MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0})
    {T : ℝ≥0} {F : Ω → ℝ} (hFm : Measurable[ℱ T] F) (hF : MemLp F 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (s : Fin n → Ω → ℝ),
      (∀ j, ∃ (k : ℕ) (a : Fin k → ℝ) (t : Fin k → ℝ≥0), (∀ i, t i ≤ T) ∧
        s j = fun ω ↦ Real.exp (∑ i, a i * B (t i) ω)) ∧
      eLpNorm (fun ω ↦ F ω - ∑ j, c j * s j ω) 2 P < ENNReal.ofReal ε := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  -- each `B t` with `t ≤ T` is `ℱ_T`-measurable
  have hBT : ∀ t, t ≤ T → Measurable[ℱ T] (B t) := by
    intro t ht
    have h2 : Filtration.natural B hBm t ≤ ℱ T := by
      rw [hℱ T]
      exact le_sup_of_le_left ((Filtration.natural B hBm).mono ht)
    exact ((Filtration.stronglyAdapted_natural hBm).adapted t).mono h2 le_rfl
  let S : Set (Ω → ℝ) := {s | ∃ (k : ℕ) (a : Fin k → ℝ) (t : Fin k → ℝ≥0), (∀ i, t i ≤ T) ∧
    s = fun ω ↦ Real.exp (∑ i, a i * B (t i) ω)}
  have hS : ∀ s ∈ S, AEStronglyMeasurable[ℱ T] s P ∧ MemLp s 2 P := by
    rintro s ⟨k, a, t, ht, rfl⟩
    refine ⟨?_, memLp_exp_sum_mul_of_isPreBrownianReal hB a t⟩
    have : Measurable[ℱ T] (fun ω ↦ Real.exp (∑ i, a i * B (t i) ω)) :=
      Real.measurable_exp.comp
        (Finset.measurable_sum _ fun i _ ↦ (hBT (t i) (ht i)).const_mul (a i))
    exact this.stronglyMeasurable.aestronglyMeasurable
  -- an `ℱ_T`-measurable `g ∈ L²` orthogonal to `S` vanishes
  have horth : ∀ g : Ω → ℝ, Measurable[ℱ T] g → MemLp g 2 P →
      (∀ s ∈ S, ∫ ω, g ω * s ω ∂P = 0) → g =ᵐ[P] 0 := by
    intro g hgm hg hgS
    have hgm' : Measurable g := hgm.mono (ℱ.le T) le_rfl
    refine ae_eq_zero_of_forall_setIntegral_cylinder_eq_zero hBm hℱ hgm
      (hg.integrable one_le_two) fun k t ht A hA ↦ ?_
    have hX : Measurable fun ω (i : Fin k) ↦ B (t i) ω :=
      measurable_pi_iff.mpr fun i ↦ (hBm (t i)).measurable
    have hcs := integral_mul_cos_sin_eq_zero_of_integral_mul_exp_eq_zero hX
      (fun y ↦ memLp_exp_sum_mul_of_isPreBrownianReal hB y t) hgm' hg
      (fun y ↦ hgS _ ⟨k, y, t, ht, rfl⟩)
    exact setIntegral_preimage_eq_zero_of_integral_mul_cos_sin_eq_zero hX
      (hg.integrable one_le_two) (fun y ↦ (hcs y).1) (fun y ↦ (hcs y).2) hA
  exact exists_sum_eLpNorm_sub_lt_of_forall_orthogonal (ℱ.le T) hS horth hFm hF hε

end AnalysisBase.Stochastic
