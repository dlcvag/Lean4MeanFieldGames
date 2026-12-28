/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Sobolev.TorusLipschitz
import AnalysisBase.Sobolev.TorusPoincare

/-!
# Constants, exponent inclusions, and Lipschitz functions in the torus Sobolev space

This module establishes four foundational properties of the first-order Sobolev space
`AnalysisBase.Sobolev.Torus.W1p d p` on the normalized torus `UnitAddTorus (Fin d)`:

1. `torus_sobolev_zero_gradient_constant`: for `1 ≤ p < ∞`, `u ∈ W^{1,p}(𝕋^d)` has all weak
   partial derivatives equal to zero if and only if its value equals its Haar mean almost
   everywhere (periodic adaptation of Brezis, Lemma 8.1, pp. 204–205, and Evans, §5.8.1,
   Theorem 1, pp. 289–290).
2. `torus_sobolev_exponent_inclusion`: for `1 ≤ q ≤ p ≤ ∞`, every `u ∈ W^{1,p}(𝕋^d)` induces an
   element of `W^{1,q}(𝕋^d)` with the same value and weak-gradient representatives almost
   everywhere and norm at most `‖u‖`.
3. `torus_lipschitz_w1_infty`: every periodic `L`-Lipschitz function on `ℝ^d` is differentiable
   almost everywhere along the torus section and defines an element of `W^{1,∞}(𝕋^d)` whose weak
   partial derivatives agree almost everywhere with its classical partial derivatives and have
   `L^∞` norms bounded by `L` (periodic adaptation of Evans–Gariepy, §4.2.3, Theorem 4.5, p. 155,
   and Evans, §5.8.2, Theorem 4, p. 294).
4. `torus_w1_infty_lipschitz_representative`: every `u ∈ W^{1,∞}(𝕋^d)` admits a periodic
   Lipschitz representative on `ℝ^d` with Lipschitz constant `∑ i, ‖∂_i u‖_{L^∞}`. This is a
   corollary of `TorusLipschitz.exists_lipschitz_representative`, which carries the proof.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology Function
open scoped ENNReal NNReal ContDiff Convolution BoundedContinuousFunction
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section

/-! ### Section 1: Zero gradient and exponent inclusion -/

/-- For `1 ≤ p < ∞`, an element of `W^{1,p}(𝕋^d)` has vanishing weak partial derivatives in all
coordinate directions if and only if its value is almost everywhere equal to its Haar mean. -/
theorem torus_sobolev_zero_gradient_constant {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) :
    (∀ i : Fin d, Torus.gradient i u = 0) ↔
      (Torus.value u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
        fun _ => ∫ y, Torus.value u y ∂torusMeasure d := by
  constructor
  · intro hgrad
    have hpoinc := TorusPoincare.poincare hp u
    simp only [hgrad, norm_zero, Finset.sum_const_zero, mul_zero] at hpoinc
    have hzero : TorusPoincare.centeredValue u = 0 := norm_le_zero_iff.mp hpoinc
    have hae : (TorusPoincare.centeredValue u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] 0 :=
      hzero ▸ Lp.coeFn_zero ℝ p (torusMeasure d)
    filter_upwards [TorusPoincare.centeredValue_ae_eq u, hae] with x hx hx0
    exact sub_eq_zero.mp (hx.symm.trans hx0)
  · intro hae
    set c : ℝ := ∫ y, Torus.value u y ∂torusMeasure d
    have hval : Torus.value u = Torus.value (Torus.const d p c) :=
      Lp.ext (hae.trans (Torus.value_const d p c).symm)
    have hu : u = Torus.const d p c := Torus.value_injective hval
    intro i
    rw [hu, Torus.gradient_const]

private theorem norm_toLp_le_of_le {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (f : Lp ℝ p (torusMeasure d)) :
    ‖((Lp.memLp f).mono_exponent hqp).toLp f‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hqp)

/-- On the normalized torus, `1 ≤ q ≤ p ≤ ∞` gives a norm-nonincreasing inclusion of
`W^{1,p}(𝕋^d)` into `W^{1,q}(𝕋^d)` preserving the value and coordinate weak-gradient classes
almost everywhere. -/
theorem torus_sobolev_exponent_inclusion {d : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) (u : Torus.W1p d p) :
    ∃ v : Torus.W1p d q,
      (Torus.value v : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] Torus.value u ∧
        (∀ i : Fin d,
          (Torus.gradient i v : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
            Torus.gradient i u) ∧
        ‖v‖ ≤ ‖u‖ := by
  let hf : MemLp (Torus.value u) q (torusMeasure d) :=
    (Lp.memLp (Torus.value u)).mono_exponent hqp
  let hg : ∀ i : Fin d, MemLp (Torus.gradient i u) q (torusMeasure d) :=
    fun i => (Lp.memLp (Torus.gradient i u)).mono_exponent hqp
  let v : Torus.W1p d q :=
    Torus.ofWeakGradient (Torus.value u) (fun i => Torus.gradient i u)
      hf hg (Torus.hasWeakDeriv u)
  refine ⟨v, MemLp.coeFn_toLp hf, fun i => MemLp.coeFn_toLp (hg i), ?_⟩
  rw [Torus.norm_eq]
  refine max_le ?_ ?_
  · exact (norm_toLp_le_of_le hqp (Torus.value u)).trans (Torus.norm_value_le u)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => ?_
    exact (norm_toLp_le_of_le hqp (Torus.gradient i u)).trans (Torus.norm_gradient_le u i)

/-! ### Section 2: Periodic Lipschitz functions belong to `W^{1,∞}(𝕋^d)` -/

private theorem torusSection_measurePreserving (d : ℕ) :
    MeasurePreserving (torusSection d) (torusMeasure d)
      (volume.restrict (euclideanCell d)) := by
  have hs : MeasurableSet {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)} :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hcell_eq : {x : Fin d → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)} = piCell d := by
    simp [piCell]
  have hsub : MeasurePreserving (Subtype.val : Cell d → Fin d → ℝ)
      (cellMeasure d) (volume.restrict (piCell d)) := by
    refine ⟨measurable_subtype_coe, ?_⟩
    dsimp only [cellMeasure]
    erw [map_comap_subtype_coe hs]
    rw [hcell_eq]
  exact ((toLp_cell_measurePreserving d).comp hsub).comp (cellEquiv_measurePreserving d)

private theorem quotient_section {d : ℕ} (x : UnitAddTorus (Fin d)) :
    torusQuotient d (torusSection d x) = x :=
  (cellEquiv d).symm_apply_apply x

private theorem norm_partialDeriv_le_of_lipschitz {d : ℕ} {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_lip : LipschitzWith L f)
    (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    ‖partialDeriv i f y‖ ≤ (L : ℝ) := by
  calc
    ‖partialDeriv i f y‖ = ‖fderiv ℝ f y (EuclideanSpace.single i 1)‖ := rfl
    _ ≤ ‖fderiv ℝ f y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        (fderiv ℝ f y).le_opNorm _
    _ ≤ (L : ℝ) * 1 := by
        gcongr
        · exact norm_fderiv_le_of_lipschitz ℝ hf_lip
        · simp
    _ = (L : ℝ) := mul_one _

private def invSucc (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem invSucc_pos (n : ℕ) : 0 < invSucc n := by
  unfold invSucc
  positivity

private theorem tendsto_invSucc_nhdsGT_zero :
    Tendsto invSucc atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within invSucc ?_
    (Eventually.of_forall fun n => invSucc_pos n)
  unfold invSucc
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private theorem tendsto_diffQuot_of_differentiableAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : DifferentiableAt ℝ f y) (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ => (invSucc n)⁻¹ * (f (y + invSucc n • v) - f y))
      atTop (𝓝 (fderiv ℝ f y v)) := by
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hy0 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • v) := by
    simpa using hy.hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ => f (y + t • v)) (fderiv ℝ f y v) 0 :=
    hy0.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hderiv.tendsto_slope_zero_right.comp tendsto_invSucc_nhdsGT_zero
  simpa [Function.comp_def, zero_add, zero_smul, smul_eq_mul] using hslope

private theorem norm_diffQuot_le_of_lipschitz {d : ℕ} {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_lip : LipschitzWith L f)
    (y v : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖(invSucc n)⁻¹ * (f (y + invSucc n • v) - f y)‖ ≤ (L : ℝ) * ‖v‖ := by
  have ht : 0 < invSucc n := invSucc_pos n
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← dist_eq_norm]
  calc
    (invSucc n)⁻¹ * dist (f (y + invSucc n • v)) (f y)
      ≤ (invSucc n)⁻¹ * ((L : ℝ) * dist (y + invSucc n • v) y) := by
          gcongr
          exact hf_lip.dist_le_mul _ _
    _ = (invSucc n)⁻¹ * ((L : ℝ) * (invSucc n * ‖v‖)) := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    _ = (L : ℝ) * ‖v‖ := by
          field_simp [ht.ne']

private theorem smoothPeriodic_lipschitz {d : ℕ} (φ : SmoothPeriodic d) :
    ∃ K : ℝ≥0, LipschitzWith K φ := by
  have hper_fderiv : IsPeriodic (fderiv ℝ φ) := by
    intro k y
    have hfun : (fun z => φ (z + WithLp.toLp 2 (fun j => (k j : ℝ)))) = φ :=
      funext (φ.periodic k)
    rw [← fderiv_comp_add_right, hfun]
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ φ y‖) :=
    (φ.smooth.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := continuous_boundedOn_cell hcont
  let K : ℝ≥0 := Real.toNNReal (max C 0)
  refine ⟨K, lipschitzWith_of_nnnorm_fderiv_le (φ.smooth.differentiable (by simp)) fun y => ?_⟩
  have hy_eq : fderiv ℝ φ y = fderiv ℝ φ (torusSection d (torusQuotient d y)) := by
    simpa only [periodize, torusSection] using (hper_fderiv.periodize_restrict y).symm
  have hnorm_le : ‖fderiv ℝ φ y‖ ≤ max C 0 := by
    rw [hy_eq]
    have hcell := hC _ (torusSection_mem_cell d (torusQuotient d y))
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hcell.trans (le_max_left C 0)
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm, Real.coe_toNNReal (max C 0) (le_max_right C 0)]
  exact hnorm_le

private theorem periodic_eval_torusSection_add {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_per : IsPeriodic f)
    (x : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    f (torusSection d (x + torusQuotient d w)) = f (torusSection d x + w) := by
  apply hf_per.eq_of_quotient_eq
  rw [quotient_section]
  change x + torusQuotient d w = torusQuotient d (torusSection d x) + torusQuotient d w
  rw [quotient_section]

private theorem periodic_eval_torusSection_sub {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_per : IsPeriodic f)
    (x : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    f (torusSection d (x - torusQuotient d w)) = f (torusSection d x - w) := by
  have hneg : torusQuotient d (-w) = -torusQuotient d w := by
    funext j
    change ((-w j : ℝ) : UnitAddCircle) = -((w j : ℝ) : UnitAddCircle)
    exact AddCircle.coe_neg (1 : ℝ)
  rw [sub_eq_add_neg, ← hneg, periodic_eval_torusSection_add hf_per x (-w), sub_eq_add_neg]

private theorem hasWeakDeriv_of_periodic_lipschitz {d : ℕ} {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_per : IsPeriodic f)
    (hf_lip : LipschitzWith L f)
    (hae_diff : ∀ᵐ x ∂torusMeasure d, DifferentiableAt ℝ f (torusSection d x))
    (i : Fin d) :
    AEStronglyMeasurable (fun x => partialDeriv i f (torusSection d x)) (torusMeasure d) ∧
      HasWeakDeriv i (fun x => f (torusSection d x))
        (fun x => partialDeriv i f (torusSection d x)) := by
  let μ := torusMeasure d
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hv_norm : ‖v‖ = 1 := by simp [v]
  let fT : UnitAddTorus (Fin d) → ℝ := fun x => f (torusSection d x)
  let gT : UnitAddTorus (Fin d) → ℝ := fun x => partialDeriv i f (torusSection d x)
  let dq (n : ℕ) (x : UnitAddTorus (Fin d)) : ℝ :=
    (invSucc n)⁻¹ * (f (torusSection d x + invSucc n • v) - f (torusSection d x))
  have hdq_meas (n : ℕ) : Measurable (dq n) := by
    have hshift : Measurable (fun x : UnitAddTorus (Fin d) =>
        f (torusSection d x + invSucc n • v)) :=
      hf_lip.continuous.measurable.comp ((torusSection_measurable d).add_const _)
    have hbase : Measurable fT := hf_lip.continuous.measurable.comp (torusSection_measurable d)
    exact measurable_const.mul (hshift.sub hbase)
  have hdq_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n => dq n x) atTop (𝓝 (gT x)) := by
    filter_upwards [hae_diff] with x hx
    exact tendsto_diffQuot_of_differentiableAt hx v
  have hgT_meas : AEStronglyMeasurable gT μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hdq_meas n).aestronglyMeasurable)
      hdq_tendsto
  have hfT_memLp : MemLp fT ⊤ μ := continuous_comp_torusSection_memLp_top hf_lip.continuous
  have hgT_memLp : MemLp gT ⊤ μ :=
    memLp_top_of_bound hgT_meas (L : ℝ)
      (Eventually.of_forall fun x => norm_partialDeriv_le_of_lipschitz hf_lip i _)
  refine ⟨hgT_meas, Torus.hasWeakDeriv_of_integral_eq
    (hfT_memLp.integrable le_top) (hgT_memLp.integrable le_top) fun φ => ?_⟩
  obtain ⟨Kφ, hφ_lip⟩ := smoothPeriodic_lipschitz φ
  obtain ⟨Cφ, hCφ⟩ := continuous_boundedOn_cell φ.smooth.continuous
  obtain ⟨Cf, hCf⟩ := continuous_boundedOn_cell hf_lip.continuous
  have hφ_bound (x : UnitAddTorus (Fin d)) : ‖φ.toTorus x‖ ≤ max Cφ 0 :=
    (hCφ _ (torusSection_mem_cell d x)).trans (le_max_left Cφ 0)
  have hfT_bound (x : UnitAddTorus (Fin d)) : ‖fT x‖ ≤ max Cf 0 :=
    (hCf _ (torusSection_mem_cell d x)).trans (le_max_left Cf 0)
  let dqφ (n : ℕ) (x : UnitAddTorus (Fin d)) : ℝ :=
    (invSucc n)⁻¹ * (φ (torusSection d x + invSucc n • (-v)) - φ (torusSection d x))
  have hdqφ_meas (n : ℕ) : Measurable (dqφ n) := by
    have hshift : Measurable (fun x : UnitAddTorus (Fin d) =>
        φ (torusSection d x + invSucc n • (-v))) :=
      φ.smooth.continuous.measurable.comp ((torusSection_measurable d).add_const _)
    exact measurable_const.mul (hshift.sub
      (φ.smooth.continuous.measurable.comp (torusSection_measurable d)))
  have hstep (n : ℕ) :
      (∫ x, dq n x * φ.toTorus x ∂μ) = ∫ x, fT x * dqφ n x ∂μ := by
    let a : UnitAddTorus (Fin d) := torusQuotient d (invSucc n • v)
    have hdq_eq (x : UnitAddTorus (Fin d)) :
        dq n x = (invSucc n)⁻¹ * (fT (x + a) - fT x) := by
      simp only [dq, fT, a, periodic_eval_torusSection_add hf_per x (invSucc n • v)]
    have hdqφ_eq (x : UnitAddTorus (Fin d)) :
        dqφ n x = (invSucc n)⁻¹ * (φ.toTorus (x - a) - φ.toTorus x) := by
      have hsub : torusSection d x + invSucc n • (-v) = torusSection d x - invSucc n • v := by
        rw [smul_neg, sub_eq_add_neg]
      simp only [dqφ, SmoothPeriodic.toTorus, a, hsub,
        periodic_eval_torusSection_sub φ.periodic x (invSucc n • v)]
    have hshift_int : (∫ x, fT (x + a) * φ.toTorus x ∂μ) =
        ∫ x, fT x * φ.toTorus (x - a) ∂μ := by
      have htr := integral_add_right_eq_self (μ := μ)
        (fun x => fT (x + a) * φ.toTorus x) (-a)
      simpa only [sub_eq_add_neg, neg_add_cancel_right] using htr.symm
    have hint1 : Integrable (fun x => fT (x + a) * φ.toTorus x) μ :=
      ((measurePreserving_add_right μ a).integrable_comp_of_integrable
        (hfT_memLp.integrable le_top)).mul_bdd
        (φ.smooth.continuous.measurable.comp (torusSection_measurable d)).aestronglyMeasurable
        (Eventually.of_forall hφ_bound)
    have hint2 : Integrable (fun x => fT x * φ.toTorus x) μ :=
      (hfT_memLp.integrable le_top).mul_bdd
        (φ.smooth.continuous.measurable.comp (torusSection_measurable d)).aestronglyMeasurable
        (Eventually.of_forall hφ_bound)
    have hint3 : Integrable (fun x => fT x * φ.toTorus (x - a)) μ := by
      have hmp : MeasurePreserving (fun x : UnitAddTorus (Fin d) => x - a) μ μ := by
        simpa only [sub_eq_add_neg] using measurePreserving_add_right μ (-a)
      exact (hfT_memLp.integrable le_top).mul_bdd
        ((φ.smooth.continuous.measurable.comp (torusSection_measurable d)).comp
          hmp.measurable).aestronglyMeasurable
        (Eventually.of_forall fun x => hφ_bound (x - a))
    have hcore : (∫ x, (fT (x + a) - fT x) * φ.toTorus x ∂μ) =
        ∫ x, fT x * (φ.toTorus (x - a) - φ.toTorus x) ∂μ := by
      simp_rw [sub_mul, mul_sub]
      rw [integral_sub hint1 hint2, integral_sub hint3 hint2, hshift_int]
    have hlhs_rw : (∫ x, dq n x * φ.toTorus x ∂μ) =
        (invSucc n)⁻¹ * ∫ x, (fT (x + a) - fT x) * φ.toTorus x ∂μ := by
      simp_rw [hdq_eq, mul_assoc, integral_const_mul]
    have hrhs_rw : (∫ x, fT x * dqφ n x ∂μ) =
        (invSucc n)⁻¹ * ∫ x, fT x * (φ.toTorus (x - a) - φ.toTorus x) ∂μ := by
      simp_rw [hdqφ_eq, mul_left_comm (fT _) (invSucc n)⁻¹, integral_const_mul]
    rw [hlhs_rw, hrhs_rw, hcore]
  have hLHS : Tendsto (fun n => ∫ x, dq n x * φ.toTorus x ∂μ) atTop
      (𝓝 (∫ x, gT x * φ.toTorus x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (L : ℝ) * max Cφ 0) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact ((hdq_meas n).mul
        (φ.smooth.continuous.measurable.comp (torusSection_measurable d))).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      refine mul_le_mul ?_ (hφ_bound x) (norm_nonneg _) (by positivity)
      simpa [dq, hv_norm] using norm_diffQuot_le_of_lipschitz hf_lip (torusSection d x) v n
    · filter_upwards [hdq_tendsto] with x hx
      exact hx.mul tendsto_const_nhds
  have hRHS : Tendsto (fun n => ∫ x, fT x * dqφ n x ∂μ) atTop
      (𝓝 (∫ x, fT x * (-φ.derivToTorus i x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => max Cf 0 * (Kφ : ℝ)) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact ((hf_lip.continuous.measurable.comp (torusSection_measurable d)).mul
        (hdqφ_meas n)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      refine mul_le_mul (hfT_bound x) ?_ (norm_nonneg _) (le_max_right Cf 0)
      simpa [dqφ, norm_neg, hv_norm] using
        norm_diffQuot_le_of_lipschitz hφ_lip (torusSection d x) (-v) n
    · refine Eventually.of_forall fun x => tendsto_const_nhds.mul ?_
      have hdiff : DifferentiableAt ℝ φ (torusSection d x) :=
        (φ.smooth.differentiable (by simp)) (torusSection d x)
      have ht := tendsto_diffQuot_of_differentiableAt hdiff (-v)
      have hval : fderiv ℝ φ (torusSection d x) (-v) = -φ.derivToTorus i x := by
        rw [ContinuousLinearMap.map_neg]
        rfl
      rwa [hval] at ht
  have hRHS' : (∫ x, fT x * (-φ.derivToTorus i x) ∂μ) =
      -(∫ x, fT x * φ.derivToTorus i x ∂μ) := by
    simp_rw [mul_neg, integral_neg]
  rw [hRHS'] at hRHS
  exact tendsto_nhds_unique hLHS (by simpa only [hstep] using hRHS)

/-- A periodic `L`-Lipschitz function on `ℝ^d` is differentiable almost everywhere along the
torus section and induces an element of `W^{1,∞}(𝕋^d)` whose weak partial derivatives equal its
classical partial derivatives almost everywhere and are bounded by `L` in `L^∞(𝕋^d)`. -/
theorem torus_lipschitz_w1_infty {d : ℕ} {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_per : IsPeriodic f)
    (hf_lip : LipschitzWith L f) :
    (∀ᵐ x ∂torusMeasure d, DifferentiableAt ℝ f (torusSection d x)) ∧
      ∃ u : Torus.W1p d ⊤,
        ((Torus.value u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
          fun x => f (torusSection d x)) ∧
        (∀ i : Fin d,
          (Torus.gradient i u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
            fun x => partialDeriv i f (torusSection d x)) ∧
        (∀ i : Fin d, ‖Torus.gradient i u‖ ≤ (L : ℝ)) := by
  have hae_eucl : ∀ᵐ y ∂volume.restrict (euclideanCell d), DifferentiableAt ℝ f y :=
    ae_restrict_of_ae hf_lip.ae_differentiableAt
  have hae_diff : ∀ᵐ x ∂torusMeasure d, DifferentiableAt ℝ f (torusSection d x) :=
    (torusSection_measurePreserving d).quasiMeasurePreserving.ae hae_eucl
  refine ⟨hae_diff, ?_⟩
  let fT : UnitAddTorus (Fin d) → ℝ := fun x => f (torusSection d x)
  let gT : Fin d → UnitAddTorus (Fin d) → ℝ :=
    fun i x => partialDeriv i f (torusSection d x)
  have hfT : MemLp fT ⊤ (torusMeasure d) :=
    continuous_comp_torusSection_memLp_top hf_lip.continuous
  have hweak_and_meas : ∀ i : Fin d, AEStronglyMeasurable (gT i) (torusMeasure d) ∧
      HasWeakDeriv i fT (gT i) :=
    fun i => hasWeakDeriv_of_periodic_lipschitz hf_per hf_lip hae_diff i
  have hgT : ∀ i : Fin d, MemLp (gT i) ⊤ (torusMeasure d) := fun i =>
    memLp_top_of_bound (hweak_and_meas i).1 (L : ℝ)
      (Eventually.of_forall fun x => norm_partialDeriv_le_of_lipschitz hf_lip i _)
  let u : Torus.W1p d ⊤ :=
    Torus.ofWeakGradient fT gT hfT hgT (fun i => (hweak_and_meas i).2)
  refine ⟨u, MemLp.coeFn_toLp hfT, fun i => MemLp.coeFn_toLp (hgT i), fun i => ?_⟩
  have hbound : ∀ᵐ x ∂torusMeasure d, ‖Torus.gradient i u x‖ ≤ (L : ℝ) := by
    filter_upwards [MemLp.coeFn_toLp (hgT i)] with x hx
    change ‖(hgT i).toLp (gT i) x‖ ≤ (L : ℝ)
    rw [hx]
    exact norm_partialDeriv_le_of_lipschitz hf_lip i (torusSection d x)
  simpa using Lp.norm_le_of_ae_bound (NNReal.coe_nonneg L) hbound

/-! ### Section 3: Periodic Lipschitz representatives of `W^{1,∞}(𝕋^d)` functions -/

/-- Every `u ∈ W^{1,∞}(𝕋^d)` has a periodic Lipschitz representative on `ℝ^d`, with Lipschitz
constant controlled by `∑ i, ‖∂_i u‖_{L^∞(𝕋^d)}`. -/
theorem torus_w1_infty_lipschitz_representative {d : ℕ} (u : Torus.W1p d ⊤) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPeriodic f ∧
        LipschitzWith (∑ i : Fin d, ‖Torus.gradient i u‖₊) f ∧
        ((Torus.value u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
          fun x => f (torusSection d x)) := by
  obtain ⟨g, hg, -, hlip⟩ := TorusLipschitz.exists_lipschitz_representative u
  refine ⟨fun y => g (torusQuotient d y), ?_, hlip, ?_⟩
  · intro k y
    exact congrArg g (torusQuotient_integer d y k)
  · filter_upwards [hg] with x hx
    simpa only [quotient_section] using hx.symm

end

end AnalysisBase.Sobolev
