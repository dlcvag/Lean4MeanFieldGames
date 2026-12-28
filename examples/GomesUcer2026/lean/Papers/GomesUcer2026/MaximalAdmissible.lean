/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongBVAdmissible
import Papers.GomesUcer2026.MaximalDeviation
import Papers.GomesUcer2026.MintyBounds
import Papers.GomesUcer2026.CrossShift
import Papers.GomesUcer2026.MaximalBounds
import AnalysisBase.BoundedVariation.CylinderBVGlueDecomp
import AnalysisBase.BoundedVariation.CylinderBVInteriorTraces

/-!
# The glued, translated value function is an admissible test value

`main.tex` 2985-3040 (the first half of the proof of `cross-estimate:mfgsolution`). For a solution
`(m, u)` with the four bounds and the fifth bound, `s ∈ (0,T)`, `y ∈ 𝕋ᵈ` and `K ≥ ‖u_T‖_∞`,

`υ(t,x) = u(t+s,x+y) - 2K` for `t < T - s`, `υ = -K` after,

is an `AdmissibleBV` test value of Lemma `lem:upsilon-improved` with `ℓ = 0`:

* the BV structure, the traces `u(s⁺,x+y) - 2K` and `-K` and the Lebesgue decomposition of the
  time measure come from `CylinderBVGlue.lean` and `CylinderBVGlueDecomp.lean`;
* `Dυ ∈ L^α` and the shift condition `(mDupsilon-shift-L1)` for `Dυ = Du(t+s,x+y)` (glued with `0`)
  follow from those of `Du`, because a shift of the glued gradient is a shift of `Du` by `(s+s',
  y+y')`, cut at `t < T - s - s'`;
* `u_t^s ≥ 0` gives the nonnegative singular part, and `b ≤ u_T ≤ K` gives the nonnegative atom
  `(K - b(x+y)) dx ⊗ δ_{T-s}` (the paper's `u(T,x) - 2K ≤ -K`);
* `-K ≤ u_T` is the choice of `K`;
* the HJB-upper condition (`upsilon-HJB-upper`) is `hjbUpper_glue`, from the fifth bound for `u`
  and Assumption `onH.remedy-bound`.

**Correction to the paper's use of Assumption 4.** `RemedyBound` holds for almost every `z` and
almost every `z'` (a product statement). The paper applies it to the pair `(z, z + (s,y))`, which
lies on a null set of pairs for a fixed `(s, y)`. `remedy_pointwise` repairs this: fixing one base
point `z₀` with `V(z₀) ≤ M₀` gives, on a conull set `G`, the bound for **all** pairs in `G × G`,
with the constant `C (2 + 2 M₀)`; then it applies at `(z, z + (s,y))` for a.e. `z`, for every
`(s,y)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGluing
open AnalysisBase.Sobolev.CylinderTranslation
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Aux

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D in
/-- **Assumption `onH.remedy-bound` for all pairs in a conull set** (see the module docstring):
there are `C' > 0` and a conull set `G` such that for all `z, z' ∈ G` and all `p`,
`|H(z,p,0) - H(z',p,0)| ≤ C' (|p|^{α(β-1)/β} + V(z) + V(z'))`. -/
theorem remedy_pointwise (hR : RemedyBound D) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ G : Set (Q d), (∀ᵐ z ∂cylinderMeasure d T, z ∈ G) ∧
      ∀ z ∈ G, ∀ z' ∈ G, ∀ p : E d,
        |D.H z p 0 - D.H z' p 0| ≤ C' * (‖p‖ ^ (α * (β - 1) / β) + D.V z + D.V z') := by
  obtain ⟨C, hC, hR⟩ := hR
  obtain ⟨M₀, hM₀, hS⟩ := exists_sublevel_pos D D.hT
  have hfreq : ∃ᵐ z ∂cylinderMeasure d T, D.V z ≤ M₀ := frequently_ae_iff.2 hS
  obtain ⟨z₀, hz₀M, hz₀⟩ := (hfreq.and_eventually hR).exists
  have hz₀' : ∀ᵐ z' ∂cylinderMeasure d T, ∀ p : E d,
      |D.H z₀ p 0 - D.H z' p 0| ≤ C * (‖p‖ ^ (α * (β - 1) / β) + D.V z₀ + D.V z') := hz₀
  refine ⟨C * (2 + 2 * M₀), by positivity, {z | (∀ p : E d, |D.H z₀ p 0 - D.H z p 0| ≤
    C * (‖p‖ ^ (α * (β - 1) / β) + D.V z₀ + D.V z)) ∧ 1 ≤ D.V z}, ?_, ?_⟩
  · filter_upwards [hz₀', D.potential_one] with z h1 h2
    exact ⟨h1, h2⟩
  · rintro z ⟨hz, hVz⟩ z' ⟨hz', hVz'⟩ p
    have a1 := hz p
    have a2 := hz' p
    rw [abs_sub_comm] at a1
    set P : ℝ := ‖p‖ ^ (α * (β - 1) / β) with hP
    have hP0 : 0 ≤ P := Real.rpow_nonneg (norm_nonneg _) _
    have hM0 : 0 ≤ M₀ := by linarith
    have hsplit : D.H z p 0 - D.H z' p 0 = (D.H z p 0 - D.H z₀ p 0) +
        (D.H z₀ p 0 - D.H z' p 0) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have k1 : 2 * M₀ ≤ 2 * M₀ * D.V z := by nlinarith
    have k2 : 2 * P + D.V z + D.V z' + 2 * M₀ ≤ (2 + 2 * M₀) * (P + D.V z + D.V z') := by
      nlinarith [mul_nonneg hM0 hP0, mul_le_mul_of_nonneg_left hVz hM0,
        mul_le_mul_of_nonneg_left hVz' hM0]
    have : C * (P + D.V z₀ + D.V z) + C * (P + D.V z₀ + D.V z') ≤
        C * (2 + 2 * M₀) * (P + D.V z + D.V z') := by
      have h3 : (P + D.V z₀ + D.V z) + (P + D.V z₀ + D.V z') ≤
          (2 + 2 * M₀) * (P + D.V z + D.V z') := by linarith
      nlinarith
    linarith

include D in
/-- `‖g‖^{α(β-1)/β} ∈ L^{β'}` for `g ∈ L^α` on any finite measure. -/
theorem memLp_normPow_grad {μ : Measure (Q d)} {g' : Q d → E d}
    (hg : MemLp g' (ENNReal.ofReal α) μ) :
    MemLp (fun z => ‖g' z‖ ^ (α * (β - 1) / β)) (ENNReal.ofReal (bp β)) μ := by
  have hβ1 := D.hβ
  have hα1 := D.hα
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hs0 : 0 < α * (β - 1) / β := by positivity
  have h := hg.norm.norm_rpow_div (ENNReal.ofReal (α * (β - 1) / β))
  rw [ENNReal.toReal_ofReal hs0.le, ← ENNReal.ofReal_div_of_pos hs0] at h
  have e : α / (α * (β - 1) / β) = bp β := by rw [bp]; field_simp
  rw [e] at h
  simpa only [norm_norm] using h

/-- The glued gradient is in the same `L^p` space. -/
theorem memLp_glueGrad {s : ℝ} (hs : 0 ≤ s) {p : ℝ≥0∞} {g' : Q d → E d}
    (hg : MemLp g' p (cylinderMeasure d T)) : MemLp (glueGrad T s g') p (cylinderMeasure d T) := by
  have e : glueGrad T s g' = {z : Q d | z.1 < T - s}.indicator (fun z => g' (z.1 + s, z.2)) := by
    funext z; simp [glueGrad, Set.indicator]
  rw [e, memLp_indicator_iff_restrict (measurableSet_lt_sub T s).nullMeasurableSet,
    cylinderMeasure_sub_eq hs]
  exact (hg.mono_measure cylinderTail_le).comp_measurePreserving
    (measurePreserving_timeShift hs)

end Aux

section Shift

variable {d : ℕ} {T α : ℝ}

/-- A shift of the glued gradient is a shift of `Du` by `(s + s', y + y')`, cut at
`t < T - s - s'`. -/
theorem shiftBound_glue {m : Q d → ℝ} {gr : Q d → E d} (hα : 0 < α) {s : ℝ}
    (hs : s ∈ Ioo 0 T) (y : UnitAddTorus (Fin d)) (h : ShiftBound m gr α T) :
    ShiftBound m (glueGrad T s (fun z => gr (z.1, z.2 + y))) α T := by
  obtain ⟨C, hC0, hC⟩ := h
  refine ⟨C, hC0, fun s' hs' y' => ?_⟩
  have hs0 : 0 ≤ s := hs.1.le
  have hs'0 : 0 ≤ s' := hs'.1
  set Pf : Q d → ℝ := fun z => m z * ‖gr (z.1 + (s + s'), z.2 + (y + y'))‖ ^ α with hPf
  have hind : (fun z : Q d => m z * ‖glueGrad T s (fun z => gr (z.1, z.2 + y))
      (z.1 + s', z.2 + y')‖ ^ α) = {z : Q d | z.1 < T - (s + s')}.indicator Pf := by
    funext z
    by_cases hz : z.1 < T - (s + s')
    · have hz' : z.1 + s' < T - s := by linarith
      have e1 : z.1 + s' + s = z.1 + (s + s') := by ring
      have e2 : z.2 + y' + y = z.2 + (y + y') := by abel
      simp only [glueGrad, hz', ite_true, Set.indicator, mem_setOf_eq, hz, hPf, e1, e2]
    · have hz' : ¬ z.1 + s' < T - s := by intro h'; apply hz; linarith
      simp [glueGrad, hz', Set.indicator, hz, Real.zero_rpow hα.ne']
  rw [hind]
  have hm : MeasurableSet {z : Q d | z.1 < T - (s + s')} :=
    measurableSet_lt measurable_fst measurable_const
  by_cases hσ : s + s' ≤ T
  · have hcut : (cylinderMeasure d (T - s')).restrict {z : Q d | z.1 < T - (s + s')} =
        cylinderMeasure d (T - (s + s')) := by
      have := cylinderMeasure_sub_eq (d := d) (T := T - s') hs0
      rw [show T - s' - s = T - (s + s') by ring] at this
      exact this
    obtain ⟨i1, i2⟩ := hC (s + s') ⟨by linarith, hσ⟩ (y + y')
    refine ⟨(integrable_indicator_iff hm).2 ?_, ?_⟩
    · rw [IntegrableOn, hcut]; exact i1
    · rw [integral_indicator hm, hcut]; exact i2
  · have h0 : {z : Q d | z.1 < T - (s + s')}.indicator Pf =ᵐ[cylinderMeasure d (T - s')] 0 := by
      filter_upwards [ae_mem_Ioo_cyl d (T - s')] with z hz
      have : ¬ z.1 < T - (s + s') := by intro h'; linarith [hz.1, not_le.1 hσ]
      simp [Set.indicator, this]
    refine ⟨(integrable_zero _ _ _).congr h0.symm, ?_⟩
    rw [integral_congr_ae h0]
    simpa using hC0

end Shift

section HJB

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

theorem max_add_le_max_add_abs (x e : ℝ) : max (x + e) 0 ≤ max x 0 + |e| := by
  refine max_le ?_ (by positivity)
  have := le_max_left x 0
  have := le_abs_self e
  linarith

include D in
/-- **`upsilon-HJB-upper`** (`main.tex` 3005-3010) for the glued, translated function with
`ℓ = 0`. -/
theorem hjbUpper_glue (hsol : IsMFGSolutionCyl D m u gr τ a bT)
    (hgr : MemLp gr (ENNReal.ofReal α) (cylinderMeasure d T))
    (h5 : FifthBound T β D.H gr τ) (hR : RemedyBound D) {s : ℝ} (hs : s ∈ Ioo 0 T)
    (y : UnitAddTorus (Fin d)) (K : ℝ) :
    ∃ ℓ : Q d → E d, MemLp ℓ ⊤ (cylinderMeasure d T) ∧
      MemLp (fun z => max (-((glueMeasure T s K (τ.map (fun z : Q d => (z.1, z.2 + -y)))
        (fun x => bT (x + y))).rnDeriv (cylinderMeasure d T) z) +
          D.H z (glueGrad T s (fun z => gr (z.1, z.2 + y)) z + ℓ z) 0) 0)
        (ENNReal.ofReal (bp β)) (cylinderMeasure d T) := by
  have hβ := D.hβ
  have hs0 : 0 ≤ s := hs.1.le
  obtain ⟨C', hC', G, hG, hGpair⟩ := remedy_pointwise D hR
  have hτ := hsol.value_bv.2.2.2.1
  refine ⟨fun _ => 0, memLp_const 0, ?_⟩
  set μ := cylinderMeasure d T with hμ
  have hmax : MemLp (fun z => max (-(τ.rnDeriv μ z) + D.H z (gr z) 0) 0)
      (ENNReal.ofReal (bp β)) μ := (acPart_of_fifthBound hβ h5).2
  have hN := memLp_normPow_grad D hgr
  have sp : ∀ {f : Q d → ℝ}, MemLp f (ENNReal.ofReal (bp β)) μ →
      MemLp (fun z => f (z.1, z.2 + y)) (ENNReal.ofReal (bp β)) μ := fun hf =>
    hf.comp_measurePreserving (measurePreserving_spaceShift T y)
  set Gd : Q d → ℝ := fun z =>
    shiftExtend T s (fun q => max (-(τ.rnDeriv μ (q.1, q.2 + y)) +
      D.H (q.1, q.2 + y) (gr (q.1, q.2 + y)) 0) 0) z +
    C' * (shiftExtend T s (fun q => ‖gr (q.1, q.2 + y)‖ ^ (α * (β - 1) / β)) z + D.V z +
      shiftExtend T s (fun q => D.V (q.1, q.2 + y)) z) + D.C * D.V z with hGd
  have hGd2 : MemLp (fun z => shiftExtend T s (fun q => ‖gr (q.1, q.2 + y)‖ ^ (α * (β - 1) / β)) z
      + D.V z + shiftExtend T s (fun q => D.V (q.1, q.2 + y)) z) (ENNReal.ofReal (bp β)) μ :=
    ((memLp_shiftExtend hs0 (sp hN)).add D.potential).add (memLp_shiftExtend hs0 (sp D.potential))
  have hGdmem : MemLp Gd (ENNReal.ofReal (bp β)) μ :=
    ((memLp_shiftExtend hs0 (sp hmax)).add (hGd2.const_mul C')).add (D.potential.const_mul D.C)
  have hn := glue_translate_rnDeriv (K := K) (τ := τ) hs0 hτ y (fun x => bT (x + y))
  have hshiftG : ∀ᵐ z ∂μ, z.1 < T - s → (z.1 + s, z.2 + y) ∈ G := by
    have := ae_shifted' (T := T) hs0 y hG
    rw [← cylinderMeasure_sub_eq hs0] at this
    exact (ae_restrict_iff' (measurableSet_lt_sub T s)).1 this
  have hgυ : MemLp (glueGrad T s (fun z => gr (z.1, z.2 + y))) (ENNReal.ofReal α) μ :=
    memLp_glueGrad hs0 (hgr.comp_measurePreserving (measurePreserving_spaceShift T y))
  have hmeas : AEStronglyMeasurable (fun z => max (-((glueMeasure T s K
      (τ.map (fun z : Q d => (z.1, z.2 + -y))) (fun x => bT (x + y))).rnDeriv μ z) +
        D.H z (glueGrad T s (fun z => gr (z.1, z.2 + y)) z + (fun _ => (0 : E d)) z) 0) 0) μ := by
    refine (continuous_id.max continuous_const).comp_aestronglyMeasurable ?_
    refine (SignedMeasure.measurable_rnDeriv _ _).neg.aestronglyMeasurable.add ?_
    have := aesm_H_comp D (p := fun z => glueGrad T s (fun z => gr (z.1, z.2 + y)) z + 0)
      (m := fun _ => (0 : ℝ≥0)) (by simpa using hgυ.aestronglyMeasurable) aestronglyMeasurable_const
    exact this
  refine hGdmem.mono' hmeas ?_
  filter_upwards [hn, hG, D.potential_one, D.growth, hshiftG] with z hnz hzG hV1 hgrow hwG
  have hV0 : 0 ≤ D.V z := by linarith
  have hnn : ∀ (f : Q d → ℝ), (∀ q, 0 ≤ f q) → 0 ≤ shiftExtend T s f z := fun f hf => by
    unfold shiftExtend; split_ifs <;> [exact hf _; exact le_rfl]
  by_cases hz : z.1 < T - s
  · have hn' : (glueMeasure T s K (τ.map (fun z : Q d => (z.1, z.2 + -y)))
        (fun x => bT (x + y))).rnDeriv μ z = τ.rnDeriv μ (z.1 + s, z.2 + y) := by
      rw [hnz]; simp [shiftExtend, hz]; rfl
    have hgz : glueGrad T s (fun z => gr (z.1, z.2 + y)) z = gr (z.1 + s, z.2 + y) := by
      simp [glueGrad, hz]
    have hw := hGpair z hzG _ (hwG hz) (gr (z.1 + s, z.2 + y))
    have e : -(τ.rnDeriv μ (z.1 + s, z.2 + y)) + D.H z (gr (z.1 + s, z.2 + y)) 0 =
        (-(τ.rnDeriv μ (z.1 + s, z.2 + y)) + D.H (z.1 + s, z.2 + y)
          (gr (z.1 + s, z.2 + y)) 0) +
        (D.H z (gr (z.1 + s, z.2 + y)) 0 - D.H (z.1 + s, z.2 + y)
          (gr (z.1 + s, z.2 + y)) 0) := by ring
    simp only [add_zero, hn', hgz]
    rw [Real.norm_of_nonneg (le_max_right _ _), e]
    refine (max_add_le_max_add_abs _ _).trans ?_
    have hG0 : 0 ≤ D.C * D.V z := mul_nonneg D.hC.le hV0
    simp only [hGd, shiftExtend, hz, ite_true]
    linarith [hw, hG0]
  · have hn' : (glueMeasure T s K (τ.map (fun z : Q d => (z.1, z.2 + -y)))
        (fun x => bT (x + y))).rnDeriv μ z = 0 := by
      rw [hnz]; simp [shiftExtend, hz]
    have hgz : glueGrad T s (fun z => gr (z.1, z.2 + y)) z = 0 := by simp [glueGrad, hz]
    simp only [add_zero, hn', hgz, neg_zero, zero_add]
    have h1 := (hgrow 0 0).1
    rw [zero_rpow_coe hβ, neg_zero, zero_div, zero_add] at h1
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have hC' := D.hC
    simp only [hGd, shiftExtend, hz, ite_false]
    refine max_le ?_ (by positivity)
    nlinarith [mul_nonneg hC'.le hV0]

end HJB

section Main

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m u : Q d → ℝ} {gr : Q d → E d} {τ : SignedMeasure (Q d)}
  {a bT : UnitAddTorus (Fin d) → ℝ}

/-- A time measure with nonnegative singular part has nonnegative mass on a time slab
`{s} × B`: the slab is a null set for the cylinder measure. -/
theorem moment_slab_nonneg (hsing : ∀ A : Set (Q d), MeasurableSet A →
      0 ≤ τ.singularPart (cylinderMeasure d T) A) (s : ℝ)
    {B : Set (UnitAddTorus (Fin d))} (hB : MeasurableSet B) : 0 ≤ moment τ {s} B := by
  unfold moment
  set A0 : Set (Q d) := Prod.fst ⁻¹' {s} ∩ Prod.snd ⁻¹' B with hA0
  have hA0m : MeasurableSet A0 :=
    (measurable_fst (measurableSet_singleton s)).inter (measurable_snd hB)
  have hnull : cylinderMeasure d T A0 = 0 :=
    measure_mono_null (fun z hz => hz.1) (cylinderMeasure_setOf_fst_eq d T s)
  have h := congrArg (fun v : SignedMeasure (Q d) => v A0)
    (SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := τ) (μ := cylinderMeasure d T))
  simp only [add_apply] at h
  rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv τ _) hA0m,
    Measure.restrict_eq_zero.2 hnull, integral_zero_measure, add_zero] at h
  rw [← h]
  exact hsing A0 hA0m

/-- The left averaged trace is below the right one if `u_t^s ≥ 0`. -/
theorem leftTrace_le_rightTrace (hsing : ∀ A : Set (Q d), MeasurableSet A →
      0 ≤ τ.singularPart (cylinderMeasure d T) A) (s : ℝ)
    {uL uR : UnitAddTorus (Fin d) → ℝ} (huL : Integrable uL (torusMeasure d))
    (huR : Integrable uR (torusMeasure d))
    (hjump : ∀ B : Set (UnitAddTorus (Fin d)), MeasurableSet B →
      ∫ x in B, (uR x - uL x) ∂torusMeasure d = moment τ {s} B) :
    ∀ᵐ x ∂torusMeasure d, uL x ≤ uR x := by
  have : 0 ≤ᵐ[torusMeasure d] fun x => uR x - uL x :=
    ae_nonneg_of_forall_setIntegral_nonneg (huR.sub huL) fun B hB _ => by
      rw [hjump B hB]; exact moment_slab_nonneg hsing s hB
  filter_upwards [this] with x hx
  exact sub_nonneg.1 hx

include D in
/-- **The glued, translated value function is admissible** (`main.tex` 2985-3040), for
`K ≥ ‖u_T‖_∞` and `s ∈ (0,T)`; together with the averaged traces `uL ≤ uR` of `u` at `s` (the
paper's `u(s⁻,·)` and `u(s⁺,·)`), the right one being the initial trace of `υ` up to the
translation and the constant `-2K`. -/
theorem admissible_glue (hsol : IsMFGSolutionCyl D m u gr τ a bT)
    (h4 : FourBounds T α β m gr τ) (h5 : FifthBound T β D.H gr τ) (hR : RemedyBound D)
    {K : ℝ} (hK : ∀ x, |terminalValue D x| ≤ K) {s : ℝ} (hs : s ∈ Ioo 0 T)
    (y : UnitAddTorus (Fin d)) :
    ∃ uL uR : UnitAddTorus (Fin d) → ℝ, Integrable uL (torusMeasure d) ∧
      Integrable uR (torusMeasure d) ∧
      Tendsto (fun r : ℝ => r⁻¹ *
        ∫ t in Ioo (s - r) s, ∫ x, |u (t, x) - uL x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0) ∧
      (∀ᵐ x ∂torusMeasure d, uL x ≤ uR x) ∧
      AdmissibleBV D m (glueFun T s K (fun z => u (z.1, z.2 + y)))
        (glueGrad T s (fun z => gr (z.1, z.2 + y)))
        (glueMeasure T s K (τ.map (fun z : Q d => (z.1, z.2 + -y))) (fun x => bT (x + y)))
        (fun x => uR (x + y) - 2 * K) (fun _ => -K) := by
  have hBV := hsol.value_bv
  obtain ⟨hT, hu, hg, hτ, htime, hsp⟩ := hBV
  obtain ⟨uL, uR, huL, huR, hLav, hRav, -, hjump, -⟩ :=
    exists_interior_traces hT hu hτ htime hsol.traces hs
  have hs0 : 0 ≤ s := hs.1.le
  have hmpa := measurePreserving_add_right (torusMeasure d) y
  refine ⟨uL, uR, huL, huR, hLav,
    leftTrace_le_rightTrace hsol.hj_singular_nonneg s huL huR hjump, ?_⟩
  obtain ⟨hbv, htr⟩ := glue_translate hsol.value_bv hsol.traces hs y K huR hRav
  refine ⟨hbv, htr, memLp_glueGrad hs0 (h4.2.1.comp_measurePreserving
      (measurePreserving_spaceShift T y)), fun A hA => ?_, ?_, ?_, ?_⟩
  · exact glue_translate_singularPart_nonneg hs0 hτ y
      (hmpa.integrable_comp_of_integrable hsol.traces.2.2.2.1)
      ((hmpa.quasiMeasurePreserving.ae hsol.terminal_le).mono fun x hx =>
        hx.trans ((le_abs_self _).trans (hK _)))
      hsol.hj_singular_nonneg hA
  · exact Eventually.of_forall fun x => (abs_le.1 (hK x)).1
  · exact hjbUpper_glue D hsol h4.2.1 h5 hR hs y K
  · exact shiftBound_glue (by linarith [D.hα]) hs y h4.2.2.2

end Main

end

end Papers.GomesUcer2026
