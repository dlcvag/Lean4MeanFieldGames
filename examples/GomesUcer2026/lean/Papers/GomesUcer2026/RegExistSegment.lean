/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.RegExistMonotone

/-!
# Regularized existence, step 4: continuity of the three integrals along a segment

Gomes and Üçer, hemicontinuity part of the proof of the proposition before `defAepsi` (`main.tex`
1499–1505) and of `prop:regularized-solutions` (1548): along `(μ_λ, υ_λ) = (1-λ)(μ̄, ῡ) + λ(μ, υ)`
every integrand of `⟨A_ε[μ_λ, υ_λ], (η, ν)⟩` is continuous in `λ` for a.e. `(t, x)` (continuity of
`H`, `D_pH` in `(p, m)` and of the power maps), and the growth bounds with
`|Dυ_λ| ≤ |Dῡ| + |Dυ|`, `μ_λ ≤ μ̄ + μ` give a fixed integrable majorant; Lebesgue's dominated
convergence theorem then gives continuity of each integral on `[0, 1]`.

The statements below are for arbitrary representatives `p₀, p₁` (gradients), `a₀, a₁` (time
derivatives), `m₀, m₁` (densities) in the right Lebesgue spaces, so that they apply to explicit
a.e. representatives of the segment (`RegExistHemi.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Pointwise

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- Growth of `H` along arbitrary real densities, with room `‖p‖ ≤ P`, `|m| ≤ M`. -/
theorem H_bound_of_le : ∃ C' : ℝ, 0 < C' ∧ ∀ᵐ z ∂cylinderMeasure d T,
    ∀ (p : E d) (m P M : ℝ), ‖p‖ ≤ P → |m| ≤ M →
      |D.H z p (Real.toNNReal m)| ≤ C' * (P ^ α + M ^ (β - 1) + |D.V z|) := by
  obtain ⟨C', hC', hH⟩ := H_abs_le D
  refine ⟨C', hC', ?_⟩
  filter_upwards [hH] with z hz p m P M hp hm
  refine (hz p (Real.toNNReal m)).trans ?_
  have h0 : 0 ≤ ‖p‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have h1 : ‖p‖ ^ α ≤ P ^ α := Real.rpow_le_rpow (norm_nonneg _) hp (by linarith [D.hα])
  have h2 : ((Real.toNNReal m : ℝ≥0) : ℝ) ^ (β - 1) ≤ M ^ (β - 1) :=
    Real.rpow_le_rpow (NNReal.coe_nonneg _) ((coe_toNNReal_le_abs D m).trans hm)
      (by linarith [D.hβ])
  have h3 : D.V z ≤ |D.V z| := le_abs_self _
  exact mul_le_mul_of_nonneg_left (by linarith) hC'.le

/-- Growth of `D_pH` along arbitrary real densities, with room `‖p‖ ≤ P`, `|m| ≤ M`. -/
theorem G_bound_of_le : ∀ᵐ z ∂cylinderMeasure d T,
    ∀ (p : E d) (m P M : ℝ), ‖p‖ ≤ P → |m| ≤ M →
      ‖D.G z p (Real.toNNReal m)‖ ≤
        D.C * (P ^ (α - 1) + M ^ ((α - 1) / α * (β - 1)) + |D.V z| ^ ((α - 1) / α)) := by
  have hα := D.hα
  have hα0 : 0 < α := by linarith
  have hθ : 0 ≤ (α - 1) / α * (β - 1) :=
    mul_nonneg (div_nonneg (by linarith) hα0.le) (by linarith [D.hβ])
  have hθ' : 0 ≤ (α - 1) / α := div_nonneg (by linarith) hα0.le
  filter_upwards [D.growth, D.potential_one] with z hz hV1 p m P M hp hm
  refine (hz p (Real.toNNReal m)).2.1.trans ?_
  have h1 : ‖p‖ ^ (α - 1) ≤ P ^ (α - 1) :=
    Real.rpow_le_rpow (norm_nonneg _) hp (by linarith)
  have h2 : ((Real.toNNReal m : ℝ≥0) : ℝ) ^ ((α - 1) / α * (β - 1)) ≤
      M ^ ((α - 1) / α * (β - 1)) :=
    Real.rpow_le_rpow (NNReal.coe_nonneg _) ((coe_toNNReal_le_abs D m).trans hm) hθ
  have h3 : D.V z ^ ((α - 1) / α) ≤ |D.V z| ^ ((α - 1) / α) :=
    Real.rpow_le_rpow (by linarith) (le_abs_self _) hθ'
  exact mul_le_mul_of_nonneg_left (by linarith) D.hC.le

end Pointwise

section SegmentBounds

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem seg_norm_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p₀ p₁ : E') :
    ‖(1 - t) • p₀ + t • p₁‖ ≤ ‖p₀‖ + ‖p₁‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
    Real.norm_of_nonneg ht.1]
  nlinarith [norm_nonneg p₀, norm_nonneg p₁, ht.1, ht.2]

theorem seg_abs_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a₀ a₁ : ℝ) :
    |(1 - t) * a₀ + t * a₁| ≤ |a₀| + |a₁| := by
  have := seg_norm_le ht a₀ a₁
  simpa [Real.norm_eq_abs, smul_eq_mul] using this

end SegmentBounds

section Dominated

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem memLp_abs_add {r : ℝ≥0∞} {f₀ f₁ : Q d → ℝ}
    (h₀ : MemLp f₀ r (cylinderMeasure d T)) (h₁ : MemLp f₁ r (cylinderMeasure d T)) :
    MemLp (fun z => |f₀ z| + |f₁ z|) r (cylinderMeasure d T) := by
  simpa only [Real.norm_eq_abs, Pi.add_def] using h₀.norm.add h₁.norm

theorem memLp_norm_add {r : ℝ≥0∞} {p₀ p₁ : Q d → E d}
    (h₀ : MemLp p₀ r (cylinderMeasure d T)) (h₁ : MemLp p₁ r (cylinderMeasure d T)) :
    MemLp (fun z => ‖p₀ z‖ + ‖p₁ z‖) r (cylinderMeasure d T) := by
  simpa only [Pi.add_def] using h₀.norm.add h₁.norm

/-- The first integral `∫ (υ_t - H(Dυ, μ)) η` is continuous along a segment (`main.tex` 1499–1505).
-/
theorem continuousOn_hj_segment {p₀ p₁ : Q d → E d} {a₀ a₁ m₀ m₁ η : Q d → ℝ}
    (hp₀ : MemLp p₀ (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (hp₁ : MemLp p₁ (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (ha₀ : MemLp a₀ (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (hm₀ : MemLp m₀ (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm₁ : MemLp m₁ (ENNReal.ofReal β) (cylinderMeasure d T))
    (hη : MemLp η (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ContinuousOn (fun t : ℝ => ∫ z, (((1 - t) * a₀ z + t * a₁ z) -
      D.H z ((1 - t) • p₀ z + t • p₁ z) (Real.toNNReal ((1 - t) * m₀ z + t * m₁ z))) * η z
      ∂cylinderMeasure d T) (Icc 0 1) := by
  obtain ⟨C', hC', hH⟩ := H_bound_of_le D
  have hα := D.hα
  have hβ := D.hβ
  set μ := cylinderMeasure d T with hμ
  have hmaj : Integrable (fun z => ((‖p₀ z‖ + ‖p₁ z‖) ^ α + (|m₀ z| + |m₁ z|) ^ (β - 1) +
      |D.V z|) * |η z|) μ := by
    have h := AnalysisBase.Lp.integrable_mfg_segment_majorant (a := α) (b := β) hα hβ
      hp₀ hp₁ hm₀ hm₁ D.potential hη (q := fun _ => (0 : ℝ)) (memLp_const 0)
    simpa using h
  have hatη : Integrable (fun z => (|a₀ z| + |a₁ z|) * |η z|) μ := by
    have := (holder_bp hβ).symm
    exact (((memLp_abs_add D ha₀ ha₁).mono_exponent
      (ENNReal.ofReal_le_ofReal (bp_le_gamma D)))).integrable_mul hη.norm
  refine continuousOn_of_dominated (μ := μ) (F := fun t z => (((1 - t) * a₀ z + t * a₁ z) -
      D.H z ((1 - t) • p₀ z + t • p₁ z) (Real.toNNReal ((1 - t) * m₀ z + t * m₁ z))) * η z)
    (s := Icc 0 1)
    (bound := fun z => (|a₀ z| + |a₁ z|) * |η z| + C' * (((‖p₀ z‖ + ‖p₁ z‖) ^ α +
      (|m₀ z| + |m₁ z|) ^ (β - 1) + |D.V z|) * |η z|)) ?_ ?_ (hatη.add (hmaj.const_mul C')) ?_
  · intro t ht
    have hpt : AEStronglyMeasurable (fun z => (1 - t) • p₀ z + t • p₁ z) μ :=
      (hp₀.aestronglyMeasurable.const_smul (1 - t)).add (hp₁.aestronglyMeasurable.const_smul t)
    have hmt : AEStronglyMeasurable (fun z => (1 - t) * m₀ z + t * m₁ z) μ :=
      (hm₀.aestronglyMeasurable.const_mul (1 - t)).add (hm₁.aestronglyMeasurable.const_mul t)
    have hat : AEStronglyMeasurable (fun z => (1 - t) * a₀ z + t * a₁ z) μ :=
      (ha₀.aestronglyMeasurable.const_mul (1 - t)).add (ha₁.aestronglyMeasurable.const_mul t)
    exact (hat.sub (aesm_H_comp D hpt
      (continuous_real_toNNReal.comp_aestronglyMeasurable hmt))).mul hη.aestronglyMeasurable
  · intro t ht
    filter_upwards [hH] with z hz
    have h := hz _ _ _ _ (seg_norm_le ht (p₀ z) (p₁ z)) (seg_abs_le ht (m₀ z) (m₁ z))
    have ha := seg_abs_le ht (a₀ z) (a₁ z)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_sub ((1 - t) * a₀ z + t * a₁ z)
      (D.H z ((1 - t) • p₀ z + t • p₁ z) (Real.toNNReal ((1 - t) * m₀ z + t * m₁ z)))
    have h2 := mul_le_mul_of_nonneg_right (h1.trans (add_le_add ha h)) (abs_nonneg (η z))
    refine h2.trans (le_of_eq ?_)
    ring
  · filter_upwards [D.continuous_HG] with z hz
    have hc : Continuous (fun t : ℝ => ((1 - t) • p₀ z + t • p₁ z,
        Real.toNNReal ((1 - t) * m₀ z + t * m₁ z))) :=
      ((continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const)).prodMk
        (continuous_real_toNNReal.comp (((continuous_const.sub continuous_id).mul
          continuous_const).add (continuous_id.mul continuous_const)))
    have := hz.1.comp hc
    exact ((((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).sub this).mul continuous_const |>.continuousOn

/-- The second integral `∫ μ (-ν_t + D_pH(Dυ, μ) · Dν)` is continuous along a segment
(`main.tex` 1499–1505). -/
theorem continuousOn_transport_segment {p₀ p₁ : Q d → E d} {m₀ m₁ s : Q d → ℝ} {q : Q d → E d}
    (hp₀ : MemLp p₀ (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (hp₁ : MemLp p₁ (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (hm₀ : MemLp m₀ (ENNReal.ofReal β) (cylinderMeasure d T))
    (hm₁ : MemLp m₁ (ENNReal.ofReal β) (cylinderMeasure d T))
    (hs : MemLp s (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (hq : MemLp q (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T)) :
    ContinuousOn (fun t : ℝ => ∫ z, ((1 - t) * m₀ z + t * m₁ z) *
      (-(s z) + inner ℝ (D.G z ((1 - t) • p₀ z + t • p₁ z)
        (Real.toNNReal ((1 - t) * m₀ z + t * m₁ z))) (q z)) ∂cylinderMeasure d T) (Icc 0 1) := by
  have hα := D.hα
  have hβ := D.hβ
  set μ := cylinderMeasure d T with hμ
  have hmaj : Integrable (fun z => (|m₀ z| + |m₁ z|) *
      ((‖p₀ z‖ + ‖p₁ z‖) ^ (α - 1) + (|m₀ z| + |m₁ z|) ^ ((α - 1) / α * (β - 1)) +
        |D.V z| ^ ((α - 1) / α)) * ‖q z‖) μ := by
    have h := AnalysisBase.Lp.integrable_mfg_segment_majorant (a := α) (b := β) hα hβ
      hp₀ hp₁ hm₀ hm₁ D.potential (η := fun _ => (0 : ℝ)) (memLp_const 0) hq
    simpa using h
  have hms : Integrable (fun z => (|m₀ z| + |m₁ z|) * |s z|) μ := by
    have := holder_bp hβ
    exact (memLp_abs_add D hm₀ hm₁).integrable_mul
      (hs.norm.mono_exponent (ENNReal.ofReal_le_ofReal (bp_le_gamma D)))
  have hG := G_bound_of_le D
  refine continuousOn_of_dominated (μ := μ) (F := fun t z => ((1 - t) * m₀ z + t * m₁ z) *
      (-(s z) + inner ℝ (D.G z ((1 - t) • p₀ z + t • p₁ z)
        (Real.toNNReal ((1 - t) * m₀ z + t * m₁ z))) (q z))) (s := Icc 0 1)
    (bound := fun z => (|m₀ z| + |m₁ z|) * |s z| + D.C * ((|m₀ z| + |m₁ z|) *
      ((‖p₀ z‖ + ‖p₁ z‖) ^ (α - 1) + (|m₀ z| + |m₁ z|) ^ ((α - 1) / α * (β - 1)) +
        |D.V z| ^ ((α - 1) / α)) * ‖q z‖)) ?_ ?_ (hms.add (hmaj.const_mul D.C)) ?_
  · intro t ht
    have hpt : AEStronglyMeasurable (fun z => (1 - t) • p₀ z + t • p₁ z) μ :=
      (hp₀.aestronglyMeasurable.const_smul (1 - t)).add (hp₁.aestronglyMeasurable.const_smul t)
    have hmt : AEStronglyMeasurable (fun z => (1 - t) * m₀ z + t * m₁ z) μ :=
      (hm₀.aestronglyMeasurable.const_mul (1 - t)).add (hm₁.aestronglyMeasurable.const_mul t)
    exact hmt.mul (hs.aestronglyMeasurable.neg.add ((aesm_G_comp D hpt
      (continuous_real_toNNReal.comp_aestronglyMeasurable hmt)).inner hq.aestronglyMeasurable))
  · intro t ht
    filter_upwards [hG] with z hz
    have hGz := hz _ _ _ _ (seg_norm_le ht (p₀ z) (p₁ z)) (seg_abs_le ht (m₀ z) (m₁ z))
    have hmz := seg_abs_le ht (m₀ z) (m₁ z)
    set Gv := D.G z ((1 - t) • p₀ z + t • p₁ z) (Real.toNNReal ((1 - t) * m₀ z + t * m₁ z))
    set S := (‖p₀ z‖ + ‖p₁ z‖) ^ (α - 1) + (|m₀ z| + |m₁ z|) ^ ((α - 1) / α * (β - 1)) +
      |D.V z| ^ ((α - 1) / α) with hS
    have hS0 : 0 ≤ S := by rw [hS]; positivity
    have hCS : 0 ≤ D.C * S * ‖q z‖ := mul_nonneg (mul_nonneg D.hC.le hS0) (norm_nonneg _)
    have hin : |inner ℝ Gv (q z)| ≤ D.C * S * ‖q z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hGz (norm_nonneg _))
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |-(s z) + inner ℝ Gv (q z)| ≤ |s z| + D.C * S * ‖q z‖ :=
      (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ((1 - t) * m₀ z + t * m₁ z))
    have h4 : |(1 - t) * m₀ z + t * m₁ z| * (|s z| + D.C * S * ‖q z‖) ≤
        (|m₀ z| + |m₁ z|) * (|s z| + D.C * S * ‖q z‖) :=
      mul_le_mul_of_nonneg_right hmz (add_nonneg (abs_nonneg _) hCS)
    refine (h3.trans h4).trans (le_of_eq ?_)
    ring
  · filter_upwards [D.continuous_HG] with z hz
    have hmc : Continuous (fun t : ℝ => (1 - t) * m₀ z + t * m₁ z) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hc : Continuous (fun t : ℝ => ((1 - t) • p₀ z + t • p₁ z,
        Real.toNNReal ((1 - t) * m₀ z + t * m₁ z))) :=
      ((continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const)).prodMk (continuous_real_toNNReal.comp hmc)
    have := hz.2.comp hc
    exact (hmc.mul ((continuous_const.neg).add (this.inner continuous_const))).continuousOn

/-- The `γ`-Laplacian integral `∫ |Dυ|^{γ-2} Dυ · Dν + |υ_t|^{γ-2} υ_t ν_t` is continuous along a
segment (`main.tex` 1548). -/
theorem continuousOn_regularizer_segment {p₀ p₁ : Q d → E d} {a₀ a₁ s : Q d → ℝ} {q : Q d → E d}
    (hp₀ : MemLp p₀ (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (hp₁ : MemLp p₁ (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (ha₀ : MemLp a₀ (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (hs : MemLp s (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T))
    (hq : MemLp q (ENNReal.ofReal (gamma α β)) (cylinderMeasure d T)) :
    ContinuousOn (fun t : ℝ => ∫ z,
      (inner ℝ (‖(1 - t) • p₀ z + t • p₁ z‖ ^ (gamma α β - 2) • ((1 - t) • p₀ z + t • p₁ z))
        (q z) + |(1 - t) * a₀ z + t * a₁ z| ^ (gamma α β - 2) * ((1 - t) * a₀ z + t * a₁ z) *
          s z) ∂cylinderMeasure d T) (Icc 0 1) := by
  have hγ := D.gamma_gt_one
  set μ := cylinderMeasure d T with hμ
  have hP : MemLp (fun z => ‖p₀ z‖ + ‖p₁ z‖) (ENNReal.ofReal (gamma α β)) μ :=
    memLp_norm_add D hp₀ hp₁
  have hA : MemLp (fun z => |a₀ z| + |a₁ z|) (ENNReal.ofReal (gamma α β)) μ :=
    memLp_abs_add D ha₀ ha₁
  have hPc := memLp_norm_rpow_conj hγ hP
  have hAc := memLp_norm_rpow_conj hγ hA
  have hI1 : Integrable (fun z => (‖p₀ z‖ + ‖p₁ z‖) ^ (gamma α β - 1) * ‖q z‖) μ := by
    have h := memLp_dx_conj_pair D (f := fun z => (‖p₀ z‖ + ‖p₁ z‖) ^ (gamma α β - 1))
      (w := fun z => ‖q z‖) (by
        refine hPc.ae_eq (Eventually.of_forall fun z => ?_)
        simp only [Real.norm_of_nonneg (add_nonneg (norm_nonneg (p₀ z)) (norm_nonneg (p₁ z)))])
      hq.norm
    exact h
  have hI2 : Integrable (fun z => (|a₀ z| + |a₁ z|) ^ (gamma α β - 1) * |s z|) μ := by
    have h := memLp_dx_conj_pair D (f := fun z => (|a₀ z| + |a₁ z|) ^ (gamma α β - 1))
      (w := fun z => |s z|) (by
        refine hAc.ae_eq (Eventually.of_forall fun z => ?_)
        simp only [Real.norm_of_nonneg (add_nonneg (abs_nonneg (a₀ z)) (abs_nonneg (a₁ z)))])
      (by simpa only [Real.norm_eq_abs] using hs.norm)
    exact h
  refine continuousOn_of_dominated (μ := μ) (F := fun t z =>
      (inner ℝ (‖(1 - t) • p₀ z + t • p₁ z‖ ^ (gamma α β - 2) • ((1 - t) • p₀ z + t • p₁ z))
        (q z) + |(1 - t) * a₀ z + t * a₁ z| ^ (gamma α β - 2) * ((1 - t) * a₀ z + t * a₁ z) *
          s z)) (s := Icc 0 1)
    (bound := fun z => (‖p₀ z‖ + ‖p₁ z‖) ^ (gamma α β - 1) * ‖q z‖ +
      (|a₀ z| + |a₁ z|) ^ (gamma α β - 1) * |s z|) ?_ ?_ (hI1.add hI2) ?_
  · intro t ht
    have hpt : AEStronglyMeasurable (fun z => (1 - t) • p₀ z + t • p₁ z) μ :=
      (hp₀.aestronglyMeasurable.const_smul (1 - t)).add (hp₁.aestronglyMeasurable.const_smul t)
    have hat : AEStronglyMeasurable (fun z => (1 - t) * a₀ z + t * a₁ z) μ :=
      (ha₀.aestronglyMeasurable.const_mul (1 - t)).add (ha₁.aestronglyMeasurable.const_mul t)
    refine AEStronglyMeasurable.add ?_ ?_
    · exact ((AnalysisBase.Convex.continuous_norm_rpow_smul hγ).comp_aestronglyMeasurable
        hpt).inner hq.aestronglyMeasurable
    · have hcr : Continuous (fun x : ℝ => |x| ^ (gamma α β - 2) * x) := by
        simpa only [Real.norm_eq_abs, smul_eq_mul] using
          AnalysisBase.Convex.continuous_norm_rpow_smul hγ (E := ℝ)
      exact (hcr.comp_aestronglyMeasurable hat).mul hs.aestronglyMeasurable
  · intro t ht
    refine Eventually.of_forall fun z => ?_
    have hp := seg_norm_le ht (p₀ z) (p₁ z)
    have ha := seg_abs_le ht (a₀ z) (a₁ z)
    have e1 := abs_inner_rpow_le hγ ((1 - t) • p₀ z + t • p₁ z) (q z)
    have e2 : |(|(1 - t) * a₀ z + t * a₁ z| ^ (gamma α β - 2) * ((1 - t) * a₀ z + t * a₁ z)) *
        s z| = |(1 - t) * a₀ z + t * a₁ z| ^ (gamma α β - 1) * |s z| := by
      rw [abs_mul, AnalysisBase.Monotone.abs_rpow_sub_two_mul hγ]
    have f1 : ‖(1 - t) • p₀ z + t • p₁ z‖ ^ (gamma α β - 1) * ‖q z‖ ≤
        (‖p₀ z‖ + ‖p₁ z‖) ^ (gamma α β - 1) * ‖q z‖ :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hp (by linarith))
        (norm_nonneg _)
    have f2 : |(1 - t) * a₀ z + t * a₁ z| ^ (gamma α β - 1) * |s z| ≤
        (|a₀ z| + |a₁ z|) ^ (gamma α β - 1) * |s z| :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) ha (by linarith))
        (abs_nonneg _)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    linarith
  · refine Eventually.of_forall fun z => ?_
    have hpc : Continuous (fun t : ℝ => (1 - t) • p₀ z + t • p₁ z) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hac : Continuous (fun t : ℝ => (1 - t) * a₀ z + t * a₁ z) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have c1 := (AnalysisBase.Convex.continuous_norm_rpow_smul hγ).comp hpc
    have c2 := (AnalysisBase.Convex.continuous_norm_rpow_smul hγ (E := ℝ)).comp hac
    simp only [Function.comp_def, Real.norm_eq_abs, smul_eq_mul] at c2
    exact ((c1.inner continuous_const).add (c2.mul continuous_const)).continuousOn

end Dominated

end

end Papers.GomesUcer2026
