/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceBasic

/-!
# Test functions that are smooth along the vertical and sheared by a Lipschitz graph

Let `a : E d → ℝ` be Lipschitz and `μ` a finite signed measure on `ℝ × E d` carried by the region
`aboveGraph a = {(s, y) | a y < s}`, and let `f` be integrable with `∂₁ f = μ` on the region in the
sense of smooth test functions (`TraceData`). A test function of the form
`Θ(s, y) = Φ(s, y) χ(s - a y)`, with `Φ`, `χ` smooth and `χ` zero near `0`, is not smooth, but it
is a uniform limit of the smooth functions `Φ(s, y) χ(s - aₖ y)` for smooth `aₖ → a`, and the
derivatives `∂₁` converge uniformly too. Hence the identity of `TraceData` holds for `Θ` with the
derivative `∂₁Φ χ(s - a y) + Φ χ'(s - a y)` (`TraceData.ibp_shear`). This is the pairing used for
the slices of Lemma 1.1 of Temam and Strang, *Functions of bounded deformation* (1980).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The region strictly above the graph of `a`, as a subset of `ℝ × E d`. -/
def aboveGraph (a : E d → ℝ) : Set (ℝ × E d) := {p | a p.2 < p.1}

theorem isOpen_aboveGraph {a : E d → ℝ} (ha : Continuous a) : IsOpen (aboveGraph a) :=
  isOpen_lt (ha.comp continuous_snd) continuous_fst

theorem measurableSet_aboveGraph {a : E d → ℝ} (ha : Continuous a) :
    MeasurableSet (aboveGraph a) :=
  (isOpen_aboveGraph ha).measurableSet

/-- **The hypotheses of the trace lemma in one chart.** `a` is Lipschitz, `f` is integrable on
`ℝ × E d`, zero on and below the graph and outside a ball, `μ` is a finite signed measure
carried by the region above the graph, and `∂₁ f = μ` on the region against smooth test
functions with compact support in the region: `∫ f ∂₁φ = - ∫ φ dμ`. -/
structure TraceData (a : E d → ℝ) (f : ℝ × E d → ℝ) (μ : SignedMeasure (ℝ × E d)) : Prop where
  lipschitz : ∃ C : ℝ≥0, LipschitzWith C a
  integrable : Integrable f
  zero_below : ∀ p : ℝ × E d, p.1 ≤ a p.2 → f p = 0
  bounded : ∃ M : ℝ, ∀ p : ℝ × E d, M < ‖p‖ → f p = 0
  carried : ∀ A, MeasurableSet A → Disjoint A (aboveGraph a) → μ A = 0
  ibp : ∀ φ : ℝ × E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ aboveGraph a →
    ∫ p, f p * fderiv ℝ φ p (1, 0) = - jordanIntegral μ φ

/-- The derivative along `(1, 0)` of `Φ(s, y) χ(s - G y)`. -/
theorem fderiv_shear_apply {Φ : ℝ × E d → ℝ} {G : E d → ℝ} {χ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hG : ContDiff ℝ ∞ G) (hχ : ContDiff ℝ ∞ χ) (p : ℝ × E d) :
    fderiv ℝ (fun q : ℝ × E d => Φ q * χ (q.1 - G q.2)) p (1, 0) =
      fderiv ℝ Φ p (1, 0) * χ (p.1 - G p.2) + Φ p * deriv χ (p.1 - G p.2) := by
  have hGd : DifferentiableAt ℝ G p.2 := (hG.differentiable (by simp)) _
  have hℓ : HasFDerivAt (fun q : ℝ × E d => q.1 - G q.2)
      ((ContinuousLinearMap.fst ℝ ℝ (E d)) -
        (fderiv ℝ G p.2).comp (ContinuousLinearMap.snd ℝ ℝ (E d))) p :=
    (hasFDerivAt_fst).sub (hGd.hasFDerivAt.comp p hasFDerivAt_snd)
  have hχd : HasDerivAt χ (deriv χ (p.1 - G p.2)) (p.1 - G p.2) :=
    ((hχ.differentiable (by simp)) _).hasDerivAt
  have h1 := hχd.comp_hasFDerivAt p hℓ
  have h2 : HasFDerivAt (fun q : ℝ × E d => Φ q * χ (q.1 - G q.2))
      (Φ p • deriv χ (p.1 - G p.2) • ((ContinuousLinearMap.fst ℝ ℝ (E d)) -
        (fderiv ℝ G p.2).comp (ContinuousLinearMap.snd ℝ ℝ (E d))) +
        χ (p.1 - G p.2) • fderiv ℝ Φ p) p :=
    ((hΦ.differentiable (by simp)) p).hasFDerivAt.mul h1
  rw [h2.fderiv]
  simp
  ring

/-! ### Fubini in the sheared coordinates -/

/-- Fubini in the coordinates `(a y + t, y)`: the slices of an integrable function. -/
theorem integral_eq_integral_slices (a : E d → ℝ) {F : ℝ × E d → ℝ} (hF : Integrable F) :
    ∫ p, F p = ∫ y, ∫ t, F (a y + t, y) := by
  rw [Measure.volume_eq_prod] at hF ⊢
  rw [integral_prod_symm _ hF]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact (integral_add_left_eq_self (fun s => F (s, y)) (a y)).symm

/-- The slices `t ↦ F (a y + t, y)` of an integrable function are integrable for almost every
`y`. -/
theorem ae_integrable_slices (a : E d → ℝ) {F : ℝ × E d → ℝ} (hF : Integrable F) :
    ∀ᵐ y, Integrable (fun t => F (a y + t, y)) := by
  rw [Measure.volume_eq_prod] at hF
  filter_upwards [hF.prod_left_ae] with y hy
  exact (measurePreserving_add_left (volume : Measure ℝ) (a y)).integrable_comp_of_integrable hy

/-- The integral over the slices of an integrable function is integrable. -/
theorem integrable_integral_slices (a : E d → ℝ) {F : ℝ × E d → ℝ} (hF : Integrable F) :
    Integrable (fun y => ∫ t, F (a y + t, y)) := by
  have h := hF
  rw [Measure.volume_eq_prod] at h
  have h2 : Integrable (fun z : E d × ℝ => F z.swap) (volume.prod volume) := h.swap
  have := h2.integral_prod_left
  refine this.congr (Eventually.of_forall fun y => ?_)
  simpa using (integral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun s => F (s, y)) (a y)).symm

/-! ### Extension of the identity to sheared test functions -/

/-- Dominated convergence for the pairing with a signed measure. -/
theorem tendsto_jordanIntegral {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α)
    {ζ : ℕ → α → ℝ} {ζ₀ : α → ℝ} {B : ℝ} (hm : ∀ k, Measurable (ζ k))
    (hB : ∀ k x, |ζ k x| ≤ B) (hlim : ∀ x, Tendsto (fun k => ζ k x) atTop (𝓝 (ζ₀ x))) :
    Tendsto (fun k => jordanIntegral μ (ζ k)) atTop (𝓝 (jordanIntegral μ ζ₀)) := by
  have key : ∀ ν : Measure α, IsFiniteMeasure ν →
      Tendsto (fun k => ∫ x, ζ k x ∂ν) atTop (𝓝 (∫ x, ζ₀ x ∂ν)) := by
    intro ν _
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun k => (hm k).aestronglyMeasurable) (integrable_const B)
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ hlim)
    simpa [Real.norm_eq_abs] using hB k x
  exact (key _ inferInstance).sub (key _ inferInstance)

/-- **The identity for sheared test functions.** Let `Φ` and `χ` be smooth and bounded, with
bounded `∂₁Φ` and `χ'`, `χ = 0` on `(-∞, c]`, and such that `Φ(s, y) χ(s - b y)` vanishes outside a
fixed ball for every `b` within `c / 2` of `a`. Then
`∫ f (∂₁Φ χ(s - a y) + Φ χ'(s - a y)) = - ∫ Φ χ(s - a y) dμ`. -/
theorem TraceData.ibp_shear {a : E d → ℝ} {f : ℝ × E d → ℝ} {μ : SignedMeasure (ℝ × E d)}
    (h : TraceData a f μ) {Φ : ℝ × E d → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {c B M : ℝ} (hc : 0 < c) (hχ0 : ∀ t, t ≤ c → χ t = 0)
    (hΦb : ∀ p, |Φ p| ≤ B) (hΦ'b : ∀ p, |fderiv ℝ Φ p (1, 0)| ≤ B) (hχb : ∀ t, |χ t| ≤ B)
    (hχ'b : ∀ t, |deriv χ t| ≤ B)
    (hsupp : ∀ p : ℝ × E d, M < ‖p‖ → ∀ b : E d → ℝ, (∀ y, |b y - a y| ≤ c / 2) →
      Φ p * χ (p.1 - b p.2) = 0) :
    ∫ p, f p * (fderiv ℝ Φ p (1, 0) * χ (p.1 - a p.2) + Φ p * deriv χ (p.1 - a p.2)) =
      - jordanIntegral μ (fun p => Φ p * χ (p.1 - a p.2)) := by
  obtain ⟨C, hC⟩ := h.lipschitz
  have hac : Continuous a := hC.continuous
  have hε : ∀ k : ℕ, 0 < c / 2 / ((k : ℝ) + 1) := fun k => by positivity
  choose G hGs hGa using fun k : ℕ => exists_smooth_uniform_approx hC (hε k)
  have hGc : ∀ k y, |G k y - a y| ≤ c / 2 := fun k y => by
    refine (hGa k y).trans ?_
    exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hzero : Tendsto (fun k : ℕ => c / 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c / 2)
    simpa [div_eq_mul_inv] using this
  have hGlim : ∀ y, Tendsto (fun k => G k y) atTop (𝓝 (a y)) := fun y => by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun k => dist_nonneg) (fun k => by rw [Real.dist_eq]; exact hGa k y) hzero
  have hχc : Continuous χ := hχ.continuous
  have hχ'c : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hΦc : Continuous Φ := hΦ.continuous
  have hΦ'c : Continuous fun p => fderiv ℝ Φ p (1, 0) :=
    (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hχb 0)
  -- the approximating test functions
  set Θ : ℕ → ℝ × E d → ℝ := fun k p => Φ p * χ (p.1 - G k p.2) with hΘ
  have hΘs : ∀ k, ContDiff ℝ ∞ (Θ k) := fun k =>
    hΦ.mul (hχ.comp (contDiff_fst.sub ((hGs k).comp contDiff_snd)))
  have hΘc : ∀ k, HasCompactSupport (Θ k) := fun k => by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 M)
      fun p hp => ?_
    rw [mem_closedBall_zero_iff]
    by_contra hn
    exact hp (hsupp p (not_le.1 hn) (G k) (hGc k))
  have hΘt : ∀ k, tsupport (Θ k) ⊆ aboveGraph a := fun k => by
    have hsub : support (Θ k) ⊆ {p : ℝ × E d | c ≤ p.1 - G k p.2} := fun p hp => by
      by_contra hn
      exact hp (by simp [hΘ, hχ0 _ (not_le.1 hn).le])
    have hcl : IsClosed {p : ℝ × E d | c ≤ p.1 - G k p.2} :=
      isClosed_le continuous_const (continuous_fst.sub ((hGs k).continuous.comp continuous_snd))
    intro p hp
    have hp' := closure_minimal hsub hcl hp
    have := hGc k p.2
    have := (abs_le.1 this).1
    change a p.2 < p.1
    have h2 : c ≤ p.1 - G k p.2 := hp'
    linarith
  have hid : ∀ k, ∫ p, f p * (fderiv ℝ Φ p (1, 0) * χ (p.1 - G k p.2) +
      Φ p * deriv χ (p.1 - G k p.2)) = - jordanIntegral μ (Θ k) := fun k => by
    have := h.ibp (Θ k) (hΘs k) (hΘc k) (hΘt k)
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change f p * _ = f p * fderiv ℝ (fun q : ℝ × E d => Φ q * χ (q.1 - G k q.2)) p (1, 0)
    rw [fderiv_shear_apply hΦ (hGs k) hχ]
  -- the left sides converge
  have hL : Tendsto (fun k => ∫ p, f p * (fderiv ℝ Φ p (1, 0) * χ (p.1 - G k p.2) +
      Φ p * deriv χ (p.1 - G k p.2))) atTop
      (𝓝 (∫ p, f p * (fderiv ℝ Φ p (1, 0) * χ (p.1 - a p.2) + Φ p * deriv χ (p.1 - a p.2)))) := by
    refine tendsto_integral_of_dominated_convergence (fun p => |f p| * (B * B + B * B))
      (fun k => h.integrable.aestronglyMeasurable.mul
        (((hΦ'c.mul (hχc.comp (continuous_fst.sub ((hGs k).continuous.comp continuous_snd)))).add
          (hΦc.mul (hχ'c.comp (continuous_fst.sub
            ((hGs k).continuous.comp continuous_snd))))).aestronglyMeasurable))
      (h.integrable.abs.mul_const _) (fun k => ae_of_all _ fun p => ?_)
      (ae_of_all _ fun p => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul (hΦ'b p) (hχb _) (abs_nonneg _) hB0
      · rw [abs_mul]; exact mul_le_mul (hΦb p) (hχ'b _) (abs_nonneg _) hB0
    · have h1 : Tendsto (fun k => p.1 - G k p.2) atTop (𝓝 (p.1 - a p.2)) :=
        tendsto_const_nhds.sub (hGlim p.2)
      exact tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul ((hχc.tendsto _).comp h1)).add
          (tendsto_const_nhds.mul ((hχ'c.tendsto _).comp h1)))
  -- the right sides converge
  have hJ : Tendsto (fun k => jordanIntegral μ (Θ k)) atTop
      (𝓝 (jordanIntegral μ (fun p => Φ p * χ (p.1 - a p.2)))) := by
    refine tendsto_jordanIntegral μ (B := B * B) (fun k => (hΘs k).continuous.measurable)
      (fun k p => ?_) (fun p => ?_)
    · rw [hΘ]; dsimp only
      rw [abs_mul]; exact mul_le_mul (hΦb p) (hχb _) (abs_nonneg _) hB0
    · have h1 : Tendsto (fun k => p.1 - G k p.2) atTop (𝓝 (p.1 - a p.2)) :=
        tendsto_const_nhds.sub (hGlim p.2)
      exact tendsto_const_nhds.mul ((hχc.tendsto _).comp h1)
  exact tendsto_nhds_unique hL (hJ.neg.congr fun k => (hid k).symm)

end

end AnalysisBase.BoundedVariation
