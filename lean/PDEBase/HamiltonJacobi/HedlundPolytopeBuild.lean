/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HedlundPolytopeTrig

/-!
# The function `a` of the Hedlund polytope construction

Step 1 of the proof of Theorem 8.7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-furtherconvex.tex`, lines 517–639): from the combinatorial data of
`HedlundPolytopeTrig.lean`, build a smooth periodic `a > 0` which equals `1/‖q_i‖` on the orbits,
and for every `p` a smooth periodic `φ_p` with `‖p + Dφ_p‖ ≤ M(p) a`.

The book's `U_{δ,i}` are the sets `{s_i < δ}`; they are disjoint because any two orbits share a
frequency whose phases cannot both be near `0` (`exists_sep`). The cut-offs are smooth functions
of `s_i`, so no distance function or lattice sum is needed. The book takes `a_A = a/A` and
`H = a_A |p|`; here `a` is the function with `H = |p|/a`.

## Main declarations

* `PDEBase.HamiltonJacobi.HedlundPolytope.Data.exists_build`
-/

set_option autoImplicit false

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi.HedlundPolytope

open AnalysisBase.Domains

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `1 - cos (α - β) ≤ 2 ((1 - cos α) + (1 - cos β))`. -/
lemma one_sub_cos_sub_le (α β : ℝ) :
    1 - Real.cos (α - β) ≤ 2 * ((1 - Real.cos α) + (1 - Real.cos β)) := by
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.sin_sq_add_cos_sq β
  have hc1 := Real.cos_le_one α
  have hc2 := Real.cos_le_one β
  have hc1' := Real.neg_one_le_cos α
  have hc2' := Real.neg_one_le_cos β
  nlinarith [sq_nonneg (Real.sin α + Real.sin β), mul_nonneg (sub_nonneg.2 hc1)
    (sub_nonneg.2 hc2), mul_nonneg (sub_nonneg.2 hc1) (neg_le_iff_add_nonneg.1 hc1'),
    mul_nonneg (sub_nonneg.2 hc2) (neg_le_iff_add_nonneg.1 hc2')]

/-- A smooth step: `1` for `t ≤ lo`, `0` for `t ≥ hi`, with values in `[0, 1]`. -/
def cutoff (lo hi t : ℝ) : ℝ := Real.smoothTransition ((hi - t) / (hi - lo))

lemma contDiff_cutoff (lo hi : ℝ) : ContDiff ℝ ∞ (cutoff lo hi) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma cutoff_nonneg (lo hi t : ℝ) : 0 ≤ cutoff lo hi t := Real.smoothTransition.nonneg _

lemma cutoff_le_one (lo hi t : ℝ) : cutoff lo hi t ≤ 1 := Real.smoothTransition.le_one _

lemma cutoff_eq_one {lo hi t : ℝ} (h : lo < hi) (ht : t ≤ lo) : cutoff lo hi t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (sub_pos.2 h)]
  linarith

lemma cutoff_eq_zero {lo hi t : ℝ} (h : lo < hi) (ht : hi ≤ t) : cutoff lo hi t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 h.le)

namespace Data

variable {n : ℕ} {ι K : Type*} [Fintype ι] [Fintype K] (D : Data n ι K)

/-- Two distinct orbits cannot both have a small `s`. -/
lemma exists_sep [Nonempty ι] :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, i ≠ j → ∀ y, η ≤ D.sFn i y + D.sFn j y := by
  classical
  have hpair : ∀ ij : ι × ι, ∃ η : ℝ,
      0 < η ∧ (ij.1 ≠ ij.2 → ∀ y, η ≤ D.sFn ij.1 y + D.sFn ij.2 y) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    · obtain ⟨k₁, k₂, hk, hcos⟩ := D.sep i j hij
      have hlt : Real.cos (2 * Real.pi * ⟪latticePoint (D.freq i k₁), D.y₀ j - D.y₀ i⟫) < 1 :=
        lt_of_le_of_ne (Real.cos_le_one _) hcos
      refine ⟨(1 - Real.cos (2 * Real.pi * ⟪latticePoint (D.freq i k₁), D.y₀ j - D.y₀ i⟫)) / 2,
        by linarith, fun _ y => ?_⟩
      have h1 := D.one_sub_cos_phase_le_sFn i k₁ y
      have h2 := D.one_sub_cos_phase_le_sFn j k₂ y
      have hα : D.phase i k₁ y - D.phase j k₂ y =
          2 * Real.pi * ⟪latticePoint (D.freq i k₁), D.y₀ j - D.y₀ i⟫ := by
        unfold phase
        rw [← hk, ← mul_sub, ← inner_sub_right]
        congr 2
        abel
      have := one_sub_cos_sub_le (D.phase i k₁ y) (D.phase j k₂ y)
      rw [hα] at this
      linarith
  choose η hη using hpair
  have hηs := fun ij => (hη ij).2
  have hη := fun ij => (hη ij).1
  obtain ⟨m, hm⟩ := Finite.exists_min η
  exact ⟨η m, hη m, fun i j hij y => (hm (i, j)).trans ((hηs (i, j) hij y))⟩

/-- The product rule for gradients. -/
lemma gradient_mul_of_differentiableAt {f g : E n → ℝ} {y : E n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    gradient (fun y => f y * g y) y = f y • gradient g y + g y • gradient f y := by
  have h : fderiv ℝ (fun y => f y * g y) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [gradient, h, map_add, map_smul]

/-- The gradient of a finite sum. -/
lemma gradient_sum_of_differentiableAt {f : ι → E n → ℝ} {y : E n}
    (hf : ∀ i, DifferentiableAt ℝ (f i) y) :
    gradient (fun y => ∑ i, f i y) y = ∑ i, gradient (f i) y := by
  have h : HasFDerivAt (fun y => ∑ i, f i y) (∑ i, fderiv ℝ (f i) y) y := by
    convert HasFDerivAt.sum (u := Finset.univ) (fun i _ => (hf i).hasFDerivAt) using 1
    funext y
    simp [Finset.sum_apply]
  simp only [gradient, h.fderiv, map_sum]

/-- The cut-off of the book's `U_{δ,i}`, used for the test function: `1` on `{s_i ≤ 3η/8}`
and `0` on `{s_i ≥ η/2}`. -/
def chiP (η : ℝ) (i : ι) (y : E n) : ℝ := cutoff (3 * η / 8) (η / 2) (D.sFn i y)

/-- The cut-off used for `a`: `1` on `{s_i ≤ η/8}` and `0` on `{s_i ≥ η/4}`. -/
def chiA (η : ℝ) (i : ι) (y : E n) : ℝ := cutoff (η / 8) (η / 4) (D.sFn i y)

/-- The test function `φ_p = Σ_i χ_i ψ_{i,p}` of Step 1. -/
def phiFn (η : ℝ) (p : E n) (y : E n) : ℝ := ∑ i, D.chiP η i y * D.psiFn i p y

lemma contDiff_chiP (η : ℝ) (i : ι) : ContDiff ℝ ∞ (D.chiP η i) :=
  (contDiff_cutoff _ _).comp (D.contDiff_sFn i)

lemma contDiff_chiA (η : ℝ) (i : ι) : ContDiff ℝ ∞ (D.chiA η i) :=
  (contDiff_cutoff _ _).comp (D.contDiff_sFn i)

lemma contDiff_phiFn (η : ℝ) (p : E n) : ContDiff ℝ ∞ (D.phiFn η p) :=
  ContDiff.sum fun i _ => (D.contDiff_chiP η i).mul (D.contDiff_psiFn i p)

lemma chiP_periodic (η : ℝ) (i : ι) : IsPeriodic (D.chiP η i) := fun κ y => by
  simp only [chiP, D.sFn_periodic i κ y]

lemma chiA_periodic (η : ℝ) (i : ι) : IsPeriodic (D.chiA η i) := fun κ y => by
  simp only [chiA, D.sFn_periodic i κ y]

lemma phiFn_periodic (η : ℝ) (p : E n) : IsPeriodic (D.phiFn η p) := fun κ y => by
  simp only [phiFn, D.chiP_periodic η _ κ y, D.psiFn_periodic _ p κ y]

/-- Near a point where `s_i < 3η/8` and `s_j > η/2` for `j ≠ i`, `φ_p` is `ψ_{i,p}`. -/
lemma phiFn_eventuallyEq (η : ℝ) (hη : 0 < η) (p : E n) {i : ι} {y : E n}
    (hi : D.sFn i y < 3 * η / 8) (hj : ∀ j, j ≠ i → η / 2 < D.sFn j y) :
    D.phiFn η p =ᶠ[nhds y] D.psiFn i p := by
  classical
  have hopen_i : ∀ᶠ z in nhds y, D.sFn i z < 3 * η / 8 :=
    (D.contDiff_sFn i).continuous.continuousAt.eventually_lt continuousAt_const hi
  have hopen_j : ∀ᶠ z in nhds y, ∀ j, j ≠ i → η / 2 < D.sFn j z := by
    rw [Filter.eventually_all]
    intro j
    by_cases hji : j = i
    · exact Filter.Eventually.of_forall fun _ h => absurd hji h
    · have := (continuousAt_const.eventually_lt (D.contDiff_sFn j).continuous.continuousAt
        (hj j hji))
      filter_upwards [this] with z hz _ using hz
  filter_upwards [hopen_i, hopen_j] with z hzi hzj
  unfold phiFn
  rw [Finset.sum_eq_single i]
  · have : D.chiP η i z = 1 := cutoff_eq_one (by linarith) hzi.le
    rw [this, one_mul]
  · intro j _ hji
    have : D.chiP η j z = 0 := cutoff_eq_zero (by linarith) (hzj j hji).le
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma gradient_phiFn_of_near (η : ℝ) (hη : 0 < η) (p : E n) {i : ι} {y : E n}
    (hi : D.sFn i y < 3 * η / 8) (hj : ∀ j, j ≠ i → η / 2 < D.sFn j y) :
    gradient (D.phiFn η p) y = gradient (D.psiFn i p) y := by
  simp only [gradient]
  rw [(D.phiFn_eventuallyEq η hη p hi hj).fderiv_eq]

/-- The operator norm of the `k`-th coefficient functional of orbit `i`. -/
def cb (i : ι) (k : K) : ℝ := ‖LinearMap.toContinuousLinearMap (D.coef i k)‖

lemma cb_nonneg (i : ι) (k : K) : 0 ≤ D.cb i k := norm_nonneg _

lemma abs_coef_le (i : ι) (k : K) (p : E n) : |D.coef i k p| ≤ D.cb i k * ‖p‖ := by
  have := (LinearMap.toContinuousLinearMap (D.coef i k)).le_opNorm p
  simpa [cb, Real.norm_eq_abs] using this

/-- The constant `Σ_k |c_k| ‖m_k‖` of orbit `i`, per unit of `‖p‖`. -/
def cm (i : ι) : ℝ := ∑ k, D.cb i k * ‖latticePoint (D.freq i k)‖

lemma cm_nonneg (i : ι) : 0 ≤ D.cm i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (D.cb_nonneg i k) (norm_nonneg _)

lemma norm_gradient_psiFn_le (i : ι) (p y : E n) :
    ‖gradient (D.psiFn i p) y‖ ≤ D.cm i * ‖p‖ := by
  rw [D.gradient_psiFn, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  rw [cm, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have h1 := D.abs_coef_le i k p
  have h2 : |Real.cos (D.phase i k y)| ≤ 1 := Real.abs_cos_le_one _
  have h3 := norm_nonneg (latticePoint (D.freq i k))
  calc |D.coef i k p| * |Real.cos (D.phase i k y)| * ‖latticePoint (D.freq i k)‖
      ≤ (D.cb i k * ‖p‖) * 1 * ‖latticePoint (D.freq i k)‖ :=
        mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (D.cb_nonneg i k)
          (norm_nonneg p))) le_rfl h3 (by have := D.cb_nonneg i k; positivity)
    _ = D.cb i k * ‖latticePoint (D.freq i k)‖ * ‖p‖ := by ring

lemma abs_psiFn_le (i : ι) (p y : E n) :
    |D.psiFn i p y| ≤ (∑ k, D.cb i k) / (2 * Real.pi) * ‖p‖ := by
  unfold psiFn
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [abs_div, abs_neg, abs_of_pos hpi, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpi,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  calc |D.coef i k p| * |Real.sin (D.phase i k y)| ≤ (D.cb i k * ‖p‖) * 1 :=
        mul_le_mul (D.abs_coef_le i k p) (Real.abs_sin_le_one _) (abs_nonneg _)
          (mul_nonneg (D.cb_nonneg i k) (norm_nonneg p))
    _ = D.cb i k * ‖p‖ := mul_one _

lemma exists_gradient_phiFn_bound (η : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p y : E n), ‖gradient (D.phiFn η p) y‖ ≤ C * ‖p‖ := by
  have hG : ∀ i : ι, ∃ G : ℝ, 0 ≤ G ∧ ∀ y, ‖gradient (D.chiP η i) y‖ ≤ G := by
    intro i
    have h1 : ContDiff ℝ 1 (D.chiP η i) := (D.contDiff_chiP η i).of_le (by simp)
    have hc : Continuous fun y => ‖gradient (D.chiP η i) y‖ :=
      (continuous_gradient h1).norm
    have hp : IsPeriodic fun y => ‖gradient (D.chiP η i) y‖ := fun κ y => by
      simp only [gradient_periodic (D.chiP_periodic η i) κ y]
    obtain ⟨G, hG⟩ := (isBounded_range_of_periodic hc hp).subset_closedBall (0 : ℝ)
    refine ⟨max G 0, le_max_right _ _, fun y => ?_⟩
    have := hG (mem_range_self y)
    simp only [Metric.mem_closedBall, dist_zero_right, norm_norm] at this
    exact this.trans (le_max_left _ _)
  choose G hG0 hG using hG
  refine ⟨∑ i, ((∑ k, D.cb i k) / (2 * Real.pi) * G i + D.cm i), ?_, fun p y => ?_⟩
  · refine Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg (div_nonneg
      (Finset.sum_nonneg fun k _ => D.cb_nonneg i k) (by positivity)) (hG0 i)) (D.cm_nonneg i)
  · have hd : ∀ i : ι, DifferentiableAt ℝ (fun y => D.chiP η i y * D.psiFn i p y) y := fun i =>
      (((D.contDiff_chiP η i).mul (D.contDiff_psiFn i p)).differentiable (by simp)) y
    have e : gradient (D.phiFn η p) y = ∑ i, (D.psiFn i p y • gradient (D.chiP η i) y +
        D.chiP η i y • gradient (D.psiFn i p) y) := by
      unfold phiFn
      rw [gradient_sum_of_differentiableAt hd]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gradient_mul_of_differentiableAt
        (((D.contDiff_chiP η i).differentiable (by simp)) y)
        (((D.contDiff_psiFn i p).differentiable (by simp)) y), add_comm]
    rw [e, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := D.abs_psiFn_le i p y
    have h2 := hG i y
    have h3 := D.norm_gradient_psiFn_le i p y
    have h4 : |D.chiP η i y| ≤ 1 := by
      unfold chiP
      rw [abs_of_nonneg (cutoff_nonneg _ _ _)]; exact cutoff_le_one _ _ _
    have hB : 0 ≤ (∑ k, D.cb i k) / (2 * Real.pi) :=
      div_nonneg (Finset.sum_nonneg fun k _ => D.cb_nonneg i k) (by positivity)
    calc |D.psiFn i p y| * ‖gradient (D.chiP η i) y‖ + |D.chiP η i y| *
          ‖gradient (D.psiFn i p) y‖
        ≤ ((∑ k, D.cb i k) / (2 * Real.pi) * ‖p‖) * G i + 1 * (D.cm i * ‖p‖) := by
          exact add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hB (norm_nonneg p)))
            (mul_le_mul h4 h3 (norm_nonneg _) zero_le_one)
      _ = ((∑ k, D.cb i k) / (2 * Real.pi) * G i + D.cm i) * ‖p‖ := by ring

/-- Near the orbit `i`, `p + Dψ_{i,p}` is the part of `p` along `q_i` up to an error of order
`s_i`: the estimate behind Step 1 of the book's proof. -/
lemma norm_add_gradient_psiFn_le (i : ι) (p y : E n) :
    ‖p + gradient (D.psiFn i p) y‖ ≤
      |⟪p, D.q i⟫| / ‖D.q i‖ + D.cm i * ‖p‖ * D.sFn i y := by
  have hq := norm_pos_iff.2 (D.q_ne i)
  have e : p + gradient (D.psiFn i p) y = (⟪p, D.q i⟫ / ‖D.q i‖ ^ 2) • D.q i +
      ∑ k, (D.coef i k p * (1 - Real.cos (D.phase i k y))) • latticePoint (D.freq i k) := by
    rw [D.gradient_psiFn]
    have h := D.rep i p
    have h2 : ∑ k, (D.coef i k p * (1 - Real.cos (D.phase i k y))) •
        latticePoint (D.freq i k) = ∑ k, D.coef i k p • latticePoint (D.freq i k) -
        ∑ k, (D.coef i k p * Real.cos (D.phase i k y)) • latticePoint (D.freq i k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_sub, mul_one, sub_smul]
    rw [h2, h]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖D.q i‖ ^ 2)]
    field_simp
    exact le_rfl
  · refine (norm_sum_le _ _).trans ?_
    rw [cm, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have h1 := D.abs_coef_le i k p
    have h2 : |1 - Real.cos (D.phase i k y)| ≤ D.sFn i y := by
      rw [abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one _))]
      exact D.one_sub_cos_phase_le_sFn i k y
    have h3 := norm_nonneg (latticePoint (D.freq i k))
    calc |D.coef i k p| * |1 - Real.cos (D.phase i k y)| * ‖latticePoint (D.freq i k)‖
        ≤ (D.cb i k * ‖p‖) * D.sFn i y * ‖latticePoint (D.freq i k)‖ :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (D.cb_nonneg i k)
            (norm_nonneg p))) le_rfl h3 (mul_nonneg (mul_nonneg (D.cb_nonneg i k)
            (norm_nonneg p)) (D.sFn_nonneg i y))
      _ = D.cb i k * ‖latticePoint (D.freq i k)‖ * ‖p‖ * D.sFn i y := by ring

/-- **Step 1 of the book's proof.** From the data and the positivity `θ ‖p‖ ≤ M(p)` of the support
function, there are a smooth periodic `a > 0`, bounded above, equal to `1/‖q_i‖` on the orbits, and
for every `p` a smooth periodic `φ` with `‖p + Dφ‖ ≤ M(p) a`. -/
theorem exists_build [Nonempty ι]
    (hθ : ∃ θ : ℝ, 0 < θ ∧ ∀ p : E n, θ * ‖p‖ ≤ supportFn D.q p) :
    ∃ a : E n → ℝ, ContDiff ℝ ∞ a ∧ IsPeriodic a ∧ (∀ y, 0 < a y) ∧ (∃ A, ∀ y, a y ≤ A) ∧
      (∀ i (t : ℝ), a (D.y₀ i + t • D.q i) ≤ 1 / ‖D.q i‖) ∧
      ∀ p : E n, ∃ φ : E n → ℝ, ContDiff ℝ 1 φ ∧ IsPeriodic φ ∧
        ∀ y, ‖p + gradient φ y‖ ≤ supportFn D.q p * a y := by
  classical
  obtain ⟨θ, hθ0, hθ⟩ := hθ
  obtain ⟨η, hη, hsep⟩ := D.exists_sep
  obtain ⟨CΨ, hCΨ0, hCΨ⟩ := D.exists_gradient_phiFn_bound η
  set Kc : ℝ := (∑ i, D.cm i) / θ with hKc
  have hKc0 : 0 ≤ Kc := div_nonneg (Finset.sum_nonneg fun i _ => D.cm_nonneg i) hθ0.le
  have hqpos : ∀ i, 0 < ‖D.q i‖ := fun i => norm_pos_iff.2 (D.q_ne i)
  set A : ℝ := (1 + CΨ) / θ + ∑ i, 1 / ‖D.q i‖ + Kc * (η / 4) + 1 with hA
  have hsum0 : 0 ≤ ∑ i, 1 / ‖D.q i‖ := Finset.sum_nonneg fun i _ => by
    have := hqpos i; positivity
  have hA1 : (1 + CΨ) / θ ≤ A := by
    have : 0 ≤ Kc * (η / 4) := by positivity
    linarith
  have hA2 : ∀ i, 1 / ‖D.q i‖ + Kc * (η / 4) ≤ A := fun i => by
    have h1 : 1 / ‖D.q i‖ ≤ ∑ i, 1 / ‖D.q i‖ :=
      Finset.single_le_sum (f := fun i => 1 / ‖D.q i‖) (fun i _ => by
        have := hqpos i; positivity) (Finset.mem_univ i)
    have : 0 ≤ (1 + CΨ) / θ := by positivity
    linarith
  have hApos : 0 < A := by
    have : 0 ≤ (1 + CΨ) / θ := by positivity
    have : 0 ≤ Kc * (η / 4) := by positivity
    linarith
  set f : ι → E n → ℝ := fun i y => 1 / ‖D.q i‖ + Kc * D.sFn i y with hf
  set a : E n → ℝ := fun y => A - ∑ i, D.chiA η i y * (A - f i y) with ha
  -- the structure of `a` at a point
  have hnear : ∀ i y, D.sFn i y < η / 4 → ∀ j, j ≠ i → 3 * η / 4 < D.sFn j y := by
    intro i y hy j hj
    have := hsep i j (Ne.symm hj) y
    linarith
  have ha_near : ∀ i y, D.sFn i y < η / 4 → a y = A - D.chiA η i y * (A - f i y) := by
    intro i y hy
    simp only [ha]
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      have : D.chiA η j y = 0 := cutoff_eq_zero (by linarith) (by
        have := hnear i y hy j hji; linarith)
      rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have ha_far : ∀ y, (∀ i, η / 4 ≤ D.sFn i y) → a y = A := by
    intro y hy
    simp only [ha]
    rw [Finset.sum_eq_zero, sub_zero]
    intro i _
    have : D.chiA η i y = 0 := cutoff_eq_zero (by linarith) (hy i)
    rw [this, zero_mul]
  have hf_pos : ∀ i y, 0 < f i y := fun i y => by
    have := hqpos i
    have := D.sFn_nonneg i y
    simp only [hf]; positivity
  have hf_le : ∀ i y, D.sFn i y < η / 4 → f i y ≤ A := fun i y hy => by
    have := hA2 i
    simp only [hf]
    nlinarith
  have ha_bounds : ∀ y, 0 < a y ∧ a y ≤ A ∧ (∀ i, D.sFn i y < η / 4 → f i y ≤ a y) := by
    intro y
    by_cases hex : ∃ i, D.sFn i y < η / 4
    · obtain ⟨i, hi⟩ := hex
      have hc0 : 0 ≤ D.chiA η i y := cutoff_nonneg _ _ _
      have hc1 : D.chiA η i y ≤ 1 := cutoff_le_one _ _ _
      have hfi := hf_le i y hi
      have hfp := hf_pos i y
      have hay := ha_near i y hi
      have hlow : f i y ≤ a y := by rw [hay]; nlinarith
      refine ⟨by linarith, by rw [hay]; nlinarith, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji; exact hlow
      · have := hnear i y hi j hji
        linarith
    · push Not at hex
      rw [ha_far y hex]
      exact ⟨hApos, le_rfl, fun j hj => absurd hj (not_lt.2 (hex j))⟩
  have hcontDiff : ContDiff ℝ ∞ a := by
    refine contDiff_const.sub (ContDiff.sum fun i _ => (D.contDiff_chiA η i).mul ?_)
    exact contDiff_const.sub (contDiff_const.add (contDiff_const.mul (D.contDiff_sFn i)))
  have hper : IsPeriodic a := fun κ y => by
    simp only [ha, hf, D.chiA_periodic η _ κ y, D.sFn_periodic _ κ y]
  refine ⟨a, hcontDiff, hper, fun y => (ha_bounds y).1, ⟨A, fun y => (ha_bounds y).2.1⟩, ?_, ?_⟩
  · intro i t
    have h0 : D.sFn i (D.y₀ i + t • D.q i) = 0 := D.sFn_line i t
    have hlt : D.sFn i (D.y₀ i + t • D.q i) < η / 4 := by rw [h0]; positivity
    rw [ha_near i _ hlt]
    have : D.chiA η i (D.y₀ i + t • D.q i) = 1 := by
      unfold chiA
      rw [h0]
      exact cutoff_eq_one (by linarith) (by positivity)
    rw [this]
    simp only [hf, h0]
    simp
  · intro p
    refine ⟨D.phiFn η p, (D.contDiff_phiFn η p).of_le (by simp), D.phiFn_periodic η p, fun y => ?_⟩
    have hM0 : 0 ≤ supportFn D.q p := supportFn_nonneg D.q p
    have hMθ := hθ p
    by_cases hex : ∃ i, D.sFn i y < η / 4
    · obtain ⟨i, hi⟩ := hex
      have hj : ∀ j, j ≠ i → η / 2 < D.sFn j y := fun j hji => by
        have := hnear i y hi j hji; linarith
      rw [D.gradient_phiFn_of_near η hη p (by linarith) hj]
      refine (D.norm_add_gradient_psiFn_le i p y).trans ?_
      have h1 : |⟪p, D.q i⟫| ≤ supportFn D.q p := abs_inner_le_supportFn D.q p i
      have h2 : D.cm i ≤ ∑ i, D.cm i :=
        Finset.single_le_sum (f := fun i => D.cm i) (fun i _ => D.cm_nonneg i) (Finset.mem_univ i)
      have h3 : ‖p‖ ≤ supportFn D.q p / θ := by rw [le_div_iff₀ hθ0]; linarith
      have hs := D.sFn_nonneg i y
      have hq := hqpos i
      have h4 : D.cm i * ‖p‖ * D.sFn i y ≤ Kc * D.sFn i y * supportFn D.q p := by
        have : D.cm i * ‖p‖ ≤ Kc * supportFn D.q p := by
          calc D.cm i * ‖p‖ ≤ (∑ i, D.cm i) * (supportFn D.q p / θ) :=
                mul_le_mul h2 h3 (norm_nonneg _) (Finset.sum_nonneg fun i _ => D.cm_nonneg i)
            _ = Kc * supportFn D.q p := by simp only [hKc]; ring
        nlinarith
      have h5 : |⟪p, D.q i⟫| / ‖D.q i‖ ≤ supportFn D.q p * (1 / ‖D.q i‖) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right h1 hq.le
      have h6 : supportFn D.q p * f i y ≤ supportFn D.q p * a y :=
        mul_le_mul_of_nonneg_left ((ha_bounds y).2.2 i hi) hM0
      have h7 : supportFn D.q p * f i y =
          supportFn D.q p * (1 / ‖D.q i‖) + Kc * D.sFn i y * supportFn D.q p := by
        simp only [hf]; ring
      linarith
    · push Not at hex
      rw [(ha_far y hex)]
      have hg := hCΨ p y
      calc ‖p + gradient (D.phiFn η p) y‖ ≤ ‖p‖ + ‖gradient (D.phiFn η p) y‖ := norm_add_le _ _
        _ ≤ ‖p‖ + CΨ * ‖p‖ := by linarith
        _ = (1 + CΨ) * ‖p‖ := by ring
        _ ≤ (1 + CΨ) * (supportFn D.q p / θ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [le_div_iff₀ hθ0]; linarith
        _ = ((1 + CΨ) / θ) * supportFn D.q p := by ring
        _ ≤ A * supportFn D.q p := mul_le_mul_of_nonneg_right hA1 hM0
        _ = supportFn D.q p * A := mul_comm _ _

end Data

end PDEBase.HamiltonJacobi.HedlundPolytope

end
