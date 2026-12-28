/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HopfFormulaValue
import PDEBase.HamiltonJacobi.HopfFormulaComparison

/-!
# The Hopf value is a viscosity supersolution

For a convex Lipschitz `u₀` and a Lipschitz `H`, the Hopf value
`w(t, x) = sup_z (⟪x, z⟫ - u₀*(z) - t H(z))` is a viscosity supersolution of `w_t + H(Dw) = 0` on
`(0, T) × ℝⁿ` (Bardi–Evans, 1984; Tran, Theorem 3.14, `chapter3-HJ.tex`, lines 698–776).

A smooth function `φ` touching `w` from below at `(t₀, x₀)` has, in every direction `d`, a
derivative `Dφ(d)` bounded by `⟪d_x, z⟫ - d_t H(z)` for some maximizer `z` of the dual planes at
`(t₀, x₀)` (`hopf_touch_ineq`). By separation, `(φ_t, D_xφ)` is in the closed convex hull of the
points `(-H(z), z)` of the maximizers. The convexity of `u₀*` makes `H` lie above its chords along
the maximizers, which gives `φ_t + H(D_xφ) ≥ 0`.
-/

set_option autoImplicit false

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

variable {n : ℕ} {u₀ H : EuclideanSpace ℝ (Fin n) → ℝ}

/-- A smooth function touching the Hopf value from below satisfies, in every direction `d`, the
bound `Dφ(d) ≤ ⟪d_x, z⟫ - d_t H(z)` for some maximizer `z` of the dual planes at `p₀`. -/
theorem hopf_touch_ineq {C₀ CH : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀)
    (hcvx : ConvexOn ℝ Set.univ u₀) (hH : LipschitzWith CH H)
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {D : ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {p₀ : ℝ × EuclideanSpace ℝ (Fin n)} (hφ : HasFDerivAt φ D p₀)
    (hmin : ∀ᶠ p in 𝓝 p₀, hopfW u₀ H p₀.1 p₀.2 - φ p₀ ≤ hopfW u₀ H p.1 p.2 - φ p)
    (d : ℝ × EuclideanSpace ℝ (Fin n)) :
    ∃ z ∈ hopfZ u₀, hopfF u₀ H p₀.1 p₀.2 z = hopfW u₀ H p₀.1 p₀.2 ∧
      D d ≤ ⟪d.2, z⟫ - d.1 * H z := by
  have hHc : Continuous H := hH.continuous
  have hwc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) => hopfW u₀ H p.1 p.2 := by
    refine continuous_of_lipschitz_bound (K := max (C₀ : ℝ) (|H 0| + CH * C₀))
      (le_trans (by positivity) (le_max_left _ _)) fun p q => ?_
    exact hopfW_lipschitz hu₀ hcvx hH p.1 q.1 p.2 q.2
  -- the points `q k = p₀ + h k • d`
  set h : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hh
  have hh0 : ∀ k, 0 < h k := fun k => by simp only [hh]; positivity
  have hhlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set q : ℕ → ℝ × EuclideanSpace ℝ (Fin n) := fun k => p₀ + h k • d with hq
  have hqlim : Tendsto q atTop (𝓝 p₀) := by
    have : Tendsto (fun k => p₀ + h k • d) atTop (𝓝 (p₀ + (0 : ℝ) • d)) :=
      tendsto_const_nhds.add (hhlim.smul_const d)
    simpa using this
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hqlim.eventually hmin)
  have hex := fun k => exists_hopfF_eq_hopfW hu₀ hcvx hH (q k).1 (q k).2
  choose zk hzkZ hzkF using hex
  have hmem : ∀ k, zk k ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C₀ := fun k => by
    rw [mem_closedBall_zero_iff]
    exact norm_le_of_mem_hopfZ hu₀ (hzkZ k)
  obtain ⟨a, _, σ, hσ, hlim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (C₀ : ℝ)).tendsto_subseq hmem
  have hσtop : Tendsto σ atTop atTop := hσ.tendsto_atTop
  -- limit of the data
  have hqσ : Tendsto (fun j => q (σ j)) atTop (𝓝 p₀) := hqlim.comp hσtop
  have hpair : Tendsto (fun j => (q (σ j), zk (σ j))) atTop (𝓝 (p₀, a)) := hqσ.prodMk_nhds hlim
  have hcontg : Continuous fun r : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      ⟪r.1.2, r.2⟫ - r.1.1 * H r.2 - hopfW u₀ H r.1.1 r.1.2 := by
    have := hwc
    fun_prop
  have hg := (hcontg.tendsto (p₀, a)).comp hpair
  have hle : ∀ j, zk (σ j) ∈ hopfZ u₀ ∧ hopfL u₀ (zk (σ j)) ≤
      ⟪(q (σ j)).2, zk (σ j)⟫ - (q (σ j)).1 * H (zk (σ j)) -
          hopfW u₀ H (q (σ j)).1 (q (σ j)).2 := by
    intro j
    refine ⟨hzkZ _, ?_⟩
    have := hzkF (σ j)
    unfold hopfF at this
    linarith
  obtain ⟨haZ, hLa⟩ := mem_hopfZ_of_tendsto (u₀ := u₀) hlim hg hle
  have hFa : hopfF u₀ H p₀.1 p₀.2 a = hopfW u₀ H p₀.1 p₀.2 := by
    refine le_antisymm (hopfF_le_hopfW hu₀ hH _ _ haZ) ?_
    unfold hopfF
    simp only at hLa
    linarith
  refine ⟨a, haZ, hFa, ?_⟩
  -- the inequality for each index
  have hineq : ∀ j, N ≤ σ j →
      (h (σ j))⁻¹ * (φ (q (σ j)) - φ p₀) ≤ ⟪d.2, zk (σ j)⟫ - d.1 * H (zk (σ j)) := by
    intro j hj
    have h1 := hN (σ j) hj
    have h2 := hzkF (σ j)
    have h3 := hopfF_le_hopfW hu₀ hH p₀.1 p₀.2 (hzkZ (σ j))
    have h4 : φ (q (σ j)) - φ p₀ ≤ h (σ j) * (⟪d.2, zk (σ j)⟫ - d.1 * H (zk (σ j))) := by
      have hqt : (q (σ j)).1 = p₀.1 + h (σ j) * d.1 := by simp [hq]
      have hqx : (q (σ j)).2 = p₀.2 + h (σ j) • d.2 := by simp [hq]
      unfold hopfF at h2 h3
      rw [hqt, hqx] at h2
      rw [hqt, hqx] at h1
      rw [inner_add_left, inner_smul_left] at h2
      simp only [RCLike.conj_to_real] at h2
      nlinarith
    rw [inv_mul_le_iff₀ (hh0 _)]
    exact h4
  -- the left side tends to `D d`
  have hline : HasDerivAt (fun s : ℝ => φ (p₀ + s • d)) (D d) 0 := by
    have h0 : HasDerivAt (fun s : ℝ => p₀ + s • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p₀
    have h1 : HasFDerivAt φ D (p₀ + (0 : ℝ) • d) := by simpa using hφ
    exact h1.comp_hasDerivAt 0 h0
  have hslope := hline.tendsto_slope_zero
  have hh_ne : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hhlim, Eventually.of_forall fun k => (hh0 k).ne'⟩
  have hLHS : Tendsto (fun j => (h (σ j))⁻¹ * (φ (q (σ j)) - φ p₀)) atTop (𝓝 (D d)) := by
    have := (hslope.comp hh_ne).comp hσtop
    refine this.congr fun j => ?_
    simp [hq, smul_eq_mul]
  have hRHS : Tendsto (fun j => ⟪d.2, zk (σ j)⟫ - d.1 * H (zk (σ j))) atTop
      (𝓝 (⟪d.2, a⟫ - d.1 * H a)) := by
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin n) => ⟪d.2, z⟫ - d.1 * H z := by
      have := hHc
      fun_prop
    exact (hc.tendsto a).comp hlim
  refine le_of_tendsto_of_tendsto hLHS hRHS ?_
  filter_upwards [hσtop.eventually (eventually_ge_atTop N)] with j hj using hineq j hj

/-- Along maximizers of the dual planes, `H` lies above its chords: a convex combination `p'` of
maximizers is in `Z`, and `H(p') ≥` the same combination of the values of `H`. -/
theorem hopf_chord {ι : Type*} [Fintype ι] {C₀ CH : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀)
    (hH : LipschitzWith CH H) {t₀ : ℝ} (ht₀ : 0 < t₀) {x₀ : EuclideanSpace ℝ (Fin n)}
    {z : ι → EuclideanSpace ℝ (Fin n)} {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hzZ : ∀ i, z i ∈ hopfZ u₀) (hzF : ∀ i, hopfF u₀ H t₀ x₀ (z i) = hopfW u₀ H t₀ x₀) :
    (∑ i, w i • z i) ∈ hopfZ u₀ ∧ ∑ i, w i * H (z i) ≤ H (∑ i, w i • z i) := by
  set p' := ∑ i, w i • z i with hp'
  have hy : ∀ y, ⟪y, p'⟫ - u₀ y ≤ ∑ i, w i * hopfL u₀ (z i) := by
    intro y
    have h1 : ⟪y, p'⟫ - u₀ y = ∑ i, w i * (⟪y, z i⟫ - u₀ y) := by
      simp only [hp', inner_sum, inner_smul_right, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hw1, one_mul]
    rw [h1]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hopfL_ge (hzZ i) y) (hw0 i)
  have hZ : p' ∈ hopfZ u₀ := ⟨_, by rintro _ ⟨y, rfl⟩; exact hy y⟩
  have hL : hopfL u₀ p' ≤ ∑ i, w i * hopfL u₀ (z i) := ciSup_le hy
  refine ⟨hZ, ?_⟩
  have hFp : hopfF u₀ H t₀ x₀ p' ≤ hopfW u₀ H t₀ x₀ := hopfF_le_hopfW hu₀ hH t₀ x₀ hZ
  have hx : ∑ i, w i * ⟪x₀, z i⟫ = ⟪x₀, p'⟫ := by
    simp [hp', inner_sum, inner_smul_right]
  have hHt : ∑ i, w i * (t₀ * H (z i)) = t₀ * ∑ i, w i * H (z i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : hopfW u₀ H t₀ x₀ = ⟪x₀, p'⟫ - ∑ i, w i * hopfL u₀ (z i) -
      t₀ * ∑ i, w i * H (z i) := by
    have : ∀ i, hopfW u₀ H t₀ x₀ = ⟪x₀, z i⟫ - hopfL u₀ (z i) - t₀ * H (z i) := fun i => by
      rw [← hzF i]; rfl
    calc hopfW u₀ H t₀ x₀ = ∑ i, w i * hopfW u₀ H t₀ x₀ := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ = ∑ i, w i * (⟪x₀, z i⟫ - hopfL u₀ (z i) - t₀ * H (z i)) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← this i]
      _ = ⟪x₀, p'⟫ - ∑ i, w i * hopfL u₀ (z i) - t₀ * ∑ i, w i * H (z i) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [hx, hHt]
  unfold hopfF at hFp
  rw [hsum] at hFp
  have : t₀ * ∑ i, w i * H (z i) ≤ t₀ * H p' := by linarith
  exact le_of_mul_le_mul_left this ht₀

/-- **The Hopf value is a viscosity supersolution** of `w_t + H(Dw) = 0` on `(0, T) × ℝⁿ`. -/
theorem hopfW_isViscositySupersolution {C₀ CH : ℝ≥0} (hu₀ : LipschitzWith C₀ u₀)
    (hcvx : ConvexOn ℝ Set.univ u₀) (hH : LipschitzWith CH H) (T : ℝ) :
    IsViscositySupersolution (Ioo 0 T)
      (fun _ _ q => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q))
      (fun p => hopfW u₀ H p.1 p.2) := by
  intro φ hφ t₀ ht₀ x₀ hmin
  set p₀ : ℝ × EuclideanSpace ℝ (Fin n) := (t₀, x₀) with hp₀
  set D := fderiv ℝ φ p₀ with hD
  have hDφ : HasFDerivAt φ D p₀ := ((hφ.differentiable (by norm_num)) p₀).hasFDerivAt
  have hmin' : ∀ᶠ p in 𝓝 p₀, hopfW u₀ H p₀.1 p₀.2 - φ p₀ ≤ hopfW u₀ H p.1 p.2 - φ p :=
    (hmin.isLocalMin ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩))
  set P := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (D.comp (inr ℝ ℝ _))
    with hP
  have hPinner : ∀ ξ, ⟪P, ξ⟫ = D (0, ξ) := fun ξ => by
    simp [hP, InnerProductSpace.toDual_symm_apply]
  have hDsplit : ∀ s ξ, D (s, ξ) = s * D (1, 0) + ⟪P, ξ⟫ := fun s ξ => by
    rw [hPinner]
    have : ((s, ξ) : ℝ × EuclideanSpace ℝ (Fin n)) = s • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
        ((0 : ℝ), ξ) := by ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  show 0 ≤ D (1, 0) + H P
  set K : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    {k | ∃ z ∈ hopfZ u₀, hopfF u₀ H p₀.1 p₀.2 z = hopfW u₀ H p₀.1 p₀.2 ∧ k = (-H z, z)} with hK
  have hKmem : (D (1, 0), P) ∈ closure (convexHull ℝ K) := by
    by_contra hnot
    obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ K).closure isClosed_closure hnot
    set ξ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (f.comp (inr ℝ ℝ _)) with hξ
    have hfsplit : ∀ s η, f (s, η) = s * f (1, 0) + ⟪ξ, η⟫ := fun s η => by
      have : ((s, η) : ℝ × EuclideanSpace ℝ (Fin n)) = s •
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
          ((0 : ℝ), η) := by ext <;> simp
      rw [this, map_add, map_smul, smul_eq_mul]
      simp [hξ, InnerProductSpace.toDual_symm_apply]
    obtain ⟨z, hzZ, hzF, hzD⟩ := hopf_touch_ineq hu₀ hcvx hH hDφ hmin' (-(f (1, 0)), -ξ)
    have hkz : (-H z, z) ∈ closure (convexHull ℝ K) :=
      subset_closure (subset_convexHull ℝ K ⟨z, hzZ, hzF, rfl⟩)
    have h1 := hf2 _ hkz
    rw [hfsplit] at h1 hf1
    rw [hDsplit] at hzD
    simp only [inner_neg_left, inner_neg_right, real_inner_comm] at hzD
    have hc := real_inner_comm P ξ
    have hc2 := real_inner_comm z ξ
    nlinarith
  by_contra hneg
  push Not at hneg
  set η := -(D (1, 0) + H P) with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hCH : (0 : ℝ) < 1 + CH := by positivity
  set ε := η / (2 * (1 + CH)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨q', hq'hull, hdist⟩ := Metric.mem_closure_iff.mp hKmem ε hε0
  obtain ⟨ι, _, k, w, hksub, _, hwpos, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hq'hull
  have hkK : ∀ i, ∃ z ∈ hopfZ u₀, hopfF u₀ H p₀.1 p₀.2 z = hopfW u₀ H p₀.1 p₀.2 ∧
      k i = (-H z, z) := fun i => hksub ⟨i, rfl⟩
  choose z hzZ hzF hkz using hkK
  obtain ⟨-, hchord⟩ := hopf_chord hu₀ hH ht₀.1 (x₀ := x₀) (fun i => (hwpos i).le) hw1 hzZ hzF
  have hq1 : q'.1 = -∑ i, w i * H (z i) := by
    rw [← hsum]
    simp [hkz, Prod.fst_sum, Prod.smul_fst, Finset.sum_neg_distrib]
  have hq2 : q'.2 = ∑ i, w i • z i := by
    rw [← hsum]
    simp [hkz, Prod.snd_sum, Prod.smul_snd]
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hdist
  simp only at hdist
  have h1 : -ε < D (1, 0) - q'.1 := (abs_lt.mp hdist.1).1
  have h2 : |H P - H q'.2| ≤ CH * ‖P - q'.2‖ := by
    have := hH.dist_le_mul P q'.2
    rwa [Real.dist_eq, dist_eq_norm] at this
  have h3 : (CH : ℝ) * ‖P - q'.2‖ ≤ CH * ε :=
    mul_le_mul_of_nonneg_left hdist.2.le CH.2
  have h4 := (abs_le.mp h2).1
  rw [← hq2] at hchord
  rw [hq1] at h1
  have h5 : η = 2 * (1 + CH) * ε := by rw [hε]; field_simp
  linarith

end PDEBase.HamiltonJacobi

end
