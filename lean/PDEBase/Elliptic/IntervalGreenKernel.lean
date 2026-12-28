/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.IntervalSturmLiouville

/-!
# Green's Function for the One-Dimensional Sturm–Liouville Dirichlet Problem

Following Friedman, *Foundations of Modern Analysis* (`friedmanFoundationsModernAnalysis1982`,
Section 6.9, pp. 240–241), for the regular self-adjoint Sturm–Liouville operator
`L u = -(p u')' + q u` on `[0, 1]` with `p ∈ C¹`, `p ≥ α > 0`, `q ∈ C([0, 1])`, `q ≥ 0`, and
Dirichlet boundary conditions `u(0) = u(1) = 0`:

* `sturmLiouvilleGreenKernel`: constructs the Green's function `G(x, y)` from two classical `C²`
  solutions `v₀, v₁` of the homogeneous equation `-(p v')' + q v = 0` with `v₀(0) = 0, v₀(1) = 1`
  and `v₁(0) = 1, v₁(1) = 0` (via `interval_sturm_liouville_dirichlet_classical_regularity`)
  and their nonzero constant Wronskian `W₀ = p(x)(v₀'(x) v₁(x) - v₀(x) v₁'(x))`.
* `sturmLiouvilleGreenKernel_symm`: symmetry `G(x, y) = G(y, x)`.
* `sturmLiouvilleGreenKernel_continuousOn`: joint continuity of `G` on `[0, 1] × [0, 1]`.
* `sturmLiouvilleGreenKernel_solves`: for every `f` continuous on `[0, 1]`,
  `u(x) = ∫ y in 0..1, G(x, y) f(y)` extends to a `C²` solution of `-(p u')' + q u = f` with
  `u(0) = u(1) = 0`.
* `sturmLiouvilleGreenKernel_reproduces`: every `u ∈ C²` with `u(0) = u(1) = 0` satisfies
  `u(x) = ∫ y in 0..1, G(x, y) (L u)(y)` for all `x ∈ [0, 1]`.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace PDEBase.Elliptic

section HomogeneousSolutions

/-- Clamping a real number to `[0, 1]`. -/
private def clamp01' (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma continuous_clamp01' : Continuous clamp01' :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp01'_mem (x : ℝ) : clamp01' x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01'_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01' x = x := by
  dsimp only [clamp01']
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Helper: the derivative of a `C²` function is `C¹`. -/
private lemma contDiff_one_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  have hf' : ContDiff ℝ ((1 : ℕ) + 1) f := by convert hf; rfl
  exact (contDiff_succ_iff_deriv.mp hf').2.2

/-- Elementary Grönwall-type uniqueness for `-(p y')' + q y = 0` on `[0, 1]`: if `y ∈ C²` solves
`-(p y')' + q y = 0` on `[0, 1]` and `y(c) = 0`, `y'(c) = 0` at `c ∈ [0, 1]`, then `y(0) = 0`. -/
private lemma eq_zero_at_zero_of_ode_zero {p q y : ℝ → ℝ} {α c : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ p x)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) (hq_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q x)
    (hy : ContDiff ℝ 2 y)
    (hode : ∀ x ∈ Icc (0 : ℝ) 1, -deriv (fun t => p t * deriv y t) x + q x * y x = 0)
    (hc : c ∈ Icc (0 : ℝ) 1) (hyc : y c = 0) (hy'c : deriv y c = 0) : y 0 = 0 := by
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  let M : ℝ := max Q 0 + α⁻¹
  have hM_nn : 0 ≤ M := by positivity
  have hpy'_c1 : ContDiff ℝ 1 (fun t => p t * deriv y t) :=
    hp.mul (contDiff_one_deriv hy)
  let E : ℝ → ℝ := fun t => (p t * deriv y t) ^ 2 + (y t) ^ 2
  let F : ℝ → ℝ := fun t => Real.exp (M * t) * E t
  have hF_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt F
      (Real.exp (M * x) * (M * E x +
        (2 * (p x * deriv y x) * (q x * y x) + 2 * y x * deriv y x))) x := by
    intro x hx
    have hpy'_d : HasDerivAt (fun t => p t * deriv y t) (q x * y x) x := by
      have hd := (hpy'_c1.differentiable (by norm_num) x).hasDerivAt
      have heq : deriv (fun t => p t * deriv y t) x = q x * y x := by linarith [hode x hx]
      rwa [heq] at hd
    have hy_d : HasDerivAt y (deriv y x) x :=
      (hy.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x).hasDerivAt
    have hE_d : HasDerivAt E (2 * (p x * deriv y x) * (q x * y x) + 2 * y x * deriv y x) x := by
      have h1 := hpy'_d.pow 2
      have h2 := hy_d.pow 2
      convert h1.add h2 using 1
      ring
    have hexp_d : HasDerivAt (fun t => Real.exp (M * t)) (Real.exp (M * x) * M) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul M).exp
    convert hexp_d.mul hE_d using 1
    ring
  have hF_mono : MonotoneOn F (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun x hx => (hF_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc (0 : ℝ) 1 := interior_subset hx
      rw [(hF_deriv x hx').deriv]
      refine mul_nonneg (Real.exp_pos _).le ?_
      have hp_pos : α ≤ p x := hp_coer x hx'
      have hpx_pos : 0 < p x := lt_of_lt_of_le hα hp_pos
      have hq_le : q x ≤ max Q 0 := by
        have h1 := hQ x hx'
        rw [Real.norm_eq_abs] at h1
        exact (le_abs_self (q x)).trans (h1.trans (le_max_left Q 0))
      have hinv_le : (p x)⁻¹ ≤ α⁻¹ := inv_anti₀ hα hp_pos
      have hcoef : 0 ≤ q x + (p x)⁻¹ := add_nonneg (hq_nonneg x hx') (inv_nonneg.mpr hpx_pos.le)
      have hcoef_le : q x + (p x)⁻¹ ≤ M := add_le_add hq_le hinv_le
      have hrewrite : 2 * (p x * deriv y x) * (q x * y x) + 2 * y x * deriv y x =
          (q x + (p x)⁻¹) * (2 * (p x * deriv y x) * y x) := by
        field_simp [hpx_pos.ne']
      rw [hrewrite]
      have hab : -(E x) ≤ 2 * (p x * deriv y x) * y x := by
        dsimp only [E]
        nlinarith [sq_nonneg (p x * deriv y x + y x)]
      have hEnn : 0 ≤ E x := add_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith
  have hle : F 0 ≤ F c := hF_mono ⟨le_rfl, zero_le_one⟩ hc hc.1
  have hFc : F c = 0 := by simp [F, E, hyc, hy'c]
  have hF0 : F 0 = (p 0 * deriv y 0) ^ 2 + (y 0) ^ 2 := by simp [F, E]
  rw [hFc, hF0] at hle
  nlinarith [sq_nonneg (p 0 * deriv y 0), sq_nonneg (y 0)]

/-- A pair of homogeneous solutions `v₀, v₁` for `-(p v')' + q v = 0` on `[0, 1]` with
`v₀(0) = 0, v₀(1) = 1`, `v₁(0) = 1, v₁(1) = 0`, and nonzero constant Wronskian
`W₀ = p(x)(v₀'(x) v₁(x) - v₀(x) v₁'(x))`. -/
private structure HomogeneousBasis (p q : ℝ → ℝ) where
  v0 : ℝ → ℝ
  v1 : ℝ → ℝ
  W0 : ℝ
  hv0_c2 : ContDiff ℝ 2 v0
  hv1_c2 : ContDiff ℝ 2 v1
  hv0_0 : v0 0 = 0
  hv0_1 : v0 1 = 1
  hv1_0 : v1 0 = 1
  hv1_1 : v1 1 = 0
  hv0_ode : ∀ x ∈ Icc (0 : ℝ) 1, -deriv (fun t => p t * deriv v0 t) x + q x * v0 x = 0
  hv1_ode : ∀ x ∈ Icc (0 : ℝ) 1, -deriv (fun t => p t * deriv v1 t) x + q x * v1 x = 0
  hW0_ne : W0 ≠ 0
  hW0_eq : ∀ x ∈ Icc (0 : ℝ) 1, p x * (deriv v0 x * v1 x - v0 x * deriv v1 x) = W0

/-- Existence of a `HomogeneousBasis p q` using `interval_sturm_liouville_dirichlet_classical_regularity`. -/
private lemma exists_homogeneousBasis {p q : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ p x)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) (hq_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q x) :
    Nonempty (HomogeneousBasis p q) := by
  have hp'_cont : Continuous (deriv p) := hp.continuous_deriv le_rfl
  -- Construct `v0 = id + w0` where `L w0 = p' - q * id`, `w0(0) = w0(1) = 0`.
  have hf0_cont : ContinuousOn (fun x : ℝ => deriv p x - q x * x) (Icc (0 : ℝ) 1) :=
    hp'_cont.continuousOn.sub (hq.mul continuousOn_id)
  obtain ⟨w0, hw0_c2, hw0_0, hw0_1, hw0_ode, _, _⟩ :=
    interval_sturm_liouville_dirichlet_classical_regularity hα hp hp_coer hq hq_nonneg hf0_cont
  let v0 : ℝ → ℝ := fun x => x + w0 x
  have hv0_c2 : ContDiff ℝ 2 v0 := contDiff_id.add hw0_c2
  have hv0_0 : v0 0 = 0 := by simp [v0, hw0_0]
  have hv0_1 : v0 1 = 1 := by simp [v0, hw0_1]
  have hv0_deriv : ∀ x, deriv v0 x = 1 + deriv w0 x := fun x => by
    have hd1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hd2 : HasDerivAt w0 (deriv w0 x) x :=
      (hw0_c2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x).hasDerivAt
    exact (hd1.add hd2).deriv
  have hv0_ode : ∀ x ∈ Icc (0 : ℝ) 1, -deriv (fun t => p t * deriv v0 t) x + q x * v0 x = 0 := by
    intro x hx
    have hfun : (fun t => p t * deriv v0 t) = fun t => p t + p t * deriv w0 t := by
      ext t; rw [hv0_deriv t]; ring
    rw [hfun]
    have hd_p : HasDerivAt p (deriv p x) x := (hp.differentiable (by norm_num) x).hasDerivAt
    have hd_pw : HasDerivAt (fun t => p t * deriv w0 t) (deriv (fun t => p t * deriv w0 t) x) x :=
      ((hp.mul (contDiff_one_deriv hw0_c2)).differentiable (by norm_num) x).hasDerivAt
    have hadd : HasDerivAt (fun t => p t + p t * deriv w0 t)
        (deriv p x + deriv (fun t => p t * deriv w0 t) x) x := hd_p.add hd_pw
    rw [hadd.deriv]
    have h := hw0_ode x hx
    dsimp only [v0]
    linarith
  -- Construct `v1 = (1 - id) + w1` where `L w1 = -p' - q * (1 - id)`, `w1(0) = w1(1) = 0`.
  have hf1_cont : ContinuousOn (fun x : ℝ => -deriv p x - q x * (1 - x)) (Icc (0 : ℝ) 1) :=
    hp'_cont.continuousOn.neg.sub (hq.mul (continuousOn_const.sub continuousOn_id))
  obtain ⟨w1, hw1_c2, hw1_0, hw1_1, hw1_ode, _, _⟩ :=
    interval_sturm_liouville_dirichlet_classical_regularity hα hp hp_coer hq hq_nonneg hf1_cont
  let v1 : ℝ → ℝ := fun x => (1 - x) + w1 x
  have hv1_c2 : ContDiff ℝ 2 v1 := (contDiff_const.sub contDiff_id).add hw1_c2
  have hv1_0 : v1 0 = 1 := by simp [v1, hw1_0]
  have hv1_1 : v1 1 = 0 := by simp [v1, hw1_1]
  have hv1_deriv : ∀ x, deriv v1 x = -1 + deriv w1 x := fun x => by
    have hd1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      rw [zero_sub] at h
      exact h
    have hd2 : HasDerivAt w1 (deriv w1 x) x :=
      (hw1_c2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x).hasDerivAt
    exact (hd1.add hd2).deriv
  have hv1_ode : ∀ x ∈ Icc (0 : ℝ) 1, -deriv (fun t => p t * deriv v1 t) x + q x * v1 x = 0 := by
    intro x hx
    have hfun : (fun t => p t * deriv v1 t) = fun t => -p t + p t * deriv w1 t := by
      ext t; rw [hv1_deriv t]; ring
    rw [hfun]
    have hd_p : HasDerivAt (fun t => -p t) (-deriv p x) x :=
      (hp.differentiable (by norm_num) x).hasDerivAt.neg
    have hd_pw : HasDerivAt (fun t => p t * deriv w1 t) (deriv (fun t => p t * deriv w1 t) x) x :=
      ((hp.mul (contDiff_one_deriv hw1_c2)).differentiable (by norm_num) x).hasDerivAt
    have hadd : HasDerivAt (fun t => -p t + p t * deriv w1 t)
        (-deriv p x + deriv (fun t => p t * deriv w1 t) x) x := hd_p.add hd_pw
    rw [hadd.deriv]
    have h := hw1_ode x hx
    dsimp only [v1]
    linarith
  -- Wronskian `W x = p x * (v0' x * v1 x - v0 x * v1' x)` is constant on `[0, 1]`.
  let W : ℝ → ℝ := fun x => p x * (deriv v0 x * v1 x - v0 x * deriv v1 x)
  have hW_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt W 0 x := by
    intro x hx
    have hW_eq : W = fun t => (p t * deriv v0 t) * v1 t - v0 t * (p t * deriv v1 t) := by
      ext t; dsimp only [W]; ring
    rw [hW_eq]
    have hpv0_d : HasDerivAt (fun t => p t * deriv v0 t) (q x * v0 x) x := by
      have hd := ((hp.mul (contDiff_one_deriv hv0_c2)).differentiable (by norm_num) x).hasDerivAt
      have heq : deriv (fun t => p t * deriv v0 t) x = q x * v0 x := by linarith [hv0_ode x hx]
      rwa [heq] at hd
    have hpv1_d : HasDerivAt (fun t => p t * deriv v1 t) (q x * v1 x) x := by
      have hd := ((hp.mul (contDiff_one_deriv hv1_c2)).differentiable (by norm_num) x).hasDerivAt
      have heq : deriv (fun t => p t * deriv v1 t) x = q x * v1 x := by linarith [hv1_ode x hx]
      rwa [heq] at hd
    have hv0_d : HasDerivAt v0 (deriv v0 x) x :=
      (hv0_c2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x).hasDerivAt
    have hv1_d : HasDerivAt v1 (deriv v1 x) x :=
      (hv1_c2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x).hasDerivAt
    convert (hpv0_d.mul hv1_d).sub (hv0_d.mul hpv1_d) using 1
    ring
  have hW_const : ∀ x ∈ Icc (0 : ℝ) 1, W x = W 0 := by
    intro x hx
    exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun y hy => (hW_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one _ hy)
          (hW_deriv y hy).differentiableAt]
        ext z
        simp [(hW_deriv y hy).hasFDerivAt.fderiv])
      hx ⟨le_rfl, zero_le_one⟩
  -- Prove `W 0 ≠ 0`.
  have hW0_ne : W 0 ≠ 0 := by
    intro hW0
    have hW_zero : ∀ x ∈ Icc (0 : ℝ) 1, deriv v0 x * v1 x - v0 x * deriv v1 x = 0 := by
      intro x hx
      have h1 : p x * (deriv v0 x * v1 x - v0 x * deriv v1 x) = 0 := by
        rw [← hW0]; exact hW_const x hx
      have hpx_ne : p x ≠ 0 := (lt_of_lt_of_le hα (hp_coer x hx)).ne'
      exact (mul_eq_zero.mp h1).resolve_left hpx_ne
    -- Let `c = sInf {x ∈ [0, 1] | v1 x = 0}`.
    let Z : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | v1 x = 0}
    have hZ_ne : Z.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hv1_1⟩
    have hZ_bdd : BddBelow Z := ⟨0, fun x hx => hx.1.1⟩
    have hZ_closed : IsClosed Z :=
      isClosed_Icc.inter (isClosed_eq hv1_c2.continuous continuous_const)
    let c : ℝ := sInf Z
    have hc_mem : c ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have hc_Icc : c ∈ Icc (0 : ℝ) 1 := hc_mem.1
    have hv1_c : v1 c = 0 := hc_mem.2
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hc_Icc.1 with h0 | hpos
      · exfalso
        rw [← h0, hv1_0] at hv1_c
        norm_num at hv1_c
      · exact hpos
    have hv1_ne_on : ∀ x ∈ Ico (0 : ℝ) c, v1 x ≠ 0 := by
      intro x hx h0
      have hxZ : x ∈ Z := ⟨⟨hx.1, hx.2.le.trans hc_Icc.2⟩, h0⟩
      exact not_lt.mpr (csInf_le hZ_bdd hxZ) hx.2
    -- On `[0, c)`, `v0 / v1` has zero derivative, hence `v0 = 0` on `[0, c)`.
    have hv0_zero_on : ∀ x ∈ Ico (0 : ℝ) c, v0 x = 0 := by
      intro x hx
      have hq_deriv : ∀ t ∈ Ico (0 : ℝ) c, HasDerivAt (fun s => v0 s / v1 s) 0 t := by
        intro t ht
        have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans hc_Icc.2⟩
        have hd0 : HasDerivAt v0 (deriv v0 t) t :=
          (hv0_c2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) t).hasDerivAt
        have hd1 : HasDerivAt v1 (deriv v1 t) t :=
          (hv1_c2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) t).hasDerivAt
        have hdiv := hd0.div hd1 (hv1_ne_on t ht)
        rw [hW_zero t ht_Icc, zero_div] at hdiv
        exact hdiv
      have hconst : v0 x / v1 x = v0 0 / v1 0 :=
        (convex_Ico (0 : ℝ) c).is_const_of_fderivWithin_eq_zero
          (fun t ht => (hq_deriv t ht).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [fderivWithin_eq_fderiv (uniqueDiffOn_Ico (0 : ℝ) c _ ht)
              (hq_deriv t ht).differentiableAt]
            ext z
            simp [(hq_deriv t ht).hasFDerivAt.fderiv])
          hx ⟨le_rfl, hc_pos⟩
      rw [hv0_0, hv1_0, zero_div] at hconst
      exact (div_eq_zero_iff.mp hconst).resolve_right (hv1_ne_on x hx)
    -- Case 1: `c = 1` contradicts `v0 1 = 1` by continuity.
    rcases eq_or_lt_of_le hc_Icc.2 with hc1 | hclt1
    · have htend : Tendsto v0 (𝓝[<] (1 : ℝ)) (𝓝 (v0 1)) :=
        hv0_c2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hzero_tend : Tendsto v0 (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact (hv0_zero_on t ⟨ht.1.le, by linarith [ht.2, hc1]⟩).symm
      have hv01_0 : v0 1 = 0 := tendsto_nhds_unique htend hzero_tend
      linarith [hv0_1]
    · -- Case 2: `c < 1`. Integrate `L(v1) * v1 = 0` on `[c, 1]` to get `v1' = 0` on `[c, 1]`.
      have hpv1'_c1 : ContDiff ℝ 1 (fun t => p t * deriv v1 t) :=
        hp.mul (contDiff_one_deriv hv1_c2)
      have hderiv_prod : ∀ t ∈ Icc c 1,
          HasDerivAt (fun s => (p s * deriv v1 s) * v1 s)
            (q t * (v1 t) ^ 2 + p t * (deriv v1 t) ^ 2) t := by
        intro t ht
        have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨hc_Icc.1.trans ht.1, ht.2⟩
        have h1 : HasDerivAt (fun s => p s * deriv v1 s) (q t * v1 t) t := by
          have hd := (hpv1'_c1.differentiable (by norm_num) t).hasDerivAt
          have heq : deriv (fun s => p s * deriv v1 s) t = q t * v1 t := by linarith [hv1_ode t ht_Icc]
          rwa [heq] at hd
        have h2 : HasDerivAt v1 (deriv v1 t) t :=
          (hv1_c2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) t).hasDerivAt
        convert h1.mul h2 using 1
        ring
      have hint_zero : ∫ t in c..1, (q t * (v1 t) ^ 2 + p t * (deriv v1 t) ^ 2) = 0 := by
        have hcont : ContinuousOn (fun t => q t * (v1 t) ^ 2 + p t * (deriv v1 t) ^ 2) (Icc c 1) := by
          refine (hq.mono (Icc_subset_Icc_left hc_Icc.1) |>.mul (hv1_c2.continuous.pow 2).continuousOn).add ?_
          exact hp.continuous.continuousOn.mul
            ((hv1_c2.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).pow 2).continuousOn
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => (p s * deriv v1 s) * v1 s)
          (f' := fun t => q t * (v1 t) ^ 2 + p t * (deriv v1 t) ^ 2)
          (fun t ht => hderiv_prod t (by rwa [uIcc_of_le hclt1.le] at ht))
          (hcont.intervalIntegrable_of_Icc hclt1.le)
        rw [hv1_1, hv1_c] at hftc
        simpa using hftc
      -- Since `p t * (v1' t)^2 ≥ 0` and `q t * (v1 t)^2 ≥ 0` and the integrand is continuous on `[c, 1]`,
      -- it must vanish at `c`, hence `deriv v1 c = 0`.
      have hv1'_c : deriv v1 c = 0 := by
        by_contra hne
        have hpos_c : 0 < q c * (v1 c) ^ 2 + p c * (deriv v1 c) ^ 2 := by
          have h1 : 0 < p c * (deriv v1 c) ^ 2 :=
            mul_pos (lt_of_lt_of_le hα (hp_coer c hc_Icc)) (sq_pos_of_ne_zero hne)
          have h2 : 0 ≤ q c * (v1 c) ^ 2 := mul_nonneg (hq_nonneg c hc_Icc) (sq_nonneg _)
          linarith
        have hcont : ContinuousOn (fun t => q t * (v1 t) ^ 2 + p t * (deriv v1 t) ^ 2) (Icc c 1) := by
          refine (hq.mono (Icc_subset_Icc_left hc_Icc.1) |>.mul (hv1_c2.continuous.pow 2).continuousOn).add ?_
          exact hp.continuous.continuousOn.mul
            ((hv1_c2.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).pow 2).continuousOn
        have hnn : ∀ t ∈ Icc c 1, 0 ≤ q t * (v1 t) ^ 2 + p t * (deriv v1 t) ^ 2 := fun t ht => by
          have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hc_Icc.1.trans ht.1, ht.2⟩
          exact add_nonneg (mul_nonneg (hq_nonneg t ht') (sq_nonneg _))
            (mul_nonneg (lt_of_lt_of_le hα (hp_coer t ht')).le (sq_nonneg _))
        have hpos_int : 0 < ∫ t in c..1, (q t * (v1 t) ^ 2 + p t * (deriv v1 t) ^ 2) := by
          rw [intervalIntegral.integral_of_le hclt1.le]
          -- Find a small interval `[c, c + δ] ⊆ [c, 1]` where the integrand is `≥ val(c) / 2`.
          let val := q c * (v1 c) ^ 2 + p c * (deriv v1 c) ^ 2
          obtain ⟨r, hr_pos, hr⟩ :=
            Metric.continuousWithinAt_iff.mp (hcont c ⟨le_rfl, hclt1.le⟩) (val / 2) (half_pos hpos_c)
          let d := min 1 (c + r / 2)
          have hcd : c < d := lt_min hclt1 (by linarith)
          have hd1 : d ≤ 1 := min_le_left _ _
          have hlow : ∀ t ∈ Ioc c d, val / 2 ≤ q t * (v1 t) ^ 2 + p t * (deriv v1 t) ^ 2 := by
            intro t ht
            have ht_Icc : t ∈ Icc c 1 := ⟨ht.1.le, ht.2.trans hd1⟩
            have hdist : dist t c < r := by
              rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
              linarith [ht.2, min_le_right 1 (c + r / 2)]
            have hlt := hr ht_Icc hdist
            rw [Real.dist_eq, abs_lt] at hlt
            linarith [hlt.1]
          have hint_Ioc : IntegrableOn (fun t => q t * (v1 t) ^ 2 + p t * (deriv v1 t) ^ 2)
              (Ioc c 1) volume :=
            (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
          calc (0 : ℝ) < (d - c) * (val / 2) := mul_pos (sub_pos.mpr hcd) (half_pos hpos_c)
            _ = ∫ _ in Ioc c d, (val / 2) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.le)]
            _ ≤ ∫ t in Ioc c d, (q t * (v1 t) ^ 2 + p t * (deriv v1 t) ^ 2) :=
                setIntegral_mono_on (integrableOn_const (by simp)) (hint_Ioc.mono_set (Ioc_subset_Ioc_right hd1))
                  measurableSet_Ioc hlow
            _ ≤ ∫ t in Ioc c 1, (q t * (v1 t) ^ 2 + p t * (deriv v1 t) ^ 2) :=
                setIntegral_mono_set hint_Ioc
                  (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hnn t (Ioc_subset_Icc_self ht))
                  (Eventually.of_forall (Ioc_subset_Ioc_right hd1))
        linarith
      -- Now Grönwall gives `v1 0 = 0`, contradicting `v1 0 = 1`.
      have hv10_0 := eq_zero_at_zero_of_ode_zero hα hp hp_coer hq hq_nonneg hv1_c2 hv1_ode hc_Icc hv1_c hv1'_c
      linarith [hv1_0]
  exact ⟨⟨v0, v1, W 0, hv0_c2, hv1_c2, hv0_0, hv0_1, hv1_0, hv1_1, hv0_ode, hv1_ode, hW0_ne, hW_const⟩⟩

end HomogeneousSolutions

/-! ## 1. Green's function `sturmLiouvilleGreenKernel` and its properties -/

/-- **Green's function for the regular Sturm–Liouville Dirichlet problem on `[0, 1]`**
(Friedman, Section 6.9, eq. (6.9.10), p. 240): for `p ∈ C¹` with `p ≥ α > 0` on `[0, 1]` and
`q ∈ C([0, 1])` with `q ≥ 0`,
`G(x, y) = v₀(x) v₁(y) / W₀` for `x ≤ y` and `v₀(y) v₁(x) / W₀` for `y < x`,
where `v₀, v₁` are the classical homogeneous solutions with `v₀(0) = 0, v₀(1) = 1`,
`v₁(0) = 1, v₁(1) = 0` and `W₀ = p (v₀' v₁ - v₀ v₁')` is their constant nonzero Wronskian. -/
def sturmLiouvilleGreenKernel {p q : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ p x)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) (hq_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q x) :
    ℝ → ℝ → ℝ :=
  let B := (exists_homogeneousBasis hα hp hp_coer hq hq_nonneg).some
  fun x y => if x ≤ y then B.v0 x * B.v1 y / B.W0 else B.v0 y * B.v1 x / B.W0

/-- Symmetry of the Sturm–Liouville Green's function: `G(x, y) = G(y, x)` (Friedman, p. 240). -/
theorem sturmLiouvilleGreenKernel_symm {p q : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ p x)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) (hq_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q x)
    (x y : ℝ) :
    sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg x y =
      sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg y x := by
  dsimp only [sturmLiouvilleGreenKernel]
  by_cases hxy : x ≤ y
  · by_cases hyx : y ≤ x
    · have heq : x = y := le_antisymm hxy hyx
      subst heq; simp
    · simp [hxy, hyx]
  · have hyx : y ≤ x := (not_le.mp hxy).le
    simp [hxy, hyx]

/-- Joint continuity of the Sturm–Liouville Green's function on `[0, 1] × [0, 1]`
(Friedman, p. 240). -/
theorem sturmLiouvilleGreenKernel_continuousOn {p q : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ p x)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) (hq_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q x) :
    ContinuousOn (Function.uncurry (sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  dsimp only [sturmLiouvilleGreenKernel, Function.uncurry]
  set B := (exists_homogeneousBasis hα hp hp_coer hq hq_nonneg).some
  have h1 : Continuous (fun z : ℝ × ℝ => B.v0 z.1 * B.v1 z.2 / B.W0) :=
    ((B.hv0_c2.continuous.comp continuous_fst).mul
      (B.hv1_c2.continuous.comp continuous_snd)).div_const _
  have h2 : Continuous (fun z : ℝ × ℝ => B.v0 z.2 * B.v1 z.1 / B.W0) :=
    ((B.hv0_c2.continuous.comp continuous_snd).mul
      (B.hv1_c2.continuous.comp continuous_fst)).div_const _
  have hcont : Continuous (fun z : ℝ × ℝ =>
      if z.1 ≤ z.2 then B.v0 z.1 * B.v1 z.2 / B.W0 else B.v0 z.2 * B.v1 z.1 / B.W0) :=
    Continuous.if_le h1 h2 continuous_fst continuous_snd (fun z hz => by rw [hz])
  exact hcont.continuousOn

/-- **Solution representation via Green's function** (Friedman, Section 6.9, eq. (6.9.10), p. 240):
for any `f` continuous on `[0, 1]`, there exists a `C²` function `u : ℝ → ℝ` with `u(0) = u(1) = 0`
satisfying `u(x) = ∫ y in 0..1, G(x, y) f(y)` and `-(p u')'(x) + q(x) u(x) = f(x)` for all
`x ∈ [0, 1]`. -/
theorem sturmLiouvilleGreenKernel_solves {p q f : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ p x)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) (hq_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q x)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        u x = ∫ y in (0 : ℝ)..1, sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg x y * f y) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, -deriv (fun t => p t * deriv u t) x + q x * u x = f x) := by
  set B := (exists_homogeneousBasis hα hp hp_coer hq hq_nonneg).some with hB_def
  let fe : ℝ → ℝ := fun y => f (clamp01' y)
  have hfe_cont : Continuous fe := hf.comp_continuous continuous_clamp01' clamp01'_mem
  let I0 : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, B.v0 y * fe y
  let I1 : ℝ → ℝ := fun x => ∫ y in x..(1 : ℝ), B.v1 y * fe y
  have hv0fe_cont : Continuous (fun y => B.v0 y * fe y) := B.hv0_c2.continuous.mul hfe_cont
  have hv1fe_cont : Continuous (fun y => B.v1 y * fe y) := B.hv1_c2.continuous.mul hfe_cont
  have hI0_d : ∀ x, HasDerivAt I0 (B.v0 x * fe x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hv0fe_cont.intervalIntegrable _ _)
      (hv0fe_cont.stronglyMeasurableAtFilter _ _) hv0fe_cont.continuousAt
  have hI1_d : ∀ x, HasDerivAt I1 (-(B.v1 x * fe x)) x := fun x => by
    have h := intervalIntegral.integral_hasDerivAt_left (hv1fe_cont.intervalIntegrable x 1)
      (hv1fe_cont.stronglyMeasurableAtFilter _ _) hv1fe_cont.continuousAt
    exact h
  let u : ℝ → ℝ := fun x => (B.v1 x / B.W0) * I0 x + (B.v0 x / B.W0) * I1 x
  have hu_d : ∀ x, HasDerivAt u
      ((deriv B.v1 x / B.W0) * I0 x + (deriv B.v0 x / B.W0) * I1 x) x := by
    intro x
    have hv0_d : HasDerivAt B.v0 (deriv B.v0 x) x :=
      (B.hv0_c2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x).hasDerivAt
    have hv1_d : HasDerivAt B.v1 (deriv B.v1 x) x :=
      (B.hv1_c2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x).hasDerivAt
    have h1 := (hv1_d.div_const B.W0).mul (hI0_d x)
    have h2 := (hv0_d.div_const B.W0).mul (hI1_d x)
    convert h1.add h2 using 1
    ring
  have hu_deriv_eq : deriv u = fun x =>
      (deriv B.v1 x / B.W0) * I0 x + (deriv B.v0 x / B.W0) * I1 x :=
    funext fun x => (hu_d x).deriv
  have hI0_c1 : ContDiff ℝ 1 I0 :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hI0_d x).differentiableAt, by
      rw [show deriv I0 = fun x => B.v0 x * fe x from funext fun x => (hI0_d x).deriv]
      exact hv0fe_cont⟩
  have hI1_c1 : ContDiff ℝ 1 I1 :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (hI1_d x).differentiableAt, by
      rw [show deriv I1 = fun x => -(B.v1 x * fe x) from funext fun x => (hI1_d x).deriv]
      exact hv1fe_cont.neg⟩
  have hu_c2 : ContDiff ℝ 2 u := by
    change ContDiff ℝ ((1 : ℕ) + 1) u
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (hu_d x).differentiableAt, by simp, ?_⟩
    rw [hu_deriv_eq]
    have hv0'_c1 : ContDiff ℝ 1 (deriv B.v0) := contDiff_one_deriv B.hv0_c2
    have hv1'_c1 : ContDiff ℝ 1 (deriv B.v1) := contDiff_one_deriv B.hv1_c2
    exact ((hv1'_c1.div_const B.W0).mul hI0_c1).add ((hv0'_c1.div_const B.W0).mul hI1_c1)
  have hu0 : u 0 = 0 := by simp [u, I0, B.hv0_0]
  have hu1 : u 1 = 0 := by simp [u, I1, B.hv1_1]
  have hu_int : ∀ x ∈ Icc (0 : ℝ) 1,
      u x = ∫ y in (0 : ℝ)..1,
        sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg x y * f y := by
    intro x hx
    have hG_eq : ∀ y ∈ Icc (0 : ℝ) 1,
        sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg x y * f y =
          (if x ≤ y then B.v0 x * B.v1 y / B.W0 else B.v0 y * B.v1 x / B.W0) * fe y := by
      intro y hy
      simp only [sturmLiouvilleGreenKernel, ← hB_def, fe, clamp01'_eq hy]
    have hcont_G : ContinuousOn
        (fun y => sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg x y * f y) (Icc (0 : ℝ) 1) :=
      ((sturmLiouvilleGreenKernel_continuousOn hα hp hp_coer hq hq_nonneg).comp
        (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)).mul hf
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume)
      (hcont_G.mono (Icc_subset_Icc_right hx.2) |>.intervalIntegrable_of_Icc hx.1)
      (hcont_G.mono (Icc_subset_Icc_left hx.1) |>.intervalIntegrable_of_Icc hx.2)).symm
    rw [hsplit]
    have hleft : (∫ y in (0 : ℝ)..x,
        sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg x y * f y) =
        (B.v1 x / B.W0) * I0 x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx.1] at hy
      have hy1 : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
      rw [hG_eq y hy1]
      by_cases hxy : x ≤ y
      · have heq : x = y := le_antisymm hxy hy.2
        subst heq; simp; ring
      · simp [hxy]; ring
    have hright : (∫ y in x..(1 : ℝ),
        sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg x y * f y) =
        (B.v0 x / B.W0) * I1 x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx.2] at hy
      have hy1 : y ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1, hy.2⟩
      rw [hG_eq y hy1, if_pos hy.1]
      ring
    rw [hleft, hright]
  have hu_ode : ∀ x ∈ Icc (0 : ℝ) 1, -deriv (fun t => p t * deriv u t) x + q x * u x = f x := by
    intro x hx
    have hpu'_eq : (fun t => p t * deriv u t) = fun t =>
        ((p t * deriv B.v1 t) / B.W0) * I0 t + ((p t * deriv B.v0 t) / B.W0) * I1 t := by
      ext t; rw [hu_deriv_eq]; ring
    rw [hpu'_eq]
    have hpv0_d : HasDerivAt (fun t => p t * deriv B.v0 t) (q x * B.v0 x) x := by
      have hd := ((hp.mul (contDiff_one_deriv B.hv0_c2)).differentiable (by norm_num) x).hasDerivAt
      have heq : deriv (fun t => p t * deriv B.v0 t) x = q x * B.v0 x := by
        linarith [B.hv0_ode x hx]
      rwa [heq] at hd
    have hpv1_d : HasDerivAt (fun t => p t * deriv B.v1 t) (q x * B.v1 x) x := by
      have hd := ((hp.mul (contDiff_one_deriv B.hv1_c2)).differentiable (by norm_num) x).hasDerivAt
      have heq : deriv (fun t => p t * deriv B.v1 t) x = q x * B.v1 x := by
        linarith [B.hv1_ode x hx]
      rwa [heq] at hd
    have h1 := (hpv1_d.div_const B.W0).mul (hI0_d x)
    have h2 := (hpv0_d.div_const B.W0).mul (hI1_d x)
    have h12 : HasDerivAt
        (fun t => p t * deriv B.v1 t / B.W0 * I0 t + p t * deriv B.v0 t / B.W0 * I1 t)
        (((q x * B.v1 x / B.W0) * I0 x + (p x * deriv B.v1 x / B.W0) * (B.v0 x * fe x)) +
          ((q x * B.v0 x / B.W0) * I1 x + (p x * deriv B.v0 x / B.W0) * -(B.v1 x * fe x))) x :=
      h1.add h2
    rw [h12.deriv]
    have hW := B.hW0_eq x hx
    have hWne := B.hW0_ne
    have hfe_x : fe x = f x := by simp [fe, clamp01'_eq hx]
    rw [hfe_x]
    dsimp only [u]
    have hcancel : -(((q x * B.v1 x / B.W0) * I0 x +
        (p x * deriv B.v1 x / B.W0) * (B.v0 x * f x)) +
        ((q x * B.v0 x / B.W0) * I1 x +
        (p x * deriv B.v0 x / B.W0) * -(B.v1 x * f x))) +
        q x * ((B.v1 x / B.W0) * I0 x + (B.v0 x / B.W0) * I1 x) =
        (p x * (deriv B.v0 x * B.v1 x - B.v0 x * deriv B.v1 x) / B.W0) * f x := by ring
    rw [hcancel, hW, div_self hWne, one_mul]
  exact ⟨u, hu_c2, hu0, hu1, hu_int, hu_ode⟩

/-- **Reproducing formula for classical domain functions** (Friedman, Section 6.9, p. 240):
every `u ∈ C²` with `u(0) = u(1) = 0` is recovered from `f = -(p u')' + q u` via
`u(x) = ∫ y in 0..1, G(x, y) f(y)` for all `x ∈ [0, 1]`. -/
theorem sturmLiouvilleGreenKernel_reproduces {p q u : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hp : ContDiff ℝ 1 p) (hp_coer : ∀ x ∈ Icc (0 : ℝ) 1, α ≤ p x)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) (hq_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q x)
    (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    let f : ℝ → ℝ := fun x => -deriv (fun t => p t * deriv u t) x + q x * u x
    ∀ x ∈ Icc (0 : ℝ) 1,
      u x = ∫ y in (0 : ℝ)..1, sturmLiouvilleGreenKernel hα hp hp_coer hq hq_nonneg x y * f y := by
  intro f
  have hpu'_c1 : ContDiff ℝ 1 (fun t => p t * deriv u t) :=
    hp.mul (contDiff_one_deriv hu)
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (hpu'_c1.continuous_deriv le_rfl).neg.continuousOn.add (hq.mul hu.continuous.continuousOn)
  obtain ⟨u_sol, hu_sol_c2, hu_sol_0, hu_sol_1, hu_sol_int, hu_sol_ode⟩ :=
    sturmLiouvilleGreenKernel_solves hα hp hp_coer hq hq_nonneg hf_cont
  obtain ⟨u_ref, _, _, _, _, _, huniq⟩ :=
    interval_sturm_liouville_dirichlet_classical_regularity hα hp hp_coer hq hq_nonneg hf_cont
  intro x hx
  have h1 : u x = u_ref x := huniq u hu hu0 hu1 (fun _ _ => rfl) x hx
  have h2 : u_sol x = u_ref x := huniq u_sol hu_sol_c2 hu_sol_0 hu_sol_1 hu_sol_ode x hx
  rw [h1, ← h2, hu_sol_int x hx]

end PDEBase.Elliptic
