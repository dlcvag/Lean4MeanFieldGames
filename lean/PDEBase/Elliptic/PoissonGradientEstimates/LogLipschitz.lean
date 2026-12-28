/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.EuclideanLaplacian
import PDEBase.Elliptic.WeakMaximumPrinciple
import PDEBase.Elliptic.PoissonGradientEstimates.CubeAndFirstEstimate
import PDEBase.Elliptic.PoissonGradientEstimates.CubeSameDirection

/-!
# Gradient Estimates for Poisson's Equation: the Log-Lipschitz Estimate

Third part of `PDEBase.Elliptic.PoissonGradientEstimates`, after Gilbarg–Trudinger,
*Elliptic Partial Differential Equations of Second Order*, Section 3.4. It proves the
transverse-direction estimate `(3.19)` on a cube (private here) and Theorem 3.9, second estimate
`(3.20)`, pp. 39–41: `PDEBase.Elliptic.gt_poisson_gradient_log_lipschitz`.
-/

set_option autoImplicit false

namespace PDEBase.Elliptic

open Set Filter Topology Metric InnerProductSpace Laplacian
open scoped BigOperators

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **Gilbarg–Trudinger, estimate `(3.19)` (p. 40):**
Transverse-direction gradient difference bound on a cube `Q_d` (`i ≠ i₀`). -/
private lemma gt_poisson_cube_cross_dir_log_lipschitz {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d)
    {u f : E n → ℝ}
    (hu : ContDiffOn ℝ 2 u {x | ∀ j : Fin n, |x j| < d})
    (hΔ : ∀ x ∈ {x : E n | ∀ j : Fin n, |x j| < d}, Δ u x = f x)
    {M N μ : ℝ} (hM0 : 0 ≤ M) (hN0 : 0 ≤ N) (hμ0 : 0 ≤ μ)
    (hM : ∀ x ∈ {x : E n | ∀ j : Fin n, |x j| < d}, |u x| ≤ M)
    (hN : ∀ x ∈ {x : E n | ∀ j : Fin n, |x j| < d}, |f x| ≤ N)
    (hμ : ∀ x ∈ {x : E n | ∀ j : Fin n, |x j| < d}, ∀ j : Fin n,
      |fderiv ℝ u x (EuclideanSpace.single j 1)| ≤ μ)
    {i : Fin n} (hi0 : i ≠ ⟨0, hn⟩)
    {y : ℝ} (hy0 : 0 < y) (hyd : y < d / 2) :
    let i₀ : Fin n := ⟨0, hn⟩
    (1 / 2 : ℝ) * |fderiv ℝ u (y • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i 1) -
        fderiv ℝ u ((-y) • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i 1)| ≤
      (4 * μ / d) * y +
        (2 / 3 : ℝ) * (N + 8 * (n : ℝ) * M / d ^ 2) * y * Real.log (2 * d / y) := by
  intro i₀
  have hi0' : i ≠ i₀ := hi0
  let Q : Set (E n) := {x | ∀ j : Fin n, |x j| < d}
  have hQ_open : IsOpen Q := by
    rw [show Q = {x : E n | ∀ j : Fin n, -d < x j ∧ x j < d} by ext x; simp [Q, abs_lt]]
    exact isOpen_openBox _ _
  let a' : Fin n → ℝ := fun j => if j = i ∨ j = i₀ then 0 else -(d / 2)
  let b' : Fin n → ℝ := fun _ => d / 2
  let Q' : Set (E n) := {x | ∀ j : Fin n, a' j < x j ∧ x j < b' j}
  have hQ'_open : IsOpen Q' := isOpen_openBox a' b'
  have hQ'_bdd : Bornology.IsBounded Q' := isBounded_openBox a' b'
  have hQ'_ne : Q'.Nonempty := by
    refine ⟨(d / 4) • (EuclideanSpace.single i 1 + EuclideanSpace.single i₀ 1), fun j => ?_⟩
    dsimp [a', b']
    by_cases h1 : j = i
    · subst h1; simp [hi0']; constructor <;> linarith
    · by_cases h2 : j = i₀
      · subst h2; simp [h1]; constructor <;> linarith
      · simp [h1, h2]; linarith
  have hQ'_cl : closure Q' = {x : E n | ∀ j : Fin n, a' j ≤ x j ∧ x j ≤ b' j} :=
    closure_openBox fun j => by dsimp [a', b']; split_ifs <;> linarith
  have hQ'_cl_sub : closure Q' ⊆ Q := fun x hx j => by
    rw [hQ'_cl] at hx
    have hj := hx j
    dsimp [a', b'] at hj
    split_ifs at hj <;> rw [abs_lt] <;> constructor <;> linarith [hj.1, hj.2]
  let Ri := reflectCoord i
  let R0 := reflectCoord i₀
  let Ri0 : E n ≃ₗᵢ[ℝ] E n := Ri.trans R0
  have hR_Q : ∀ (R : E n ≃ₗᵢ[ℝ] E n) (k : Fin n), R = reflectCoord k →
      ∀ x ∈ Q, R x ∈ Q := fun R k hR x hx j => by
    subst hR; rw [reflectCoord_apply]; split_ifs <;> simpa using hx j
  have hRi_cl : ∀ x ∈ closure Q', Ri x ∈ Q := fun x hx => hR_Q Ri i rfl x (hQ'_cl_sub hx)
  have hR0_cl : ∀ x ∈ closure Q', R0 x ∈ Q := fun x hx => hR_Q R0 i₀ rfl x (hQ'_cl_sub hx)
  have hRi0_cl : ∀ x ∈ closure Q', Ri0 x ∈ Q := fun x hx =>
    hR_Q R0 i₀ rfl (Ri x) (hRi_cl x hx)
  -- `φ(x) = (1/4)(u x - u (Ri x) - u (R0 x) + u (Ri0 x))`
  let φ : E n → ℝ := fun x => (1 / 4 : ℝ) * (u x - u (Ri x) - u (R0 x) + u (Ri0 x))
  have hu1 : ContDiffOn ℝ 2 u Q' := hu.mono fun x hx => hQ'_cl_sub (subset_closure hx)
  have hu2 : ContDiffOn ℝ 2 (fun x => u (Ri x)) Q' :=
    hu.comp Ri.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffOn
      fun x hx => hRi_cl x (subset_closure hx)
  have hu3 : ContDiffOn ℝ 2 (fun x => u (R0 x)) Q' :=
    hu.comp R0.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffOn
      fun x hx => hR0_cl x (subset_closure hx)
  have hu4 : ContDiffOn ℝ 2 (fun x => u (Ri0 x)) Q' :=
    hu.comp Ri0.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffOn
      fun x hx => hRi0_cl x (subset_closure hx)
  have hφ_c2 : ContDiffOn ℝ 2 φ Q' := contDiffOn_const.mul (((hu1.sub hu2).sub hu3).add hu4)
  have hφ_cont : ContinuousOn φ (closure Q') :=
    continuousOn_const.mul ((((hu.continuousOn.mono hQ'_cl_sub).sub
      (hu.continuousOn.comp Ri.continuous.continuousOn hRi_cl)).sub
      (hu.continuousOn.comp R0.continuous.continuousOn hR0_cl)).add
      (hu.continuousOn.comp Ri0.continuous.continuousOn hRi0_cl))
  have hΔφ : ∀ x ∈ Q', |Δ φ x| ≤ N := by
    intro x hx
    have hxcl := subset_closure hx
    have hval : Δ φ x = (1 / 4 : ℝ) * (f x - f (Ri x) - f (R0 x) + f (Ri0 x)) := by
      dsimp [φ]
      rw [laplacian_const_mul_on hQ'_open (1 / 4) (((hu1.sub hu2).sub hu3).add hu4) hx,
        laplacian_add_on hQ'_open ((hu1.sub hu2).sub hu3) hu4 hx,
        laplacian_sub_on hQ'_open (hu1.sub hu2) hu3 hx,
        laplacian_sub_on hQ'_open hu1 hu2 hx]
      have hL2 : Δ (fun y => u (Ri y)) x = Δ u (Ri x) := by
        simpa using laplacian_comp_isometry hQ_open hu 0 Ri (by simpa using hRi_cl x hxcl)
      have hL3 : Δ (fun y => u (R0 y)) x = Δ u (R0 x) := by
        simpa using laplacian_comp_isometry hQ_open hu 0 R0 (by simpa using hR0_cl x hxcl)
      have hL4 : Δ (fun y => u (Ri0 y)) x = Δ u (Ri0 x) := by
        simpa using laplacian_comp_isometry hQ_open hu 0 Ri0 (by simpa using hRi0_cl x hxcl)
      rw [hL2, hL3, hL4, hΔ x (hQ'_cl_sub hxcl), hΔ (Ri x) (hRi_cl x hxcl),
        hΔ (R0 x) (hR0_cl x hxcl), hΔ (Ri0 x) (hRi0_cl x hxcl)]
    rw [hval, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hf1 := hN x (hQ'_cl_sub hxcl)
    have hf2 := hN (Ri x) (hRi_cl x hxcl)
    have hf3 := hN (R0 x) (hR0_cl x hxcl)
    have hf4 := hN (Ri0 x) (hRi0_cl x hxcl)
    have := abs_add_le (f x - f (Ri x) - f (R0 x)) (f (Ri0 x))
    have := abs_sub (f x - f (Ri x)) (f (R0 x))
    have := abs_sub (f x) (f (Ri x))
    linarith
  -- Barrier `ψ`.
  let S_other : Finset (Fin n) := (Finset.univ.erase i).erase i₀
  let k : ℝ := (2 / 3 : ℝ) * (N + 8 * (n : ℝ) * M / d ^ 2)
  have hk0 : 0 ≤ k := by positivity
  let ψ : E n → ℝ := fun x =>
    (4 * M / d ^ 2) * (∑ j ∈ S_other, (x j) ^ 2) +
      (4 * μ / d) * (x i * x i₀) + k * logBarrier d i i₀ x
  have hlog_c2 : ContDiffOn ℝ 2 (logBarrier d i i₀) Q' :=
    contDiffOn_logBarrier hd i i₀ fun x hx => by
      have hi := hx i; have h0 := hx i₀
      simp only [a', b', true_or, or_true, ↓reduceIte] at hi h0
      exact ⟨hi.1, h0.1⟩
  have hψ_c2 : ContDiffOn ℝ 2 ψ Q' :=
    ((contDiffOn_const.mul (by fun_prop)).add (contDiffOn_const.mul (by fun_prop))).add
      (contDiffOn_const.mul hlog_c2)
  have hlog_cont : ContinuousOn (logBarrier d i i₀) (closure Q') :=
    continuousOn_logBarrier hd i i₀ fun x hx => by
      rw [hQ'_cl] at hx
      have hi := hx i; have h0 := hx i₀
      simp only [a', b', true_or, or_true, ↓reduceIte] at hi h0
      exact ⟨hi.1, h0.1, by linarith [hi.2, h0.2]⟩
  have hψ_cont : ContinuousOn ψ (closure Q') :=
    ((continuousOn_const.mul (by fun_prop)).add (continuousOn_const.mul (by fun_prop))).add
      (continuousOn_const.mul hlog_cont)
  -- `Δ ψ ≤ -N` on `Q'`.
  have hΔψ : ∀ x ∈ Q', Δ ψ x ≤ -N := by
    intro x hx
    have hi := hx i; have h0 := hx i₀
    simp only [a', b', true_or, or_true, ↓reduceIte] at hi h0
    rw [laplacian_eq_sum_fderiv_euclidean]
    have hpt : ∀ j : Fin n, fderiv ℝ (fderiv ℝ ψ) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
        (4 * M / d ^ 2) * (if j ∈ S_other then 2 else 0) +
          k * fderiv ℝ (fderiv ℝ (logBarrier d i i₀)) x
            (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := fun j => by
      dsimp [ψ]
      rw [second_fderiv_sum hQ'_open
        ((contDiffOn_const.mul (by fun_prop)).add (contDiffOn_const.mul (by fun_prop)))
        (contDiffOn_const.mul hlog_c2) hx,
        second_fderiv_sum hQ'_open (contDiffOn_const.mul (by fun_prop))
          (contDiffOn_const.mul (by fun_prop)) hx,
        second_fderiv_const_mul hQ'_open (4 * M / d ^ 2) (by fun_prop) hx,
        second_fderiv_const_mul hQ'_open (4 * μ / d) (by fun_prop) hx,
        second_fderiv_const_mul hQ'_open k hlog_c2 hx,
        second_fderiv_sum_sq, second_fderiv_coord_prod hi0]
      ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hsum1 : ∑ j : Fin n, (4 * M / d ^ 2) * (if j ∈ S_other then 2 else 0) ≤
        8 * (n : ℝ) * M / d ^ 2 := by
      have hterm : ∀ j : Fin n, (4 * M / d ^ 2) * (if j ∈ S_other then 2 else 0) =
          if j ∈ S_other then 8 * M / d ^ 2 else 0 := fun j => by
        by_cases hj : j ∈ S_other
        · simp [hj]; ring
        · simp [hj]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (S_other.card : ℝ) ≤ n := by
        have hle : S_other.card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_univ S_other
        rw [Finset.card_univ, Fintype.card_fin] at hle
        exact_mod_cast hle
      have hnonneg : 0 ≤ 8 * M / d ^ 2 := by positivity
      calc (S_other.card : ℝ) * (8 * M / d ^ 2) ≤ (n : ℝ) * (8 * M / d ^ 2) :=
            mul_le_mul_of_nonneg_right hcard hnonneg
        _ = 8 * (n : ℝ) * M / d ^ 2 := by ring
    have hsum2 : ∑ j : Fin n, k * fderiv ℝ (fderiv ℝ (logBarrier d i i₀)) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) ≤ -(3 / 2 : ℝ) * k := by
      rw [← Finset.mul_sum]
      have hlog_sum : ∑ j : Fin n, fderiv ℝ (fderiv ℝ (logBarrier d i i₀)) x
          (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) ≤ -(3 / 2 : ℝ) := by
        simp_rw [second_fderiv_logBarrier hd hi0' hi.1 h0.1]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0'.symm, Finset.mem_univ i₀⟩)]
        have hzero : ∑ j ∈ (Finset.univ.erase i).erase i₀,
            (if j = i then -(x i₀ * (x i + 2 * x i₀)) / (x i + x i₀) ^ 2
             else if j = i₀ then -(x i * (2 * x i + x i₀)) / (x i + x i₀) ^ 2
             else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hj0 := (Finset.mem_erase.mp hj).1
            have hji := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [hji, hj0]
        rw [hzero, add_zero]
        simp only [hi0'.symm, ↓reduceIte]
        have hpos : 0 < (x i + x i₀) ^ 2 := sq_pos_of_pos (by linarith [hi.1, h0.1])
        rw [show -(x i₀ * (x i + 2 * x i₀)) / (x i + x i₀) ^ 2 +
            -(x i * (2 * x i + x i₀)) / (x i + x i₀) ^ 2 =
            -(2 * x i ^ 2 + 2 * x i * x i₀ + 2 * x i₀ ^ 2) / (x i + x i₀) ^ 2 by ring]
        rw [div_le_iff₀ hpos]
        nlinarith [sq_nonneg (x i - x i₀)]
      nlinarith
    have hk_eq : 8 * (n : ℝ) * M / d ^ 2 + -(3 / 2 : ℝ) * k = -N := by dsimp [k]; ring
    linarith
  -- Boundary inequality `|φ x| ≤ ψ x` on `frontier Q'`.
  have hbdry : ∀ x ∈ frontier Q', |φ x| ≤ ψ x := by
    intro x hx
    have hx_cl : x ∈ closure Q' := hx.1
    rw [hQ'_cl] at hx_cl
    have hi := hx_cl i; have h0 := hx_cl i₀
    simp only [a', b', true_or, or_true, ↓reduceIte] at hi h0
    have hsum_nonneg : 0 ≤ (4 * M / d ^ 2) * ∑ j ∈ S_other, (x j) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hprod_nonneg : 0 ≤ (4 * μ / d) * (x i * x i₀) :=
      mul_nonneg (by positivity) (mul_nonneg hi.1 h0.1)
    have hlog_nonneg : 0 ≤ k * logBarrier d i i₀ x := by
      refine mul_nonneg hk0 ?_
      dsimp [logBarrier]
      by_cases hs : x i + x i₀ = 0
      · simp [show x i = 0 by linarith]
      · have hpos : 0 < x i + x i₀ := lt_of_le_of_ne (by linarith) (Ne.symm hs)
        have hge1 : (1 : ℝ) ≤ 2 * d / (x i + x i₀) := by
          rw [le_div_iff₀ hpos]; linarith [hi.2, h0.2]
        exact mul_nonneg (mul_nonneg hi.1 h0.1) (Real.log_nonneg hge1)
    by_cases hxi0 : x i = 0
    · have hRi : Ri x = x := by
        ext j; rw [reflectCoord_apply]; by_cases h : j = i
        · subst h; simp [hxi0]
        · simp [h]
      have hRi0 : Ri0 x = R0 x := by simp [Ri0, hRi]
      have hφ0 : φ x = 0 := by dsimp [φ]; rw [hRi, hRi0]; ring
      rw [hφ0, abs_zero]; dsimp [ψ]; linarith
    · by_cases hx00 : x i₀ = 0
      · have hR0 : R0 x = x := by
          ext j; rw [reflectCoord_apply]; by_cases h : j = i₀
          · subst h; simp [hx00]
          · simp [h]
        have hRi0 : Ri0 x = Ri x := by
          ext j; change R0 (Ri x) j = Ri x j
          rw [reflectCoord_apply]
          by_cases h : j = i₀
          · subst h; rw [reflectCoord_apply]; simp [hx00]
          · simp [h]
        have hφ0 : φ x = 0 := by dsimp [φ]; rw [hR0, hRi0]; ring
        rw [hφ0, abs_zero]; dsimp [ψ]; linarith
      · have hx_not_Q' : x ∉ Q' := by rw [frontier, hQ'_open.interior_eq] at hx; exact hx.2
        by_cases hxid : x i = d / 2
        · -- MVT in coordinate `i₀` for `u x - u (R0 x)` and `u (Ri x) - u (Ri0 x)`.
          have hmvt_0 : ∀ z : E n, (∀ j : Fin n, |z j| ≤ d / 2) → z i₀ = x i₀ →
              |u z - u (R0 z)| ≤ 2 * μ * x i₀ := fun z hz hz0 => by
            let base : E n := WithLp.toLp 2 fun j => if j = i₀ then 0 else z j
            have hseg : ∀ t ∈ Icc (-x i₀) (x i₀),
                base + t • EuclideanSpace.single i₀ 1 ∈ Q := fun t ht j => by
              by_cases hj : j = i₀
              · subst hj
                have hval : (base + t • EuclideanSpace.single i₀ (1 : ℝ)) i₀ = t := by simp [base]
                rw [hval]
                have := abs_le.mpr ht
                linarith [h0.2]
              · have hval : (base + t • EuclideanSpace.single i₀ (1 : ℝ)) j = z j := by
                  simp [base, hj]
                rw [hval]
                linarith [hz j]
            have h1 := mvt_coord_diff hQ_open hu (a := -x i₀) (b := x i₀) (μ := μ)
              (by linarith [h0.1]) hseg (fun t ht => hμ _ (hseg t ht) i₀)
            have heq1 : base + x i₀ • EuclideanSpace.single i₀ 1 = z := by
              ext j; by_cases hj : j = i₀
              · subst hj; simp [base, hz0]
              · simp [base, hj]
            have heq2 : base + (-x i₀) • EuclideanSpace.single i₀ 1 = R0 z := by
              ext j; rw [reflectCoord_apply]; by_cases hj : j = i₀
              · subst hj; simp [base, hz0]
              · simp [base, hj]
            rw [heq1, heq2] at h1
            linarith
          have hbd_x : ∀ j : Fin n, |x j| ≤ d / 2 := fun j => by
            have hj := hx_cl j; dsimp [a', b'] at hj
            split_ifs at hj <;> rw [abs_le] <;> constructor <;> linarith [hj.1, hj.2]
          have hbd_Ri : ∀ j : Fin n, |Ri x j| ≤ d / 2 := fun j => by
            rw [reflectCoord_apply]; split_ifs <;> simpa using hbd_x j
          have h1 := hmvt_0 x hbd_x rfl
          have h2 := hmvt_0 (Ri x) hbd_Ri (by dsimp [Ri]; rw [reflectCoord_apply]; simp [hi0'.symm])
          have hφ_bd : |φ x| ≤ μ * x i₀ := by
            dsimp [φ]
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            have hrew : u x - u (Ri x) - u (R0 x) + u (Ri0 x) =
                (u x - u (R0 x)) - (u (Ri x) - u (R0 (Ri x))) := by
              change u x - u (Ri x) - u (R0 x) + u (R0 (Ri x)) = _
              ring
            rw [hrew]
            have := abs_sub (u x - u (R0 x)) (u (Ri x) - u (R0 (Ri x)))
            linarith
          have hμ_ge : μ * x i₀ ≤ (4 * μ / d) * (x i * x i₀) := by
            rw [hxid]
            have : (4 * μ / d) * (d / 2 * x i₀) = 2 * (μ * x i₀) := by field_simp [hd.ne']; ring
            linarith [mul_nonneg hμ0 h0.1]
          dsimp [ψ]; linarith
        · by_cases hx0d : x i₀ = d / 2
          · -- MVT in coordinate `i` for `u x - u (Ri x)` and `u (R0 x) - u (Ri0 x)`.
            have hmvt_i : ∀ z : E n, (∀ j : Fin n, |z j| ≤ d / 2) → z i = x i →
                |u z - u (Ri z)| ≤ 2 * μ * x i := fun z hz hzi => by
              let base : E n := WithLp.toLp 2 fun j => if j = i then 0 else z j
              have hseg : ∀ t ∈ Icc (-x i) (x i),
                  base + t • EuclideanSpace.single i 1 ∈ Q := fun t ht j => by
                by_cases hj : j = i
                · subst hj
                  have hval : (base + t • EuclideanSpace.single j (1 : ℝ)) j = t := by simp [base]
                  rw [hval]
                  have := abs_le.mpr ht
                  linarith [hi.2]
                · have hval : (base + t • EuclideanSpace.single i (1 : ℝ)) j = z j := by
                    simp [base, hj]
                  rw [hval]
                  linarith [hz j]
              have h1 := mvt_coord_diff hQ_open hu (a := -x i) (b := x i) (μ := μ)
                (by linarith [hi.1]) hseg (fun t ht => hμ _ (hseg t ht) i)
              have heq1 : base + x i • EuclideanSpace.single i 1 = z := by
                ext j; by_cases hj : j = i
                · subst hj; simp [base, hzi]
                · simp [base, hj]
              have heq2 : base + (-x i) • EuclideanSpace.single i 1 = Ri z := by
                ext j; rw [reflectCoord_apply]; by_cases hj : j = i
                · subst hj; simp [base, hzi]
                · simp [base, hj]
              rw [heq1, heq2] at h1
              linarith
            have hbd_x : ∀ j : Fin n, |x j| ≤ d / 2 := fun j => by
              have hj := hx_cl j; dsimp [a', b'] at hj
              split_ifs at hj <;> rw [abs_le] <;> constructor <;> linarith [hj.1, hj.2]
            have hbd_R0 : ∀ j : Fin n, |R0 x j| ≤ d / 2 := fun j => by
              rw [reflectCoord_apply]; split_ifs <;> simpa using hbd_x j
            have hcomm : Ri0 x = Ri (R0 x) := by
              ext j; change R0 (Ri x) j = Ri (R0 x) j
              rw [reflectCoord_apply, reflectCoord_apply, reflectCoord_apply, reflectCoord_apply]
              by_cases h1 : j = i₀
              · subst h1; simp [hi0'.symm]
              · by_cases h2 : j = i
                · subst h2; simp [hi0']
                · simp [h1, h2]
            have h1 := hmvt_i x hbd_x rfl
            have h2 := hmvt_i (R0 x) hbd_R0 (by dsimp [R0]; rw [reflectCoord_apply]; simp [hi0'])
            have hφ_bd : |φ x| ≤ μ * x i := by
              dsimp [φ]
              rw [hcomm, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
              have hrew : u x - u (Ri x) - u (R0 x) + u (Ri (R0 x)) =
                  (u x - u (Ri x)) - (u (R0 x) - u (Ri (R0 x))) := by ring
              rw [hrew]
              have := abs_sub (u x - u (Ri x)) (u (R0 x) - u (Ri (R0 x)))
              linarith
            have hμ_ge : μ * x i ≤ (4 * μ / d) * (x i * x i₀) := by
              rw [hx0d]
              have : (4 * μ / d) * (x i * (d / 2)) = 2 * (μ * x i) := by field_simp [hd.ne']; ring
              linarith [mul_nonneg hμ0 hi.1]
            dsimp [ψ]; linarith
          · -- Some `j ∈ S_other` satisfies `|x j| = d / 2`.
            have hex_j : ∃ j ∈ S_other, |x j| = d / 2 := by
              by_contra hall
              push Not at hall
              apply hx_not_Q'
              intro j
              by_cases hji : j = i
              · subst hji; simp only [a', b', true_or, ↓reduceIte]
                exact ⟨lt_of_le_of_ne hi.1 (Ne.symm hxi0), lt_of_le_of_ne hi.2 hxid⟩
              · by_cases hj0 : j = i₀
                · subst hj0; simp only [a', b', or_true, ↓reduceIte]
                  exact ⟨lt_of_le_of_ne h0.1 (Ne.symm hx00), lt_of_le_of_ne h0.2 hx0d⟩
                · have hjS : j ∈ S_other :=
                    Finset.mem_erase.mpr ⟨hj0, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
                  have hcl := hx_cl j
                  simp only [a', b', hji, hj0, or_self, ↓reduceIte] at hcl ⊢
                  exact abs_lt.mp (lt_of_le_of_ne (abs_le.mpr hcl) (hall j hjS))
            obtain ⟨j, hjS, hxjd⟩ := hex_j
            have hsq_le : (d / 2) ^ 2 ≤ ∑ l ∈ S_other, (x l) ^ 2 := by
              have h1 := Finset.single_le_sum (fun l _ => sq_nonneg (x l)) hjS
              rw [← sq_abs (x j), hxjd] at h1
              exact h1
            have hφ_M : |φ x| ≤ M := by
              dsimp [φ]
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
              have hu1' := hM x (hQ'_cl_sub hx.1)
              have hu2' := hM (Ri x) (hRi_cl x hx.1)
              have hu3' := hM (R0 x) (hR0_cl x hx.1)
              have hu4' := hM (Ri0 x) (hRi0_cl x hx.1)
              have := abs_add_le (u x - u (Ri x) - u (R0 x)) (u (Ri0 x))
              have := abs_sub (u x - u (Ri x)) (u (R0 x))
              have := abs_sub (u x) (u (Ri x))
              linarith
            have hM_le : M ≤ (4 * M / d ^ 2) * ∑ l ∈ S_other, (x l) ^ 2 :=
              calc M = (4 * M / d ^ 2) * (d / 2) ^ 2 := by field_simp [hd.ne']; ring
                _ ≤ (4 * M / d ^ 2) * ∑ l ∈ S_other, (x l) ^ 2 :=
                    mul_le_mul_of_nonneg_left hsq_le (by positivity)
            dsimp [ψ]; linarith
  -- Apply `diag_min_principle` to `ψ ± φ` on `Q'`.
  have hle_pos : ∀ x ∈ closure Q', 0 ≤ ψ x + φ x := by
    refine diag_min_principle hn hQ'_open hQ'_bdd hQ'_ne (c := fun _ => 1) zero_lt_one
      (fun _ => le_rfl) (hψ_c2.add hφ_c2) (hψ_cont.add hφ_cont)
      (fun x hx => ?_) (fun x hx => by linarith [neg_abs_le (φ x), hbdry x hx])
    have hsum : ∑ j : Fin n, (1 : ℝ) * fderiv ℝ (fderiv ℝ (fun z => ψ z + φ z)) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = Δ (fun z => ψ z + φ z) x := by
      simp [laplacian_eq_sum_fderiv_euclidean]
    rw [hsum, laplacian_add_on hQ'_open hψ_c2 hφ_c2 hx]
    linarith [hΔψ x hx, le_abs_self (Δ φ x), hΔφ x hx]
  have hle_neg : ∀ x ∈ closure Q', 0 ≤ ψ x - φ x := by
    refine diag_min_principle hn hQ'_open hQ'_bdd hQ'_ne (c := fun _ => 1) zero_lt_one
      (fun _ => le_rfl) (hψ_c2.sub hφ_c2) (hψ_cont.sub hφ_cont)
      (fun x hx => ?_) (fun x hx => by linarith [le_abs_self (φ x), hbdry x hx])
    have hsum : ∑ j : Fin n, (1 : ℝ) * fderiv ℝ (fderiv ℝ (fun z => ψ z - φ z)) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = Δ (fun z => ψ z - φ z) x := by
      simp [laplacian_eq_sum_fderiv_euclidean]
    rw [hsum, laplacian_sub_on hQ'_open hψ_c2 hφ_c2 hx]
    linarith [hΔψ x hx, neg_abs_le (Δ φ x), hΔφ x hx]
  -- Evaluate at `xz z = z • single i 1 + y • single i₀ 1`, divide by `z`, let `z → 0⁺`.
  let xz : ℝ → E n := fun z =>
    z • EuclideanSpace.single i 1 + y • EuclideanSpace.single i₀ 1
  have hbound_z : ∀ z ∈ Ioo (0 : ℝ) (d / 2),
      |φ (xz z) / z| ≤ (4 * μ / d) * y + k * y * Real.log (2 * d / (z + y)) := by
    intro z hz
    have hxz_cl : xz z ∈ closure Q' := by
      rw [hQ'_cl]; intro j; dsimp [xz, a', b']
      by_cases h1 : j = i
      · subst h1; simp [hi0', hz.1.le, hz.2.le]
      · by_cases h2 : j = i₀
        · subst h2; simp [h1, hy0.le, hyd.le]
        · simp [h1, h2]; linarith
    have habs : |φ (xz z)| ≤ ψ (xz z) :=
      abs_le.mpr ⟨by linarith [hle_pos (xz z) hxz_cl], by linarith [hle_neg (xz z) hxz_cl]⟩
    have hsum0 : ∑ j ∈ S_other, (xz z j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hj0 := (Finset.mem_erase.mp hj).1
        have hji := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [xz, hji, hj0]
    have hi_eq : xz z i = z := by simp [xz, hi0']
    have h0_eq : xz z i₀ = y := by simp [xz, hi0'.symm]
    have hψ_eq : ψ (xz z) = z * ((4 * μ / d) * y + k * y * Real.log (2 * d / (z + y))) := by
      dsimp [ψ, logBarrier]; rw [hsum0, hi_eq, h0_eq]; ring
    rw [hψ_eq] at habs
    rw [abs_div, abs_of_pos hz.1, div_le_iff₀ hz.1]
    linarith
  have hpy_mem : y • EuclideanSpace.single i₀ 1 ∈ Q := fun j => by
    by_cases h : j = i₀
    · subst h; simp [abs_of_pos hy0]; linarith
    · simp [h, hd]
  have hmy_mem : (-y) • EuclideanSpace.single i₀ 1 ∈ Q := fun j => by
    by_cases h : j = i₀
    · subst h; simp [abs_of_pos hy0]; linarith
    · simp [h, hd]
  have hdp : DifferentiableAt ℝ u (y • EuclideanSpace.single i₀ 1) :=
    (hu.contDiffAt (hQ_open.mem_nhds hpy_mem)).differentiableAt (by simp)
  have hdm : DifferentiableAt ℝ u ((-y) • EuclideanSpace.single i₀ 1) :=
    (hu.contDiffAt (hQ_open.mem_nhds hmy_mem)).differentiableAt (by simp)
  have hderiv_seg : ∀ (p : E n) (s : ℝ), DifferentiableAt ℝ u p →
      HasDerivAt (fun z : ℝ => u (p + (s * z) • EuclideanSpace.single i 1))
        (s * fderiv ℝ u p (EuclideanSpace.single i 1)) 0 := fun p s hdp' => by
    have hl : HasDerivAt (fun z : ℝ => p + (s * z) • EuclideanSpace.single i (1 : ℝ))
        (s • EuclideanSpace.single i 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul s).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add p
    have hdp0 : HasFDerivAt u (fderiv ℝ u p)
        (p + (s * (0 : ℝ)) • EuclideanSpace.single i (1 : ℝ)) := by simpa using hdp'.hasFDerivAt
    have hc := hdp0.comp_hasDerivAt 0 hl
    rw [map_smul, smul_eq_mul] at hc
    exact hc
  have hderiv_φ : HasDerivAt (fun z : ℝ => φ (xz z))
      ((1 / 2 : ℝ) * (fderiv ℝ u (y • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i 1) -
        fderiv ℝ u ((-y) • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i 1))) 0 := by
    have heq1 : (fun z : ℝ => u (xz z)) =
        fun z => u (y • EuclideanSpace.single i₀ 1 + (1 * z) • EuclideanSpace.single i 1) := by
      ext z; congr 1; simp [xz, add_comm]
    have heq2 : (fun z : ℝ => u (Ri (xz z))) =
        fun z => u (y • EuclideanSpace.single i₀ 1 + ((-1) * z) • EuclideanSpace.single i 1) := by
      ext z; congr 1; ext j; rw [reflectCoord_apply]
      by_cases h1 : j = i
      · subst h1; simp [xz, hi0']
      · by_cases h2 : j = i₀
        · subst h2; simp [xz, h1]
        · simp [xz, h1, h2]
    have heq3 : (fun z : ℝ => u (R0 (xz z))) =
        fun z => u ((-y) • EuclideanSpace.single i₀ 1 + (1 * z) • EuclideanSpace.single i 1) := by
      ext z; congr 1; ext j; rw [reflectCoord_apply]
      by_cases h1 : j = i₀
      · subst h1; simp [xz, hi0'.symm]
      · by_cases h2 : j = i
        · subst h2; simp [xz, h1]
        · simp [xz, h1, h2]
    have heq4 : (fun z : ℝ => u (Ri0 (xz z))) =
        fun z => u ((-y) • EuclideanSpace.single i₀ 1 +
          ((-1) * z) • EuclideanSpace.single i 1) := by
      ext z; congr 1; ext j; change R0 (Ri (xz z)) j = _
      rw [reflectCoord_apply, reflectCoord_apply]
      by_cases h1 : j = i₀
      · subst h1; simp [xz, hi0'.symm]
      · by_cases h2 : j = i
        · subst h2; simp [xz, h1]
        · simp [xz, h1, h2]
    have hd1 : HasDerivAt (fun z => u (xz z))
        (1 * fderiv ℝ u (y • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i 1)) 0 := by
      rw [heq1]; exact hderiv_seg _ 1 hdp
    have hd2 : HasDerivAt (fun z => u (Ri (xz z)))
        ((-1) * fderiv ℝ u (y • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i 1)) 0 := by
      rw [heq2]; exact hderiv_seg _ (-1) hdp
    have hd3 : HasDerivAt (fun z => u (R0 (xz z)))
        (1 * fderiv ℝ u ((-y) • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i 1)) 0 := by
      rw [heq3]; exact hderiv_seg _ 1 hdm
    have hd4 : HasDerivAt (fun z => u (Ri0 (xz z)))
        ((-1) * fderiv ℝ u ((-y) • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i 1)) 0 := by
      rw [heq4]; exact hderiv_seg _ (-1) hdm
    have hall := (((hd1.sub hd2).sub hd3).add hd4).const_mul (1 / 4 : ℝ)
    convert hall using 1
    ring
  have hslope_tend : Tendsto (fun z : ℝ => |φ (xz z) / z|) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 / 2 : ℝ) * |fderiv ℝ u (y • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i 1) -
        fderiv ℝ u ((-y) • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i 1)|)) := by
    have h0 : φ (xz 0) = 0 := by
      have hRi : Ri (xz 0) = xz 0 := by
        ext j; rw [reflectCoord_apply]; by_cases h : j = i
        · subst h; simp [xz, hi0']
        · simp [h]
      have hRi0 : Ri0 (xz 0) = R0 (xz 0) := by simp [Ri0, hRi]
      dsimp [φ]; rw [hRi, hRi0]; ring
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hderiv_φ
    have hsub_ne : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun z hz => hz.ne'
    have hmono := (hs.mono_left (nhdsWithin_mono 0 hsub_ne)).abs
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmono
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    simp [h0, smul_eq_mul, div_eq_inv_mul]
  have hrhs_tend : Tendsto (fun z : ℝ => (4 * μ / d) * y + k * y * Real.log (2 * d / (z + y)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((4 * μ / d) * y + k * y * Real.log (2 * d / y))) := by
    have hca : ContinuousAt (fun z : ℝ => (4 * μ / d) * y + k * y * Real.log (2 * d / (z + y)))
        0 := by
      refine continuousAt_const.add (continuousAt_const.mul ?_)
      have hdiv_ne : 2 * d / (0 + y) ≠ 0 := by rw [zero_add]; exact (div_pos (by linarith) hy0).ne'
      have hy_ne : (0 : ℝ) + y ≠ 0 := by rw [zero_add]; exact hy0.ne'
      exact ContinuousAt.log (continuousAt_const.div (continuousAt_id.add continuousAt_const) hy_ne)
        hdiv_ne
    have h0 := hca.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [zero_add] at h0
  exact le_of_tendsto_of_tendsto hslope_tend hrhs_tend
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < d / 2)) hbound_z)

/-! ### Theorem 3.9, second estimate `(3.20)` (pp. 39–41) -/

/-- **Gilbarg–Trudinger, Theorem 3.9, second estimate `(3.20)` (pp. 39–41).**
For every `n > 0`, there exists `C > 0` depending only on `n` such that for every open
`Ω ⊆ ℝⁿ`, every `u ∈ C²(Ω)` with `Δu = f` in `Ω`, and `M, K ≥ 0` with `|u| ≤ M` and
`d_x² |f(x)| ≤ K` on `Ω`, all `x, y ∈ Ω` with `x ≠ y` satisfy
`d_{x,y}² ‖Du(x) - Du(y)‖ / ‖x - y‖ ≤ C (M + K) (|log(d_{x,y} / ‖x - y‖)| + 1)`,
where `d_{x,y} = min(d_x, d_y)`. -/
theorem gt_poisson_gradient_log_lipschitz {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} (_hΩ : IsOpen Ω)
        {u f : EuclideanSpace ℝ (Fin n) → ℝ}
        (_hu : ContDiffOn ℝ 2 u Ω)
        (_hΔ : ∀ x ∈ Ω, Laplacian.laplacian u x = f x)
        {M K : ℝ} (_hM0 : 0 ≤ M) (_hK0 : 0 ≤ K)
        (_hM : ∀ x ∈ Ω, |u x| ≤ M)
        (_hK : ∀ x ∈ Ω, (Metric.infDist x (frontier Ω)) ^ 2 * |f x| ≤ K),
        ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y →
          let dxy := min (Metric.infDist x (frontier Ω)) (Metric.infDist y (frontier Ω))
          dxy ^ 2 * ‖fderiv ℝ u x - fderiv ℝ u y‖ / ‖x - y‖ ≤
            C * (M + K) * (|Real.log (dxy / ‖x - y‖)| + 1) := by
  obtain ⟨C₁, hC₁_pos, h316⟩ := gt_poisson_gradient_estimate hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let C : ℝ := 32 * (n : ℝ) * Real.sqrt n * C₁ + 64 * (n : ℝ) ^ 3
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro Ω hΩ u f hu hΔ M K hM0 hK0 hM hK x hx y hy hxy
  dsimp only
  set dxy : ℝ := min (Metric.infDist x (frontier Ω)) (Metric.infDist y (frontier Ω))
  have hdxy_nonneg : 0 ≤ dxy := le_min Metric.infDist_nonneg Metric.infDist_nonneg
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rcases eq_or_lt_of_le hdxy_nonneg with hdxy0 | hdxy_pos
  · rw [show dxy = 0 from hdxy0.symm]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div]
    positivity
  have hlog_ge1 : (1 : ℝ) ≤ |Real.log (dxy / ‖x - y‖)| + 1 := by
    linarith [abs_nonneg (Real.log (dxy / ‖x - y‖))]
  -- Case 1: `‖x - y‖ > dxy / (8 √n)` — immediate from `(3.16)` and triangle inequality.
  by_cases hfar : dxy / (8 * Real.sqrt n) < ‖x - y‖
  · have hdx : dxy ≤ Metric.infDist x (frontier Ω) := min_le_left _ _
    have hdy : dxy ≤ Metric.infDist y (frontier Ω) := min_le_right _ _
    have hx_bd : dxy * ‖fderiv ℝ u x‖ ≤ C₁ * (M + K) :=
      (mul_le_mul_of_nonneg_right hdx (norm_nonneg _)).trans
        (h316 hΩ hu hΔ hM0 hK0 hM hK x hx)
    have hy_bd : dxy * ‖fderiv ℝ u y‖ ≤ C₁ * (M + K) :=
      (mul_le_mul_of_nonneg_right hdy (norm_nonneg _)).trans
        (h316 hΩ hu hΔ hM0 hK0 hM hK y hy)
    have hdiff_bd : dxy * ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ 2 * C₁ * (M + K) := by
      have htri := norm_sub_le (fderiv ℝ u x) (fderiv ℝ u y)
      nlinarith
    have hratio : dxy / ‖x - y‖ ≤ 8 * Real.sqrt n := by
      rw [div_le_iff₀ hnorm_pos]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * Real.sqrt n)).mp hfar
      linarith
    have h1 : dxy ^ 2 * ‖fderiv ℝ u x - fderiv ℝ u y‖ / ‖x - y‖ =
        (dxy / ‖x - y‖) * (dxy * ‖fderiv ℝ u x - fderiv ℝ u y‖) := by ring
    rw [h1]
    have h2 : (dxy / ‖x - y‖) * (dxy * ‖fderiv ℝ u x - fderiv ℝ u y‖) ≤
        (8 * Real.sqrt n) * (2 * C₁ * (M + K)) :=
      mul_le_mul hratio hdiff_bd (by positivity) (by positivity)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hC_ge : 16 * Real.sqrt n * C₁ ≤ C := by
      dsimp [C]; nlinarith [mul_pos hsqn_pos hC₁_pos, pow_pos hn_pos 3]
    calc (dxy / ‖x - y‖) * (dxy * ‖fderiv ℝ u x - fderiv ℝ u y‖)
        ≤ 16 * Real.sqrt n * C₁ * (M + K) := by linarith
      _ ≤ C * (M + K) := mul_le_mul_of_nonneg_right hC_ge (by linarith)
      _ ≤ C * (M + K) * (|Real.log (dxy / ‖x - y‖)| + 1) :=
          le_mul_of_one_le_right (by positivity) hlog_ge1
  · -- Case 2: `0 < ‖x - y‖ ≤ dxy / (8 √n)`.
    push Not at hfar
    let i₀ : Fin n := ⟨0, hn⟩
    let p : E n := (1 / 2 : ℝ) • (x + y)
    let r : ℝ := ‖x - y‖ / 2
    have hr_pos : 0 < r := by positivity
    let ev : E n := ‖x - y‖⁻¹ • (x - y)
    have hev_norm : ‖ev‖ = 1 := by
      dsimp [ev]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    obtain ⟨O, hOe⟩ := householderEquiv i₀ hev_norm
    let d : ℝ := dxy / (2 * Real.sqrt n)
    have hd_pos : 0 < d := div_pos hdxy_pos (by positivity)
    have hr_lt : r < d / 4 := by
      have h8 : ‖x - y‖ * (8 * Real.sqrt n) ≤ dxy :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Real.sqrt n)).mp hfar
      have hr8 : r ≤ d / 8 := by
        dsimp [r, d]
        rw [div_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt n * 8)]
        linarith
      linarith
    let Q : Set (E n) := {z | ∀ j : Fin n, |z j| < d}
    have hnorm_Q : ∀ z ∈ Q, ‖O z‖ ≤ dxy / 2 := by
      intro z hz
      rw [O.norm_map]
      have hsq : ∑ j : Fin n, ‖z j‖ ^ 2 ≤ (n : ℝ) * d ^ 2 := by
        calc ∑ j : Fin n, ‖z j‖ ^ 2 ≤ ∑ _ : Fin n, d ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [Real.norm_eq_abs, sq_abs]
              have h := (hz j).le
              exact sq_le_sq.mpr (by rwa [abs_of_nonneg hd_pos.le])
          _ = (n : ℝ) * d ^ 2 := by simp
      calc ‖z‖ = Real.sqrt (∑ j : Fin n, ‖z j‖ ^ 2) := EuclideanSpace.norm_eq z
        _ ≤ Real.sqrt ((n : ℝ) * d ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt n * d := by rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hd_pos.le]
        _ = dxy / 2 := by dsimp [d]; field_simp [hsqn_pos.ne']
    have hpx_norm : ‖p - x‖ = r := by
      have : p - x = (-(1 / 2 : ℝ)) • (x - y) := by dsimp [p]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      dsimp [r]; ring
    have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hsub_Ω : ∀ z ∈ Q, p + O z ∈ Ω := fun z hz => by
      apply ball_infDist_frontier_subset hΩ hx
      rw [mem_ball, dist_eq_norm, show p + O z - x = (p - x) + O z by abel]
      have htri := norm_add_le (p - x) (O z)
      have h1 := hnorm_Q z hz
      have hdx : dxy ≤ Metric.infDist x (frontier Ω) := min_le_left _ _
      have hr_le : r ≤ dxy / 16 := by
        have : dxy / (8 * Real.sqrt n) ≤ dxy / 8 :=
          div_le_div_of_nonneg_left hdxy_pos.le (by norm_num) (by linarith)
        dsimp [r]; linarith
      linarith
    have hinf_ge : ∀ z ∈ Q, dxy / 4 ≤ Metric.infDist (p + O z) (frontier Ω) := fun z hz => by
      have hlip := Metric.infDist_le_infDist_add_dist (x := x) (y := p + O z) (s := frontier Ω)
      rw [dist_eq_norm, show x - (p + O z) = -(p - x) - O z by abel] at hlip
      have htri : ‖-(p - x) - O z‖ ≤ ‖p - x‖ + ‖O z‖ := by
        have := norm_sub_le (-(p - x)) (O z)
        rwa [norm_neg] at this
      have h1 := hnorm_Q z hz
      have hdx : dxy ≤ Metric.infDist x (frontier Ω) := min_le_left _ _
      have hr_le : r ≤ dxy / 16 := by
        have : dxy / (8 * Real.sqrt n) ≤ dxy / 8 :=
          div_le_div_of_nonneg_left hdxy_pos.le (by norm_num) (by linarith)
        dsimp [r]; linarith
      linarith
    -- Define rotated/translated `v z = u (p + O z)` and `g z = f (p + O z)` on `Q`.
    let v : E n → ℝ := fun z => u (p + O z)
    let g : E n → ℝ := fun z => f (p + O z)
    have hv_c2 : ContDiffOn ℝ 2 v Q :=
      hu.comp (contDiff_const.add O.toLinearIsometry.toContinuousLinearMap.contDiff).contDiffOn
        hsub_Ω
    have hv_Δ : ∀ z ∈ Q, Δ v z = g z := fun z hz =>
      (laplacian_comp_isometry hΩ hu p O (hsub_Ω z hz)).trans (hΔ (p + O z) (hsub_Ω z hz))
    let N : ℝ := 16 * K / dxy ^ 2
    let μ : ℝ := 4 * C₁ * (M + K) / dxy
    have hN0 : 0 ≤ N := by positivity
    have hμ0 : 0 ≤ μ := by positivity
    have hg_bd : ∀ z ∈ Q, |g z| ≤ N := fun z hz => by
      have hdy := hinf_ge z hz
      have hKz := hK (p + O z) (hsub_Ω z hz)
      have hsq : (dxy / 4) ^ 2 ≤ (Metric.infDist (p + O z) (frontier Ω)) ^ 2 := by nlinarith
      have h1 : (dxy / 4) ^ 2 * |g z| ≤ K :=
        (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)).trans hKz
      dsimp [N]; rw [le_div_iff₀ (sq_pos_of_pos hdxy_pos)]; linarith
    have hfd_v : ∀ z ∈ Q, fderiv ℝ v z =
        (fderiv ℝ u (p + O z)).comp O.toLinearIsometry.toContinuousLinearMap := fun z hz => by
      have hd : DifferentiableAt ℝ u (p + O z) :=
        (hu.contDiffAt (hΩ.mem_nhds (hsub_Ω z hz))).differentiableAt (by simp)
      have haff : HasFDerivAt (fun w : E n => p + O w)
          O.toLinearIsometry.toContinuousLinearMap z :=
        O.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.const_add p
      exact (hd.hasFDerivAt.comp z haff).fderiv
    have hμ_bd : ∀ z ∈ Q, ∀ j : Fin n, |fderiv ℝ v z (EuclideanSpace.single j 1)| ≤ μ := by
      intro z hz j
      rw [hfd_v z hz, ContinuousLinearMap.comp_apply]
      have hnorm_e : ‖O (EuclideanSpace.single j 1)‖ = 1 := by simp
      have h1 : |fderiv ℝ u (p + O z) (O (EuclideanSpace.single j 1))| ≤
          ‖fderiv ℝ u (p + O z)‖ := by
        simpa [Real.norm_eq_abs, hnorm_e] using
          (fderiv ℝ u (p + O z)).le_opNorm (O (EuclideanSpace.single j 1))
      have h2 := h316 hΩ hu hΔ hM0 hK0 hM hK (p + O z) (hsub_Ω z hz)
      have h3 := hinf_ge z hz
      have h4 : (dxy / 4) * ‖fderiv ℝ u (p + O z)‖ ≤ C₁ * (M + K) :=
        (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h2
      have h5 : dxy * |fderiv ℝ u (p + O z) (O (EuclideanSpace.single j 1))| ≤
          dxy * ‖fderiv ℝ u (p + O z)‖ :=
        mul_le_mul_of_nonneg_left h1 hdxy_pos.le
      dsimp [μ]
      rw [le_div_iff₀ hdxy_pos]
      linarith
    -- Apply `(3.18)` for `j = i₀` and `(3.19)` for `j ≠ i₀`.
    let kmax : ℝ := (4 / 3 : ℝ) * (N + 8 * (n : ℝ) * M / d ^ 2)
    have hlog_pos : 0 ≤ Real.log (2 * d / r) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hr_pos]; linarith
    have hcoord_diff : ∀ j : Fin n,
        |(fderiv ℝ v (r • EuclideanSpace.single i₀ 1) -
            fderiv ℝ v ((-r) • EuclideanSpace.single i₀ 1)) (EuclideanSpace.single j 1)| ≤
          2 * ((4 * μ / d) * r + kmax * r * Real.log (2 * d / r)) := by
      intro j
      rw [sub_apply]
      by_cases hj : j = i₀
      · subst hj
        have h318 := gt_poisson_cube_same_dir_log_lipschitz hn hd_pos hv_c2 hv_Δ
          hM0 hN0 hμ0 (fun z hz => hM (p + O z) (hsub_Ω z hz)) hg_bd
          (fun z hz => hμ_bd z hz i₀) hr_pos hr_lt
        dsimp only [i₀, kmax] at h318 ⊢
        linarith
      · have h319 := gt_poisson_cube_cross_dir_log_lipschitz hn hd_pos hv_c2 hv_Δ
          hM0 hN0 hμ0 (fun z hz => hM (p + O z) (hsub_Ω z hz)) hg_bd hμ_bd hj hr_pos
          (by linarith)
        dsimp only at h319
        have hk_le : (2 / 3 : ℝ) * (N + 8 * (n : ℝ) * M / d ^ 2) ≤ kmax := by
          dsimp [kmax]; have : 0 ≤ N + 8 * (n : ℝ) * M / d ^ 2 := by positivity
          linarith
        have hmul : (2 / 3 : ℝ) * (N + 8 * (n : ℝ) * M / d ^ 2) * r * Real.log (2 * d / r) ≤
            kmax * r * Real.log (2 * d / r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_le hr_pos.le) hlog_pos
        linarith
    -- Relate `‖Du(x) - Du(y)‖` to `‖Dv(r e₀) - Dv(-r e₀)‖`.
    have hpr_mem : r • EuclideanSpace.single i₀ 1 ∈ Q := fun j => by
      by_cases h : j = i₀
      · subst h; simp [abs_of_pos hr_pos]; linarith
      · simp [h, hd_pos]
    have hmr_mem : (-r) • EuclideanSpace.single i₀ 1 ∈ Q := fun j => by
      by_cases h : j = i₀
      · subst h; simp [abs_of_pos hr_pos]; linarith
      · simp [h, hd_pos]
    have hpx : p + O (r • EuclideanSpace.single i₀ 1) = x := by
      rw [map_smul, hOe]
      dsimp [p, r, ev]
      rw [smul_smul, show ‖x - y‖ / 2 * ‖x - y‖⁻¹ = 1 / 2 by field_simp [hnorm_pos.ne']]
      module
    have hpy : p + O ((-r) • EuclideanSpace.single i₀ 1) = y := by
      rw [map_smul, hOe]
      dsimp [p, r, ev]
      rw [smul_smul, show -(‖x - y‖ / 2) * ‖x - y‖⁻¹ = -(1 / 2) by field_simp [hnorm_pos.ne']]
      module
    have hnorm_eq : ‖fderiv ℝ u x - fderiv ℝ u y‖ =
        ‖fderiv ℝ v (r • EuclideanSpace.single i₀ 1) -
          fderiv ℝ v ((-r) • EuclideanSpace.single i₀ 1)‖ := by
      let L : E n →L[ℝ] ℝ := fderiv ℝ u x - fderiv ℝ u y
      have hcomp : fderiv ℝ v (r • EuclideanSpace.single i₀ 1) -
          fderiv ℝ v ((-r) • EuclideanSpace.single i₀ 1) =
          L.comp O.toLinearIsometry.toContinuousLinearMap := by
        rw [hfd_v _ hpr_mem, hfd_v _ hmr_mem, hpx, hpy]
        ext w; simp [L]
      rw [hcomp]
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
        have h1 := (L.comp O.toLinearIsometry.toContinuousLinearMap).le_opNorm (O.symm w)
        simpa [L, O.apply_symm_apply, O.symm.norm_map] using h1
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
        simpa [O.norm_map] using L.le_opNorm (O w)
    -- Sum coordinate bounds and simplify algebra.
    have hnorm_bd : ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤
        (n : ℝ) * (2 * ((4 * μ / d) * r + kmax * r * Real.log (2 * d / r))) := by
      rw [hnorm_eq]
      calc ‖fderiv ℝ v (r • EuclideanSpace.single i₀ 1) -
              fderiv ℝ v ((-r) • EuclideanSpace.single i₀ 1)‖
          ≤ ∑ j : Fin n, |(fderiv ℝ v (r • EuclideanSpace.single i₀ 1) -
              fderiv ℝ v ((-r) • EuclideanSpace.single i₀ 1)) (EuclideanSpace.single j 1)| :=
            opNorm_le_sum_coords _
        _ ≤ ∑ _ : Fin n, (2 * ((4 * μ / d) * r + kmax * r * Real.log (2 * d / r))) :=
            Finset.sum_le_sum fun j _ => hcoord_diff j
        _ = (n : ℝ) * (2 * ((4 * μ / d) * r + kmax * r * Real.log (2 * d / r))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlog_bd : Real.log (2 * d / r) ≤ |Real.log (dxy / ‖x - y‖)| + 1 := by
      have harg : 2 * d / r = (2 / Real.sqrt n) * (dxy / ‖x - y‖) := by
        dsimp [d, r]; field_simp [hsqn_pos.ne', hnorm_pos.ne']
      rw [harg, Real.log_mul (div_pos (by norm_num) hsqn_pos).ne'
        (div_pos hdxy_pos hnorm_pos).ne']
      have h2_le : Real.log (2 / Real.sqrt n) ≤ 1 := by
        have hle2 : 2 / Real.sqrt n ≤ Real.exp 1 := by
          have h1 : 2 / Real.sqrt n ≤ 2 := div_le_self (by norm_num) hsqn_ge1
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ)
            linarith
          linarith
        calc Real.log (2 / Real.sqrt n) ≤ Real.log (Real.exp 1) :=
              Real.log_le_log (div_pos (by norm_num) hsqn_pos) hle2
          _ = 1 := Real.log_exp 1
      linarith [le_abs_self (Real.log (dxy / ‖x - y‖))]
    have hcoeff1 : dxy ^ 2 * (4 * μ / d) = 32 * Real.sqrt n * C₁ * (M + K) := by
      dsimp [μ, d]
      have hdxy_ne : dxy ≠ 0 := hdxy_pos.ne'
      field_simp [hdxy_ne, hsqn_pos.ne']
      ring
    have hcoeff2 : dxy ^ 2 * kmax ≤ 64 * (n : ℝ) ^ 2 * (M + K) := by
      have hsq2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
      have heq : dxy ^ 2 * kmax = (64 / 3 : ℝ) * K + (128 / 3 : ℝ) * (n : ℝ) ^ 2 * M := by
        dsimp [kmax, N, d]
        have hdxy_ne : dxy ≠ 0 := hdxy_pos.ne'
        field_simp [hdxy_ne, hsqn_pos.ne']
        rw [hsq2]; ring
      rw [heq]
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact one_le_pow₀ h1
      have hK_le : (64 / 3 : ℝ) * K ≤ 64 * (n : ℝ) ^ 2 * K := by
        have h1 : (64 / 3 : ℝ) ≤ 64 * (n : ℝ) ^ 2 := by linarith
        exact mul_le_mul_of_nonneg_right h1 hK0
      have hM_le : (128 / 3 : ℝ) * (n : ℝ) ^ 2 * M ≤ 64 * (n : ℝ) ^ 2 * M := by
        have h1 : (128 / 3 : ℝ) * (n : ℝ) ^ 2 ≤ 64 * (n : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right h1 hM0
      linarith
    have hdiv_r : dxy ^ 2 * ‖fderiv ℝ u x - fderiv ℝ u y‖ / ‖x - y‖ ≤
        (n : ℝ) * (dxy ^ 2 * (4 * μ / d) + dxy ^ 2 * kmax * Real.log (2 * d / r)) := by
      have h1 : dxy ^ 2 * ‖fderiv ℝ u x - fderiv ℝ u y‖ / ‖x - y‖ ≤
          dxy ^ 2 * ((n : ℝ) * (2 * ((4 * μ / d) * r + kmax * r * Real.log (2 * d / r)))) /
            ‖x - y‖ := by
        gcongr
      refine h1.trans_eq ?_
      dsimp [r]
      field_simp [hnorm_pos.ne']
    have hstep1 : dxy ^ 2 * (4 * μ / d) + dxy ^ 2 * kmax * Real.log (2 * d / r) ≤
        32 * Real.sqrt n * C₁ * (M + K) * (|Real.log (dxy / ‖x - y‖)| + 1) +
        64 * (n : ℝ) ^ 2 * (M + K) * (|Real.log (dxy / ‖x - y‖)| + 1) := by
      have ha : dxy ^ 2 * (4 * μ / d) ≤
          32 * Real.sqrt n * C₁ * (M + K) * (|Real.log (dxy / ‖x - y‖)| + 1) := by
        rw [hcoeff1]
        exact le_mul_of_one_le_right (by positivity) hlog_ge1
      have hb : dxy ^ 2 * kmax * Real.log (2 * d / r) ≤
          64 * (n : ℝ) ^ 2 * (M + K) * (|Real.log (dxy / ‖x - y‖)| + 1) :=
        mul_le_mul hcoeff2 hlog_bd hlog_pos (by positivity)
      linarith
    calc dxy ^ 2 * ‖fderiv ℝ u x - fderiv ℝ u y‖ / ‖x - y‖
        ≤ (n : ℝ) * (dxy ^ 2 * (4 * μ / d) + dxy ^ 2 * kmax * Real.log (2 * d / r)) := hdiv_r
      _ ≤ (n : ℝ) * (32 * Real.sqrt n * C₁ * (M + K) * (|Real.log (dxy / ‖x - y‖)| + 1) +
            64 * (n : ℝ) ^ 2 * (M + K) * (|Real.log (dxy / ‖x - y‖)| + 1)) :=
          mul_le_mul_of_nonneg_left hstep1 hn_pos.le
      _ = C * (M + K) * (|Real.log (dxy / ‖x - y‖)| + 1) := by dsimp [C]; ring

end PDEBase.Elliptic
