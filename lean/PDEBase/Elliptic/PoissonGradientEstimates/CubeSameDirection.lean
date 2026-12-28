/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.EuclideanLaplacian
import PDEBase.Elliptic.WeakMaximumPrinciple
import PDEBase.Elliptic.PoissonGradientEstimates.CubeAndFirstEstimate

/-!
# Gradient Estimates for Poisson's Equation: the Same-Direction Cube Estimate

Second part of `PDEBase.Elliptic.PoissonGradientEstimates`, after Gilbarg–Trudinger,
*Elliptic Partial Differential Equations of Second Order*, Section 3.4. It contains the
auxiliary lemmas for the log-Lipschitz gradient estimate `(3.20)` (log barrier, Householder
reflection, mean value helper) and the same-direction estimate `(3.18)` on a cube,
`PDEBase.Elliptic.gt_poisson_cube_same_dir_log_lipschitz`.
-/

set_option autoImplicit false

namespace PDEBase.Elliptic

open Set Filter Topology Metric InnerProductSpace Laplacian
open scoped BigOperators

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Auxiliary lemmas for the log-Lipschitz gradient estimate `(3.20)` -/

/-- Second directional Fréchet derivative equals the second 1D derivative along `t ↦ x + t • v`. -/
private lemma second_fderiv_eq_deriv_deriv {m : ℕ} {U : Set (E m)} (hU : IsOpen U)
    {F : E m → ℝ} (hF : ContDiffOn ℝ 2 F U) {x : E m} (hx : x ∈ U) (v : E m) :
    fderiv ℝ (fderiv ℝ F) x v v = deriv (deriv (fun t : ℝ => F (x + t • v))) 0 := by
  have hopen : IsOpen ((fun t : ℝ => x + t • v) ⁻¹' U) :=
    hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => x + t • v) ⁻¹' U := by simpa using hx
  have h1 : ∀ t ∈ (fun t : ℝ => x + t • v) ⁻¹' U,
      deriv (fun s : ℝ => F (x + s • v)) t = fderiv ℝ F (x + t • v) v := fun t ht => by
    have hd : DifferentiableAt ℝ F (x + t • v) :=
      (hF.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (hd.hasFDerivAt.comp_hasDerivAt t hl).deriv
  have hev : deriv (fun s : ℝ => F (x + s • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => fderiv ℝ F (x + t • v) v :=
    Filter.eventually_of_mem (hopen.mem_nhds h0) h1
  rw [hev.deriv_eq]
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hl0 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hdF' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) (x + (0 : ℝ) • v) := by
    simpa using hdF.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ F (x + t • v))
      (fderiv ℝ (fderiv ℝ F) x v) 0 := hdF'.comp_hasDerivAt 0 hl0
  let ev : (E m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hfinal : HasDerivAt (fun t : ℝ => ev (fderiv ℝ F (x + t • v)))
      (ev (fderiv ℝ (fderiv ℝ F) x v)) 0 :=
    ev.hasFDerivAt.comp_hasDerivAt 0 hcomp
  exact hfinal.deriv.symm

/-- Logarithmic barrier building block `g(x) = x p * x q * log(2d / (x p + x q))`. -/
noncomputable def logBarrier {m : ℕ} (d : ℝ) (p q : Fin m) (x : E m) : ℝ :=
  x p * x q * Real.log (2 * d / (x p + x q))

/-- `logBarrier` is `C²` on a set where both coordinates `p` and `q` are positive. -/
lemma contDiffOn_logBarrier {m : ℕ} {d : ℝ} (hd : 0 < d) (p q : Fin m)
    {U : Set (E m)} (hU : ∀ x ∈ U, 0 < x p ∧ 0 < x q) :
    ContDiffOn ℝ 2 (logBarrier d p q) U := by
  have h1 : ContDiffOn ℝ 2 (fun x : E m => x p * x q) U := by fun_prop
  have h2 : ContDiffOn ℝ 2 (fun x : E m => Real.log (2 * d / (x p + x q))) U := by
    refine ContDiffOn.log ?_ ?_
    · refine contDiffOn_const.div (by fun_prop) fun x hx => ?_
      linarith [(hU x hx).1, (hU x hx).2]
    · intro x hx
      exact (div_pos (by linarith) (by linarith [(hU x hx).1, (hU x hx).2])).ne'
  exact h1.mul h2

/-- `logBarrier` is continuous on a set where both coordinates are nonnegative with sum at most `d`.
-/
lemma continuousOn_logBarrier {m : ℕ} {d : ℝ} (hd : 0 < d) (p q : Fin m)
    {S : Set (E m)} (hS : ∀ x ∈ S, 0 ≤ x p ∧ 0 ≤ x q ∧ x p + x q ≤ d) :
    ContinuousOn (logBarrier d p q) S := by
  intro x hx
  have hxp := (hS x hx).1
  have hxq := (hS x hx).2.1
  by_cases hsum : x p + x q = 0
  · -- Both `x p = 0` and `x q = 0`; squeeze between `0` and
    -- `(y p + y q)^2 * log(2d) - (y p + y q) * ((y p + y q) * log(y p + y q))`.
    have hx0 : logBarrier d p q x = 0 := by
      simp [logBarrier, show x p = 0 by linarith]
    rw [ContinuousWithinAt, hx0]
    let hi : E m → ℝ := fun y =>
      (y p + y q) ^ 2 * Real.log (2 * d) - (y p + y q) * ((y p + y q) * Real.log (y p + y q))
    have hhi_cont : Continuous hi := by
      dsimp [hi]
      have hmul_log : Continuous (fun y : E m => (y p + y q) * Real.log (y p + y q)) :=
        Real.continuous_mul_log.comp (by fun_prop)
      exact ((by fun_prop : Continuous fun y : E m => (y p + y q) ^ 2 * Real.log (2 * d)).sub
        ((by fun_prop : Continuous fun y : E m => y p + y q).mul hmul_log))
    have hhi_x : hi x = 0 := by simp [hi, hsum]
    have hhi_tend : Tendsto hi (𝓝[S] x) (𝓝 0) := by
      rw [← hhi_x]
      exact (hhi_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_tend ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hyp := (hS y hy).1
      have hyq := (hS y hy).2.1
      have hyle := (hS y hy).2.2
      by_cases hys : y p + y q = 0
      · simp [logBarrier, show y p = 0 by linarith]
      · have hys_pos : 0 < y p + y q := lt_of_le_of_ne (by linarith) (Ne.symm hys)
        have hge1 : (1 : ℝ) ≤ 2 * d / (y p + y q) := by
          rw [le_div_iff₀ hys_pos]; linarith
        exact mul_nonneg (mul_nonneg hyp hyq) (Real.log_nonneg hge1)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hyp := (hS y hy).1
      have hyq := (hS y hy).2.1
      have hyle := (hS y hy).2.2
      by_cases hys : y p + y q = 0
      · have hyp0 : y p = 0 := by linarith
        have hyq0 : y q = 0 := by linarith
        simp [logBarrier, hi, hyp0, hyq0]
      · have hys_pos : 0 < y p + y q := lt_of_le_of_ne (by linarith) (Ne.symm hys)
        have hge1 : (1 : ℝ) ≤ 2 * d / (y p + y q) := by
          rw [le_div_iff₀ hys_pos]; linarith
        have hlog_eq : Real.log (2 * d / (y p + y q)) =
            Real.log (2 * d) - Real.log (y p + y q) :=
          Real.log_div (by linarith) hys_pos.ne'
        have hprod_le : y p * y q ≤ (y p + y q) ^ 2 := by nlinarith
        have hle1 : logBarrier d p q y ≤ (y p + y q) ^ 2 * Real.log (2 * d / (y p + y q)) :=
          mul_le_mul_of_nonneg_right hprod_le (Real.log_nonneg hge1)
        have hhi_eq : (y p + y q) ^ 2 * Real.log (2 * d / (y p + y q)) = hi y := by
          rw [hlog_eq]; dsimp [hi]; ring
        linarith
  · -- `x p + x q > 0`, so `logBarrier` is directly continuous at `x`.
    have hsum_pos : 0 < x p + x q := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    have hca : ContinuousAt (logBarrier d p q) x := by
      refine ContinuousAt.mul (by fun_prop) ?_
      exact ContinuousAt.log (continuousAt_const.div (by fun_prop) hsum_pos.ne')
        (div_pos (by linarith : (0 : ℝ) < 2 * d) hsum_pos).ne'
    exact hca.continuousWithinAt

/-- Pure second derivative of `logBarrier d p q` along coordinate `j`. -/
lemma second_fderiv_logBarrier {m : ℕ} {d : ℝ} (hd : 0 < d) {p q : Fin m} (hpq : p ≠ q)
    {x : E m} (hxp : 0 < x p) (hxq : 0 < x q) (j : Fin m) :
    fderiv ℝ (fderiv ℝ (logBarrier d p q)) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
      if j = p then -(x q * (x p + 2 * x q)) / (x p + x q) ^ 2
      else if j = q then -(x p * (2 * x p + x q)) / (x p + x q) ^ 2
      else 0 := by
  let U : Set (E m) := {y | 0 < y p ∧ 0 < y q}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj p).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj q).continuous)
  have hxU : x ∈ U := ⟨hxp, hxq⟩
  have hF : ContDiffOn ℝ 2 (logBarrier d p q) U := contDiffOn_logBarrier hd p q fun _ hy => hy
  rw [second_fderiv_eq_deriv_deriv hU_open hF hxU]
  -- Helper for the 1D function `t ↦ (a + t) * b * log(2d / (a + t + b))` at `t = 0`.
  have h1d : ∀ (a b : ℝ), 0 < a → 0 < b →
      deriv (deriv (fun t : ℝ => (a + t) * b * Real.log (2 * d / (a + t + b)))) 0 =
        -(b * (a + 2 * b)) / (a + b) ^ 2 := by
    intro a b ha hb
    let I : Set ℝ := Ioo (-(a + b) / 2) ((a + b) / 2)
    have hI_open : IsOpen I := isOpen_Ioo
    have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
    have hpos : ∀ t ∈ I, 0 < a + t + b := fun t ht => by linarith [ht.1]
    have hd1 : ∀ t ∈ I,
        deriv (fun s : ℝ => (a + s) * b * Real.log (2 * d / (a + s + b))) t =
          b * Real.log (2 * d / (a + t + b)) - (a + t) * b / (a + t + b) := fun t ht => by
      have hpt := hpos t ht
      have hlin : HasDerivAt (fun s : ℝ => a + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add a
      have hlin2 : HasDerivAt (fun s : ℝ => a + s + b) 1 t := by
        simpa using hlin.add_const b
      have hprod : HasDerivAt (fun s : ℝ => (a + s) * b) b t := by
        simpa using hlin.mul_const b
      have hquot : HasDerivAt (fun s : ℝ => 2 * d / (a + s + b))
          (-(2 * d) / (a + t + b) ^ 2) t := by
        have := (hasDerivAt_const t (2 * d)).div hlin2 hpt.ne'
        convert this using 1; ring
      have hlog : HasDerivAt (fun s : ℝ => Real.log (2 * d / (a + s + b)))
          (-(1 / (a + t + b))) t := by
        have := hquot.log (div_pos (by linarith) hpt).ne'
        convert this using 1
        field_simp [hd.ne', hpt.ne']
      have hmul := hprod.mul hlog
      convert hmul.deriv using 1
      field_simp [hpt.ne']
      ring
    have hev : deriv (fun s : ℝ => (a + s) * b * Real.log (2 * d / (a + s + b))) =ᶠ[𝓝 0]
        fun t => b * Real.log (2 * d / (a + t + b)) - (a + t) * b / (a + t + b) :=
      Filter.eventually_of_mem (hI_open.mem_nhds h0I) hd1
    rw [hev.deriv_eq]
    have hab : 0 < a + b := by linarith
    have hlin0 : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add a
    have hlin20 : HasDerivAt (fun t : ℝ => a + t + b) 1 0 := by
      simpa using hlin0.add_const b
    have hquot0 : HasDerivAt (fun t : ℝ => 2 * d / (a + t + b))
        (-(2 * d) / (a + b) ^ 2) 0 := by
      have := (hasDerivAt_const (0 : ℝ) (2 * d)).div hlin20 (by simpa using hab.ne')
      convert this using 1; ring
    have hlog0 : HasDerivAt (fun t : ℝ => b * Real.log (2 * d / (a + t + b)))
        (-b / (a + b)) 0 := by
      have h1 := hquot0.log (by simpa using (div_pos (by linarith) hab).ne')
      have h2 := h1.const_mul b
      convert h2 using 1
      field_simp [hd.ne', hab.ne']
      ring
    have hrat0 : HasDerivAt (fun t : ℝ => (a + t) * b / (a + t + b))
        (b ^ 2 / (a + b) ^ 2) 0 := by
      have hnum : HasDerivAt (fun t : ℝ => (a + t) * b) b 0 := by
        simpa using hlin0.mul_const b
      have := hnum.div hlin20 (by simpa using hab.ne')
      convert this using 1
      field_simp [hab.ne']
      ring
    have hsub := hlog0.sub hrat0
    convert hsub.deriv using 1
    field_simp [hab.ne']
    ring
  by_cases hjp : j = p
  · subst hjp
    simp only [↓reduceIte]
    have heq : (fun t : ℝ => logBarrier d j q (x + t • EuclideanSpace.single j 1)) =
        fun t : ℝ => (x j + t) * x q * Real.log (2 * d / (x j + t + x q)) := by
      ext t; simp [logBarrier, hpq.symm]
    rw [heq]
    exact h1d (x j) (x q) hxp hxq
  · by_cases hjq : j = q
    · subst hjq
      simp only [hjp, ↓reduceIte]
      have heq : (fun t : ℝ => logBarrier d p j (x + t • EuclideanSpace.single j 1)) =
          fun t : ℝ => (x j + t) * x p * Real.log (2 * d / (x j + t + x p)) := by
        ext t; simp [logBarrier, hpq]; ring_nf
      rw [heq]
      convert h1d (x j) (x p) hxq hxp using 1
      ring
    · simp only [hjp, hjq, ↓reduceIte]
      have heq : (fun t : ℝ => logBarrier d p q (x + t • EuclideanSpace.single j 1)) =
          fun _ => logBarrier d p q x := by
        ext t; simp [logBarrier, Ne.symm hjp, Ne.symm hjq]
      rw [heq]
      simp

/-- Pure second derivative of `x ↦ x p * x q` (`p ≠ q`) vanishes along every coordinate `j`. -/
lemma second_fderiv_coord_prod {m : ℕ} {p q : Fin m} (hpq : p ≠ q) (j : Fin m) (x : E m) :
    fderiv ℝ (fderiv ℝ (fun y : E m => y p * y q)) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0 := by
  have hF : ContDiffOn ℝ 2 (fun y : E m => y p * y q) Set.univ := by fun_prop
  rw [second_fderiv_eq_deriv_deriv isOpen_univ hF (mem_univ x)]
  by_cases hjp : j = p
  · subst hjp
    have heq : (fun t : ℝ => (x + t • (EuclideanSpace.single j 1 : E m)) j *
        (x + t • (EuclideanSpace.single j 1 : E m)) q) = fun t => x j * x q + x q * t := by
      ext t; simp [hpq.symm]; ring
    rw [heq]
    have hd1 : deriv (fun t : ℝ => x j * x q + x q * t) = fun _ => x q := funext fun t => by
      have h : HasDerivAt (fun s : ℝ => x j * x q + x q * s) (x q) t := by
        simpa using ((hasDerivAt_id t).const_mul (x q)).const_add (x j * x q)
      exact h.deriv
    rw [hd1]; simp
  · by_cases hjq : j = q
    · subst hjq
      have heq : (fun t : ℝ => (x + t • (EuclideanSpace.single j 1 : E m)) p *
          (x + t • (EuclideanSpace.single j 1 : E m)) j) = fun t => x p * x j + x p * t := by
        ext t; simp [hpq]; ring
      rw [heq]
      have hd1 : deriv (fun t : ℝ => x p * x j + x p * t) = fun _ => x p := funext fun t => by
        have h : HasDerivAt (fun s : ℝ => x p * x j + x p * s) (x p) t := by
          simpa using ((hasDerivAt_id t).const_mul (x p)).const_add (x p * x j)
        exact h.deriv
      rw [hd1]; simp
    · have heq : (fun t : ℝ => (x + t • (EuclideanSpace.single j 1 : E m)) p *
          (x + t • (EuclideanSpace.single j 1 : E m)) q) = fun _ => x p * x q := by
        ext t; simp [Ne.symm hjp, Ne.symm hjq]
      rw [heq]; simp

/-- 1D Mean Value Theorem bound along a coordinate segment `t ↦ x + t • single i 1`. -/
lemma mvt_coord_diff {n : ℕ} {U : Set (E n)} (hU : IsOpen U) {u : E n → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {x : E n} {i : Fin n} {a b μ : ℝ} (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, x + t • EuclideanSpace.single i 1 ∈ U)
    (hμ : ∀ t ∈ Icc a b, |fderiv ℝ u (x + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1)| ≤ μ) :
    |u (x + b • EuclideanSpace.single i 1) - u (x + a • EuclideanSpace.single i 1)| ≤
      μ * (b - a) := by
  let g : ℝ → ℝ := fun t => u (x + t • EuclideanSpace.single i 1)
  have hdiff : ∀ t ∈ Icc a b, HasDerivAt g
      (fderiv ℝ u (x + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) t := by
    intro t ht
    have hd : DifferentiableAt ℝ u (x + t • EuclideanSpace.single i 1) :=
      (hu.contDiffAt (hU.mem_nhds (hseg t ht))).differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) t := by
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
    exact hd.hasFDerivAt.comp_hasDerivAt t hl
  have hcont : ContinuousOn g (Icc a b) := fun t ht =>
    (hdiff t ht).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Ioo a b, ‖deriv g t‖ ≤ μ := fun t ht => by
    rw [(hdiff t (Ioo_subset_Icc_self ht)).deriv, Real.norm_eq_abs]
    exact hμ t (Ioo_subset_Icc_self ht)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hdiff t ht).differentiableAt) (fun t ht => by
      rw [(hdiff t ht).deriv, Real.norm_eq_abs]; exact hμ t ht)
    (convex_Icc a b) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa [g, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hmvt

/-- Householder linear isometry sending `e₀ = single i₀ 1` to any unit vector `e` in `ℝⁿ`. -/
noncomputable def householderEquiv {n : ℕ} (i₀ : Fin n) {e : E n} (he : ‖e‖ = 1) :
    {O : E n ≃ₗᵢ[ℝ] E n // O (EuclideanSpace.single i₀ 1) = e} := by
  classical
  let e₀ : E n := EuclideanSpace.single i₀ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  by_cases h : e = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ (E n), by simp [h, e₀]⟩
  · let w : E n := e₀ - e
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    let f : E n → E n := fun x => x - (2 * inner ℝ w x / ‖w‖ ^ 2) • w
    have hf_add : ∀ x y, f (x + y) = f x + f y := fun x y => by
      dsimp [f]; rw [inner_add_right]; module
    have hf_smul : ∀ (c : ℝ) x, f (c • x) = c • f x := fun c x => by
      dsimp [f]; rw [inner_smul_right]; module
    have hf_inv : ∀ x, f (f x) = x := fun x => by
      dsimp [f]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoeff : 2 * (inner ℝ w x - 2 * inner ℝ w x / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * inner ℝ w x / ‖w‖ ^ 2) := by
        field_simp [hw_sq]; ring
      rw [hcoeff]
      module
    have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp [f]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm x w]
        field_simp [hw_sq]
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    let O : E n ≃ₗᵢ[ℝ] E n :=
      { toLinearEquiv :=
          { toFun := f
            invFun := f
            map_add' := hf_add
            map_smul' := hf_smul
            left_inv := hf_inv
            right_inv := hf_inv }
        norm_map' := hf_norm }
    refine ⟨O, ?_⟩
    change f e₀ = e
    have hcoeff : 2 * inner ℝ w e₀ / ‖w‖ ^ 2 = 1 := by
      have h1 : ‖w‖ ^ 2 = 2 - 2 * inner ℝ e₀ e := by
        dsimp [w]
        rw [norm_sub_sq_real, he₀, he]
        ring
      have h2 : inner ℝ w e₀ = 1 - inner ℝ e₀ e := by
        dsimp [w]
        rw [inner_sub_left, real_inner_self_eq_norm_sq, he₀, real_inner_comm e e₀]
        ring
      rw [h1, h2]
      have hne : 2 - 2 * inner ℝ e₀ e ≠ 0 := by rwa [← h1]
      rw [show 2 * (1 - inner ℝ e₀ e) = 2 - 2 * inner ℝ e₀ e by ring]
      exact div_self hne
    dsimp [f]
    rw [hcoeff, one_smul]
    dsimp [w]
    abel

/-- Helper: second derivative of `∑ k ∈ s, (x k)^2` along `single j 1`. -/
lemma second_fderiv_sum_sq {m : ℕ} (s : Finset (Fin m)) (j : Fin m) (x : E m) :
    fderiv ℝ (fderiv ℝ (fun y : E m => ∑ k ∈ s, (y k) ^ 2)) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
      if j ∈ s then 2 else 0 := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, ↓reduceIte]
    have h0 : fderiv ℝ (fun _ : E m => (0 : ℝ)) = fun _ => 0 :=
      funext fun _ => fderiv_const_apply 0
    rw [h0, fderiv_const_apply]; simp
  | @insert a s ha ih =>
    have hrew : (fun y : E m => ∑ k ∈ insert a s, (y k) ^ 2) =
        fun y => (y a) ^ 2 + ∑ k ∈ s, (y k) ^ 2 := by
      ext y; exact Finset.sum_insert ha
    rw [hrew, second_fderiv_sum isOpen_univ (by fun_prop) (by fun_prop) (mem_univ x),
      second_fderiv_coord_sq, ih]
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

set_option maxHeartbeats 400000 in
-- Large self-contained barrier + MVT + minimum-principle proof in `ℝ^{n+1}` for GT (3.18).
/-- **Gilbarg–Trudinger, estimate `(3.18)` (p. 40):**
Same-direction gradient difference bound on a cube `Q_d`. -/
lemma gt_poisson_cube_same_dir_log_lipschitz {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 < d)
    {u f : E n → ℝ}
    (hu : ContDiffOn ℝ 2 u {x | ∀ j : Fin n, |x j| < d})
    (hΔ : ∀ x ∈ {x : E n | ∀ j : Fin n, |x j| < d}, Δ u x = f x)
    {M N μ : ℝ} (hM0 : 0 ≤ M) (hN0 : 0 ≤ N) (hμ0 : 0 ≤ μ)
    (hM : ∀ x ∈ {x : E n | ∀ j : Fin n, |x j| < d}, |u x| ≤ M)
    (hN : ∀ x ∈ {x : E n | ∀ j : Fin n, |x j| < d}, |f x| ≤ N)
    (hμ : ∀ x ∈ {x : E n | ∀ j : Fin n, |x j| < d},
      |fderiv ℝ u x (EuclideanSpace.single ⟨0, hn⟩ 1)| ≤ μ)
    {y : ℝ} (hy0 : 0 < y) (hyd : y < d / 4) :
    let i₀ : Fin n := ⟨0, hn⟩
    (1 / 2 : ℝ) * |fderiv ℝ u (y • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1) -
        fderiv ℝ u ((-y) • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1)| ≤
      (4 * μ / d) * y +
        (4 / 3 : ℝ) * (N + 8 * (n : ℝ) * M / d ^ 2) * y * Real.log (2 * d / y) := by
  intro i₀
  let Q : Set (E n) := {x | ∀ j : Fin n, |x j| < d}
  have hQ_open : IsOpen Q := by
    rw [show Q = {x : E n | ∀ j : Fin n, -d < x j ∧ x j < d} by ext x; simp [Q, abs_lt]]
    exact isOpen_openBox _ _
  -- Work in `E (n + 1)` with `idxY = castSucc i₀`, `idxZ = last n`.
  let idxY : Fin (n + 1) := Fin.castSucc i₀
  let idxZ : Fin (n + 1) := Fin.last n
  have hYZ : idxY ≠ idxZ := Fin.castSucc_ne_last i₀
  let a' : Fin (n + 1) → ℝ := fun j => if j = idxY ∨ j = idxZ then 0 else -(d / 2)
  let b' : Fin (n + 1) → ℝ := fun j => if j = idxY ∨ j = idxZ then d / 4 else d / 2
  let Q' : Set (E (n + 1)) := {w | ∀ j : Fin (n + 1), a' j < w j ∧ w j < b' j}
  have hQ'_open : IsOpen Q' := isOpen_openBox a' b'
  have hQ'_bdd : Bornology.IsBounded Q' := isBounded_openBox a' b'
  have hQ'_ne : Q'.Nonempty := by
    refine ⟨(d / 8) • (EuclideanSpace.single idxY 1 + EuclideanSpace.single idxZ 1), fun j => ?_⟩
    dsimp [a', b']
    by_cases h1 : j = idxY
    · subst h1; simp [hYZ]; constructor <;> linarith
    · by_cases h2 : j = idxZ
      · subst h2; simp [h1]; constructor <;> linarith
      · simp [h1, h2]; linarith
  have hQ'_cl : closure Q' = {w : E (n + 1) | ∀ j : Fin (n + 1), a' j ≤ w j ∧ w j ≤ b' j} :=
    closure_openBox fun j => by dsimp [a', b']; split_ifs <;> linarith
  -- Four linear maps `P s1 s2 : E (n + 1) →L[ℝ] E n` (`s1, s2 ∈ {1, -1}`).
  let P : ℝ → ℝ → (E (n + 1) →L[ℝ] E n) := fun s1 s2 =>
    LinearMap.toContinuousLinearMap
      { toFun := fun w => WithLp.toLp 2 fun k =>
          if k = i₀ then s1 * w idxY + s2 * w idxZ else w (Fin.castSucc k)
        map_add' := fun u v => by
          ext k; by_cases h : k = i₀
          · simp [h]; ring
          · simp [h]
        map_smul' := fun c u => by
          ext k; by_cases h : k = i₀
          · simp [h]; ring
          · simp [h] }
  have hP_apply : ∀ s1 s2 (w : E (n + 1)) (k : Fin n),
      P s1 s2 w k = if k = i₀ then s1 * w idxY + s2 * w idxZ else w (Fin.castSucc k) :=
    fun _ _ _ _ => rfl
  have hP_in_Q : ∀ s1 s2, |s1| = 1 → |s2| = 1 → ∀ w ∈ closure Q', P s1 s2 w ∈ Q := by
    intro s1 s2 hs1 hs2 w hw k
    rw [hQ'_cl] at hw
    rw [hP_apply]
    split_ifs with hk
    · have hY := hw idxY
      have hZ := hw idxZ
      simp only [a', b', true_or, or_true, ↓reduceIte] at hY hZ
      calc |s1 * w idxY + s2 * w idxZ|
          ≤ |s1 * w idxY| + |s2 * w idxZ| := abs_add_le _ _
        _ = w idxY + w idxZ := by
            rw [abs_mul, abs_mul, hs1, hs2, one_mul, one_mul,
              abs_of_nonneg hY.1, abs_of_nonneg hZ.1]
        _ < d := by linarith [hY.2, hZ.2]
    · have hneY : Fin.castSucc k ≠ idxY := fun h => hk (Fin.castSucc_injective n h)
      have hneZ : Fin.castSucc k ≠ idxZ := Fin.castSucc_ne_last k
      have hk_bd := hw (Fin.castSucc k)
      simp only [a', b', hneY, hneZ, or_self, ↓reduceIte] at hk_bd
      rw [abs_lt]; constructor <;> linarith [hk_bd.1, hk_bd.2]
  -- Elliptic operator weights `c j = 1/2` for `j ∈ {idxY, idxZ}` and `1` otherwise.
  let c : Fin (n + 1) → ℝ := fun j => if j = idxY ∨ j = idxZ then 1 / 2 else 1
  have hc_ge : ∀ j : Fin (n + 1), (1 / 2 : ℝ) ≤ c j := fun j => by
    dsimp [c]; split_ifs <;> norm_num
  -- Compute `L (u ∘ P s1 s2) w = f (P s1 s2 w)` for `s1, s2 ∈ {±1}`.
  have hLP : ∀ s1 s2, |s1| = 1 → |s2| = 1 → ∀ w ∈ Q',
      ∑ j : Fin (n + 1), c j * fderiv ℝ (fderiv ℝ (fun z => u (P s1 s2 z))) w
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = f (P s1 s2 w) := by
    intro s1 s2 hs1 hs2 w hw
    have hwQ : P s1 s2 w ∈ Q := hP_in_Q s1 s2 hs1 hs2 w (subset_closure hw)
    have hterm : ∀ j : Fin (n + 1),
        fderiv ℝ (fderiv ℝ (fun z => u (P s1 s2 z))) w
          (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
          (P s1 s2 (EuclideanSpace.single j 1)) (P s1 s2 (EuclideanSpace.single j 1)) :=
      fun j => second_fderiv_comp_clm hQ_open hu (P s1 s2) hwQ _ _
    simp_rw [hterm]
    have hP_eY : P s1 s2 (EuclideanSpace.single idxY 1) = s1 • EuclideanSpace.single i₀ 1 := by
      ext k; rw [hP_apply]; by_cases hk : k = i₀
      · subst hk; simp [hYZ]
      · simp [hk, show Fin.castSucc k ≠ idxY from fun h => hk (Fin.castSucc_injective n h)]
    have hP_eZ : P s1 s2 (EuclideanSpace.single idxZ 1) = s2 • EuclideanSpace.single i₀ 1 := by
      ext k; rw [hP_apply]; by_cases hk : k = i₀
      · subst hk; simp [hYZ.symm]
      · have hne : Fin.castSucc k ≠ idxZ := Fin.castSucc_ne_last k
        simp [hk, hne]
    have hP_ek : ∀ k : Fin n, k ≠ i₀ →
        P s1 s2 (EuclideanSpace.single (Fin.castSucc k) 1) = EuclideanSpace.single k 1 := by
      intro k hk; ext l; rw [hP_apply]
      have hneY : idxY ≠ Fin.castSucc k := fun h => hk (Fin.castSucc_injective n h.symm)
      have hneZ : idxZ ≠ Fin.castSucc k := (Fin.castSucc_ne_last k).symm
      by_cases hl : l = i₀
      · subst hl; simp [hneY, hneZ, hk.symm]
      · by_cases hlk : l = k
        · subst hlk; simp [hl]
        · have hcs : Fin.castSucc l ≠ Fin.castSucc k :=
            fun h => hlk (Fin.castSucc_injective n h)
          simp [hl, hlk, EuclideanSpace.single, hcs]
    have hs1_sq : s1 * s1 = 1 := by
      have : s1 ^ 2 = 1 := by rw [← sq_abs, hs1]; norm_num
      linarith [sq s1]
    have hs2_sq : s2 * s2 = 1 := by
      have : s2 ^ 2 = 1 := by rw [← sq_abs, hs2]; norm_num
      linarith [sq s2]
    rw [Fin.sum_univ_castSucc]
    have hlast : c (Fin.last n) * fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
        (P s1 s2 (EuclideanSpace.single (Fin.last n) 1))
        (P s1 s2 (EuclideanSpace.single (Fin.last n) 1)) =
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
          (EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1) := by
      change c idxZ * fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
        (P s1 s2 (EuclideanSpace.single idxZ 1))
        (P s1 s2 (EuclideanSpace.single idxZ 1)) = _
      simp only [hP_eZ, map_smul, smul_apply, smul_eq_mul, c, or_true, ↓reduceIte]
      have hmul : (1 / 2 : ℝ) * (s2 * (s2 * fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
          (EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1))) =
          (1 / 2 : ℝ) * ((s2 * s2) * fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
            (EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1)) := by ring
      rw [hmul, hs2_sq, one_mul]
    rw [hlast, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi0 : c (Fin.castSucc i₀) * fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
        (P s1 s2 (EuclideanSpace.single (Fin.castSucc i₀) 1))
        (P s1 s2 (EuclideanSpace.single (Fin.castSucc i₀) 1)) =
        (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
          (EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1) := by
      change c idxY * fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
        (P s1 s2 (EuclideanSpace.single idxY 1))
        (P s1 s2 (EuclideanSpace.single idxY 1)) = _
      simp only [hP_eY, map_smul, smul_apply, smul_eq_mul, c, true_or, ↓reduceIte]
      have hmul : (1 / 2 : ℝ) * (s1 * (s1 * fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
          (EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1))) =
          (1 / 2 : ℝ) * ((s1 * s1) * fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
            (EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1)) := by ring
      rw [hmul, hs1_sq, one_mul]
    rw [hi0]
    have hrest : ∑ k ∈ Finset.univ.erase i₀, c (Fin.castSucc k) * fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
        (P s1 s2 (EuclideanSpace.single (Fin.castSucc k) 1))
        (P s1 s2 (EuclideanSpace.single (Fin.castSucc k) 1)) =
        ∑ k ∈ Finset.univ.erase i₀, fderiv ℝ (fderiv ℝ u) (P s1 s2 w)
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i₀ := (Finset.mem_erase.mp hk).1
      have hneY : Fin.castSucc k ≠ idxY := fun h => hki (Fin.castSucc_injective n h)
      have hneZ : Fin.castSucc k ≠ idxZ := Fin.castSucc_ne_last k
      simp only [c, hneY, hneZ, or_self, ↓reduceIte, one_mul, hP_ek k hki]
    rw [hrest, ← hΔ (P s1 s2 w) hwQ, laplacian_eq_sum_fderiv_euclidean,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    ring
  -- Define `φ` on `E (n + 1)`.
  let φ : E (n + 1) → ℝ := fun w =>
    (1 / 4 : ℝ) * (u (P 1 1 w) - u (P 1 (-1) w) - u (P (-1) 1 w) + u (P (-1) (-1) w))
  have hP_c2 : ∀ s1 s2, |s1| = 1 → |s2| = 1 → ContDiffOn ℝ 2 (fun w => u (P s1 s2 w)) Q' :=
    fun s1 s2 hs1 hs2 => hu.comp (P s1 s2).contDiff.contDiffOn
      fun w hw => hP_in_Q s1 s2 hs1 hs2 w (subset_closure hw)
  have hP_cont : ∀ s1 s2, |s1| = 1 → |s2| = 1 →
      ContinuousOn (fun w => u (P s1 s2 w)) (closure Q') :=
    fun s1 s2 hs1 hs2 => hu.continuousOn.comp (P s1 s2).continuous.continuousOn
      fun w hw => hP_in_Q s1 s2 hs1 hs2 w hw
  have hφ_c2 : ContDiffOn ℝ 2 φ Q' :=
    contDiffOn_const.mul ((((hP_c2 1 1 (by norm_num) (by norm_num)).sub
      (hP_c2 1 (-1) (by norm_num) (by norm_num))).sub
      (hP_c2 (-1) 1 (by norm_num) (by norm_num))).add
      (hP_c2 (-1) (-1) (by norm_num) (by norm_num)))
  have hφ_cont : ContinuousOn φ (closure Q') :=
    continuousOn_const.mul ((((hP_cont 1 1 (by norm_num) (by norm_num)).sub
      (hP_cont 1 (-1) (by norm_num) (by norm_num))).sub
      (hP_cont (-1) 1 (by norm_num) (by norm_num))).add
      (hP_cont (-1) (-1) (by norm_num) (by norm_num)))
  have hLφ : ∀ w ∈ Q', |∑ j : Fin (n + 1), c j * fderiv ℝ (fderiv ℝ φ) w
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)| ≤ N := by
    intro w hw
    have h1 := hP_c2 1 1 (by norm_num) (by norm_num)
    have h2 := hP_c2 1 (-1) (by norm_num) (by norm_num)
    have h3 := hP_c2 (-1) 1 (by norm_num) (by norm_num)
    have h4 := hP_c2 (-1) (-1) (by norm_num) (by norm_num)
    have hval : ∑ j : Fin (n + 1), c j * fderiv ℝ (fderiv ℝ φ) w
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
        (1 / 4 : ℝ) * (f (P 1 1 w) - f (P 1 (-1) w) - f (P (-1) 1 w) + f (P (-1) (-1) w)) := by
      have hpt : ∀ j : Fin (n + 1), fderiv ℝ (fderiv ℝ φ) w
          (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
          (1 / 4 : ℝ) * (
            fderiv ℝ (fderiv ℝ (fun z => u (P 1 1 z))) w
              (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) -
            fderiv ℝ (fderiv ℝ (fun z => u (P 1 (-1) z))) w
              (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) -
            fderiv ℝ (fderiv ℝ (fun z => u (P (-1) 1 z))) w
              (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
            fderiv ℝ (fderiv ℝ (fun z => u (P (-1) (-1) z))) w
              (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) := fun j => by
        dsimp [φ]
        rw [second_fderiv_const_mul hQ'_open (1 / 4) (((h1.sub h2).sub h3).add h4) hw,
          second_fderiv_sum hQ'_open ((h1.sub h2).sub h3) h4 hw,
          second_fderiv_sub hQ'_open (h1.sub h2) h3 hw,
          second_fderiv_sub hQ'_open h1 h2 hw]
      simp_rw [hpt]
      have hdist : ∀ j : Fin (n + 1), c j * ((1 / 4 : ℝ) * (
          fderiv ℝ (fderiv ℝ (fun z => u (P 1 1 z))) w
            (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) -
          fderiv ℝ (fderiv ℝ (fun z => u (P 1 (-1) z))) w
            (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) -
          fderiv ℝ (fderiv ℝ (fun z => u (P (-1) 1 z))) w
            (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (fderiv ℝ (fun z => u (P (-1) (-1) z))) w
            (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))) =
          (1 / 4 : ℝ) * (
            c j * fderiv ℝ (fderiv ℝ (fun z => u (P 1 1 z))) w
              (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) -
            c j * fderiv ℝ (fderiv ℝ (fun z => u (P 1 (-1) z))) w
              (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) -
            c j * fderiv ℝ (fderiv ℝ (fun z => u (P (-1) 1 z))) w
              (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
            c j * fderiv ℝ (fderiv ℝ (fun z => u (P (-1) (-1) z))) w
              (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) := fun j => by ring
      simp_rw [hdist, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hLP 1 1 (by norm_num) (by norm_num) w hw,
        hLP 1 (-1) (by norm_num) (by norm_num) w hw,
        hLP (-1) 1 (by norm_num) (by norm_num) w hw,
        hLP (-1) (-1) (by norm_num) (by norm_num) w hw]
    rw [hval, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hf1 := hN (P 1 1 w) (hP_in_Q 1 1 (by norm_num) (by norm_num) w (subset_closure hw))
    have hf2 := hN (P 1 (-1) w) (hP_in_Q 1 (-1) (by norm_num) (by norm_num) w (subset_closure hw))
    have hf3 := hN (P (-1) 1 w) (hP_in_Q (-1) 1 (by norm_num) (by norm_num) w (subset_closure hw))
    have hf4 := hN (P (-1) (-1) w)
      (hP_in_Q (-1) (-1) (by norm_num) (by norm_num) w (subset_closure hw))
    have htri : |f (P 1 1 w) - f (P 1 (-1) w) - f (P (-1) 1 w) + f (P (-1) (-1) w)| ≤
        |f (P 1 1 w)| + |f (P 1 (-1) w)| + |f (P (-1) 1 w)| + |f (P (-1) (-1) w)| := by
      have := abs_add_le (f (P 1 1 w) - f (P 1 (-1) w) - f (P (-1) 1 w)) (f (P (-1) (-1) w))
      have := abs_sub (f (P 1 1 w) - f (P 1 (-1) w)) (f (P (-1) 1 w))
      have := abs_sub (f (P 1 1 w)) (f (P 1 (-1) w))
      linarith
    linarith
  -- Barrier `ψ` from GT (3.17), p. 40.
  let S_other : Finset (Fin (n + 1)) := (Finset.univ.erase idxY).erase idxZ
  let k : ℝ := (4 / 3 : ℝ) * (N + 8 * (n : ℝ) * M / d ^ 2)
  have hk0 : 0 ≤ k := by positivity
  let ψ : E (n + 1) → ℝ := fun w =>
    (4 * M / d ^ 2) * (∑ j ∈ S_other, (w j) ^ 2) +
      (4 * μ / d) * (w idxY * w idxZ) + k * logBarrier d idxY idxZ w
  have hlog_c2 : ContDiffOn ℝ 2 (logBarrier d idxY idxZ) Q' :=
    contDiffOn_logBarrier hd idxY idxZ fun w hw => by
      have hY := hw idxY; have hZ := hw idxZ
      simp only [a', b', true_or, or_true, ↓reduceIte] at hY hZ
      exact ⟨hY.1, hZ.1⟩
  have hψ_c2 : ContDiffOn ℝ 2 ψ Q' :=
    ((contDiffOn_const.mul (by fun_prop)).add (contDiffOn_const.mul (by fun_prop))).add
      (contDiffOn_const.mul hlog_c2)
  have hlog_cont : ContinuousOn (logBarrier d idxY idxZ) (closure Q') :=
    continuousOn_logBarrier hd idxY idxZ fun w hw => by
      rw [hQ'_cl] at hw
      have hY := hw idxY; have hZ := hw idxZ
      simp only [a', b', true_or, or_true, ↓reduceIte] at hY hZ
      exact ⟨hY.1, hZ.1, by linarith [hY.2, hZ.2]⟩
  have hψ_cont : ContinuousOn ψ (closure Q') :=
    ((continuousOn_const.mul (by fun_prop)).add (continuousOn_const.mul (by fun_prop))).add
      (continuousOn_const.mul hlog_cont)
  -- `L ψ ≤ -N` on `Q'`.
  have hLψ : ∀ w ∈ Q', ∑ j : Fin (n + 1), c j * fderiv ℝ (fderiv ℝ ψ) w
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) ≤ -N := by
    intro w hw
    have hY := hw idxY; have hZ := hw idxZ
    simp only [a', b', true_or, or_true, ↓reduceIte] at hY hZ
    have hpt : ∀ j : Fin (n + 1), fderiv ℝ (fderiv ℝ ψ) w
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
        (4 * M / d ^ 2) * (if j ∈ S_other then 2 else 0) +
          k * fderiv ℝ (fderiv ℝ (logBarrier d idxY idxZ)) w
            (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := fun j => by
      dsimp [ψ]
      rw [second_fderiv_sum hQ'_open
        ((contDiffOn_const.mul (by fun_prop)).add (contDiffOn_const.mul (by fun_prop)))
        (contDiffOn_const.mul hlog_c2) hw,
        second_fderiv_sum hQ'_open (contDiffOn_const.mul (by fun_prop))
          (contDiffOn_const.mul (by fun_prop)) hw,
        second_fderiv_const_mul hQ'_open (4 * M / d ^ 2) (by fun_prop) hw,
        second_fderiv_const_mul hQ'_open (4 * μ / d) (by fun_prop) hw,
        second_fderiv_const_mul hQ'_open k hlog_c2 hw,
        second_fderiv_sum_sq, second_fderiv_coord_prod hYZ]
      ring
    simp_rw [hpt, mul_add, Finset.sum_add_distrib]
    have hsum1 : ∑ j : Fin (n + 1), c j * ((4 * M / d ^ 2) * if j ∈ S_other then 2 else 0) ≤
        8 * (n : ℝ) * M / d ^ 2 := by
      have hterm : ∀ j : Fin (n + 1),
          c j * ((4 * M / d ^ 2) * if j ∈ S_other then 2 else 0) =
          if j ∈ S_other then 8 * M / d ^ 2 else 0 := fun j => by
        by_cases hj : j ∈ S_other
        · have hjZ : j ≠ idxZ := (Finset.mem_erase.mp hj).1
          have hjY : j ≠ idxY := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp only [hj, ↓reduceIte, c, hjY, hjZ, or_self]
          ring
        · simp [hj]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (S_other.card : ℝ) ≤ n := by
        have hle : S_other.card ≤ n := by
          have : S_other.card = n + 1 - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hYZ.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          omega
        exact_mod_cast hle
      have hnonneg : 0 ≤ 8 * M / d ^ 2 := by positivity
      calc (S_other.card : ℝ) * (8 * M / d ^ 2) ≤ (n : ℝ) * (8 * M / d ^ 2) :=
            mul_le_mul_of_nonneg_right hcard hnonneg
        _ = 8 * (n : ℝ) * M / d ^ 2 := by ring
    have hsum2 : ∑ j : Fin (n + 1), c j * (k * fderiv ℝ (fderiv ℝ (logBarrier d idxY idxZ)) w
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) ≤ -(3 / 4 : ℝ) * k := by
      have hrew : ∀ j : Fin (n + 1),
          c j * (k * fderiv ℝ (fderiv ℝ (logBarrier d idxY idxZ)) w
            (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) =
          k * (c j * fderiv ℝ (fderiv ℝ (logBarrier d idxY idxZ)) w
            (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) := fun _ => by ring
      simp_rw [hrew, ← Finset.mul_sum]
      have hlog_sum : ∑ j : Fin (n + 1), c j * fderiv ℝ (fderiv ℝ (logBarrier d idxY idxZ)) w
          (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) ≤ -(3 / 4 : ℝ) := by
        simp_rw [second_fderiv_logBarrier hd hYZ hY.1 hZ.1]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxY),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hYZ.symm, Finset.mem_univ idxZ⟩)]
        have hzero : ∑ j ∈ (Finset.univ.erase idxY).erase idxZ, c j *
            (if j = idxY then -(w idxZ * (w idxY + 2 * w idxZ)) / (w idxY + w idxZ) ^ 2
             else if j = idxZ then -(w idxY * (2 * w idxY + w idxZ)) / (w idxY + w idxZ) ^ 2
             else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hjZ := (Finset.mem_erase.mp hj).1
            have hjY := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [hjY, hjZ]
        rw [hzero, add_zero]
        simp only [c, true_or, or_true, hYZ.symm, ↓reduceIte]
        have hpos : 0 < (w idxY + w idxZ) ^ 2 := sq_pos_of_pos (by linarith [hY.1, hZ.1])
        rw [show (1 / 2 : ℝ) * (-(w idxZ * (w idxY + 2 * w idxZ)) / (w idxY + w idxZ) ^ 2) +
            (1 / 2 : ℝ) * (-(w idxY * (2 * w idxY + w idxZ)) / (w idxY + w idxZ) ^ 2) =
            -(w idxY ^ 2 + w idxY * w idxZ + w idxZ ^ 2) / (w idxY + w idxZ) ^ 2 by ring]
        rw [div_le_iff₀ hpos]
        nlinarith [sq_nonneg (w idxY - w idxZ)]
      nlinarith
    have hk_eq : 8 * (n : ℝ) * M / d ^ 2 + -(3 / 4 : ℝ) * k = -N := by dsimp [k]; ring
    linarith
  -- Boundary inequality `|φ w| ≤ ψ w` on `frontier Q'`.
  have hbdry : ∀ w ∈ frontier Q', |φ w| ≤ ψ w := by
    intro w hw
    have hw_cl : w ∈ closure Q' := hw.1
    rw [hQ'_cl] at hw_cl
    have hY := hw_cl idxY; have hZ := hw_cl idxZ
    simp only [a', b', true_or, or_true, ↓reduceIte] at hY hZ
    have hsum_nonneg : 0 ≤ (4 * M / d ^ 2) * ∑ j ∈ S_other, (w j) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hprod_nonneg : 0 ≤ (4 * μ / d) * (w idxY * w idxZ) :=
      mul_nonneg (by positivity) (mul_nonneg hY.1 hZ.1)
    have hlog_nonneg : 0 ≤ k * logBarrier d idxY idxZ w := by
      refine mul_nonneg hk0 ?_
      dsimp [logBarrier]
      by_cases h0 : w idxY + w idxZ = 0
      · simp [show w idxY = 0 by linarith]
      · have hpos : 0 < w idxY + w idxZ := lt_of_le_of_ne (by linarith) (Ne.symm h0)
        have hge1 : (1 : ℝ) ≤ 2 * d / (w idxY + w idxZ) := by
          rw [le_div_iff₀ hpos]; linarith [hY.2, hZ.2]
        exact mul_nonneg (mul_nonneg hY.1 hZ.1) (Real.log_nonneg hge1)
    by_cases hY0 : w idxY = 0
    · have h1 : P 1 1 w = P (-1) 1 w := by ext k; rw [hP_apply, hP_apply]; split_ifs <;> simp [hY0]
      have h2 : P 1 (-1) w = P (-1) (-1) w := by
        ext k; rw [hP_apply, hP_apply]; split_ifs <;> simp [hY0]
      have hφ0 : φ w = 0 := by dsimp [φ]; rw [h1, h2]; ring
      rw [hφ0, abs_zero]; dsimp [ψ]; linarith
    · by_cases hZ0 : w idxZ = 0
      · have h1 : P 1 1 w = P 1 (-1) w := by
          ext k; rw [hP_apply, hP_apply]; split_ifs <;> simp [hZ0]
        have h2 : P (-1) 1 w = P (-1) (-1) w := by
          ext k; rw [hP_apply, hP_apply]; split_ifs <;> simp [hZ0]
        have hφ0 : φ w = 0 := by dsimp [φ]; rw [h1, h2]; ring
        rw [hφ0, abs_zero]; dsimp [ψ]; linarith
      · -- Both `w idxY > 0` and `w idxZ > 0`.
        have hw_not_Q' : w ∉ Q' := by rw [frontier, hQ'_open.interior_eq] at hw; exact hw.2
        by_cases hYd : w idxY = d / 4
        · -- MVT along coordinate `i₀` for `u(P 1 1 w) - u(P 1 (-1) w)` and the `-1` pair.
          let base : ℝ → E n := fun s => WithLp.toLp 2 fun k =>
            if k = i₀ then s * w idxY else w (Fin.castSucc k)
          have hmvt_s : ∀ s : ℝ, |s| = 1 →
              |u (P s 1 w) - u (P s (-1) w)| ≤ 2 * μ * w idxZ := fun s hs => by
            have hseg : ∀ t ∈ Icc (-w idxZ) (w idxZ),
                base s + t • EuclideanSpace.single i₀ 1 ∈ Q := fun t ht k => by
              by_cases hk : k = i₀
              · subst hk
                have hval : (base s + t • EuclideanSpace.single i₀ (1 : ℝ)) i₀ =
                    s * w idxY + t := by simp [base]
                rw [hval]
                have habs_t : |t| ≤ w idxZ := abs_le.mpr ht
                calc |s * w idxY + t| ≤ |s * w idxY| + |t| := abs_add_le _ _
                  _ = w idxY + |t| := by rw [abs_mul, hs, one_mul, abs_of_nonneg hY.1]
                  _ < d := by linarith [hY.2, hZ.2]
              · have hval : (base s + t • EuclideanSpace.single i₀ (1 : ℝ)) k =
                    w (Fin.castSucc k) := by
                  simp [base, hk]
                rw [hval]
                have hneY : Fin.castSucc k ≠ idxY := fun h => hk (Fin.castSucc_injective n h)
                have hneZ : Fin.castSucc k ≠ idxZ := Fin.castSucc_ne_last k
                have hkd := hw_cl (Fin.castSucc k)
                simp only [a', b', hneY, hneZ, or_self, ↓reduceIte] at hkd
                rw [abs_lt]; constructor <;> linarith [hkd.1, hkd.2]
            have h1 := mvt_coord_diff hQ_open hu (a := -w idxZ) (b := w idxZ) (μ := μ)
              (by linarith [hZ.1]) hseg (fun t ht => hμ _ (hseg t ht))
            have heq1 : base s + w idxZ • EuclideanSpace.single i₀ 1 = P s 1 w := by
              ext k; rw [hP_apply]; by_cases hk : k = i₀
              · subst hk; simp [base]
              · simp [base, hk]
            have heq2 : base s + (-w idxZ) • EuclideanSpace.single i₀ 1 = P s (-1) w := by
              ext k; rw [hP_apply]; by_cases hk : k = i₀
              · subst hk; simp [base]
              · simp [base, hk]
            rw [heq1, heq2] at h1
            linarith
          have h1 := hmvt_s 1 (by norm_num)
          have h2 := hmvt_s (-1) (by norm_num)
          have hφ_bd : |φ w| ≤ μ * w idxZ := by
            dsimp [φ]
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            have hrew : u (P 1 1 w) - u (P 1 (-1) w) - u (P (-1) 1 w) + u (P (-1) (-1) w) =
                (u (P 1 1 w) - u (P 1 (-1) w)) - (u (P (-1) 1 w) - u (P (-1) (-1) w)) := by ring
            rw [hrew]
            have htri := abs_sub (u (P 1 1 w) - u (P 1 (-1) w)) (u (P (-1) 1 w) - u (P (-1) (-1) w))
            linarith
          have hμ_eq : (4 * μ / d) * (w idxY * w idxZ) = μ * w idxZ := by
            rw [hYd]; field_simp [hd.ne']
          dsimp [ψ]; linarith
        · by_cases hZd : w idxZ = d / 4
          · -- MVT along coordinate `i₀` for `u(P 1 s w) - u(P (-1) s w)`.
            let base : ℝ → E n := fun s => WithLp.toLp 2 fun k =>
              if k = i₀ then s * w idxZ else w (Fin.castSucc k)
            have hmvt_s : ∀ s : ℝ, |s| = 1 →
                |u (P 1 s w) - u (P (-1) s w)| ≤ 2 * μ * w idxY := fun s hs => by
              have hseg : ∀ t ∈ Icc (-w idxY) (w idxY),
                  base s + t • EuclideanSpace.single i₀ 1 ∈ Q := fun t ht k => by
                by_cases hk : k = i₀
                · subst hk
                  have hval : (base s + t • EuclideanSpace.single i₀ (1 : ℝ)) i₀ =
                      s * w idxZ + t := by simp [base]
                  rw [hval]
                  have habs_t : |t| ≤ w idxY := abs_le.mpr ht
                  calc |s * w idxZ + t| ≤ |s * w idxZ| + |t| := abs_add_le _ _
                    _ = w idxZ + |t| := by rw [abs_mul, hs, one_mul, abs_of_nonneg hZ.1]
                    _ < d := by linarith [hY.2, hZ.2]
                · have hval : (base s + t • EuclideanSpace.single i₀ (1 : ℝ)) k =
                      w (Fin.castSucc k) := by simp [base, hk]
                  rw [hval]
                  have hneY : Fin.castSucc k ≠ idxY := fun h => hk (Fin.castSucc_injective n h)
                  have hneZ : Fin.castSucc k ≠ idxZ := Fin.castSucc_ne_last k
                  have hkd := hw_cl (Fin.castSucc k)
                  simp only [a', b', hneY, hneZ, or_self, ↓reduceIte] at hkd
                  rw [abs_lt]; constructor <;> linarith [hkd.1, hkd.2]
              have h1 := mvt_coord_diff hQ_open hu (a := -w idxY) (b := w idxY) (μ := μ)
                (by linarith [hY.1]) hseg (fun t ht => hμ _ (hseg t ht))
              have heq1 : base s + w idxY • EuclideanSpace.single i₀ 1 = P 1 s w := by
                ext k; rw [hP_apply]; by_cases hk : k = i₀
                · subst hk; simp [base]; ring
                · simp [base, hk]
              have heq2 : base s + (-w idxY) • EuclideanSpace.single i₀ 1 = P (-1) s w := by
                ext k; rw [hP_apply]; by_cases hk : k = i₀
                · subst hk; simp [base]; ring
                · simp [base, hk]
              rw [heq1, heq2] at h1
              linarith
            have h1 := hmvt_s 1 (by norm_num)
            have h2 := hmvt_s (-1) (by norm_num)
            have hφ_bd : |φ w| ≤ μ * w idxY := by
              dsimp [φ]
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
              have hrew : u (P 1 1 w) - u (P 1 (-1) w) - u (P (-1) 1 w) + u (P (-1) (-1) w) =
                  (u (P 1 1 w) - u (P (-1) 1 w)) - (u (P 1 (-1) w) - u (P (-1) (-1) w)) := by ring
              rw [hrew]
              have htri := abs_sub (u (P 1 1 w) - u (P (-1) 1 w))
                (u (P 1 (-1) w) - u (P (-1) (-1) w))
              linarith
            have hμ_eq : (4 * μ / d) * (w idxY * w idxZ) = μ * w idxY := by
              rw [hZd]; field_simp [hd.ne']
            dsimp [ψ]; linarith
          · -- Some `j ∈ S_other` satisfies `|w j| = d / 2`.
            have hex_j : ∃ j ∈ S_other, |w j| = d / 2 := by
              by_contra hall
              push Not at hall
              apply hw_not_Q'
              intro j
              by_cases hjY : j = idxY
              · subst hjY
                simp only [a', b', true_or, ↓reduceIte]
                exact ⟨lt_of_le_of_ne hY.1 (Ne.symm hY0), lt_of_le_of_ne hY.2 hYd⟩
              · by_cases hjZ : j = idxZ
                · subst hjZ
                  simp only [a', b', or_true, ↓reduceIte]
                  exact ⟨lt_of_le_of_ne hZ.1 (Ne.symm hZ0), lt_of_le_of_ne hZ.2 hZd⟩
                · have hjS : j ∈ S_other :=
                    Finset.mem_erase.mpr ⟨hjZ, Finset.mem_erase.mpr ⟨hjY, Finset.mem_univ j⟩⟩
                  have hcl := hw_cl j
                  simp only [a', b', hjY, hjZ, or_self, ↓reduceIte] at hcl ⊢
                  exact abs_lt.mp (lt_of_le_of_ne (abs_le.mpr hcl) (hall j hjS))
            obtain ⟨j, hjS, hwjd⟩ := hex_j
            have hsq_le : (d / 2) ^ 2 ≤ ∑ l ∈ S_other, (w l) ^ 2 := by
              have h1 := Finset.single_le_sum (fun l _ => sq_nonneg (w l)) hjS
              rw [← sq_abs (w j), hwjd] at h1
              exact h1
            have hφ_M : |φ w| ≤ M := by
              dsimp [φ]
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
              have hu1 := hM _ (hP_in_Q 1 1 (by norm_num) (by norm_num) w hw.1)
              have hu2 := hM _ (hP_in_Q 1 (-1) (by norm_num) (by norm_num) w hw.1)
              have hu3 := hM _ (hP_in_Q (-1) 1 (by norm_num) (by norm_num) w hw.1)
              have hu4 := hM _ (hP_in_Q (-1) (-1) (by norm_num) (by norm_num) w hw.1)
              have := abs_add_le (u (P 1 1 w) - u (P 1 (-1) w) - u (P (-1) 1 w))
                (u (P (-1) (-1) w))
              have := abs_sub (u (P 1 1 w) - u (P 1 (-1) w)) (u (P (-1) 1 w))
              have := abs_sub (u (P 1 1 w)) (u (P 1 (-1) w))
              linarith
            have hM_le : M ≤ (4 * M / d ^ 2) * ∑ l ∈ S_other, (w l) ^ 2 :=
              calc M = (4 * M / d ^ 2) * (d / 2) ^ 2 := by field_simp [hd.ne']; ring
                _ ≤ (4 * M / d ^ 2) * ∑ l ∈ S_other, (w l) ^ 2 :=
                    mul_le_mul_of_nonneg_left hsq_le (by positivity)
            dsimp [ψ]; linarith
  -- Apply `diag_min_principle` to `ψ + φ` and `ψ - φ` on `Q'`.
  have hle_pos : ∀ w ∈ closure Q', 0 ≤ ψ w + φ w := by
    refine diag_min_principle (Nat.succ_pos n) hQ'_open hQ'_bdd hQ'_ne (c := c)
      (by norm_num : (0 : ℝ) < 1 / 2) hc_ge (hψ_c2.add hφ_c2) (hψ_cont.add hφ_cont)
      (fun w hw => ?_) (fun w hw => by linarith [neg_abs_le (φ w), hbdry w hw])
    have hpt : ∀ j : Fin (n + 1), c j * fderiv ℝ (fderiv ℝ (fun z => ψ z + φ z)) w
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
        c j * fderiv ℝ (fderiv ℝ ψ) w (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
        c j * fderiv ℝ (fderiv ℝ φ) w (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) :=
      fun j => by rw [second_fderiv_sum hQ'_open hψ_c2 hφ_c2 hw, mul_add]
    simp_rw [hpt, Finset.sum_add_distrib]
    linarith [hLψ w hw, le_abs_self (∑ j : Fin (n + 1), c j * fderiv ℝ (fderiv ℝ φ) w
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)), hLφ w hw]
  have hle_neg : ∀ w ∈ closure Q', 0 ≤ ψ w - φ w := by
    refine diag_min_principle (Nat.succ_pos n) hQ'_open hQ'_bdd hQ'_ne (c := c)
      (by norm_num : (0 : ℝ) < 1 / 2) hc_ge (hψ_c2.sub hφ_c2) (hψ_cont.sub hφ_cont)
      (fun w hw => ?_) (fun w hw => by linarith [le_abs_self (φ w), hbdry w hw])
    have hpt : ∀ j : Fin (n + 1), c j * fderiv ℝ (fderiv ℝ (fun z => ψ z - φ z)) w
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
        c j * fderiv ℝ (fderiv ℝ ψ) w (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) -
        c j * fderiv ℝ (fderiv ℝ φ) w (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) :=
      fun j => by rw [second_fderiv_sub hQ'_open hψ_c2 hφ_c2 hw, mul_sub]
    simp_rw [hpt, Finset.sum_sub_distrib]
    linarith [hLψ w hw, neg_abs_le (∑ j : Fin (n + 1), c j * fderiv ℝ (fderiv ℝ φ) w
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)), hLφ w hw]
  -- Evaluate at `w_z = y • single idxY 1 + z • single idxZ 1`, divide by `z`, and let `z → 0⁺`.
  let wz : ℝ → E (n + 1) := fun z =>
    y • EuclideanSpace.single idxY 1 + z • EuclideanSpace.single idxZ 1
  have hbound_z : ∀ z ∈ Ioo (0 : ℝ) (d / 4),
      |φ (wz z) / z| ≤ (4 * μ / d) * y + k * y * Real.log (2 * d / (y + z)) := by
    intro z hz
    have hwz_cl : wz z ∈ closure Q' := by
      rw [hQ'_cl]
      intro j
      dsimp [wz, a', b']
      by_cases h1 : j = idxY
      · subst h1; simp [hYZ, hy0.le, hyd.le]
      · by_cases h2 : j = idxZ
        · subst h2; simp [h1, hz.1.le, hz.2.le]
        · simp [h1, h2]; linarith
    have habs : |φ (wz z)| ≤ ψ (wz z) :=
      abs_le.mpr ⟨by linarith [hle_pos (wz z) hwz_cl], by linarith [hle_neg (wz z) hwz_cl]⟩
    have hsum0 : ∑ j ∈ S_other, (wz z j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hjZ := (Finset.mem_erase.mp hj).1
        have hjY := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [wz, hjY, hjZ]
    have hY_eq : wz z idxY = y := by simp [wz, hYZ]
    have hZ_eq : wz z idxZ = z := by simp [wz, hYZ.symm]
    have hψ_eq : ψ (wz z) = z * ((4 * μ / d) * y + k * y * Real.log (2 * d / (y + z))) := by
      dsimp [ψ, logBarrier]
      rw [hsum0, hY_eq, hZ_eq]
      ring
    rw [hψ_eq] at habs
    rw [abs_div, abs_of_pos hz.1, div_le_iff₀ hz.1]
    linarith
  -- Limit of `|φ (wz z) / z|` as `z → 0⁺`.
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
  have hderiv_s : ∀ (s1 s2 : ℝ) (p : E n),
      DifferentiableAt ℝ u p → p = (s1 * y) • EuclideanSpace.single i₀ 1 →
      HasDerivAt (fun z : ℝ => u (P s1 s2 (wz z)))
        (s2 * fderiv ℝ u p (EuclideanSpace.single i₀ 1)) 0 := by
    intro s1 s2 p hdp' hp
    have heq : ∀ z : ℝ, P s1 s2 (wz z) = p + (s2 * z) • EuclideanSpace.single i₀ 1 := by
      intro z; ext k
      rw [hP_apply, hp]
      by_cases hk : k = i₀
      · subst hk; simp [wz, hYZ, hYZ.symm]
      · simp [wz, hk, idxZ, Fin.castSucc_ne_last, EuclideanSpace.single,
          show Fin.castSucc k ≠ idxY from fun h => hk (Fin.castSucc_injective n h)]
    simp_rw [heq]
    have hl : HasDerivAt (fun z : ℝ => p + (s2 * z) • EuclideanSpace.single i₀ (1 : ℝ))
        (s2 • EuclideanSpace.single i₀ 1) 0 := by
      have h1 : HasDerivAt (fun z : ℝ => s2 * z) s2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul s2
      exact (h1.smul_const (EuclideanSpace.single i₀ (1 : ℝ))).const_add p
    have hdp0 : HasFDerivAt u (fderiv ℝ u p)
        (p + (s2 * (0 : ℝ)) • EuclideanSpace.single i₀ (1 : ℝ)) := by
      rw [mul_zero, zero_smul, add_zero]
      exact hdp'.hasFDerivAt
    have hc := hdp0.comp_hasDerivAt 0 hl
    rw [map_smul, smul_eq_mul] at hc
    exact hc
  have hderiv_φ : HasDerivAt (fun z : ℝ => φ (wz z))
      ((1 / 2 : ℝ) * (fderiv ℝ u (y • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1) -
        fderiv ℝ u ((-y) • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1))) 0 := by
    have hd1 := hderiv_s 1 1 _ hdp (by simp)
    have hd2 := hderiv_s 1 (-1) _ hdp (by simp)
    have hd3 := hderiv_s (-1) 1 _ hdm (by simp)
    have hd4 := hderiv_s (-1) (-1) _ hdm (by simp)
    have hall := (((hd1.sub hd2).sub hd3).add hd4).const_mul (1 / 4 : ℝ)
    convert hall using 1
    ring
  have hslope_tend : Tendsto (fun z : ℝ => |φ (wz z) / z|) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 / 2 : ℝ) * |fderiv ℝ u (y • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1) -
        fderiv ℝ u ((-y) • EuclideanSpace.single i₀ 1) (EuclideanSpace.single i₀ 1)|)) := by
    have h0 : φ (wz 0) = 0 := by
      have h1 : P 1 1 (wz 0) = P 1 (-1) (wz 0) := by
        ext k; rw [hP_apply, hP_apply]; split_ifs <;> simp [wz, hYZ.symm]
      have h2 : P (-1) 1 (wz 0) = P (-1) (-1) (wz 0) := by
        ext k; rw [hP_apply, hP_apply]; split_ifs <;> simp [wz, hYZ.symm]
      dsimp [φ]; rw [h1, h2]; ring
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hderiv_φ
    have hsub_ne : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun z hz => hz.ne'
    have hmono := (hs.mono_left (nhdsWithin_mono 0 hsub_ne)).abs
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmono
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    simp [h0, smul_eq_mul, div_eq_inv_mul]
  have hrhs_tend : Tendsto (fun z : ℝ => (4 * μ / d) * y + k * y * Real.log (2 * d / (y + z)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((4 * μ / d) * y + k * y * Real.log (2 * d / y))) := by
    have hca : ContinuousAt (fun z : ℝ => (4 * μ / d) * y + k * y * Real.log (2 * d / (y + z)))
        0 := by
      refine continuousAt_const.add (continuousAt_const.mul ?_)
      have hdiv_ne : 2 * d / (y + 0) ≠ 0 := by rw [add_zero]; exact (div_pos (by linarith) hy0).ne'
      have hy_ne : y + (0 : ℝ) ≠ 0 := by rw [add_zero]; exact hy0.ne'
      exact ContinuousAt.log (continuousAt_const.div (continuousAt_const.add continuousAt_id) hy_ne)
        hdiv_ne
    have h0 := hca.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [add_zero] at h0
  exact le_of_tendsto_of_tendsto hslope_tend hrhs_tend
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < d / 4)) hbound_z)

end PDEBase.Elliptic
