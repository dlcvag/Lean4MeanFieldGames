/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.HopfLax

/-!
# The Hopf–Lax formula as the variational value function

For a convex superlinear Lagrangian `L : ℝⁿ → ℝ` and a Lipschitz initial datum `g : ℝⁿ → ℝ`,
L. C. Evans, *Partial Differential Equations*, 2nd ed., §3.3.2, Theorem 4 (pp. 123–124), identifies
the value function of the calculus-of-variations problem (17),
`u(x, t) = inf { ∫₀ᵗ L(w'(s)) ds + g(w(0)) | w ∈ C¹([0, t]; ℝⁿ), w(t) = x }` (`t > 0`),
with the Hopf–Lax formula (21), `min_{y ∈ ℝⁿ} { t L((x - y)/t) + g(y) }`.

We prove both parts of Theorem 4 for `PDEBase.HamiltonJacobi.hopfLax`:

* `PDEBase.HamiltonJacobi.hopfLax_isLeast`: the infimum in `hopfLax L g x t` over `y ∈ ℝⁿ` is
  attained as a minimum (Evans §3.3.2, Theorem 4, eq. (21) and Step 3, pp. 123–124);
* `PDEBase.HamiltonJacobi.hopfLax_value_function`: for every `C¹` curve `w` on `[0, t]`, the
  Lagrangian integrand `s ↦ L(derivWithin w [0, t] s)` is interval-integrable on `0..t`, and
  `hopfLax L g x t` is both the least element (`IsLeast`) and the infimum (`sInf`) of the augmented
  action `∫₀ᵗ L(w'(s)) ds + g(w(0))` over `C¹` curves `w` on `[0, t]` satisfying `w(t) = x`
  (Evans §3.3.2, Theorem 4, pp. 123–124).

## Main declarations

* `PDEBase.HamiltonJacobi.hopfLax_isLeast`: attainment of the minimum in the Hopf–Lax formula
  (`Hopf-Lax-Minimizer-Exists`).
* `PDEBase.HamiltonJacobi.hopfLax_value_function`: variational value-function representation of the
  Hopf–Lax formula (`Hopf-Lax-Value-Function`).
-/

open Set Filter Topology Metric MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Private trajectory regularity and Jensen helpers -/

private theorem intervalIntegrable_lagrangian_derivWithin {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : ConvexOn ℝ Set.univ L)
    {t : ℝ} (ht : 0 < t) {w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffOn ℝ 1 w (Set.Icc 0 t)) :
    IntervalIntegrable (fun s => L (derivWithin w (Set.Icc 0 t) s)) MeasureTheory.volume 0 t := by
  have hL_cont : Continuous L := continuousOn_univ.mp (hL.continuousOn isOpen_univ)
  have hdw_cont : ContinuousOn (derivWithin w (Set.Icc 0 t)) (Set.Icc 0 t) :=
    (hw.derivWithin (uniqueDiffOn_Icc ht) (m := 0) (by simp)).continuousOn
  exact (hL_cont.comp_continuousOn hdw_cont).intervalIntegrable_of_Icc ht.le

private theorem jensen_action_lower_bound {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → ℝ} (hL : ConvexOn ℝ Set.univ L)
    {t : ℝ} (ht : 0 < t) {w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hw : ContDiffOn ℝ 1 w (Set.Icc 0 t)) :
    t * L (t⁻¹ • (w t - w 0)) ≤ ∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s) := by
  have hdw_cont : ContinuousOn (derivWithin w (Set.Icc 0 t)) (Set.Icc 0 t) :=
    (hw.derivWithin (uniqueDiffOn_Icc ht) (m := 0) (by simp)).continuousOn
  have hdw_int : IntegrableOn (derivWithin w (Set.Icc 0 t)) (Set.Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (hdw_cont.intervalIntegrable_of_Icc ht.le)
  have hLw_int :
      IntegrableOn (L ∘ derivWithin w (Set.Icc 0 t)) (Set.Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (intervalIntegrable_lagrangian_derivWithin hL ht hw)
  have hvol_pos : (0 : ENNReal) < volume (Set.Ioc 0 t) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)
  have hvol_ne_top : volume (Set.Ioc 0 t) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hvol_real : volume.real (Set.Ioc 0 t) = t := by
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal ht.le]
  have hjensen := hL.map_set_average_le (hL.continuousOn isOpen_univ) isClosed_univ
    hvol_pos.ne' hvol_ne_top (Eventually.of_forall fun _ => Set.mem_univ _) hdw_int hLw_int
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, hvol_real,
    ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hw ht.le, smul_eq_mul] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen ht.le
  rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul

private theorem straightLine_action {n : ℕ}
    (L g : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) :
    let w : ℝ → EuclideanSpace ℝ (Fin n) := fun s => y + (s / t) • (x - y)
    ContDiffOn ℝ 1 w (Set.Icc 0 t) ∧ w t = x ∧
      (∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s)) + g (w 0) =
        t * L (t⁻¹ • (x - y)) + g y := by
  intro w
  have hw_cd : ContDiff ℝ 1 w :=
    contDiff_const.add ((contDiff_id.div_const t).smul contDiff_const)
  have hw_deriv : ∀ s ∈ Set.Icc 0 t, derivWithin w (Set.Icc 0 t) s = t⁻¹ • (x - y) := by
    intro s hs
    have hd : HasDerivAt w ((1 / t) • (x - y)) s :=
      (((hasDerivAt_id s).div_const t).smul_const (x - y)).const_add y
    rw [one_div] at hd
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht s hs)
  have hint :
      (∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s)) = t * L (t⁻¹ • (x - y)) := by
    have hcongr :
        (∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s)) =
          ∫ _ in (0 : ℝ)..t, L (t⁻¹ • (x - y)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.le] at hs
      rw [hw_deriv s hs]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  refine ⟨hw_cd.contDiffOn, ?_, ?_⟩
  · simp [w, div_self ht.ne']
  · have hw0 : w 0 = y := by simp [w]
    rw [hint, hw0]

/-! ### Main theorems -/

/-- **Evans §3.3.2, Theorem 4, eq. (21) and Step 3 (pp. 123–124): attainment in the Hopf–Lax
formula.** For a convex superlinear Lagrangian `L : ℝⁿ → ℝ`, a `K`-Lipschitz initial datum
`g : ℝⁿ → ℝ`, `x ∈ ℝⁿ`, and `t > 0`, `hopfLax L g x t` is the least element of
`{ t L((x - y)/t) + g(y) | y ∈ ℝⁿ }`; in particular, the infimum defining `hopfLax` is attained at
some `y ∈ ℝⁿ`. -/
theorem hopfLax_isLeast {n : ℕ}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hg : LipschitzWith K g)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    IsLeast (Set.range fun y => t * L (t⁻¹ • (x - y)) + g y) (hopfLax L g x t) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y => t * L (t⁻¹ • (x - y)) + g y
  obtain ⟨M, hM⟩ := hs.exists_bound hL ((K : ℝ) + 1)
  have hf_coercive : ∀ y, g x - t * M + ‖x - y‖ ≤ f y := by
    intro y
    have hg_lip : g x - g y ≤ (K : ℝ) * ‖x - y‖ := by
      have hdist := hg.dist_le_mul x y
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at hdist
      exact (le_abs_self _).trans hdist
    have hnorm : ‖t⁻¹ • (x - y)‖ = t⁻¹ * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have hL_low := hM (t⁻¹ • (x - y))
    rw [hnorm] at hL_low
    have htL := mul_le_mul_of_nonneg_left hL_low ht.le
    have hsimp : t * (((K : ℝ) + 1) * (t⁻¹ * ‖x - y‖) - M) =
        ((K : ℝ) + 1) * ‖x - y‖ - t * M := by
      field_simp
    rw [hsimp] at htL
    dsimp [f]
    linarith
  have hL_cont : Continuous L := continuousOn_univ.mp (hL.continuousOn isOpen_univ)
  have hg_cont : Continuous g := hg.continuous
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  let r : ℝ := max 0 (t * L 0 + t * M)
  have hr0 : 0 ≤ r := le_max_left 0 _
  have hx_mem : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr0
  obtain ⟨y₀, _, hy₀_min⟩ :=
    (isCompact_closedBall x r).exists_isMinOn ⟨x, hx_mem⟩ hf_cont.continuousOn
  have hfx : f x = t * L 0 + g x := by simp [f]
  have hy₀_le_x : f y₀ ≤ f x := hy₀_min hx_mem
  have hy₀_le : ∀ y, f y₀ ≤ f y := by
    intro y
    by_cases hy : y ∈ Metric.closedBall x r
    · exact hy₀_min hy
    · have hr_lt : r < ‖x - y‖ := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
        exact hy
      have hbound : t * L 0 + t * M ≤ r := le_max_right 0 _
      have hcoer := hf_coercive y
      linarith
  have hleast : IsLeast (Set.range f) (f y₀) :=
    ⟨⟨y₀, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hy₀_le y⟩
  have heq : hopfLax L g x t = f y₀ := by
    rw [hopfLax_of_pos ht, hopfLaxInf, ← sInf_range]
    exact hleast.csInf_eq
  simpa only [f, heq] using hleast

/-- **Evans §3.3.2, Theorem 4 (pp. 123–124): the Hopf–Lax formula is the value function.**
For a convex superlinear Lagrangian `L : ℝⁿ → ℝ`, a `K`-Lipschitz initial datum `g : ℝⁿ → ℝ`,
`x ∈ ℝⁿ`, and `t > 0`:
1. for every curve `w ∈ C¹([0, t]; ℝⁿ)`, the running cost `s ↦ L(derivWithin w [0, t] s)` is
   interval-integrable on `0..t`;
2. `hopfLax L g x t` is the least element (`IsLeast`) of the set of augmented action values
   `∫₀ᵗ L(w'(s)) ds + g(w(0))` over curves `w ∈ C¹([0, t]; ℝⁿ)` satisfying `w(t) = x`; and
3. the infimum (`sInf`) of those augmented action values equals `hopfLax L g x t`.

Compared with Evans's eqs. (17) and (21), curves in `C¹([0, t]; ℝⁿ)` are represented by
`ContDiffOn ℝ 1 w (Set.Icc 0 t)` with within-derivative `derivWithin w (Set.Icc 0 t) s` (which
depends only on `w` on `[0, t]` and agrees with `deriv w s` on `(0, t)`), and integrability and
`IsLeast` are stated explicitly alongside `sInf` so that neither the interval integral nor the
conditional real infimum can take a junk value. -/
theorem hopfLax_value_function {n : ℕ}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hg : LipschitzWith K g)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    (∀ w : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 w (Set.Icc 0 t) →
      IntervalIntegrable (fun s => L (derivWithin w (Set.Icc 0 t) s))
        MeasureTheory.volume 0 t) ∧
    IsLeast
      { J : ℝ | ∃ w : ℝ → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ 1 w (Set.Icc 0 t) ∧ w t = x ∧
          J = (∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s)) + g (w 0) }
      (hopfLax L g x t) ∧
    sInf
      { J : ℝ | ∃ w : ℝ → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ 1 w (Set.Icc 0 t) ∧ w t = x ∧
          J = (∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s)) + g (w 0) } =
      hopfLax L g x t := by
  have hHL := hopfLax_isLeast hL hs hg x ht
  have hleast :
      IsLeast
        { J : ℝ | ∃ w : ℝ → EuclideanSpace ℝ (Fin n),
          ContDiffOn ℝ 1 w (Set.Icc 0 t) ∧ w t = x ∧
            J = (∫ s in (0 : ℝ)..t, L (derivWithin w (Set.Icc 0 t) s)) + g (w 0) }
        (hopfLax L g x t) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨y₀, hy₀⟩ := hHL.1
      obtain ⟨hw₀_cd, hw₀_end, hw₀_act⟩ := straightLine_action L g x y₀ ht
      exact ⟨_, hw₀_cd, hw₀_end, (hw₀_act.trans hy₀).symm⟩
    · rintro _ ⟨w, hw_cd, hwt, rfl⟩
      have hmin : hopfLax L g x t ≤ t * L (t⁻¹ • (x - w 0)) + g (w 0) :=
        hHL.2 ⟨w 0, rfl⟩
      have hjensen := jensen_action_lower_bound hL ht hw_cd
      rw [hwt] at hjensen
      linarith
  exact ⟨fun _ hw => intervalIntegrable_lagrangian_derivWithin hL ht hw, hleast, hleast.csInf_eq⟩

end PDEBase.HamiltonJacobi
