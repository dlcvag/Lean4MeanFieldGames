/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.MinimizerRegularity

/-!
# Hamilton's system for a periodic Tonelli Lagrangian

Helper file for `PDEBase.Control.EulerLagrangeFlow`, the Euler–Lagrange flow of Chapter 7 of Hung
V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. The Euler–Lagrange equation
`d/dt D_vL(γ, γ') = D_xL(γ, γ')` of a periodic Tonelli Lagrangian `L` is the first-order system
`(x, p)' = elField L (x, p)` in the variables `x = γ`, `p = D_vL(γ, γ')`, whose right-hand side
`(x, p) ↦ (v(x, p), D_xL(x, v(x, p)))` is `C¹` and `ℤⁿ`-periodic in `x`, with `v = velOfMom L`
the inverse of `D_vL`. This file proves the facts about that system the global theory needs:

* the Legendre inversion `D_vL(x, v(x, p)) = p` and `v(x, D_vL(x, v)) = v`,
* the periodicity of `D_vL`, `D_xL` and `v` in `x`,
* conservation of the energy `hamOfTonelli L x p` along every solution of `z' = c(t) • elField L z`,
* the coercivity `θ ‖v‖² / 2 - L(x, 0) ≤ H(x, p)` and the resulting bound of `p` on the sublevel
  sets of `H`, uniform in `x`.

## Main declarations

* `PDEBase.Control.elField`: the vector field of Hamilton's system.
* `PDEBase.Control.energy_const_of_hasDerivAt`: conservation of energy.
* `PDEBase.Control.exists_bound_of_energy_le`: a bound of `‖p‖` on `{H ≤ c}`.
-/

set_option autoImplicit false

open Set Filter Topology

noncomputable section

namespace PDEBase.Control

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- The lattice vector `k ∈ ℤⁿ` as an element of `ℝⁿ`. -/
abbrev latVec {n : ℕ} (k : Fin n → ℤ) : Euc n := WithLp.toLp 2 (fun i => (k i : ℝ))

lemma isSmooth_zero_of_periodicTonelli (hL : IsPeriodicTonelli L θ) :
    IsSmooth L (fun _ _ => (0 : ℝ)) where
  L_contDiff := hL.contDiff.of_le (by norm_num)
  c_diff := fun _ => differentiable_const _
  c_grad_cont := by simpa [gradient] using continuous_const

/-! ### Legendre inversion -/

lemma DvL_strong_mono' (hL : IsPeriodicTonelli L θ) (y v₁ v₂ : Euc n) :
    θ * ‖v₂ - v₁‖ ^ 2 ≤ inner ℝ (DvL L y v₂ - DvL L y v₁) (v₂ - v₁) := by
  have h1 := hL.taylor_lower y v₁ (v₂ - v₁)
  have h2 := hL.taylor_lower y v₂ (v₁ - v₂)
  simp only [add_sub_cancel] at h1 h2
  have hfd1 : fderiv ℝ (L y) v₁ (v₂ - v₁) = inner ℝ (DvL L y v₁) (v₂ - v₁) := by
    unfold DvL; rw [inner_gradient_left]
  have hfd2 : fderiv ℝ (L y) v₂ (v₁ - v₂) = -inner ℝ (DvL L y v₂) (v₂ - v₁) := by
    unfold DvL
    rw [inner_gradient_left, show v₁ - v₂ = -(v₂ - v₁) by abel, map_neg]
  rw [hfd1] at h1
  rw [hfd2, norm_sub_rev] at h2
  rw [inner_sub_left]
  linarith

lemma existsUnique_DvL_eq' (hL : IsPeriodicTonelli L θ) (y p : Euc n) :
    ∃! v : Euc n, DvL L y v = p := by
  obtain ⟨K, hK_pos, hK⟩ := hL.quadratic_bounds
  have hθ := hL.theta_pos
  let f : Euc n → ℝ := fun v => L y v - inner ℝ p v
  have hf_cont : Continuous f :=
    (hL.contDiff_right y).continuous.sub (innerSL ℝ p).continuous
  let R : ℝ := 4 * (‖p‖ + 2 * K + 1) / θ + 1
  have hR_pos : 0 < R := by positivity
  have hne : (Metric.closedBall (0 : Euc n) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_closedBall (0 : Euc n) R).exists_isMinOn hne hf_cont.continuousOn
  have hout : ∀ v : Euc n, R < ‖v‖ → f 0 < f v := by
    intro v hv
    have hL0 : L y 0 ≤ K := by simpa using (hK y 0).2
    have hLv : θ / 4 * ‖v‖ ^ 2 - K ≤ L y v := (hK y v).1
    have hcs : inner ℝ p v ≤ ‖p‖ * ‖v‖ := real_inner_le_norm p v
    have h1 : ‖p‖ + 2 * K + 1 < θ / 4 * ‖v‖ := by
      have hA : θ / 4 * (4 * (‖p‖ + 2 * K + 1) / θ) = ‖p‖ + 2 * K + 1 := by
        field_simp [ne_of_gt hθ]
      have hlt : 4 * (‖p‖ + 2 * K + 1) / θ < ‖v‖ := by dsimp [R] at hv; linarith
      have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < θ / 4)
      linarith
    have hv1 : 1 ≤ ‖v‖ := by
      dsimp [R] at hv
      have hnn : 0 ≤ 4 * (‖p‖ + 2 * K + 1) / θ := by positivity
      linarith
    have h2 : (‖p‖ + 2 * K + 1) * ‖v‖ < θ / 4 * ‖v‖ ^ 2 := by nlinarith
    dsimp only [f]
    simp only [inner_zero_right, sub_zero]
    nlinarith
  have hv₀_glob : IsMinOn f Set.univ v₀ := by
    intro v _
    by_cases hv : v ∈ Metric.closedBall (0 : Euc n) R
    · exact hv₀_min hv
    · have hgt : R < ‖v‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      exact (hv₀_min (Metric.mem_closedBall_self hR_pos.le)).trans (hout v hgt).le
  have hfd_zero : fderiv ℝ f v₀ = 0 :=
    (hv₀_glob.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hfd_f : HasFDerivAt f (fderiv ℝ (L y) v₀ - innerSL ℝ p) v₀ :=
    ((hL.contDiff_right y).differentiable (by norm_num) v₀).hasFDerivAt.sub
      (innerSL ℝ p).hasFDerivAt
  have hDvL : DvL L y v₀ = p := by
    have heq : fderiv ℝ (L y) v₀ = innerSL ℝ p := sub_eq_zero.mp (hfd_f.fderiv.symm.trans hfd_zero)
    unfold DvL gradient
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (Euc n)).symm_apply_apply p
  refine ⟨v₀, hDvL, fun v hv => ?_⟩
  have hmono := DvL_strong_mono' hL y v₀ v
  rw [hv, hDvL, sub_self, inner_zero_left] at hmono
  have hsq : ‖v - v₀‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖v - v₀‖]
  have h0 : ‖v - v₀‖ = 0 := by nlinarith [norm_nonneg (v - v₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- `v(x, ·)` inverts `D_vL(x, ·)` on the left: `D_vL(x, v(x, p)) = p`. -/
lemma DvL_velOfMom' (hL : IsPeriodicTonelli L θ) (y p : Euc n) :
    DvL L y (velOfMom L y p) = p := by
  classical
  have hex : ∃ v, DvL L y v = p := (existsUnique_DvL_eq' hL y p).exists
  unfold velOfMom
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- `v(x, ·)` inverts `D_vL(x, ·)` on the right: `v(x, D_vL(x, v)) = v`. -/
lemma velOfMom_DvL' (hL : IsPeriodicTonelli L θ) (y v : Euc n) :
    velOfMom L y (DvL L y v) = v :=
  (existsUnique_DvL_eq' hL y (DvL L y v)).unique (DvL_velOfMom' hL y (DvL L y v)) rfl

lemma contDiff_DxL' (hL : IsPeriodicTonelli L θ) :
    ContDiff ℝ 1 (fun z : Euc n × Euc n => DxL L z.1 z.2) := by
  have hs := isSmooth_zero_of_periodicTonelli hL
  have heq : (fun z : Euc n × Euc n => DxL L z.1 z.2) =
      fun z => (InnerProductSpace.toDual ℝ (Euc n)).symm
        ((fderiv ℝ (Function.uncurry L) z).comp
          (ContinuousLinearMap.inl ℝ (Euc n) (Euc n))) := by
    funext z; unfold DxL gradient; rw [hs.fderiv_left]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (Euc n)).symm.contDiff.comp
    ((hL.contDiff.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const)

/-! ### Periodicity -/

lemma DvL_periodic (hL : IsPeriodicTonelli L θ) (k : Fin n → ℤ) (y v : Euc n) :
    DvL L (y + latVec k) v = DvL L y v := by
  have h : L (y + latVec k) = L y := funext fun w => hL.periodic w k y
  unfold DvL
  rw [h]

lemma DxL_periodic (hL : IsPeriodicTonelli L θ) (k : Fin n → ℤ) (y v : Euc n) :
    DxL L (y + latVec k) v = DxL L y v := by
  have h : (fun x => (fun y' => L y' v) (x + latVec k)) = fun y' => L y' v :=
    funext fun x => hL.periodic v k x
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y' => L y' v) (x := y) (latVec k)
  rw [h] at h2
  unfold DxL gradient
  rw [← h2]

lemma velOfMom_periodic (hL : IsPeriodicTonelli L θ) (k : Fin n → ℤ) (y p : Euc n) :
    velOfMom L (y + latVec k) p = velOfMom L y p := by
  have h : DvL L y (velOfMom L (y + latVec k) p) = p := by
    rw [← DvL_periodic hL k y]
    exact DvL_velOfMom' hL (y + latVec k) p
  have := velOfMom_DvL' hL y (velOfMom L (y + latVec k) p)
  rw [h] at this
  exact this.symm

/-! ### Hamilton's vector field -/

/-- **Hamilton's vector field** `(x, p) ↦ (v(x, p), D_xL(x, v(x, p)))` of the Euler–Lagrange
equation, in the variables `x = γ` and `p = D_vL(γ, γ')`. -/
def elField (L : Euc n → Euc n → ℝ) (z : Euc n × Euc n) : Euc n × Euc n :=
  (velOfMom L z.1 z.2, DxL L z.1 (velOfMom L z.1 z.2))

lemma contDiff_elField (hL : IsPeriodicTonelli L θ) : ContDiff ℝ 1 (elField L) := by
  have hV : ContDiff ℝ 1 (fun z : Euc n × Euc n => velOfMom L z.1 z.2) :=
    contDiff_velOfMom hL
  exact hV.prodMk ((contDiff_DxL' hL).comp (contDiff_fst.prodMk hV))

lemma elField_periodic (hL : IsPeriodicTonelli L θ) (k : Fin n → ℤ) (z : Euc n × Euc n) :
    elField L (z.1 + latVec k, z.2) = elField L z := by
  simp only [elField, velOfMom_periodic hL k, DxL_periodic hL k]

/-! ### Conservation of energy -/

/-- **Energy is conserved** along every solution of `z' = c(t) • elField L z`, for any scalar
function `c`: `H(x, p) = ⟪p, v⟫ - L(x, v)` with `v = v(x, p)` is constant. -/
theorem energy_const_of_hasDerivAt (hL : IsPeriodicTonelli L θ) {z : ℝ → Euc n × Euc n}
    {c : ℝ → ℝ} (hz : ∀ t, HasDerivAt z (c t • elField L (z t)) t) (t : ℝ) :
    hamOfTonelli L (z t).1 (z t).2 = hamOfTonelli L (z 0).1 (z 0).2 := by
  have hs := isSmooth_zero_of_periodicTonelli hL
  have hV : ContDiff ℝ 1 (Function.uncurry (velOfMom L)) := contDiff_velOfMom hL
  have hd : ∀ s, HasDerivAt (fun r => hamOfTonelli L (z r).1 (z r).2) 0 s := by
    intro s
    have hx : HasDerivAt (fun r => (z r).1) (c s • velOfMom L (z s).1 (z s).2) s := by
      exact (hasFDerivAt_fst (𝕜 := ℝ) (p := z s)).comp_hasDerivAt s (hz s)
    have hp : HasDerivAt (fun r => (z r).2) (c s • DxL L (z s).1 (velOfMom L (z s).1 (z s).2)) s
        := by
      exact (hasFDerivAt_snd (𝕜 := ℝ) (p := z s)).comp_hasDerivAt s (hz s)
    have hy := ((hV.differentiable (by norm_num)) (z s)).hasFDerivAt.comp_hasDerivAt s (hz s)
    set y' := (fderiv ℝ (Function.uncurry (velOfMom L)) (z s)) (c s • elField L (z s)) with hy'
    have hy2 : HasDerivAt (fun r => velOfMom L (z r).1 (z r).2) y' s := hy
    have hin := (hp.inner ℝ hy2)
    have hxy := hx.prodMk hy2
    have hLd := (hs.hasFDerivAt_uncurry ((z s).1, velOfMom L (z s).1 (z s).2)).comp_hasDerivAt s hxy
    have hLd2 : HasDerivAt (fun r => L (z r).1 (velOfMom L (z r).1 (z r).2))
        (inner ℝ (DxL L (z s).1 (velOfMom L (z s).1 (z s).2)) (c s • velOfMom L (z s).1 (z s).2) +
          inner ℝ (DvL L (z s).1 (velOfMom L (z s).1 (z s).2)) y') s := by
      have := hs.fderiv_uncurry_apply (z s).1 (velOfMom L (z s).1 (z s).2)
        (c s • velOfMom L (z s).1 (z s).2) y'
      rw [← this]
      exact hLd
    have := hin.sub hLd2
    unfold hamOfTonelli
    convert this using 1
    rw [DvL_velOfMom' hL]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm (velOfMom L (z s).1 (z s).2)]
    ring
  have := is_const_of_deriv_eq_zero (f := fun r => hamOfTonelli L (z r).1 (z r).2)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  exact this

/-! ### Coercivity and the bound of the momentum -/

/-- `H(x, p) ≥ θ ‖v(x, p)‖² / 2 - L(x, 0)`. -/
lemma coercive_hamOfTonelli (hL : IsPeriodicTonelli L θ) (y p : Euc n) :
    θ * ‖velOfMom L y p‖ ^ 2 / 2 - L y 0 ≤ hamOfTonelli L y p := by
  set v := velOfMom L y p with hv
  have hp : DvL L y v = p := DvL_velOfMom' hL y p
  have h := hL.taylor_lower y v (-v)
  rw [add_neg_cancel, norm_neg, map_neg] at h
  have hfd : fderiv ℝ (L y) v v = inner ℝ p v := by
    rw [← hp]; unfold DvL; rw [inner_gradient_left]
  rw [hfd] at h
  unfold hamOfTonelli
  rw [← hv]
  linarith

/-- A continuous function of `(y, v)` that is `ℤⁿ`-periodic in `y` is bounded for `‖v‖ ≤ R`. -/
lemma exists_bound_periodic_prod {W : Type*} [NormedAddCommGroup W]
    {f : Euc n × Euc n → W} (hf : Continuous f)
    (hper : ∀ (k : Fin n → ℤ) y v, f (y + latVec k, v) = f (y, v)) (R : ℝ) :
    ∃ M, ∀ y v, ‖v‖ ≤ R → ‖f (y, v)‖ ≤ M := by
  have hK : IsCompact (((WithLp.toLp 2 : (Fin n → ℝ) → Euc n) ''
      (Set.pi univ fun _ : Fin n => Icc (0 : ℝ) 1)) ×ˢ Metric.closedBall (0 : Euc n) R) :=
    ((isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)).prod
      (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M, fun y v hv => ?_⟩
  have hy : y = WithLp.toLp 2 (fun i => Int.fract (y i)) + latVec (fun i => ⌊y i⌋) := by
    ext i
    simp only [PiLp.add_apply, latVec]
    exact (Int.fract_add_floor _).symm
  rw [hy, hper (fun i => ⌊y i⌋) _]
  refine hM _ ⟨⟨fun i => Int.fract (y i), fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    rfl⟩, ?_⟩
  simpa using hv

/-- **A bound of the momentum on the sublevel sets of the energy**, uniform in `x`. -/
theorem exists_bound_of_energy_le (hL : IsPeriodicTonelli L θ) (c : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ y p : Euc n, hamOfTonelli L y p ≤ c → ‖p‖ ≤ P := by
  have hs := isSmooth_zero_of_periodicTonelli hL
  have hθ := hL.theta_pos
  obtain ⟨M0, hM0⟩ := exists_bound_of_periodic (n := n) (f := fun y => L y 0)
    ((hL.contDiff.continuous).comp (continuous_id.prodMk continuous_const))
    (fun k y => hL.periodic 0 k y)
  set R : ℝ := 2 * (c + M0) / θ + 1 with hR
  obtain ⟨M, hM⟩ := exists_bound_periodic_prod
    (f := fun w : Euc n × Euc n => DvL L w.1 w.2) hs.continuous_DvL
    (fun k y v => DvL_periodic hL k y v) R
  refine ⟨max M 0, le_max_right _ _, fun y p hp => ?_⟩
  have h1 := coercive_hamOfTonelli hL y p
  have h2 : ‖L y 0‖ ≤ M0 := hM0 y
  have h3 : θ * ‖velOfMom L y p‖ ^ 2 / 2 ≤ c + M0 := by
    have := (abs_le.mp (by simpa [Real.norm_eq_abs] using h2)).2
    linarith
  have h4 : ‖velOfMom L y p‖ ^ 2 ≤ 2 * (c + M0) / θ := by
    rw [le_div_iff₀ hθ]; nlinarith
  have h5 : ‖velOfMom L y p‖ ≤ R := by
    nlinarith [sq_nonneg (‖velOfMom L y p‖ - 1), norm_nonneg (velOfMom L y p)]
  have := hM y (velOfMom L y p) h5
  rw [DvL_velOfMom' hL] at this
  exact this.trans (le_max_left _ _)

end PDEBase.Control

end
