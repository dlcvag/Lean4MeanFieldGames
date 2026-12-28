/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJStaticBounds
import PDEBase.Parabolic.ViscousHJStaticInterp

/-!
# The static viscous equation: the limit of the discounted evolution is a classical solution

Fourth file of the packet `S5-EXIST` (plan in `ViscousHJStaticGlobal.lean`, step 3).  The sequence
`F k = U(·, t₁ + 1 + k)` satisfies the hypotheses of `c2_limit` (interpolation twice, using the
uniform `D²`, `D³` bounds of `ViscousHJStaticBounds.lean` and the decay of
`ViscousHJStaticDecay.lean`).  The limit `u` is `C²` with `D F k → Du`, `D² F k → D² u` uniformly,
and the equation passes to the limit because `U_t → 0` (`|U_t| ≤ h₀ e^{-λ t}`).

* `static_limit`: the limit is a bounded `C²` function with `|u| ≤ h₀ / λ`, `‖Du‖ ≤ R`,
  `‖D²u‖ ≤ K₂`, and `λ u + H(x, Du) = ε Δu`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ} {U : Eucl n × ℝ → ℝ}

/-- `c e^{-λ (t₀ + k)} → 0`. -/
theorem tendsto_exp_decay_nat (hlam : 0 < lam) (c t0 : ℝ) :
    Tendsto (fun k : ℕ => c * rexp (-(lam * (t0 + k)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => lam * t0 + lam * (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hlam)
  have h2 : Tendsto (fun k : ℕ => rexp (-(lam * (t0 + k)))) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot).comp (tendsto_neg_atTop_atBot.comp ?_)
    simpa [mul_add] using h1
  simpa using h2.const_mul c

/-- **The limit of the discounted evolution is a classical static solution.**  Let `U` be a global
solution of `U_t + λ U + H(x, DU) = ε ΔU` with `U(·, 0) = 0`, `λ > 0`, `|U| ≤ h₀ / λ`,
`‖DU‖ ≤ R`, `|U_t| ≤ h₀ e^{-λ t}`, `C³` in `x` for `t > 0`, with the uniform bounds
`‖D²U‖ ≤ K₂` (`t ≥ t₁`) and `‖D²(∂_e U)‖ ≤ K₃` (`t ≥ t₁ + 1`).  Then
there is `u ∈ C²(ℝⁿ)` with `|u| ≤ h₀ / λ`, `‖Du‖ ≤ R`, `‖D²u‖ ≤ K₂`, `U(·, t) → u` uniformly and
`λ u + H(x, Du) - ε Δu = 0` on `ℝⁿ`.  Not in the book (it quotes the solution). -/
theorem static_limit (hlam : 0 < lam) (hH : IsBoundedHamiltonian 3 H)
    (hU : IsGlobalHJSolution ε lam H (fun _ => 0) U) {h0 R t1 K2 K3 : ℝ}
    (hC3 : ∀ t : ℝ, 0 < t → ContDiff ℝ 3 (fun y => U (y, t)))
    (hbd0 : ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → |U (x, t)| ≤ h0 / lam) (h0nn : 0 ≤ h0)
    (hgrad : ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → ‖gradient (fun y => U (y, t)) x‖ ≤ R)
    (hUt : ∀ x : Eucl n, ∀ t : ℝ, 0 < t → |deriv (fun s => U (x, s)) t| ≤ h0 * rexp (-(lam * t)))
    (hε : 0 < ε) (ht1 : 0 < t1)
    (hD2 : ∀ x : Eucl n, ∀ t : ℝ, t1 ≤ t → ‖dx2 U x t‖ ≤ K2)
    (hD3 : ∀ x : Eucl n, ∀ t : ℝ, t1 + 1 ≤ t → ∀ e : Eucl n, ‖e‖ ≤ 1 →
      ‖fderiv ℝ (fderiv ℝ (fun y => dx1 U y t e)) x‖ ≤ K3)
    (hconv : ∃ u : Eucl n → ℝ, ∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t →
      |U (x, t) - u x| ≤ h0 / lam * rexp (-(lam * t))) :
    ∃ u : Eucl n → ℝ, ContDiff ℝ 2 u ∧ (∀ x, |u x| ≤ h0 / lam) ∧
      (∀ x, ‖gradient u x‖ ≤ R) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K2) ∧
      (∀ x : Eucl n, ∀ t : ℝ, 0 ≤ t → |U (x, t) - u x| ≤ h0 / lam * rexp (-(lam * t))) ∧
      ∀ x : Eucl n, lam * u x + H x (gradient u x) -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0 := by
  have hHc : Continuous (hamF H) := hH.contDiff.continuous
  obtain ⟨u, hu⟩ := hconv
  set T0 : ℝ := t1 + 1 with hT0
  have hT0pos : 0 < T0 := by linarith
  let F : ℕ → Eucl n → ℝ := fun k y => U (y, T0 + k)
  have hkpos : ∀ k : ℕ, 0 < T0 + (k : ℝ) := fun k => by positivity
  have hF : ∀ k, ContDiff ℝ 3 (F k) := fun k => hC3 _ (hkpos k)
  have hK2 : ∀ k y, ‖fderiv ℝ (fderiv ℝ (F k)) y‖ ≤ K2 := fun k y =>
    hD2 y (T0 + k) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hK3 : ∀ k, ∀ e : Eucl n, ‖e‖ ≤ 1 → ∀ y,
      ‖fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ (F k) z e)) y‖ ≤ K3 := fun k e he y =>
    hD3 y (T0 + k) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) e he
  have hFu : ∀ y k, |F k y - u y| ≤ h0 / lam * rexp (-(lam * (T0 + k))) := fun y k =>
    hu y (T0 + k) (hkpos k).le
  have hlim : ∀ y, Tendsto (fun k => F k y) atTop (𝓝 (u y)) := by
    intro y
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => by
      rw [Real.norm_eq_abs]; exact hFu y k) (tendsto_exp_decay_nat hlam _ _)
  have hc : ∀ δ > 0, ∃ N : ℕ, ∀ k m, N ≤ k → N ≤ m → ∀ y, |F k y - F m y| ≤ δ := by
    intro δ hδ
    have hev := (tendsto_exp_decay_nat hlam (h0 / lam) T0).eventually (ge_mem_nhds (by linarith :
      (0 : ℝ) < δ / 2))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun k m hk hm y => ?_⟩
    have h1 := (hFu y k).trans (hN k hk)
    have h2 := (hFu y m).trans (hN m hm)
    have : |F k y - F m y| ≤ |F k y - u y| + |F m y - u y| := by
      calc |F k y - F m y| = |(F k y - u y) - (F m y - u y)| := by ring_nf
        _ ≤ |F k y - u y| + |F m y - u y| := abs_sub _ _
    linarith
  obtain ⟨g1, g2, hg1, hg2, hD1, hD2', hu2⟩ := c2_limit hF hK2 hK3 hc hlim
  have hfd1 : ∀ y, fderiv ℝ u y = g1 y := fun y => (hD1 y).fderiv
  have hfd2 : ∀ y, fderiv ℝ (fderiv ℝ u) y = g2 y := fun y => by
    have : fderiv ℝ u = g1 := funext hfd1
    rw [this]; exact (hD2' y).fderiv
  refine ⟨u, hu2, ?_, ?_, ?_, hu, ?_⟩
  · intro x
    have hl := (hlim x).abs
    refine le_of_tendsto hl (Eventually.of_forall fun k => ?_)
    exact hbd0 x _ (hkpos k).le
  · intro x
    have hl : Tendsto (fun k => ‖fderiv ℝ (F k) x‖) atTop (𝓝 ‖g1 x‖) := (hg1.tendsto_at x).norm
    have : ‖g1 x‖ ≤ R := by
      refine le_of_tendsto hl (Eventually.of_forall fun k => ?_)
      have := hgrad x (T0 + k) (hkpos k).le
      rw [norm_gradient_eq] at this
      exact this
    have e : gradient u x = rieszSymm n (g1 x) := by rw [← hfd1 x]; rfl
    rw [e, norm_rieszSymm]
    exact this
  · intro x
    rw [hfd2 x]
    have hl : Tendsto (fun k => ‖fderiv ℝ (fderiv ℝ (F k)) x‖) atTop (𝓝 ‖g2 x‖) :=
      (hg2.tendsto_at x).norm
    exact le_of_tendsto hl (Eventually.of_forall fun k => hK2 k x)
  · intro x
    -- the equation passes to the limit
    have heq : ∀ k : ℕ,
        deriv (fun s => U (x, s)) (T0 + k) -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (F k)) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1) + lam * F k x +
          H x (gradient (F k) x) = 0 := by
      intro k
      obtain ⟨A0, A1, A2, hA⟩ := hU.closed (T0 + k + 1) (by linarith [hkpos k])
      have := hA.eq (x, T0 + k) ⟨trivial, hkpos k, by linarith⟩
      simpa [F] using this
    have t1 : Tendsto (fun k : ℕ => deriv (fun s => U (x, s)) (T0 + k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) (tendsto_exp_decay_nat hlam h0 T0)
      rw [Real.norm_eq_abs]
      exact hUt x _ (hkpos k)
    have t2 : Tendsto (fun k : ℕ => ∑ i : Fin n, fderiv ℝ (fderiv ℝ (F k)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) atTop
        (𝓝 (∑ i : Fin n, g2 x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))) := by
      have h2 : Tendsto (fun k : ℕ => fderiv ℝ (fderiv ℝ (F k)) x) atTop (𝓝 (g2 x)) :=
        hg2.tendsto_at x
      refine tendsto_finset_sum _ (fun i _ => ?_)
      exact (((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ) : Eucl n)).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ (Eucl n →L[ℝ] ℝ)
          (EuclideanSpace.single i (1 : ℝ) : Eucl n)).continuous.tendsto _).comp h2))
    have t3 : Tendsto (fun k : ℕ => lam * F k x) atTop (𝓝 (lam * u x)) :=
      (hlim x).const_mul lam
    have t4 : Tendsto (fun k : ℕ => H x (gradient (F k) x)) atTop
        (𝓝 (H x (rieszSymm n (g1 x)))) := by
      have hg : Tendsto (fun k : ℕ => gradient (F k) x) atTop (𝓝 (rieszSymm n (g1 x))) :=
        ((rieszSymm n).continuous.tendsto (g1 x)).comp (hg1.tendsto_at x)
      have hcont : Continuous (fun p : Eucl n => H x p) :=
        hHc.comp (Continuous.prodMk continuous_const continuous_id)
      exact (hcont.tendsto _).comp hg
    have hall := ((t1.sub (t2.const_mul ε)).add t3).add t4
    have hz : Tendsto (fun k : ℕ => deriv (fun s => U (x, s)) (T0 + k) -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (F k)) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) + lam * F k x + H x (gradient (F k) x)) atTop (𝓝 0) := by
      simpa [heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    have := tendsto_nhds_unique hall hz
    have e : gradient u x = rieszSymm n (g1 x) := by rw [← hfd1 x]; rfl
    rw [e, hfd2 x]
    linarith

end PDEBase.Parabolic

end
