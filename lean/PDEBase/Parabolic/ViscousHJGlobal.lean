/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJGlobalContinue

/-!
# Regularity and continuation from an a priori gradient bound

This completes the interface of `TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE`, reusing the regularity,
second-derivative and continuation proofs already in the library. Tran's Theorem 1.25
(`thm: gradient bounds by Bernstein`, `chapter1-HJ.tex`, lines 1295-1401, PDF pages 37-39)
assumes the existence and regularity justified here; it does not prove these results.

Third derivatives are represented by the Hessians of directional derivatives, uniformly over
directions of norm at most one. Together with spatial `C³`, this is the usual third derivative
tensor, with its operator norm. Continuity can equivalently be tested in a finite basis.
Likewise, `C¹` time regularity of every directional derivative is `C¹` time regularity of `Du`.
At the final time the equation uses the derivative within `(0, T]`, as the local solution does.

The second-derivative estimate is already `hj_second_derivative_bound` with `lam = 0`.
No copy of that proof or of the weighted regularity argument is needed. The last theorem
converts a bound assumed only for solutions with third regularity into the hypothesis of
`viscous_hj_continuation`, by first proving that regularity for each candidate solution.
-/

open Set Real
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

/-- The positive-time regularity needed to differentiate Tran's viscous equation in space.
Source: Theorem 1.25, Step 2, `chapter1-HJ.tex`, lines 1340-1355, PDF page 38. The book
assumes this regularity; the packet proves it for `H ∈ C³`. The Hessians of `∂_e u`, for
all unit-ball directions, represent `D³u` without choosing tensor coordinates. -/
structure ViscousHJThirdRegularity {n : ℕ} (ε : ℝ) (H : Eucl n → Eucl n → ℝ)
    (T : ℝ) (u : Eucl n × ℝ → ℝ) : Prop where
  smooth : ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 3 (fun x => u (x, t))
  third_cont : ∀ e : Eucl n, ‖e‖ ≤ 1 →
    ContinuousOn (fun p => dx2 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) p.1 p.2)
      (univ ×ˢ Ioc 0 T)
  third_bdd : ∀ t₁ : ℝ, 0 < t₁ → ∃ C : ℝ, ∀ e : Eucl n, ‖e‖ ≤ 1 →
    ∀ x : Eucl n, ∀ t ∈ Icc t₁ T,
      ‖dx2 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) x t‖ ≤ C
  time_smooth : ∀ e : Eucl n, ‖e‖ ≤ 1 → ∀ x : Eucl n,
    ContDiffOn ℝ 1 (fun t => dx1 u x t e) (Ioc 0 T)
  eq : ∀ e : Eucl n, ‖e‖ ≤ 1 → ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T,
    derivWithin (fun s => dx1 u x s e) (Ioc 0 T) t -
        ε * ∑ i : Fin n, dx2 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) x t
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x t))
        (e, rieszSymm n (dx2 u x t e)) = 0

/-- The linearized equation also holds at the final time, with a left derivative.
Source: Tran, Theorem 1.25, Step 2, `chapter1-HJ.tex`, lines 1340-1348, PDF page 38.
This extends the library's interior equation by continuity, without differentiating at `t = 0`. -/
theorem hj_dir_equation_on_Ioc {n : ℕ} {ε : ℝ} {H : Eucl n → Eucl n → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hH : IsBoundedHamiltonian 3 H)
    {T A0 A1 A2 : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ}
    (hu : IsRegularHJSolution ε 0 H T u A0 A1 A2) {C0 C1 C2 : ℝ}
    (hb : HamBounds H A1 C0 C1 C2) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (e : Eucl n) (he : ‖e‖ ≤ 1) (x : Eucl n) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    derivWithin (fun s => dx1 u x s e) (Ioc 0 T) t -
        ε * ∑ i : Fin n, dx2 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) x t
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x t))
        (e, rieszSymm n (dx2 u x t e)) = 0 := by
  have hr := hj_regularity_positive_time hn hε le_rfl hH hT hu hb hC1 hC2 e he
  have hx : MapsTo (fun s : ℝ => (x, s)) (Ioc 0 T) (univ ×ˢ Ioc 0 T) :=
    fun _ hs => ⟨mem_univ _, hs⟩
  have hc : Continuous (fun s : ℝ => (x, s)) := continuous_const.prodMk continuous_id
  have hP := hu.dx1_cont.comp hc.continuousOn hx
  have hQ := hu.dx2_cont.comp hc.continuousOn hx
  have hD := hr.1.comp hc.continuousOn hx
  have hdt := (hr.2.2 x).1.continuousOn_derivWithin (uniqueDiffOn_Ioc 0 T) le_rfl
  have hDH : Continuous (fderiv ℝ (hamF H)) :=
    hH.contDiff.continuous_fderiv (by norm_num)
  have hF : ContinuousOn (fun s : ℝ =>
      derivWithin (fun r => dx1 u x r e) (Ioc 0 T) s -
        ε * ∑ i : Fin n, dx2 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) x s
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x s))
        (e, rieszSymm n (dx2 u x s e))) (Ioc 0 T) :=
    (hdt.sub (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      (hD.clm_apply continuousOn_const).clm_apply continuousOn_const))).add
      ((hDH.comp_continuousOn (continuousOn_const.prodMk
        ((rieszSymm n).continuous.comp_continuousOn hP))).clm_apply
          (continuousOn_const.prodMk ((rieszSymm n).continuous.comp_continuousOn
            (hQ.clm_apply continuousOn_const))))
  have hEq : EqOn (fun s : ℝ =>
      derivWithin (fun r => dx1 u x r e) (Ioc 0 T) s -
        ε * ∑ i : Fin n, dx2 (fun q : Eucl n × ℝ => dx1 u q.1 q.2 e) x s
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x s))
        (e, rieszSymm n (dx2 u x s e))) (fun _ => (0 : ℝ)) (Ioo 0 T) := by
    intro s hs
    have h := hj_dir_equation hn hε le_rfl hH hT hu hb hC1 hC2 e he x hs
    have hd : derivWithin (fun r => dx1 u x r e) (Ioc 0 T) s =
        deriv (fun r => dx1 u x r e) s :=
      derivWithin_of_mem_nhds (Ioc_mem_nhds hs.1 hs.2)
    beta_reduce
    rw [hd]
    simpa only [zero_mul, add_zero, dx2] using h
  exact hEq.of_subset_closure hF continuousOn_const Ioo_subset_Ioc_self
    (by rw [closure_Ioo hT.ne]; exact Ioc_subset_Icc_self) ht

/-- Positive-time third regularity for the classical solutions constructed locally.
Source: the existence assertion before Tran's Theorem 1.25 (`chapter1-HJ.tex`, line 1295)
and Step 2 (lines 1340-1355), PDF pages 37-38. The weighted linear regularity theorem supplies
the extra derivative; a positive lower time makes its singular bound finite. -/
theorem viscous_hj_third_regularity {n : ℕ} {ε : ℝ} {H : Eucl n → Eucl n → ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hH : IsBoundedHamiltonian 3 H)
    {T A0 A1 A2 : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ}
    (hu : IsRegularHJSolution ε 0 H T u A0 A1 A2) :
    ViscousHJThirdRegularity ε H T u := by
  have hA1 : 0 ≤ A1 := (norm_nonneg _).trans (hu.bound1 0 T ⟨hT, le_rfl⟩)
  have hA2 : 0 ≤ A2 := (norm_nonneg _).trans (hu.bound2 0 T ⟨hT, le_rfl⟩)
  obtain ⟨C0, C1, C2, _, hC1, hC2, hb⟩ :=
    hH.exists_hamBounds (by norm_num) (R := A1) (by linarith)
  have hr := fun e he => hj_regularity_positive_time hn hε le_rfl hH hT hu hb hC1 hC2 e he
  refine ⟨fun _ ht => hj_contDiff_three hn hε le_rfl hH hT hu hb hC1 hC2 ht,
    fun e he => (hr e he).1, ?_, fun e he x => ((hr e he).2.2 x).1,
    fun e he x _ ht => hj_dir_equation_on_Ioc hn hε hH hT hu hb hC1 hC2 e he x ht⟩
  intro t₁ ht₁
  let τ := linTime n ε (|(0 : ℝ)| + C1 + C2 * (A2 + 1))
  let a := 2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * A2
  let K := linBound n ε 0 A1 A2 a C1 (C2 * (A2 + 1)) C1 (C2 * (A2 + 1)) τ
  have hτ : 0 < τ := linTime_pos hε (by positivity)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨a * (min t₁ τ / 2) ^ (-(1 / 2 : ℝ)) + K, ?_⟩
  intro e he x t ht
  have hbound := ((hr e he).2.1 t ⟨ht₁.trans_le ht.1, ht.2⟩).2 x
  have hmin : min t₁ τ / 2 ≤ min t τ / 2 := by
    have := min_le_min ht.1 (le_refl τ)
    linarith
  have hp : (min t τ / 2) ^ (-(1 / 2 : ℝ)) ≤ (min t₁ τ / 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hmin (by norm_num)
  exact hbound.trans (add_le_add_left (mul_le_mul_of_nonneg_left hp ha) K)

/-- The local solution has the third regularity used in Tran's Theorem 1.25.
Source: `chapter1-HJ.tex`, line 1295 and lines 1340-1355, PDF pages 37-38. This keeps the
same local time and bounds as `viscous_hj_local_existence`, under the packet's `C³` hypothesis. -/
theorem viscous_hj_local_existence_third {n : ℕ} {ε : ℝ} {u₀ : Eucl n → ℝ}
    {H : Eucl n → Eucl n → ℝ} {A0 A1 A2 C0 C1 C2 τ : ℝ}
    (hn : 0 < n) (hH : IsBoundedHamiltonian 3 H)
    (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) :
    ∃ u : Eucl n × ℝ → ℝ,
      IsClosedHJSolution ε 0 H τ u (A0 + τ * C0) (A1 + 1) (A2 + 1) ∧
      IsViscousHJSolution ε H τ u ∧ ViscousHJThirdRegularity ε H τ u ∧
      ∀ x, u (x, 0) = u₀ x := by
  obtain ⟨u, _, h0, hsm, hd1, hd2, h1, h2, _, hreg, hsol, hinit, _⟩ :=
    viscous_hj_local_existence hL
  have hu : IsClosedHJSolution ε 0 H τ u (A0 + τ * C0) (A1 + 1) (A2 + 1) := by
    refine ⟨hreg, hsm, ?_, hd1, hd2, ?_, h1, h2⟩
    · intro p hp
      have h := hsol.eq p ⟨hp.1, hp.2.1, hp.2.2.le⟩
      rw [derivWithin_of_mem_nhds (Ioc_mem_nhds hp.2.1 hp.2.2)] at h
      simpa only [zero_mul, add_zero] using h
    · intro x t ht
      simpa only [Real.norm_eq_abs] using h0 (x, t) ⟨mem_univ _, ht⟩
  exact ⟨u, hu, hsol, viscous_hj_third_regularity hn hL.hε hH hL.tau_pos hu.toRegular,
    hinit⟩

/-- Continuation assuming a gradient bound only for solutions with positive-time third
regularity. Source: the existence assertion preceding Tran's Theorem 1.25,
`chapter1-HJ.tex`, line 1295, PDF page 37; there is no continuation proof in the book.
The packet's finite-restart argument is `viscous_hj_continuation`. Here each candidate is
first upgraded by `viscous_hj_third_regularity`, so the a priori hypothesis has precisely
the regularity needed by the subsequent Bernstein argument. -/
theorem viscous_hj_continuation_of_third_regularity {n : ℕ} {ε : ℝ}
    {H : Eucl n → Eucl n → ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hH : IsBoundedHamiltonian 3 H) {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hu₀ : InitialDatum u₀ A0 A1 A2) {T M : ℝ} (hT : 0 < T)
    (hM : ∀ T' ∈ Ioc (0 : ℝ) T, ∀ v : Eucl n × ℝ → ℝ,
      IsViscousHJSolution ε H T' v → ViscousHJThirdRegularity ε H T' v →
      (∀ x, v (x, 0) = u₀ x) → ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 v x t‖ ≤ M) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ HamBounds H (M + 1) C0 C1 C2 ∧
      ∃ u : Eucl n × ℝ → ℝ,
        IsClosedHJSolution ε 0 H T u (A0 + C0 * T) M (secondConst n ε 0 M C1 A2 T) ∧
        (∀ x, u (x, 0) = u₀ x) ∧ IsViscousHJSolution ε H T u ∧
        ViscousHJThirdRegularity ε H T u ∧
        ∀ v : Eucl n × ℝ → ℝ, IsViscousHJSolution ε H T v → (∀ x, v (x, 0) = u₀ x) →
          ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, v p = u p := by
  have hH2 : IsBoundedHamiltonian 2 H := hH.mono (by norm_num)
  have hclosed : ∀ T' ∈ Ioc (0 : ℝ) T, ∀ (v : Eucl n × ℝ → ℝ) (B0 B1 B2 : ℝ),
      IsClosedHJSolution ε 0 H T' v B0 B1 B2 → (∀ x, v (x, 0) = u₀ x) →
      ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 v x t‖ ≤ M := by
    intro T' hT' v B0 B1 B2 hv hinit
    exact hM T' hT' v (hv.toSolutionL hH2.contDiff_two.continuous hT'.1).toZero
      (viscous_hj_third_regularity hn hε hH hT'.1 hv.toRegular) hinit
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, hb, u, hu, hinit, hsol, huniq⟩ :=
    viscous_hj_continuation hn hε le_rfl hH2 hu₀ hT hclosed
  exact ⟨C0, C1, C2, hC0, hC1, hC2, hb, u, hu, hinit, hsol.toZero,
    viscous_hj_third_regularity hn hε hH hT hu.toRegular,
    fun v hv h0 => huniq v hv.toL h0⟩

end PDEBase.Parabolic

end
