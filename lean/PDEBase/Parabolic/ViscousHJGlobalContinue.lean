/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJLocalLambdaUnique
import PDEBase.Parabolic.ViscousHJGlobalSecond
import PDEBase.Parabolic.ViscousHJGlobalGlue

/-!
# Continuation of the classical solution of the viscous Hamilton–Jacobi equation (item 3)

Fifth file of the packet `TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE` (plan in `ViscousHJGlobalSecond.lean`).

**Statement** (`viscous_hj_continuation`).  Let `H ∈ C²` with bounded derivatives on `ℝⁿ × B(0, R)`
for every `R` (`IsBoundedHamiltonian 2`), `λ ≥ 0`, `ε > 0`, `T > 0`, and `u₀ ∈ C²` with `u₀`, `Du₀`,
`D²u₀` bounded.  Suppose there is `M` such that every classical solution `v` on `ℝⁿ × [0, T']`,
`T' ≤ T`, with `v(·, 0) = u₀` (in the sense of `IsClosedHJSolution`: `v`, `Dv`, `D²v` continuous and
bounded up to `t = 0`) has `‖Dv‖ ≤ M`.  Then there is a classical solution on `ℝⁿ × [0, T]` with
`u(·, 0) = u₀`, `|u| ≤ ‖u₀‖ + C₀ T`, `‖Du‖ ≤ M`, `‖D²u‖ ≤ secondConst …`, and it is unique among
bounded classical solutions with bounded gradient.

**The route.**  By induction on `k`, a solution `u` on `[0, a_k]`, `a_k = min (τ₀ + k τ*, T)`:
1. the hypothesis gives `‖Du‖ ≤ M` on `[0, a_k]`;
2. the comparison principle with the supersolution `‖u₀‖ + C₀ t` gives `|u| ≤ ‖u₀‖ + C₀ T`
   (`closed_sup_bound`; here `λ ≥ 0` is used, and there is no exponential);
3. `hj_second_derivative_bound` gives `‖D²u‖ ≤ secondConst … T`, with `A₂ = ‖D²u₀‖`;
4. so the datum `u(·, a_k)` has bounds `B₀, M, B₂` that do not depend on `k`; the local time
   `τ* = lamTime n ε λ B₀ M B₂ C₀ C₁ C₂` of `viscous_hj_local_existence_lam` (`C₀, C₁, C₂` bound
   `H, DH, D²H` on `ℝⁿ × B(0, M + 1)`) is therefore the same at every step: the hypothesis `LamHyp`
   of stage 2 needs exactly `λ`, `‖u‖, ‖Du‖, ‖D²u‖` of the datum and the `H`-bounds on
   `B(0, M + 1)`,
   and nothing else;
5. the restart is glued to `u` (`IsClosedHJSolution.glue`).
Since `τ*` does not depend on `k`, finitely many steps reach `T`.

Uniqueness is `viscous_hj_local_uniqueL`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

section Tools

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

theorem HamBounds.mono {R R' C0 C1 C2 : ℝ} (h : HamBounds H R' C0 C1 C2) (hR : R ≤ R') :
    HamBounds H R C0 C1 C2 := fun x p hp => h x p (hp.trans hR)

/-- The hypothesis `IsBoundedHamiltonian k` implies `IsBoundedHamiltonian j` for `j ≤ k`. -/
theorem IsBoundedHamiltonian.mono {j k : ℕ} (hjk : j ≤ k) (hH : IsBoundedHamiltonian k H) :
    IsBoundedHamiltonian j H where
  contDiff := hH.contDiff.of_le (by exact_mod_cast hjk)
  bounded R := by
    obtain ⟨C, hC⟩ := hH.bounded R
    exact ⟨C, fun x p hp i hi => hC x p hp i (hi.trans hjk)⟩

/-- Changing the constants of a classical solution when other bounds are known. -/
theorem IsClosedHJSolution.weaken {T A0 A1 A2 B0 B1 B2 : ℝ} {u : Eucl n × ℝ → ℝ}
    (hu : IsClosedHJSolution ε lam H T u A0 A1 A2)
    (h0 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖u (x, t)‖ ≤ B0)
    (h1 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖dx1 u x t‖ ≤ B1)
    (h2 : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖dx2 u x t‖ ≤ B2) :
    IsClosedHJSolution ε lam H T u B0 B1 B2 :=
  ⟨hu.heat, hu.smooth, hu.eq, hu.dx1_cont, hu.dx2_cont, h0, h1, h2⟩

/-- A closed solution is a regular solution (the class of the regularity packet). -/
theorem IsClosedHJSolution.toRegular {T A0 A1 A2 : ℝ} {u : Eucl n × ℝ → ℝ}
    (hu : IsClosedHJSolution ε lam H T u A0 A1 A2) : IsRegularHJSolution ε lam H T u A0 A1 A2 where
  heat := hu.heat
  smooth t ht := hu.smooth t ⟨ht.1.le, ht.2⟩
  eq := hu.eq
  dx1_cont := hu.dx1_cont.mono (prod_mono subset_rfl Ioc_subset_Icc_self)
  dx2_cont := hu.dx2_cont.mono (prod_mono subset_rfl Ioc_subset_Icc_self)
  bound0 x t ht := hu.bound0 x t ⟨ht.1.le, ht.2⟩
  bound1 x t ht := hu.bound1 x t ⟨ht.1.le, ht.2⟩
  bound2 x t ht := hu.bound2 x t ⟨ht.1.le, ht.2⟩

/-- The local solution of stage 2 is a closed solution. -/
theorem closed_of_local {u₀ : Eucl n → ℝ} {A0 A1 A2 C0 C1 C2 τ : ℝ}
    (hL : LamHyp ε lam u₀ H A0 A1 A2 C0 C1 C2 τ) :
    ∃ u : Eucl n × ℝ → ℝ, IsClosedHJSolution ε lam H τ u (A0 + 1) (A1 + 1) (A2 + 1) ∧
      ∀ x, u (x, 0) = u₀ x := by
  obtain ⟨u, hcont, h0, hsm, hd1, hd2, h1, h2, -, hreg, hsol, hinit, -⟩ :=
    viscous_hj_local_existence_lam hL
  refine ⟨u, ⟨hreg, hsm, ?_, hd1, hd2, ?_, ?_, ?_⟩, hinit⟩
  · intro p hp
    have h := hsol.eq p ⟨trivial, hp.2.1, hp.2.2.le⟩
    rwa [derivWithin_of_mem_nhds (Ioc_mem_nhds hp.2.1 hp.2.2)] at h
  · intro x t ht
    have := h0 (x, t) ⟨trivial, ht⟩
    rwa [Real.norm_eq_abs]
  · intro x t ht
    exact h1 x t ht
  · intro x t ht
    exact h2 x t ht

end Tools

section SupBound

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- The comparison function `α + β t`: its equation expression is `β + λ (α + β t) + H(x, 0)`. -/
theorem affine_expr (α β : ℝ) (ε lam : ℝ) (H : Eucl n → Eucl n → ℝ) {T' : ℝ}
    (p : Eucl n × ℝ) (hp : p.2 ∈ Ioc (0 : ℝ) T') :
    derivWithin (fun s => (fun q : Eucl n × ℝ => α + β * q.2) (p.1, s)) (Ioc 0 T') p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => (fun q : Eucl n × ℝ => α + β * q.2)
          (y, p.2))) p.1 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      lam * (fun q : Eucl n × ℝ => α + β * q.2) p +
      H p.1 (gradient (fun y => (fun q : Eucl n × ℝ => α + β * q.2) (y, p.2)) p.1) =
      β + lam * (α + β * p.2) + H p.1 0 := by
  have hd : derivWithin (fun s : ℝ => α + β * s) (Ioc 0 T') p.2 = β := by
    have := ((hasDerivAt_id' p.2).const_mul β).const_add α
    have h2 := this.hasDerivWithinAt (s := Ioc 0 T')
    rw [h2.derivWithin (uniqueDiffOn_Ioc 0 T' p.2 hp), mul_one]
  have hg : gradient (fun y : Eucl n => α + β * p.2) p.1 = 0 := gradient_fun_const _ _
  simp only [hd, hg]
  simp

/-- **A bound for `|u|`** by the comparison principle: a classical solution with `|u(·, 0)| ≤ A₀`
satisfies `|u| ≤ A₀ + C₀ T'`, where `|H(x, 0)| ≤ C₀` (here `λ ≥ 0` is used). -/
theorem closed_sup_bound (hH : IsBoundedHamiltonian 2 H) (hε : 0 < ε) (hlam : 0 ≤ lam)
    {T' A0 A1 A2 A0d C0 : ℝ} (hT' : 0 < T') {u : Eucl n × ℝ → ℝ}
    (hu : IsClosedHJSolution ε lam H T' u A0 A1 A2) (hu0 : ∀ x : Eucl n, |u (x, 0)| ≤ A0d)
    (hC0 : ∀ x : Eucl n, |H x 0| ≤ C0) :
    ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T', |u p| ≤ A0d + C0 * T' := by
  have hHc : Continuous (hamF H) := hH.contDiff_two.continuous
  have hsol := hu.toSolutionL hHc hT'
  have hA0d : 0 ≤ A0d := (abs_nonneg _).trans (hu0 0)
  have hC00 : 0 ≤ C0 := (abs_nonneg _).trans (hC0 0)
  have hLip : ∀ R : ℝ, ∃ L : ℝ, ∀ x : Eucl n, ∀ p ∈ closedBall (0 : Eucl n) R,
      ∀ q ∈ closedBall (0 : Eucl n) R, |H x p - H x q| ≤ L * ‖p - q‖ := by
    intro R
    obtain ⟨C0, C1, C2, -, -, -, hb⟩ :=
      hH.exists_hamBounds (le_refl 2) (R := max R 0) (le_max_right R 0)
    refine ⟨C1, fun x p hp q hq => ?_⟩
    exact abs_ham_sub_le (hH.contDiff_two.of_le (by norm_num)) hb x
      ((mem_closedBall_zero_iff.mp hp).trans (le_max_left _ _))
      ((mem_closedBall_zero_iff.mp hq).trans (le_max_left _ _))
  -- the affine comparison functions
  have haff : ∀ α β : ℝ, ((∀ t ∈ Ioc (0 : ℝ) T', ContDiff ℝ 2
        (fun x : Eucl n => (fun q : Eucl n × ℝ => α + β * q.2) (x, t))) ∧
      (∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => (fun q : Eucl n × ℝ => α + β * q.2) (x, t))
        (Ioc 0 T')) ∧
      ContinuousOn (fun q : Eucl n × ℝ => α + β * q.2) (univ ×ˢ Icc 0 T') ∧
      (∃ C : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T',
        |(fun q : Eucl n × ℝ => α + β * q.2) p| ≤ C) ∧
      (∃ G : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T',
        ‖gradient (fun y => (fun q : Eucl n × ℝ => α + β * q.2) (y, p.2)) p.1‖ ≤ G)) := by
    intro α β
    refine ⟨fun t _ => (contDiff_const : ContDiff ℝ 2 (fun _ : Eucl n => α + β * t)),
      fun x => ?_, ?_, ?_, ⟨0, fun p _ => ?_⟩⟩
    · exact ((contDiff_const.add (contDiff_const.mul contDiff_id)) :
        ContDiff ℝ 1 (fun t : ℝ => α + β * t)).contDiffOn
    · exact ((continuous_const.add (continuous_const.mul continuous_snd)) :
        Continuous (fun q : Eucl n × ℝ => α + β * q.2)).continuousOn
    · refine ⟨|α| + |β| * T', fun p hp => ?_⟩
      have h1 : |α + β * p.2| ≤ |α| + |β * p.2| := abs_add_le _ _
      have h2 : |β * p.2| ≤ |β| * T' := by
        rw [abs_mul, abs_of_nonneg hp.2.1]
        exact mul_le_mul_of_nonneg_left hp.2.2 (abs_nonneg _)
      linarith
    · have hg0 : gradient (fun y : Eucl n => α + β * p.2) p.1 = 0 := gradient_fun_const _ _
      show ‖gradient (fun y : Eucl n => α + β * p.2) p.1‖ ≤ 0
      simp [hg0]
  -- upper bound
  have hup : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T', u p ≤ A0d + C0 * p.2 := by
    obtain ⟨hx, ht, hc, hb, hg⟩ := haff A0d C0
    have := viscous_hj_comparison_lam hT' hε hlam hLip hsol.x_smooth hsol.t_smooth hsol.cont hx ht
      hc hsol.bdd hb hsol.grad_bdd hg (fun p hp => (hsol.eq p hp).le)
      (fun p hp => by
        refine le_of_le_of_eq (b := C0 + lam * (A0d + C0 * p.2) + H p.1 0) ?_
          (affine_expr A0d C0 ε lam H p hp.2).symm
        have h1 : 0 ≤ lam * (A0d + C0 * p.2) :=
          mul_nonneg hlam (add_nonneg hA0d (mul_nonneg hC00 hp.2.1.le))
        have h2 := (abs_le.mp (hC0 p.1)).1
        linarith) (M := 0) (fun x => by
          have := (abs_le.mp (hu0 x)).2
          simp only [mul_zero, add_zero]
          linarith)
    intro p hp
    have h := this p hp
    simp only [max_self] at h
    linarith
  have hlo : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T', -(A0d + C0 * p.2) ≤ u p := by
    obtain ⟨hx, ht, hc, hb, hg⟩ := haff (-A0d) (-C0)
    have := viscous_hj_comparison_lam hT' hε hlam hLip hx ht hc hsol.x_smooth hsol.t_smooth
      hsol.cont hb hsol.bdd hg hsol.grad_bdd
      (fun p hp => by
        refine le_of_eq_of_le (affine_expr (-A0d) (-C0) ε lam H p hp.2) ?_
        have h1 : lam * (-A0d + -C0 * p.2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlam (by nlinarith [mul_nonneg hC00 hp.2.1.le])
        have h2 := (abs_le.mp (hC0 p.1)).2
        linarith)
      (fun p hp => (hsol.eq p hp).ge) (M := 0) (fun x => by
          have := (abs_le.mp (hu0 x)).1
          simp only [mul_zero, add_zero]
          linarith)
    intro p hp
    have h := this p hp
    simp only [max_self] at h
    linarith
  intro p hp
  have h1 := hup p hp
  have h2 := hlo p hp
  have h3 : C0 * p.2 ≤ C0 * T' := mul_le_mul_of_nonneg_left hp.2.2 hC00
  rw [abs_le]
  constructor <;> linarith

end SupBound

section Continuation

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

theorem lamTime_pos' {A0 A1 A2 C0 C1 C2 : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (hA0 : 0 ≤ A0)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) :
    0 < lamTime n ε lam A0 A1 A2 C0 C1 C2 := by
  have h := one_le_localConst hA2 hC0 hC1 hC2
  have hK : 1 ≤ lamConst lam A0 A1 A2 C0 C1 C2 := by
    unfold lamConst
    nlinarith [mul_nonneg hlam (by linarith : (0 : ℝ) ≤ A0 + A1 + 2)]
  have hK0 : 0 < lamConst lam A0 A1 A2 C0 C1 C2 := by linarith
  unfold lamTime timeOf
  exact lt_min (by positivity) (by positivity)

/-- **One restart.**  A classical solution `u` on `ℝⁿ × [0, a]`, `a ≤ T`, with `u(·, 0) = u₀`, in a
situation where every such solution has `‖Du‖ ≤ M`, extends to a classical solution on
`ℝⁿ × [0, min (a + τ*, T)]`, where `τ*` is the local time of the datum bounds
`‖u‖ ≤ ‖u₀‖ + C₀ T`, `‖Du‖ ≤ M`, `‖D²u‖ ≤ secondConst … T`, which do not depend on `a` or `u`. -/
theorem continuation_step (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : IsBoundedHamiltonian 2 H) {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hu₀ : InitialDatum u₀ A0 A1 A2) {T M C0 C1 C2 : ℝ} (hb : HamBounds H (M + 1) C0 C1 C2)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hM0 : 0 ≤ M)
    (hM : ∀ T' ∈ Ioc (0 : ℝ) T, ∀ (v : Eucl n × ℝ → ℝ) (B0 B1 B2 : ℝ),
      IsClosedHJSolution ε lam H T' v B0 B1 B2 → (∀ x, v (x, 0) = u₀ x) →
      ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 v x t‖ ≤ M)
    {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) T) {u : Eucl n × ℝ → ℝ} {B0 B1 B2 : ℝ}
    (hu : IsClosedHJSolution ε lam H a u B0 B1 B2) (hinit : ∀ x, u (x, 0) = u₀ x) :
    ∃ (w : Eucl n × ℝ → ℝ) (D0 D1 D2 : ℝ), IsClosedHJSolution ε lam H
      (min (a + lamTime n ε lam (A0 + C0 * T) M (secondConst n ε lam M C1 A2 T) C0 C1 C2) T)
        w D0 D1 D2 ∧ ∀ x, w (x, 0) = u₀ x := by
  have hHc : Continuous (hamF H) := hH.contDiff_two.continuous
  have hnn := hu₀.nonneg
  have hMu := hM a ha u B0 B1 B2 hu hinit
  have hC0' : ∀ x : Eucl n, |H x 0| ≤ C0 := fun x =>
    (hb x 0 (by rw [norm_zero]; linarith)).1
  have hsup := closed_sup_bound hH hε hlam ha.1 hu (A0d := A0)
    (fun x => by rw [hinit x, ← Real.norm_eq_abs]; exact hu₀.bound0 x) hC0'
  have hA2d : ∀ y : Eucl n, ‖dx2 u y 0‖ ≤ A2 := fun y => by
    have e : (fun y => u (y, 0)) = u₀ := funext hinit
    unfold dx2; rw [e]; exact hu₀.bound2 y
  have hD2 := hj_second_derivative_bound hn hε hlam hH.contDiff_two
    (hb.mono (by linarith : M ≤ M + 1)) ha.1 hu hMu hA2d
  have hmono : secondConst n ε lam M C1 A2 a ≤ secondConst n ε lam M C1 A2 T :=
    secondConst_mono hε hlam hM0 hC1 hnn.2.2 ha.1.le ha.2
  have hd : InitialDatum (fun y => u (y, a)) (A0 + C0 * T) M (secondConst n ε lam M C1 A2 T) := by
    refine ⟨hu.smooth a ⟨ha.1.le, le_rfl⟩, fun y => ?_, fun y => hMu y a ⟨ha.1.le, le_rfl⟩,
      fun y => (hD2 y a ⟨ha.1.le, le_rfl⟩).trans hmono⟩
    have h1 : |u (y, a)| ≤ A0 + C0 * a := hsup (y, a) ⟨trivial, ha.1.le, le_rfl⟩
    have h2 : C0 * a ≤ C0 * T := mul_le_mul_of_nonneg_left ha.2 hC0
    rw [Real.norm_eq_abs]
    show |u (y, a)| ≤ A0 + C0 * T
    linarith
  have hL : LamHyp ε lam (fun y => u (y, a)) H (A0 + C0 * T) M
      (secondConst n ε lam M C1 A2 T) C0 C1 C2
      (lamTime n ε lam (A0 + C0 * T) M (secondConst n ε lam M C1 A2 T) C0 C1 C2) :=
    ⟨hε, hlam, hd, hH.contDiff_two, hb, hC0, hC1, hC2, rfl⟩
  obtain ⟨w, hw, hw0⟩ := closed_of_local hL
  have hglue := IsClosedHJSolution.glue hHc ha.1 hL.tau_pos hu hw (fun x => hw0 x)
  refine ⟨timeGlue a u w, _, _, _, hglue.mono (min_le_left _ _), fun x => ?_⟩
  simp [timeGlue, ha.1.le, hinit x]

/-- **G4: continuation of the classical solution to time `T`**, given an a priori gradient bound.

Let `H ∈ C²` with bounded derivatives on `ℝⁿ × B(0, R)` for each `R` (`IsBoundedHamiltonian 2`),
`λ ≥ 0`, `ε > 0`, `u₀ ∈ C²` with `u₀, Du₀, D²u₀` bounded (`InitialDatum`), `T > 0`.  Suppose `M` is
such that every classical solution `v` on `ℝⁿ × [0, T']`, `T' ∈ (0, T]`, with `v(·, 0) = u₀`
(`IsClosedHJSolution`: `v`, `Dv`, `D²v` continuous and bounded up to `t = 0`) has `‖Dv‖ ≤ M`.
Then there are bounds `C₀, C₁, C₂` of `H, DH, D²H` on `ℝⁿ × B(0, M + 1)` and a classical solution
`u` on `ℝⁿ × [0, T]` with `u(·, 0) = u₀`, `‖u‖ ≤ ‖u₀‖ + C₀ T`, `‖Du‖ ≤ M`,
`‖D²u‖ ≤ secondConst n ε λ M C₁ ‖D²u₀‖ T`; it is unique among bounded classical solutions with
bounded gradient (`IsViscousHJSolutionL`).  Role in the chain: stage 4 (Bernstein) supplies `M`
(Theorem 1.25), and this gives global existence; with `H ∈ C³` the solution is regular for `t > 0`
(`viscous_hj_continuation_regular`). -/
theorem viscous_hj_continuation (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : IsBoundedHamiltonian 2 H) {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hu₀ : InitialDatum u₀ A0 A1 A2) {T M : ℝ} (hT : 0 < T)
    (hM : ∀ T' ∈ Ioc (0 : ℝ) T, ∀ (v : Eucl n × ℝ → ℝ) (B0 B1 B2 : ℝ),
      IsClosedHJSolution ε lam H T' v B0 B1 B2 → (∀ x, v (x, 0) = u₀ x) →
      ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 v x t‖ ≤ M) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ HamBounds H (M + 1) C0 C1 C2 ∧
      ∃ u : Eucl n × ℝ → ℝ,
        IsClosedHJSolution ε lam H T u (A0 + C0 * T) M (secondConst n ε lam M C1 A2 T) ∧
        (∀ x, u (x, 0) = u₀ x) ∧ IsViscousHJSolutionL ε lam H T u ∧
        ∀ v : Eucl n × ℝ → ℝ, IsViscousHJSolutionL ε lam H T v → (∀ x, v (x, 0) = u₀ x) →
          ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, v p = u p := by
  have hHc : Continuous (hamF H) := hH.contDiff_two.continuous
  have hnn := hu₀.nonneg
  -- the first local solution, with the constants of the datum
  obtain ⟨C0', C1', C2', hC0', hC1', hC2', hb'⟩ :=
    hH.exists_hamBounds (le_refl 2) (R := A1 + 1) (by linarith [hnn.2.1])
  have hL0 : LamHyp ε lam u₀ H A0 A1 A2 C0' C1' C2'
      (lamTime n ε lam A0 A1 A2 C0' C1' C2') :=
    ⟨hε, hlam, hu₀, hH.contDiff_two, hb', hC0', hC1', hC2', rfl⟩
  obtain ⟨u1, hu1, hu10⟩ := closed_of_local hL0
  have hτ₀ : 0 < lamTime n ε lam A0 A1 A2 C0' C1' C2' := hL0.tau_pos
  set τ₀ := lamTime n ε lam A0 A1 A2 C0' C1' C2' with hτ₀def
  have hmin0 : 0 < min τ₀ T := lt_min hτ₀ hT
  have hu1' := hu1.mono (min_le_left τ₀ T)
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM (min τ₀ T) ⟨hmin0, min_le_right _ _⟩ u1 _ _ _ hu1' hu10 0 0
      ⟨le_rfl, hmin0.le⟩)
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, hb⟩ :=
    hH.exists_hamBounds (le_refl 2) (R := M + 1) (by linarith)
  set τ := lamTime n ε lam (A0 + C0 * T) M (secondConst n ε lam M C1 A2 T) C0 C1 C2 with hτdef
  have hτ : 0 < τ := by
    refine lamTime_pos' hε hlam (by nlinarith [hnn.1, mul_nonneg hC0 hT.le]) hM0
      (le_trans hnn.2.2 (le_secondConst_A2 hε hlam hM0 hC1 hnn.2.2 hT.le)) hC0 hC1 hC2
  -- induction on the number of steps
  have hind : ∀ k : ℕ, ∃ (u : Eucl n × ℝ → ℝ) (B0 B1 B2 : ℝ),
      IsClosedHJSolution ε lam H (min (τ₀ + k * τ) T) u B0 B1 B2 ∧ ∀ x, u (x, 0) = u₀ x := by
    intro k
    induction k with
    | zero => exact ⟨u1, A0 + 1, A1 + 1, A2 + 1, by simpa using hu1', hu10⟩
    | succ k ih =>
      obtain ⟨u, B0, B1, B2, hu, hinit⟩ := ih
      have hpos : 0 < min (τ₀ + k * τ) T := lt_min (by positivity) hT
      obtain ⟨w, D0, D1, D2, hw, hw0⟩ := continuation_step hn hε hlam hH hu₀ hb hC0 hC1 hC2 hM0 hM
        ⟨hpos, min_le_right _ _⟩ hu hinit
      have e : min (min (τ₀ + k * τ) T + τ) T = min (τ₀ + ((k + 1 : ℕ) : ℝ) * τ) T := by
        push_cast
        have hexp : τ₀ + ((k : ℝ) + 1) * τ = τ₀ + k * τ + τ := by ring
        rw [hexp]
        rcases le_total (τ₀ + k * τ) T with h | h
        · rw [min_eq_left h]
        · have h1 : min (τ₀ + k * τ) T = T := min_eq_right h
          have h2 : min (T + τ) T = T := min_eq_right (by linarith)
          have h3 : min (τ₀ + k * τ + τ) T = T := min_eq_right (by linarith)
          rw [h1, h2, h3]
      have hw' : IsClosedHJSolution ε lam H (min (min (τ₀ + k * τ) T + τ) T) w D0 D1 D2 := hw
      rw [e] at hw'
      exact ⟨w, D0, D1, D2, hw', hw0⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (T / τ)
  have hkτ : T < k * τ := (div_lt_iff₀ hτ).1 hk
  obtain ⟨u, B0, B1, B2, hu, hinit⟩ := hind k
  have hmT : min (τ₀ + k * τ) T = T := min_eq_right (by linarith)
  rw [hmT] at hu
  have hMu := hM T ⟨hT, le_rfl⟩ u B0 B1 B2 hu hinit
  have hC0' : ∀ x : Eucl n, |H x 0| ≤ C0 := fun x =>
    (hb x 0 (by rw [norm_zero]; linarith)).1
  have hsup := closed_sup_bound hH hε hlam hT hu (A0d := A0)
    (fun x => by rw [hinit x, ← Real.norm_eq_abs]; exact hu₀.bound0 x) hC0'
  have hA2d : ∀ y : Eucl n, ‖dx2 u y 0‖ ≤ A2 := fun y => by
    have e : (fun y => u (y, 0)) = u₀ := funext hinit
    unfold dx2; rw [e]; exact hu₀.bound2 y
  have hD2 := hj_second_derivative_bound hn hε hlam hH.contDiff_two
    (hb.mono (by linarith : M ≤ M + 1)) hT hu hMu hA2d
  have hfin : IsClosedHJSolution ε lam H T u (A0 + C0 * T) M (secondConst n ε lam M C1 A2 T) :=
    hu.weaken (fun x t ht => by rw [Real.norm_eq_abs]; exact hsup (x, t) ⟨trivial, ht⟩) hMu hD2
  refine ⟨C0, C1, C2, hC0, hC1, hC2, hb, u, hfin, hinit, hfin.toSolutionL hHc hT, ?_⟩
  intro v hv hv0 p hp
  exact viscous_hj_local_uniqueL hH hε hlam hT hv (hfin.toSolutionL hHc hT)
    (fun x => by rw [hv0, hinit]) p hp

/-- **G4 with the regularity of the regularity packet.**  With `H ∈ C³` (`IsBoundedHamiltonian 3`)
the solution of `viscous_hj_continuation` is a regular solution
(`IsRegularHJSolution`, to which `hj_regularity_positive_time` and `hj_dir_equation` apply) and is
`C³` in `x` for every `t ∈ (0, T]`.  Role in the chain: this is the solution to which Bernstein's
estimate (Theorem 1.25) is applied. -/
theorem viscous_hj_continuation_regular (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : IsBoundedHamiltonian 3 H) {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hu₀ : InitialDatum u₀ A0 A1 A2) {T M : ℝ} (hT : 0 < T)
    (hM : ∀ T' ∈ Ioc (0 : ℝ) T, ∀ (v : Eucl n × ℝ → ℝ) (B0 B1 B2 : ℝ),
      IsClosedHJSolution ε lam H T' v B0 B1 B2 → (∀ x, v (x, 0) = u₀ x) →
      ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T', ‖dx1 v x t‖ ≤ M) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ HamBounds H (M + 1) C0 C1 C2 ∧
      ∃ u : Eucl n × ℝ → ℝ,
        IsRegularHJSolution ε lam H T u (A0 + C0 * T) M (secondConst n ε lam M C1 A2 T) ∧
        (∀ x, u (x, 0) = u₀ x) ∧ IsViscousHJSolutionL ε lam H T u ∧
        (∀ v : Eucl n × ℝ → ℝ, IsViscousHJSolutionL ε lam H T v → (∀ x, v (x, 0) = u₀ x) →
          ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, v p = u p) ∧
        ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 3 (fun y => u (y, t)) := by
  obtain ⟨C0, C1, C2, hC0, hC1, hC2, hb, u, hfin, hinit, hsol, huniq⟩ :=
    viscous_hj_continuation hn hε hlam (hH.mono (by norm_num)) hu₀ hT hM
  exact ⟨C0, C1, C2, hC0, hC1, hC2, hb, u, hfin.toRegular, hinit, hsol, huniq,
    fun t ht => hj_contDiff_three hn hε hlam hH hT hfin.toRegular
      (hb.mono (by linarith)) hC1 hC2 ht⟩

end Continuation

end PDEBase.Parabolic

end
