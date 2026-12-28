/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.Spec.Schemes.PeriodicFokkerPlanck
import NumericsBase.Spec.Schemes.PeriodicGridDifference

/-!
# Summation by parts and the discrete Poincaré inequality on the periodic grid

On the periodic grid `ZMod N` (`N ≥ 1`) with mesh `h = 1 / N`, the forward and backward
differences `D₊`, `D₋` commute, `D₋ D₊` is the three-point second difference
(`periodicBackwardDiff_forwardDiff_eq_periodicLaplacian`), and summation by parts
`⟨y, D₋ z⟩ₕ = -⟨D₊ y, z⟩ₕ` holds without boundary terms, so `⟨y, -D₋ D₊ y⟩ₕ = ‖D₊ y‖ₕ²` and
`‖D₋ y‖ₕ = ‖D₊ y‖ₕ`.

For `N ≥ 2` and a grid function of mean zero, the discrete Poincaré inequality
`λ₁,N ‖y‖ₕ² ≤ ‖D₊ y‖ₕ²` holds with `λ₁,N = 4 N² sin²(π / N)`, which satisfies
`16 ≤ λ₁,N < 4 π²` and tends to `4 π²`. The proof is by the discrete Fourier transform: the
transform of `D₊ y` is `(ζᵏ - 1)` times that of `y`, where `ζ = exp(2 π i / N)`, and
`|ζᵏ - 1|² = 4 sin²(π k / N)`.

The definitions are in `NumericsBase.Spec.Schemes.PeriodicGridDifference`; the periodic grid is
the one of `NumericsBase.Spec.Schemes.PeriodicFokkerPlanck`.
-/

open Filter Topology

noncomputable section

namespace NumericsBase.Schemes

/-! ### The Fourier proof on `Fin N` -/

private lemma sum_fin_sub_one {N : ℕ} [NeZero N] {α : Type*} [AddCommMonoid α] (f : Fin N → α) :
    ∑ i : Fin N, f (i - 1) = ∑ i : Fin N, f i := Equiv.sum_comp (Equiv.subRight (1 : Fin N)) f

private lemma root_unity_props (N : ℕ) [NeZero N] :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    starRingEnd ℂ ζ = ζ⁻¹ ∧ ζ ^ N = 1 :=
  ⟨(Complex.inv_eq_conj (by
      rw [show (2 * Real.pi * Complex.I / (N : ℂ)) = ((2 * Real.pi / N : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I])).symm,
    by rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
      Complex.exp_two_pi_mul_I]⟩
private lemma complex_root_unity_pow_ne_one {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ k ≠ 1 := by
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]; intro ⟨m, hm⟩
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (k : ℂ) = (m : ℂ) * (N : ℂ) := mul_right_cancel₀ (by simp [Real.pi_ne_zero,
    Complex.I_ne_zero] : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0) (by
      calc (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = (N : ℂ) * ((k : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))) := by field_simp [hN0]
        _ = ((m : ℂ) * (N : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
            rw [show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) = (m : ℂ) *
              (2 * (Real.pi : ℂ) * Complex.I) by simpa [mul_assoc, mul_comm] using hm]; ring)
  have : (k : ℤ) = m * (N : ℤ) := by exact_mod_cast congrArg Complex.re he
  rcases le_or_gt m 0 with _ | _ <;> nlinarith
private lemma sum_root_unity_orthog {N : ℕ} [NeZero N] (j j' : Fin N) :
    (∑ k : Fin N, (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (j : ℕ) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (j' : ℕ))) ^ (k : ℕ)) =
      if j = j' then (N : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  obtain ⟨hζi, hζN⟩ := root_unity_props N; have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hu : ζ ^ j.1 * starRingEnd ℂ (ζ ^ j'.1) = ζ ^ j.1 * (ζ ^ j'.1)⁻¹ := by
    rw [map_pow, hζi, inv_pow]
  by_cases hjj' : j = j'; · subst hjj'; rw [hu, mul_inv_cancel₀ (pow_ne_zero _ hζ0)]; simp
  have hp (a : Fin N) : (ζ ^ a.1) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]
  have huN : (ζ ^ j.1 * starRingEnd ℂ (ζ ^ j'.1)) ^ N = 1 := by
    rw [hu, mul_pow, inv_pow, hp j, hp j']; simp
  have hu1 : ζ ^ j.1 * starRingEnd ℂ (ζ ^ j'.1) ≠ 1 := fun h1 ↦ by
    have heq := eq_of_mul_inv_eq_one (hu ▸ h1)
    have hd {a b : Fin N} (h : a.1 < b.1) (he : ζ ^ a.1 = ζ ^ b.1) : False :=
      complex_root_unity_pow_ne_one (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)
        (mul_left_cancel₀ (pow_ne_zero _ hζ0) (by rw [← pow_add, Nat.add_sub_cancel' h.le, he,
          mul_one]))
    rcases Nat.lt_trichotomy j.1 j'.1 with h | h | h <;>
      [exact hd h heq; exact hjj' (Fin.ext h); exact hd h heq.symm]
  have hs := geom_sum_mul (ζ ^ j.1 * starRingEnd ℂ (ζ ^ j'.1)) N
  rw [← Fin.sum_univ_eq_sum_range _ N, huN, sub_self, mul_eq_zero] at hs
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjj']; exact hs.resolve_right (sub_ne_zero.mpr hu1)
private lemma pow_sub_one_mul_root_unity {N : ℕ} [NeZero N] (ζ : ℂ) (hζ : ζ ^ N = 1)
    (k : ℕ) (j : Fin N) : (ζ ^ k) ^ ((j - 1 : Fin N) : ℕ) * ζ ^ k = (ζ ^ k) ^ (j : ℕ) := by
  rw [← pow_succ]; have hm : (((j - 1 : Fin N) : ℕ) + 1) % N = (j : ℕ) := by
    rcases eq_or_ne N 1 with rfl | hN1; · omega
    have hv := congrArg Fin.val (sub_add_cancel j 1); simp only [Fin.val_add] at hv
    rwa [show (1 : Fin N).val = 1 from Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (NeZero.pos N)
      hN1.symm)] at hv
  rw [show (((j - 1 : Fin N) : ℕ) + 1) = N * ((((j - 1 : Fin N) : ℕ) + 1) / N) + (j : ℕ) by
    conv_lhs => rw [← Nat.div_add_mod (((j - 1 : Fin N) : ℕ) + 1) N, hm], pow_add, pow_mul,
    show (ζ ^ k) ^ N = (ζ ^ N) ^ k by ring, hζ, one_pow, one_pow, one_mul]
private lemma sin_ge_sin_pi_div_N {N k : ℕ} (hN : 2 ≤ N) (hk0 : 1 ≤ k) (hkN : k < N) :
    Real.sin (Real.pi / (N : ℝ)) ≤ Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) := by
  have hNp : (0 : ℝ) < N := by positivity
  have hlo : Real.pi / (N : ℝ) ≤ Real.pi * k / (N : ℝ) := (div_le_div_iff_of_pos_right hNp).mpr
    (by nlinarith [Real.pi_pos, (by exact_mod_cast hk0 : (1 : ℝ) ≤ k)])
  have hkl : (k : ℝ) ≤ (N : ℝ) - 1 := by linarith [(by exact_mod_cast hkN : (k : ℝ) + 1 ≤ N)]
  have hhi : Real.pi * k / (N : ℝ) ≤ Real.pi - Real.pi / (N : ℝ) := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hkl Real.pi_pos.le) hNp.le).trans_eq (by field_simp [hNp.ne'])
  have hpl : Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hN)
  have hpn : -(Real.pi / 2) ≤ Real.pi / (N : ℝ) := by linarith [div_nonneg Real.pi_pos.le hNp.le]
  rcases le_or_gt (Real.pi * k / (N : ℝ)) (Real.pi / 2) with hl | _
  · exact Real.strictMonoOn_sin.monotoneOn ⟨hpn, hpl⟩ ⟨hpn.trans hlo, hl⟩ hlo
  · conv_rhs => rw [← Real.sin_pi_sub]
    exact Real.strictMonoOn_sin.monotoneOn ⟨hpn, hpl⟩ ⟨by linarith [Real.pi_pos], by linarith⟩
      (by linarith)
/-- **Discrete DFT Poincaré inequality** on zero-mean periodic `N`-vectors (`N ≥ 2`). -/
private theorem discrete_poincare_fin {N : ℕ} [NeZero N] (hN : 2 ≤ N) (y : Fin N → ℝ)
    (hy : ∑ i : Fin N, y i = 0) : 4 * (Real.sin (Real.pi / (N : ℝ))) ^ 2 * ∑ i : Fin N, (y i) ^ 2 ≤
      ∑ i : Fin N, (y (i + 1) - y i) ^ 2 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  obtain ⟨hζi, hζN⟩ := root_unity_props N; have hNp : (0 : ℝ) < N := by positivity
  let dft (u : Fin N → ℝ) (k : Fin N) : ℂ :=
    ∑ j : Fin N, (u j : ℂ) * (starRingEnd ℂ (ζ ^ (j : ℕ))) ^ (k : ℕ)
  have hpl (u : Fin N → ℝ) : ∑ k : Fin N, ‖dft u k‖ ^ 2 = (N : ℝ) * ∑ j : Fin N, (u j) ^ 2 := by
    have hc : ∑ k : Fin N, dft u k * starRingEnd ℂ (dft u k) =
        (N : ℂ) * ∑ j : Fin N, (u j : ℂ) ^ 2 := by
      have hexp : ∑ k : Fin N, dft u k * starRingEnd ℂ (dft u k) = ∑ j : Fin N, ∑ j' : Fin N,
          ((u j : ℂ) * (u j' : ℂ)) *
          ∑ k : Fin N, (ζ ^ (j' : ℕ) * starRingEnd ℂ (ζ ^ (j : ℕ))) ^ (k : ℕ) := by
        simp only [dft, map_sum, map_mul, map_pow, Complex.conj_ofReal,
          RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
        (conv_rhs => rw [Finset.sum_comm]); rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (j : ℕ) k, mul_comm (j' : ℕ) k, pow_mul,
            pow_mul]; ring
      have hs (j : Fin N) : ∑ j' : Fin N, ((u j : ℂ) * (u j' : ℂ)) *
          (if j' = j then (N : ℂ) else 0) = (N : ℂ) * (u j : ℂ) ^ 2 := by
        rw [Finset.sum_eq_single j] <;> simp_all [sq]; ring
      rw [hexp]; simp_rw [show ζ = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) from rfl,
        fun j j' ↦ sum_root_unity_orthog (N := N) j' j, hs, ← Finset.mul_sum]
    have hr := congrArg Complex.re hc
    rwa [Complex.re_sum, Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq], show (∑ j : Fin N, (u j : ℂ) ^ 2) =
      ((∑ j : Fin N, (u j) ^ 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hr
  let d : Fin N → ℝ := fun i ↦ y (i + 1) - y i
  have hd_d (k : Fin N) : dft d k = (ζ ^ (k : ℕ) - 1) * dft y k := by
    have hsh : ∑ j : Fin N, (y (j + 1) : ℂ) * (starRingEnd ℂ (ζ ^ (j : ℕ))) ^ (k : ℕ) =
        ζ ^ (k : ℕ) * ∑ j : Fin N, (y j : ℂ) * (starRingEnd ℂ (ζ ^ (j : ℕ))) ^ (k : ℕ) := by
      rw [← sum_fin_sub_one (fun j ↦ (y (j + 1) : ℂ) * (starRingEnd ℂ (ζ ^ (j : ℕ))) ^ (k : ℕ)),
        Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [sub_add_cancel]
      have h1 (a : Fin N) : (starRingEnd ℂ (ζ ^ (a : ℕ))) ^ (k : ℕ) =
          (ζ⁻¹ ^ (k : ℕ)) ^ (a : ℕ) := by
        rw [map_pow, hζi, ← pow_mul, ← pow_mul, mul_comm (a : ℕ) (k : ℕ)]
      rw [h1 (j - 1), h1 j, ← pow_sub_one_mul_root_unity ζ⁻¹ (by rw [inv_pow, hζN, inv_one])
        (k : ℕ) j]
      calc (y j : ℂ) * (ζ⁻¹ ^ (k : ℕ)) ^ ((j - 1 : Fin N) : ℕ) = (y j : ℂ) * ((ζ ^ (k : ℕ) *
            (ζ⁻¹ ^ (k : ℕ))) * (ζ⁻¹ ^ (k : ℕ)) ^ ((j - 1 : Fin N) : ℕ)) := by
            rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), one_mul]
        _ = _ := by ring
    simp only [dft, d, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, hsh, one_mul]
  have hnd (k : Fin N) : ‖ζ ^ (k : ℕ) - 1‖ ^ 2 = 4 * (Real.sin (Real.pi * k / N)) ^ 2 := by
    have hp : ζ ^ (k : ℕ) = Complex.exp (((2 * Real.pi * k / N : ℝ) : ℂ) * Complex.I) := by
      rw [show ζ = Complex.exp _ from rfl, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [← Complex.normSq_eq_norm_sq, hp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, show (Real.cos (2 * Real.pi * k / N) : ℂ) + (Real.sin (2 * Real.pi *
        k / N) : ℂ) * Complex.I - 1 = ((Real.cos (2 * Real.pi * k / N) - 1 : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * k / N) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.normSq_add_mul_I]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * k / N), (by rw [show 2 * Real.pi * k / N =
      2 * (Real.pi * k / N) by ring, Real.cos_two_mul, Real.cos_sq']; ring :
      Real.cos (2 * Real.pi * k / N) = 1 - 2 * (Real.sin (Real.pi * k / N)) ^ 2)]
  have hsp : 4 * (Real.sin (Real.pi / N)) ^ 2 * ∑ k : Fin N, ‖dft y k‖ ^ 2 ≤
      ∑ k : Fin N, ‖dft d k‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hd_d k, norm_mul, mul_pow, hnd k]; rcases eq_or_ne k 0 with rfl | hk0
    · simp [show dft y 0 = 0 by simp only [dft, Fin.val_zero, pow_zero, mul_one]; exact_mod_cast hy]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self Real.pi_pos.le
        (by exact_mod_cast (by omega : 1 ≤ N)))) (sin_ge_sin_pi_div_N hN
          (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)) k.isLt) 2) (by norm_num)) (sq_nonneg _)
  rw [hpl y, hpl d] at hsp; exact le_of_mul_le_mul_left (by linarith) hNp

/-! ### Transfer to `ZMod N` -/

/-- The unweighted discrete Poincaré inequality on `ZMod N` for `N ≥ 2` and mean zero. -/
theorem periodic_sum_sq_poincare {N : ℕ} [NeZero N] (hN : 2 ≤ N) (y : ZMod N → ℝ)
    (hy : ∑ i : ZMod N, y i = 0) :
    4 * (Real.sin (Real.pi / (N : ℝ))) ^ 2 * ∑ i : ZMod N, (y i) ^ 2 ≤
      ∑ i : ZMod N, (y (i + 1) - y i) ^ 2 := by
  let e : Fin N ≃+* ZMod N := ZMod.finEquiv N
  have hs : ∀ i : Fin N, e (i + 1) = e i + 1 := fun i => by rw [map_add, map_one]
  have h0 : ∑ i : Fin N, y (e i) = 0 := by
    rw [← hy]; exact Equiv.sum_comp e.toEquiv y
  have h := discrete_poincare_fin hN (fun i : Fin N => y (e i)) h0
  have h1 : ∑ i : Fin N, (y (e i)) ^ 2 = ∑ j : ZMod N, (y j) ^ 2 :=
    Equiv.sum_comp e.toEquiv (fun j => (y j) ^ 2)
  have h2 : ∑ i : Fin N, (y (e (i + 1)) - y (e i)) ^ 2 =
      ∑ j : ZMod N, (y (j + 1) - y j) ^ 2 := by
    simp only [hs]
    exact Equiv.sum_comp e.toEquiv (fun j => (y (j + 1) - y j) ^ 2)
  rw [h1] at h
  have h3 : ∑ i : Fin N, (y (e (i + 1)) - y (e i)) ^ 2 ≤ _ := le_refl _
  simpa only [h2] using h

private lemma sum_shift_add {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ i : ZMod N, f (i + 1) = ∑ i : ZMod N, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) f

private lemma sum_shift_sub {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ i : ZMod N, f (i - 1) = ∑ i : ZMod N, f i :=
  Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) f

/-! ### Differences and summation by parts -/

/-- The forward and backward differences commute. -/
theorem periodicBackwardDiff_forwardDiff_comm {N : ℕ} (y : ZMod N → ℝ) :
    periodicBackwardDiff N (periodicForwardDiff N y) =
      periodicForwardDiff N (periodicBackwardDiff N y) := by
  ext i
  simp only [periodicBackwardDiff, periodicForwardDiff, add_sub_cancel_right, sub_add_cancel]

/-- `D₋ D₊` is the periodic three-point second difference `Δₕ` with mesh `h = 1 / N`, for
`N ≥ 1`. -/
theorem periodicBackwardDiff_forwardDiff_eq_periodicLaplacian {N : ℕ} [NeZero N]
    (y : ZMod N → ℝ) (i : ZMod N) :
    periodicBackwardDiff N (periodicForwardDiff N y) i = periodicLaplacian (1 / (N : ℝ)) y i := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [periodicBackwardDiff, periodicForwardDiff, periodicLaplacian, sub_add_cancel]
  field_simp
  ring

/-- Summation by parts: `⟨y, D₋ z⟩ₕ = -⟨D₊ y, z⟩ₕ`, with no boundary term. -/
theorem periodicGridInner_backwardDiff {N : ℕ} [NeZero N] (y z : ZMod N → ℝ) :
    periodicGridInner N y (periodicBackwardDiff N z) =
      -periodicGridInner N (periodicForwardDiff N y) z := by
  have hsh := sum_shift_add (fun j => y j * z (j - 1))
  simp only [add_sub_cancel_right] at hsh
  simp only [periodicGridInner, periodicBackwardDiff, periodicForwardDiff]
  have e1 : ∑ i : ZMod N, y i * ((N : ℝ) * (z i - z (i - 1))) =
      (N : ℝ) * (∑ i : ZMod N, y i * z i - ∑ i : ZMod N, y i * z (i - 1)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i : ZMod N, (N : ℝ) * (y (i + 1) - y i) * z i =
      (N : ℝ) * (∑ i : ZMod N, y (i + 1) * z i - ∑ i : ZMod N, y i * z i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, hsh]
  ring

/-- The inner product is symmetric. -/
theorem periodicGridInner_comm {N : ℕ} [NeZero N] (y z : ZMod N → ℝ) :
    periodicGridInner N y z = periodicGridInner N z y := by
  simp only [periodicGridInner, mul_comm (y _)]

/-- Summation by parts: `⟨y, D₊ z⟩ₕ = -⟨D₋ y, z⟩ₕ`, with no boundary term. -/
theorem periodicGridInner_forwardDiff {N : ℕ} [NeZero N] (y z : ZMod N → ℝ) :
    periodicGridInner N y (periodicForwardDiff N z) =
      -periodicGridInner N (periodicBackwardDiff N y) z := by
  have h := periodicGridInner_backwardDiff z y
  rw [periodicGridInner_comm y, periodicGridInner_comm (periodicBackwardDiff N y)]
  linarith

/-- The inner product is linear under negation in the second argument. -/
theorem periodicGridInner_neg_right {N : ℕ} [NeZero N] (z w : ZMod N → ℝ) :
    periodicGridInner N z (-w) = -periodicGridInner N z w := by
  simp only [periodicGridInner, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- `⟨y, -Δₕ y⟩ₕ = ‖D₊ y‖ₕ²`, for the second difference `Δₕ = D₋ D₊`. -/
theorem periodicGridInner_neg_laplacian {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    periodicGridInner N y (-(periodicBackwardDiff N (periodicForwardDiff N y))) =
      periodicGridInner N (periodicForwardDiff N y) (periodicForwardDiff N y) := by
  rw [periodicGridInner_neg_right, periodicGridInner_backwardDiff, neg_neg]

/-- `‖D₋ y‖ₕ = ‖D₊ y‖ₕ`, in squared form. -/
theorem periodicGridInner_backwardDiff_self {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    periodicGridInner N (periodicBackwardDiff N y) (periodicBackwardDiff N y) =
      periodicGridInner N (periodicForwardDiff N y) (periodicForwardDiff N y) := by
  rw [← periodicGridInner_neg_laplacian, periodicBackwardDiff_forwardDiff_comm,
    periodicGridInner_neg_right, periodicGridInner_forwardDiff, neg_neg]

/-! ### The discrete Poincaré inequality -/

/-- **Discrete Poincaré inequality** on the periodic grid: for `N ≥ 2` and `∑ᵢ yᵢ = 0`,
`λ₁,N ‖y‖ₕ² ≤ ‖D₊ y‖ₕ²`, with `λ₁,N = 4 N² sin²(π / N)`. -/
theorem periodicGridInner_forwardDiff_poincare {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (y : ZMod N → ℝ) (hy : ∑ i : ZMod N, y i = 0) :
    periodicGridGap N * periodicGridInner N y y ≤
      periodicGridInner N (periodicForwardDiff N y) (periodicForwardDiff N y) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hm := mul_le_mul_of_nonneg_left (periodic_sum_sq_poincare hN y hy) (by positivity :
    (0 : ℝ) ≤ N)
  have k1 : periodicGridGap N * periodicGridInner N y y =
      (N : ℝ) * (4 * (Real.sin (Real.pi / (N : ℝ))) ^ 2 * ∑ i : ZMod N, (y i) ^ 2) := by
    simp only [periodicGridGap, periodicGridInner, sq]
    field_simp
  have k2 : periodicGridInner N (periodicForwardDiff N y) (periodicForwardDiff N y) =
      (N : ℝ) * ∑ i : ZMod N, (y (i + 1) - y i) ^ 2 := by
    simp only [periodicGridInner, periodicForwardDiff]
    have : ∀ i : ZMod N, (N : ℝ) * (y (i + 1) - y i) * ((N : ℝ) * (y (i + 1) - y i)) =
        (N : ℝ) ^ 2 * (y (i + 1) - y i) ^ 2 := fun i => by ring
    simp_rw [this, ← Finset.mul_sum]
    field_simp
  rw [k1, k2]
  exact hm

/-! ### The spectral gap -/

/-- Spectral gap bounds for `N ≥ 2`: `16 ≤ λ₁,N < 4 π²`. -/
theorem periodicGridGap_bounds {N : ℕ} (hN : 2 ≤ N) : 16 ≤ periodicGridGap N ∧ periodicGridGap N <
    4 * Real.pi ^ 2 := by
  have hNp : (0 : ℝ) < N := by positivity
  have hpl : Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hN)
  have hsp := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hNp)
    (lt_of_le_of_lt hpl (by linarith [Real.pi_pos]))
  have hsge : (2 : ℝ) / (N : ℝ) ≤ Real.sin (Real.pi / (N : ℝ)) := by
    simpa [(by field_simp : 2 / Real.pi * (Real.pi / (N : ℝ)) = 2 / (N : ℝ))] using
      Real.mul_le_sin (div_nonneg Real.pi_pos.le hNp.le) hpl
  refine ⟨?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsge 2)
      (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2)
    simpa [periodicGridGap, (by field_simp [hNp.ne']; norm_num :
      4 * (N : ℝ) ^ 2 * ((2 : ℝ) / (N : ℝ)) ^ 2 = 16)] using hm
  · have hm := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (Real.sin_lt (div_pos Real.pi_pos hNp))
      hsp.le two_ne_zero) (by positivity : (0 : ℝ) < 4 * (N : ℝ) ^ 2)
    simpa [periodicGridGap, (by field_simp [hNp.ne'] :
      4 * (N : ℝ) ^ 2 * (Real.pi / (N : ℝ)) ^ 2 = 4 * Real.pi ^ 2)] using hm

/-- The discrete spectral gap tends to `4 π²`, the sharp constant of the continuous inequality. -/
theorem tendsto_periodicGridGap : Tendsto periodicGridGap atTop (𝓝 (4 * Real.pi ^ 2)) := by
  have hs : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hpi : Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      eventually_ge_atTop 1 |>.mono fun _ _ ↦ (div_pos Real.pi_pos (by positivity)).ne'⟩
  refine (((tendsto_const_nhds (x := 4 * Real.pi ^ 2)).mul ((hs.comp hpi).pow 2)).congr'
    (eventually_ge_atTop 1 |>.mono fun N (_ : 1 ≤ N) ↦ ?_)).trans (by simp)
  simp only [periodicGridGap, Function.comp_apply]
  field_simp [(by positivity : (N : ℝ) ≠ 0), Real.pi_ne_zero]

end NumericsBase.Schemes
