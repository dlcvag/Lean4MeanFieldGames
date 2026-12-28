/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Radial differential identities for `(1 / r) (d / dr)`

For a one-variable function `φ : ℝ → ℝ` of class `C^{k + 1}` and `k ≥ 1`, this module establishes
the identities for powers of the radial operator `(1 / r) (d / dr)` used to reduce the odd-dimension
Euler–Poisson–Darboux equation to the one-dimensional wave equation (L. C. Evans, *Partial
Differential Equations*, 2nd ed., §2.4.1, Lemma 2, printed p. 74):

* `(d² / dr²) ((1 / r) (d / dr))^{k - 1} (r^{2k - 1} φ(r))
    = ((1 / r) (d / dr))^k (r^{2k} φ'(r))` for `r ≠ 0`;
* `((1 / r) (d / dr))^{k - 1} (r^{2k - 1} φ(r))
    = ∑_{j = 0}^{k - 1} β_j^k r^{j + 1} φ^{(j)}(r)` for `r ≠ 0`, with constants `β_j^k`
  independent of `φ`;
* `β_0^k = 1 · 3 · 5 ⋯ (2k - 1)`.

Because division by `0` evaluates to `0` in Lean, the pointwise identities are stated for `r ≠ 0`
(in Evans §2.4.1d, pp. 74–76, `r > 0` is the radial variable), and
`radialInvDeriv_iterate_contDiffOn` certifies that every intermediate function differentiated on
`{0}ᶜ` is genuinely differentiable.

## Main declarations

* `PDEBase.Hyperbolic.radialInvDeriv`: the operator `φ ↦ fun r => (1 / r) * deriv φ r`.
* `PDEBase.Hyperbolic.radialCoeff`: the constants `β_j^k` independent of `φ`.
* `PDEBase.Hyperbolic.radialInvDeriv_iterate_contDiffOn`: `C^{n - m}` regularity of the `m`-fold
  iterate of `radialInvDeriv` on `{0}ᶜ`, certifying non-vacuity of all derivatives.
* `PDEBase.Hyperbolic.iteratedDeriv_two_radialInvDeriv_iterate`: Evans §2.4.1, Lemma 2 (i), p. 74.
* `PDEBase.Hyperbolic.radialInvDeriv_iterate_pow_mul`: Evans §2.4.1, Lemma 2 (ii), p. 74.
* `PDEBase.Hyperbolic.radialCoeff_zero`: Evans §2.4.1, Lemma 2 (iii), p. 74.
-/

open Set Filter Topology
open scoped BigOperators

noncomputable section

namespace PDEBase.Hyperbolic

/-- The radial differential operator `(1 / r) (d / dr)` on `ℝ → ℝ`
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1, Lemma 2, printed p. 74). -/
def radialInvDeriv (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / r) * deriv φ r

/-- The constants `β_j^k` (`k ≥ 1`, `0 ≤ j ≤ k - 1`), independent of `φ`, in the expansion
`((1 / r) (d / dr))^{k - 1} (r^{2k - 1} φ(r)) = ∑_{j = 0}^{k - 1} β_j^k r^{j + 1} φ^{(j)}(r)`
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1, Lemma 2 (ii), printed p. 74;
recurrence from Step 2 of the proof, printed p. 75). -/
def radialCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | m + 2, 0 => (2 * (m : ℝ) + 3) * radialCoeff (m + 1) 0
  | m + 2, j + 1 =>
      (2 * (m : ℝ) + (j : ℝ) + 4) * radialCoeff (m + 1) (j + 1) + radialCoeff (m + 1) j

/-- Shifted index `m = k - 1` form of `radialCoeff` for induction on `m`. -/
private def radialCoeffAux : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => (2 * (m : ℝ) + 3) * radialCoeffAux m 0
  | m + 1, j + 1 =>
      (2 * (m : ℝ) + (j : ℝ) + 4) * radialCoeffAux m (j + 1) + radialCoeffAux m j

private theorem radialCoeff_succ_eq_aux : ∀ m j : ℕ, radialCoeff (m + 1) j = radialCoeffAux m j
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, 0 => by simp [radialCoeff, radialCoeffAux, radialCoeff_succ_eq_aux m 0]
  | m + 1, j + 1 => by
    simp [radialCoeff, radialCoeffAux, radialCoeff_succ_eq_aux m (j + 1),
      radialCoeff_succ_eq_aux m j]

private theorem radialCoeffAux_eq_zero_of_lt : ∀ m j : ℕ, m < j → radialCoeffAux m j = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, j + 1, h => by
    simp [radialCoeffAux, radialCoeffAux_eq_zero_of_lt m (j + 1) (by omega),
      radialCoeffAux_eq_zero_of_lt m j (by omega)]

/-! ### Local congruence and regularity on `{0}ᶜ` -/

private theorem radialInvDeriv_eqOn_compl_zero {f g : ℝ → ℝ}
    (h : EqOn f g ({0}ᶜ : Set ℝ)) :
    EqOn (radialInvDeriv f) (radialInvDeriv g) ({0}ᶜ : Set ℝ) := by
  intro r hr
  have hev : f =ᶠ[𝓝 r] g :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hr) h
  simp only [radialInvDeriv, Filter.EventuallyEq.deriv_eq hev]

private theorem radialInvDeriv_iterate_eqOn_compl_zero (m : ℕ) {f g : ℝ → ℝ}
    (h : EqOn f g ({0}ᶜ : Set ℝ)) :
    EqOn (radialInvDeriv^[m] f) (radialInvDeriv^[m] g) ({0}ᶜ : Set ℝ) := by
  induction m generalizing f g with
  | zero => exact h
  | succ m ih =>
    simpa only [Function.iterate_succ_apply] using ih (radialInvDeriv_eqOn_compl_zero h)

private theorem contDiffOn_radialInvDeriv {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f ({0}ᶜ : Set ℝ)) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (radialInvDeriv f) ({0}ᶜ : Set ℝ) := by
  have hopen : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
  have hderiv : ContDiffOn ℝ (n : WithTop ℕ∞) (deriv f) ({0}ᶜ : Set ℝ) := by
    have hdw : ContDiffOn ℝ (n : WithTop ℕ∞) (derivWithin f ({0}ᶜ : Set ℝ)) ({0}ᶜ : Set ℝ) :=
      hf.derivWithin hopen.uniqueDiffOn (by norm_cast)
    refine hdw.congr fun r hr => ?_
    exact (derivWithin_of_isOpen hopen hr).symm
  have hinv : ContDiffOn ℝ (n : WithTop ℕ∞) (fun r : ℝ => 1 / r) ({0}ᶜ : Set ℝ) :=
    contDiffOn_const.div contDiffOn_id fun r hr => hr
  exact hinv.mul hderiv

/-- **Regularity of iterated `radialInvDeriv` away from `0`**
(supporting non-vacuity for L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.4.1,
Lemma 2, printed p. 74). If `φ : ℝ → ℝ` is `C^n` on `{0}ᶜ` and `m ≤ n`, then the `m`-fold iterate
`radialInvDeriv^[m] φ` is `C^{n - m}` on `{0}ᶜ`; in particular, for `m < n` every intermediate
application of `deriv` in `radialInvDeriv^[m + 1] φ` is taken at a point of differentiability. -/
theorem radialInvDeriv_iterate_contDiffOn {n m : ℕ} (hm : m ≤ n) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ (n : WithTop ℕ∞) φ ({0}ᶜ : Set ℝ)) :
    ContDiffOn ℝ ((n - m : ℕ) : WithTop ℕ∞) (radialInvDeriv^[m] φ) ({0}ᶜ : Set ℝ) := by
  induction m with
  | zero => simpa using hφ
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hprev := ih (Nat.le_of_succ_le hm)
    have heq : (n - m : ℕ) = (n - (m + 1)) + 1 := by omega
    rw [heq] at hprev
    exact contDiffOn_radialInvDeriv hprev

/-! ### Single-step action on `r^{q + 2} * φ(r)` and Leibniz identity for `r * φ'(r)` -/

private theorem radialInvDeriv_pow_add_two_mul (q : ℕ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    {r : ℝ} (hr : r ≠ 0) :
    radialInvDeriv (fun s => s ^ (q + 2) * φ s) r =
      (q + 2 : ℝ) * r ^ q * φ r + r ^ (q + 1) * deriv φ r := by
  have hd : HasDerivAt (fun s => s ^ (q + 2) * φ s)
      (((q + 2 : ℝ) * r ^ (q + 1)) * φ r + r ^ (q + 2) * deriv φ r) r := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ (q + 2)) ((q + 2 : ℝ) * r ^ (q + 1)) r := by
      simpa using (hasDerivAt_pow (q + 2) r)
    exact h1.mul (hφ r).hasDerivAt
  unfold radialInvDeriv
  rw [hd.deriv]
  have hpow1 : r ^ (q + 1) = r * r ^ q := pow_succ' r q
  have hpow2 : r ^ (q + 2) = r * r ^ (q + 1) := pow_succ' r (q + 1)
  rw [hpow2, hpow1]
  field_simp [hr]

private theorem radialInvDeriv_odd_pow_mul (m : ℕ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    {r : ℝ} (hr : r ≠ 0) :
    radialInvDeriv (fun s => s ^ (2 * m + 3) * φ s) r =
      r ^ (2 * m + 1) * ((2 * (m : ℝ) + 3) * φ r + r * deriv φ r) := by
  have h := radialInvDeriv_pow_add_two_mul (2 * m + 1) hφ hr
  have hpow : r ^ (2 * m + 2) = r ^ (2 * m + 1) * r := pow_succ r (2 * m + 1)
  rw [show 2 * m + 1 + 2 = 2 * m + 3 by omega,
    show 2 * m + 1 + 1 = 2 * m + 2 by omega, hpow] at h
  push_cast at h ⊢
  linarith

private theorem iteratedDeriv_id_mul (j : ℕ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ (j : WithTop ℕ∞) ψ) (r : ℝ) :
    iteratedDeriv j (fun s => s * ψ s) r =
      r * iteratedDeriv j ψ r + (j : ℝ) * iteratedDeriv (j - 1) ψ r := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    have hψ_j : ContDiff ℝ (j : WithTop ℕ∞) ψ := hψ.of_le (by norm_cast; omega)
    have hfun : iteratedDeriv j (fun s => s * ψ s) =
        fun x => x * iteratedDeriv j ψ x + (j : ℝ) * iteratedDeriv (j - 1) ψ x :=
      funext (ih hψ_j)
    rw [iteratedDeriv_succ, hfun]
    have hd_j : DifferentiableAt ℝ (iteratedDeriv j ψ) r := by
      have hc1 : ContDiff ℝ 1 (iteratedDeriv j ψ) :=
        (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hψ).2
      exact (hc1.differentiable (by simp)) r
    cases j with
    | zero =>
      simp only [zero_add, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
        iteratedDeriv_zero, iteratedDeriv_one]
      have hd : HasDerivAt (fun x => x * ψ x) (1 * ψ r + r * deriv ψ r) r :=
        (hasDerivAt_id' r).mul hd_j.hasDerivAt
      rw [hd.deriv]
      ring
    | succ i =>
      have hd_prev : HasDerivAt (iteratedDeriv i ψ) (iteratedDeriv (i + 1) ψ r) r := by
        have hc1 : ContDiff ℝ 1 (iteratedDeriv i ψ) := by
          have hi : ContDiff ℝ ((i + 1 : ℕ) : WithTop ℕ∞) ψ := hψ.of_le (by norm_cast; omega)
          exact (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hi).2
        have hd := ((hc1.differentiable (by simp)) r).hasDerivAt
        rwa [← iteratedDeriv_succ] at hd
      simp only [Nat.add_sub_cancel]
      have htot : HasDerivAt
          (fun x => x * iteratedDeriv (i + 1) ψ x + ((i + 1 : ℕ) : ℝ) * iteratedDeriv i ψ x)
          ((1 * iteratedDeriv (i + 1) ψ r + r * deriv (iteratedDeriv (i + 1) ψ) r) +
            ((i + 1 : ℕ) : ℝ) * iteratedDeriv (i + 1) ψ r) r :=
        ((hasDerivAt_id' r).mul hd_j.hasDerivAt).add (hd_prev.const_mul ((i + 1 : ℕ) : ℝ))
      rw [htot.deriv, ← iteratedDeriv_succ]
      push_cast
      ring

/-! ### Main theorems (Evans §2.4.1, Lemma 2, p. 74) -/

private theorem radialInvDeriv_iterate_aux (m : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (m : WithTop ℕ∞) φ) {r : ℝ} (hr : r ≠ 0) :
    radialInvDeriv^[m] (fun s => s ^ (2 * m + 1) * φ s) r =
      ∑ j ∈ Finset.range (m + 1), radialCoeffAux m j * r ^ (j + 1) * iteratedDeriv j φ r := by
  induction m generalizing φ with
  | zero =>
    simp [radialCoeffAux]
  | succ m ih =>
    let ψ : ℝ → ℝ := fun s => (2 * (m : ℝ) + 3) * φ s + s * deriv φ s
    have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hderiv_cd : ContDiff ℝ (m : WithTop ℕ∞) (deriv φ) :=
      hφ.iterate_deriv' m 1
    have hψ_cd : ContDiff ℝ (m : WithTop ℕ∞) ψ :=
      (contDiff_const.mul (hφ.of_le (by norm_cast; omega))).add (contDiff_id.mul hderiv_cd)
    have heq_step : EqOn (radialInvDeriv (fun s => s ^ (2 * (m + 1) + 1) * φ s))
        (fun s => s ^ (2 * m + 1) * ψ s) ({0}ᶜ : Set ℝ) := by
      intro s hs
      simpa [ψ, show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using
        radialInvDeriv_odd_pow_mul m hφ_diff hs
    rw [Function.iterate_succ_apply,
      radialInvDeriv_iterate_eqOn_compl_zero m heq_step hr, ih hψ_cd]
    have hψ_iter : ∀ j ≤ m,
        iteratedDeriv j ψ r =
          (2 * (m : ℝ) + 3 + (j : ℝ)) * iteratedDeriv j φ r + r * iteratedDeriv (j + 1) φ r := by
      intro j hj
      have hφj : ContDiff ℝ (j : WithTop ℕ∞) φ := hφ.of_le (by norm_cast; omega)
      have hdj : ContDiff ℝ (j : WithTop ℕ∞) (deriv φ) := hderiv_cd.of_le (by exact mod_cast hj)
      have h1 : (fun s => (2 * (m : ℝ) + 3) * φ s) = (2 * (m : ℝ) + 3) • φ := by
        ext s; simp [smul_eq_mul]
      have hadd := iteratedDeriv_add (n := j)
        (((contDiff_const (c := 2 * (m : ℝ) + 3)).mul hφj).contDiffAt (x := r))
        ((contDiff_fun_id.mul hdj).contDiffAt (x := r))
      change iteratedDeriv j ((fun s => (2 * (m : ℝ) + 3) * φ s) + fun s => s * deriv φ s) r = _
      rw [hadd, h1, iteratedDeriv_const_smul_field,
        iteratedDeriv_id_mul j hdj r, ← iteratedDeriv_succ' (n := j)]
      cases j with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero, zero_add]
        ring
      | succ i =>
        simp only [Nat.add_sub_cancel, ← iteratedDeriv_succ' (n := i)]
        push_cast
        ring
    have hsum_rw :
        ∑ j ∈ Finset.range (m + 1), radialCoeffAux m j * r ^ (j + 1) * iteratedDeriv j ψ r =
          (∑ j ∈ Finset.range (m + 1),
              radialCoeffAux m j * (2 * (m : ℝ) + 3 + (j : ℝ)) *
                r ^ (j + 1) * iteratedDeriv j φ r) +
            ∑ j ∈ Finset.range (m + 1),
              radialCoeffAux m j * r ^ (j + 2) * iteratedDeriv (j + 1) φ r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hψ_iter j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      have hpow : r ^ (j + 2) = r ^ (j + 1) * r := pow_succ r (j + 1)
      rw [hpow]
      ring
    rw [hsum_rw]
    have hvanish : radialCoeffAux m (m + 1) = 0 :=
      radialCoeffAux_eq_zero_of_lt m (m + 1) (by omega)
    rw [Finset.sum_range_succ' _ (m + 1)]
    nth_rw 1 [Finset.sum_range_succ' _ m]
    rw [Finset.sum_range_succ _ m]
    simp only [radialCoeffAux, Nat.cast_zero, add_zero]
    have htail :
        (∑ k ∈ Finset.range m,
            radialCoeffAux m (k + 1) * (2 * (m : ℝ) + 3 + ((k + 1 : ℕ) : ℝ)) *
              r ^ (k + 1 + 1) * iteratedDeriv (k + 1) φ r) +
          ((∑ j ∈ Finset.range m,
              radialCoeffAux m j * r ^ (j + 2) * iteratedDeriv (j + 1) φ r) +
            radialCoeffAux m m * r ^ (m + 2) * iteratedDeriv (m + 1) φ r) =
        ∑ x ∈ Finset.range (m + 1),
          ((2 * (m : ℝ) + (x : ℝ) + 4) * radialCoeffAux m (x + 1) + radialCoeffAux m x) *
            r ^ (x + 1 + 1) * iteratedDeriv (x + 1) φ r := by
      rw [Finset.sum_range_succ _ m, hvanish, mul_zero, zero_add, ← add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast
      ring
    linarith [htail]

/-- **Radial differential operator identity (i)** (L. C. Evans, *Partial Differential Equations*,
2nd ed., §2.4.1, Lemma 2 (i), printed p. 74). For `k ≥ 1`, `φ ∈ C^{k + 1}(ℝ)`, and `r ≠ 0`,
`(d² / dr²) ((1 / r) (d / dr))^{k - 1} (r^{2k - 1} φ(r))
  = ((1 / r) (d / dr))^k (r^{2k} φ'(r))`.

Comparison with the source: Evans leaves `r ≠ 0` implicit in `(1 / r) (d / dr)` (using Lemma 2 for
`r > 0` on pp. 75–77); `r ≠ 0` is made explicit here so `1 / r` never hits division by zero. -/
theorem iteratedDeriv_two_radialInvDeriv_iterate {k : ℕ} (hk : 1 ≤ k) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ) {r : ℝ} (hr : r ≠ 0) :
    iteratedDeriv 2 (radialInvDeriv^[k - 1] (fun s => s ^ (2 * k - 1) * φ s)) r =
      radialInvDeriv^[k] (fun s => s ^ (2 * k) * deriv φ s) r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m generalizing φ with
  | zero =>
    simp only [zero_add, mul_one, Function.iterate_zero, id_eq, Function.iterate_one]
    have hφ2 : ContDiff ℝ 2 φ := by simpa using hφ
    have hφ_diff : Differentiable ℝ φ := hφ2.differentiable (by simp)
    have hderiv_diff : Differentiable ℝ (deriv φ) :=
      (hφ2.iterate_deriv' 1 1).differentiable (by simp)
    have hd1 : ∀ s, HasDerivAt (fun t => t * φ t) (1 * φ s + s * deriv φ s) s := fun s =>
      (hasDerivAt_id' s).mul (hφ_diff s).hasDerivAt
    have hd1_eq : deriv (fun t => t ^ 1 * φ t) = fun s => φ s + s * deriv φ s := by
      ext s
      have hs := (hd1 s).deriv
      simpa [pow_one, one_mul] using hs
    have hd2 : HasDerivAt (fun s => φ s + s * deriv φ s)
        (deriv φ r + (1 * deriv φ r + r * deriv (deriv φ) r)) r :=
      (hφ_diff r).hasDerivAt.add ((hasDerivAt_id' r).mul (hderiv_diff r).hasDerivAt)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq, hd2.deriv]
    have hrhs := radialInvDeriv_pow_add_two_mul 0 hderiv_diff hr
    simp only [zero_add, Nat.cast_zero, pow_zero, pow_one] at hrhs
    linarith [hrhs]
  | succ m ih =>
    let ψ : ℝ → ℝ := fun s => (2 * (m : ℝ) + 3) * φ s + s * deriv φ s
    have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hderiv_cd : ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (deriv φ) := by
      have := hφ.iterate_deriv' (m + 2) 1
      simpa [show m + 2 + 1 = m + 1 + 1 + 1 by omega] using this
    have hψ_cd : ContDiff ℝ ((m + 1 + 1 : ℕ) : WithTop ℕ∞) ψ :=
      (contDiff_const.mul (hφ.of_le (by norm_cast; omega))).add (contDiff_id.mul hderiv_cd)
    have heq_lhs : EqOn (radialInvDeriv (fun s => s ^ (2 * (m + 1 + 1) - 1) * φ s))
        (fun s => s ^ (2 * (m + 1) - 1) * ψ s) ({0}ᶜ : Set ℝ) := by
      intro s hs
      simpa [ψ, show 2 * (m + 1 + 1) - 1 = 2 * m + 3 by omega,
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using
        radialInvDeriv_odd_pow_mul m hφ_diff hs
    have heq_iter : EqOn
        (radialInvDeriv^[m + 1] (fun s => s ^ (2 * (m + 1 + 1) - 1) * φ s))
        (radialInvDeriv^[m] (fun s => s ^ (2 * (m + 1) - 1) * ψ s)) ({0}ᶜ : Set ℝ) := by
      rw [Function.iterate_succ_apply]
      exact radialInvDeriv_iterate_eqOn_compl_zero m heq_lhs
    have hlhs :
        iteratedDeriv 2 (radialInvDeriv^[m + 1] (fun s => s ^ (2 * (m + 1 + 1) - 1) * φ s)) r =
          iteratedDeriv 2 (radialInvDeriv^[m] (fun s => s ^ (2 * (m + 1) - 1) * ψ s)) r := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      have hev1 :
          deriv (radialInvDeriv^[m + 1] (fun s => s ^ (2 * (m + 1 + 1) - 1) * φ s)) =ᶠ[𝓝 r]
            deriv (radialInvDeriv^[m] (fun s => s ^ (2 * (m + 1) - 1) * ψ s)) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hr] with s hs
        exact Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hs) heq_iter)
      exact Filter.EventuallyEq.deriv_eq hev1
    rw [hlhs, ih hψ_cd]
    have hderiv_diff : Differentiable ℝ (deriv φ) := hderiv_cd.differentiable (by simp)
    have hψ_deriv : ∀ s, deriv ψ s = (2 * (m : ℝ) + 4) * deriv φ s + s * deriv (deriv φ) s := by
      intro s
      have htot : HasDerivAt (fun t => (2 * (m : ℝ) + 3) * φ t + t * deriv φ t)
          ((2 * (m : ℝ) + 3) * deriv φ s + (1 * deriv φ s + s * deriv (deriv φ) s)) s :=
        (((hφ_diff s).hasDerivAt).const_mul (2 * (m : ℝ) + 3)).add
          ((hasDerivAt_id' s).mul (hderiv_diff s).hasDerivAt)
      change deriv (fun t => (2 * (m : ℝ) + 3) * φ t + t * deriv φ t) s = _
      rw [htot.deriv]
      ring
    have heq_rhs : EqOn
        (fun s => s ^ (2 * (m + 1)) * deriv ψ s)
        (radialInvDeriv (fun s => s ^ (2 * (m + 1 + 1)) * deriv φ s)) ({0}ᶜ : Set ℝ) := by
      intro s hs
      change s ^ (2 * (m + 1)) * deriv ψ s =
        radialInvDeriv (fun t => t ^ (2 * (m + 1 + 1)) * deriv φ t) s
      have hstep := radialInvDeriv_pow_add_two_mul (2 * (m + 1)) hderiv_diff hs
      have h1 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
      have h3 : s ^ (2 * (m + 1) + 1) = s ^ (2 * (m + 1)) * s := pow_succ s (2 * (m + 1))
      rw [h1, hstep, h3, hψ_deriv s]
      push_cast
      ring
    rw [radialInvDeriv_iterate_eqOn_compl_zero (m + 1) heq_rhs hr, ← Function.iterate_succ_apply]

/-- **Radial differential operator identity (ii)** (L. C. Evans, *Partial Differential Equations*,
2nd ed., §2.4.1, Lemma 2 (ii), printed p. 74). For `k ≥ 1`, `φ ∈ C^{k + 1}(ℝ)`, and `r ≠ 0`,
`((1 / r) (d / dr))^{k - 1} (r^{2k - 1} φ(r))
  = ∑_{j = 0}^{k - 1} β_j^k r^{j + 1} (d^j φ / dr^j)(r)`,
where `β_j^k = radialCoeff k j` is independent of `φ`. -/
theorem radialInvDeriv_iterate_pow_mul {k : ℕ} (hk : 1 ≤ k) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ) {r : ℝ} (hr : r ≠ 0) :
    radialInvDeriv^[k - 1] (fun s => s ^ (2 * k - 1) * φ s) r =
      ∑ j ∈ Finset.range k, radialCoeff k j * r ^ (j + 1) * iteratedDeriv j φ r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hφm : ContDiff ℝ (m : WithTop ℕ∞) φ := hφ.of_le (by norm_cast; omega)
  simpa [radialCoeff_succ_eq_aux, show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using
    radialInvDeriv_iterate_aux m hφm hr

/-- **Leading coefficient in the radial operator expansion** (L. C. Evans, *Partial Differential
Equations*, 2nd ed., §2.4.1, Lemma 2 (iii), printed p. 74). For every `k ≥ 1`,
`β_0^k = 1 · 3 · 5 ⋯ (2k - 1) = (2k - 1)‼`. -/
theorem radialCoeff_zero {k : ℕ} (hk : 1 ≤ k) :
    radialCoeff k 0 = (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) ∧
      radialCoeff k 0 = ((2 * k - 1).doubleFactorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  clear hk
  rw [radialCoeff_succ_eq_aux]
  have hprod : radialCoeffAux m 0 = ∏ i ∈ Finset.range (m + 1), (2 * (i : ℝ) + 1) := by
    induction m with
    | zero => simp [radialCoeffAux]
    | succ n ih =>
      rw [Finset.prod_range_succ, ← ih]
      simp only [radialCoeffAux]
      push_cast
      ring
  have hdf : radialCoeffAux m 0 = ((2 * m + 1).doubleFactorial : ℝ) := by
    clear hprod
    induction m with
    | zero => simp [radialCoeffAux]
    | succ n ih =>
      have hstep : (2 * (n + 1) + 1).doubleFactorial =
          (2 * n + 3) * (2 * n + 1).doubleFactorial := by
        simp [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]
      rw [hstep, Nat.cast_mul, ← ih]
      simp only [radialCoeffAux]
      push_cast
      ring
  refine ⟨hprod, ?_⟩
  rw [hdf, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

end PDEBase.Hyperbolic
