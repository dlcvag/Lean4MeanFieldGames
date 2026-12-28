/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJRegularityHJ
import PDEBase.Parabolic.ViscousHJBernsteinCalculus
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# The differential inequality for `ψ = ½ |Du|²` (Bernstein's method)

Second file of the packet `TRAN-BERNSTEIN-CAUCHY` (plan in `ViscousHJBernsteinCalculus.lean`).

Let `u` be a regular solution of `u_t + λ u + H(x, Du) = ε Δu` on `ℝⁿ × (0, T]` in the sense of
`IsRegularHJSolution`, with `H ∈ C³` bounded (`IsBoundedHamiltonian 3`).  This file proves
Step 2 of the proof of Theorem 1.25 of H. V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter1-HJ.tex`, lines 1346 to 1366): the pointwise inequality

`ψ_t + 2 λ ψ + D_pH(x, Du) · Dψ - ε Δψ + Φ(x, Du) ≤ (u_t + λ u)²`  for `t ∈ (0, T)`,

where `ψ = ½ |Du|²` and `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p`.  For `λ = 0` this is the
inequality displayed in the book as `Lec 7-Bernstein-pt3` (with `C = ‖u_t‖²_∞`).

## The computation

For every direction `e`, `∂_e u` solves the linearized equation (`hj_dir_equation`).  Multiply the
one for `e = eᵢ` by `∂ᵢ u` and sum over `i`:

`ψ_t + 2 λ ψ + D_pH · Dψ + D_xH · Du = ε ∑ᵢ ∂ᵢu Δ(∂ᵢu) = ε Δψ - ε |D²u|²`

(`bernstein_identity`; `Δψ = ∑ᵢ ∂ᵢu Δ(∂ᵢ u) + |D²u|²` is `fderiv_fderiv_halfSumSq_apply`).  Then,
with `s = u_t + λ u`, so that `ε Δu = s + H`:

`ε |D²u|² ≥ ε (Δu)² / n ≥ ε² (Δu)² = (s + H)² ≥ ½ H² - s²`.

**Where `n ε ≤ 1` is used.**  Only in the middle inequality `ε/n ≥ ε²`, that is, `ε n ≤ 1`.  The
book states the theorem for `ε ∈ (0, 1)`, but its proof says "for each `ε < 1/n`, `ε/n > ε²`"; the
hypothesis here is `ε n ≤ 1`.

## Main declarations

* `bernPsi`: `ψ(x, t) = ½ ∑ᵢ (∂ᵢ u)²`; `bernPsi_eq_half_norm_sq`: it is `½ |Du|²`.
* `hjPhi`: `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p`.
* `hjDrift`: `b = D_pH(x, Du)`.
* `bernstein_identity`, `bernstein_pointwise`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

section Defs

variable {n : ℕ}

/-- `ψ(x, t) = ½ ∑ᵢ (∂ᵢ u(x, t))²`, that is, `½ |Du|²` (`bernPsi_eq_half_norm_sq`). -/
def bernPsi (u : Eucl n × ℝ → ℝ) (p : Eucl n × ℝ) : ℝ :=
  halfSumSq (fun (i : Fin n) (y : Eucl n) => dx1 u y p.2 (EuclideanSpace.single i (1 : ℝ))) p.1

/-- The drift `b = D_pH(x, Du(x, t))` of the linearized equation. -/
def hjDrift (H : Eucl n → Eucl n → ℝ) (u : Eucl n × ℝ → ℝ) (x : Eucl n) (t : ℝ) : Eucl n :=
  rieszSymm n (restrInr n (fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x t))))

theorem rieszSymm_eq_sum (L : Eucl n →L[ℝ] ℝ) :
    rieszSymm n L = ∑ i : Fin n, L (EuclideanSpace.single i (1 : ℝ)) •
      EuclideanSpace.single i (1 : ℝ) := by
  ext j
  have h := inner_rieszSymm L (EuclideanSpace.single j (1 : ℝ))
  rw [EuclideanSpace.inner_single_right] at h
  simp only [one_mul, conj_trivial] at h
  simp [Finset.sum_apply, Pi.single_apply, h]

theorem norm_sq_rieszSymm (L : Eucl n →L[ℝ] ℝ) :
    ‖rieszSymm n L‖ ^ 2 = ∑ i : Fin n, (L (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := inner_rieszSymm L (EuclideanSpace.single i (1 : ℝ))
  rw [EuclideanSpace.inner_single_right] at h
  simp only [one_mul, conj_trivial] at h
  rw [Real.norm_eq_abs, sq_abs, h]

theorem bernPsi_eq_half_norm_sq (u : Eucl n × ℝ → ℝ) (x : Eucl n) (t : ℝ) :
    bernPsi u (x, t) = 1 / 2 * ‖gradient (fun y => u (y, t)) x‖ ^ 2 := by
  have : gradient (fun y => u (y, t)) x = rieszSymm n (dx1 u x t) := rfl
  rw [this, norm_sq_rieszSymm]
  rfl

theorem bernPsi_nonneg (u : Eucl n × ℝ → ℝ) (p : Eucl n × ℝ) : 0 ≤ bernPsi u p := by
  unfold bernPsi halfSumSq
  positivity

theorem hjPhi_sum (H : Eucl n → Eucl n → ℝ) (x : Eucl n) (L : Eucl n →L[ℝ] ℝ) :
    fderiv ℝ (hamF H) (x, rieszSymm n L) (rieszSymm n L, 0) =
      ∑ i : Fin n, L (EuclideanSpace.single i (1 : ℝ)) *
        fderiv ℝ (hamF H) (x, rieszSymm n L) (EuclideanSpace.single i (1 : ℝ), 0) := by
  set M := fderiv ℝ (hamF H) (x, rieszSymm n L)
  have : ((rieszSymm n L : Eucl n), (0 : Eucl n)) =
      ∑ i : Fin n, L (EuclideanSpace.single i (1 : ℝ)) •
        ((EuclideanSpace.single i (1 : ℝ) : Eucl n), (0 : Eucl n)) := by
    ext
    · simp [Prod.fst_sum, rieszSymm_eq_sum L]
    · simp [Prod.snd_sum]
  rw [this, map_sum]
  simp only [map_smul, smul_eq_mul]

end Defs

section Algebra

theorem sum_alg {n : ℕ} (g a L q m : Fin n → ℝ) (ε lam : ℝ) :
    ∑ i, g i * (a i - ε * L i + lam * g i + (q i + m i)) =
      ∑ i, g i * a i - ε * ∑ i, g i * L i + lam * ∑ i, g i ^ 2 + ∑ i, g i * q i +
        ∑ i, g i * m i := by
  have h : ∀ i, g i * (a i - ε * L i + lam * g i + (q i + m i)) =
      g i * a i - ε * (g i * L i) + lam * g i ^ 2 + g i * q i + g i * m i := fun i => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The inequality at the heart of Step 2: `ε |D²u|² ≥ ½ H² - s²`, given `ε Δu = s + H`,
`(Δu)² ≤ n |D²u|²` and `ε n ≤ 1`.  This is where `ε n ≤ 1` is used. -/
theorem bern_alg {ε N S lap s H : ℝ} (hN : 0 < N) (hε : 0 < ε) (hεN : ε * N ≤ 1)
    (hS : lap ^ 2 ≤ N * S) (heq : ε * lap = s + H) : 1 / 2 * H ^ 2 - ε * S ≤ s ^ 2 := by
  have hS0 : 0 ≤ S := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg lap, mul_neg_of_pos_of_neg hN h]
  have h1 : (s + H) ^ 2 ≤ ε * S := by
    rw [← heq]
    calc (ε * lap) ^ 2 = ε ^ 2 * lap ^ 2 := by ring
      _ ≤ ε ^ 2 * (N * S) := mul_le_mul_of_nonneg_left hS (sq_nonneg ε)
      _ = (ε * N) * (ε * S) := by ring
      _ ≤ 1 * (ε * S) := mul_le_mul_of_nonneg_right hεN (mul_nonneg hε.le hS0)
      _ = ε * S := one_mul _
  nlinarith [sq_nonneg (s + H / 2)]

end Algebra

section Pointwise

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- **The identity behind Step 2 of Theorem 1.25.**  For `t ∈ (0, T)`,
`ψ_t + 2 λ ψ + D_pH · Dψ + D_xH · Du = ε Δψ - ε |D²u|²`, where `|D²u|² = ∑ᵢⱼ (∂ⱼ ∂ᵢ u)²`.
Source: `chapter1-HJ.tex` lines 1346 to 1366 (the display before `Lec 7-Bernstein-pt3`);
the book has `λ = 0`, assumes `u` smooth enough, and writes `Δψ - |D²u|²` for
`∑ₖ Δ u_{x_k} u_{x_k}`, which is rigorous here by `fderiv_fderiv_halfSumSq_apply`. -/
theorem bernstein_identity (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam)
    (hH : IsBoundedHamiltonian 3 H) {T A0 A1 A2 : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ}
    (hu : IsRegularHJSolution ε lam H T u A0 A1 A2) {C0 C1 C2 : ℝ} (hb : HamBounds H A1 C0 C1 C2)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (x : Eucl n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    deriv (fun s => bernPsi u (x, s)) t -
        ε * ∑ j : Fin n, fderiv ℝ (fderiv ℝ (fun y => bernPsi u (y, t))) x
          (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y => bernPsi u (y, t)) x (hjDrift H u x t) +
      2 * lam * bernPsi u (x, t) + hjPhi H x (gradient (fun y => u (y, t)) x) -
        1 / 2 * H x (gradient (fun y => u (y, t)) x) ^ 2 =
      -(ε * ∑ i : Fin n, ∑ j : Fin n,
        (fderiv ℝ (fun y => dx1 u y t (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1)) ^ 2) := by
  have htI : t ∈ Ioc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
  have hsm := hu.smooth t htI
  have hn1 : ∀ i : Fin n, ‖(EuclideanSpace.single i (1 : ℝ) : Eucl n)‖ ≤ 1 := fun i => by simp
  -- the functions `gᵢ = ∂ᵢ u(·, t)` and their time derivatives
  set g : Fin n → Eucl n → ℝ := fun i y => dx1 u y t (EuclideanSpace.single i (1 : ℝ)) with hg
  have hgC : ∀ i, ContDiff ℝ 2 (g i) := fun i =>
    (hj_regularity_positive_time hn hε hlam hH hT hu hb hC1 hC2 _ (hn1 i)).2.1 t htI |>.1
  have hreg := fun i => hj_regularity_positive_time hn hε hlam hH hT hu hb hC1 hC2
    (EuclideanSpace.single i (1 : ℝ)) (hn1 i)
  have hdiffT : ∀ i : Fin n, HasDerivAt (fun s => dx1 u x s (EuclideanSpace.single i (1 : ℝ)))
      (deriv (fun s => dx1 u x s (EuclideanSpace.single i (1 : ℝ))) t) t := fun i => by
    have h1 := ((hreg i).2.2 x).1
    have h2 : ContDiffAt ℝ 1 (fun s => dx1 u x s (EuclideanSpace.single i (1 : ℝ))) t :=
      h1.contDiffAt (Ioc_mem_nhds ht.1 ht.2)
    exact (h2.differentiableAt one_ne_zero).hasDerivAt
  have hT1 : deriv (fun s => bernPsi u (x, s)) t =
      ∑ i : Fin n, dx1 u x t (EuclideanSpace.single i (1 : ℝ)) *
        deriv (fun s => dx1 u x s (EuclideanSpace.single i (1 : ℝ))) t :=
    (hasDerivAt_halfSumSq hdiffT).deriv
  -- spatial derivatives of `ψ`
  have hψfun : (fun y => bernPsi u (y, t)) = halfSumSq g := rfl
  have hT2 : ∀ v : Eucl n, fderiv ℝ (fderiv ℝ (fun y => bernPsi u (y, t))) x v v =
      ∑ i : Fin n, ((fderiv ℝ (g i) x v) ^ 2 + g i x * fderiv ℝ (fderiv ℝ (g i)) x v v) := by
    intro v
    rw [hψfun]
    exact fderiv_fderiv_halfSumSq_apply hgC x v
  have hT3 : fderiv ℝ (fun y => bernPsi u (y, t)) x (hjDrift H u x t) =
      ∑ i : Fin n, g i x *
        (dx2 u x t).flip (EuclideanSpace.single i (1 : ℝ)) (hjDrift H u x t) := by
    rw [hψfun, fderiv_halfSumSq_apply hgC]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hasFDerivAt_dx1_dir hsm x (EuclideanSpace.single i (1 : ℝ))).fderiv]
  -- the linearized equations
  have heq : ∀ i : Fin n,
      deriv (fun s => dx1 u x s (EuclideanSpace.single i (1 : ℝ))) t -
        ε * ∑ j : Fin n, fderiv ℝ (fderiv ℝ (g i)) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1) + lam * g i x +
        ((dx2 u x t).flip (EuclideanSpace.single i (1 : ℝ)) (hjDrift H u x t) +
          fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x t))
            (EuclideanSpace.single i (1 : ℝ), 0)) = 0 := by
    intro i
    have h := hj_dir_equation hn hε hlam hH hT hu hb hC1 hC2 _ (hn1 i) x ht
    have hs := flip_coef_sum (dx2 u x t) (fun e1 e2 => symm_dx2 hsm x e1 e2)
      (fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x t))) (EuclideanSpace.single i (1 : ℝ))
    rw [← hjDrift] at hs
    linarith [h, hs]
  -- multiply by `gᵢ` and sum
  have hsum : ∑ i : Fin n, g i x * (deriv (fun s => dx1 u x s (EuclideanSpace.single i (1 : ℝ))) t -
        ε * ∑ j : Fin n, fderiv ℝ (fderiv ℝ (g i)) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1) + lam * g i x +
        ((dx2 u x t).flip (EuclideanSpace.single i (1 : ℝ)) (hjDrift H u x t) +
          fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x t)) (EuclideanSpace.single i (1 : ℝ), 0)))
      = 0 := Finset.sum_eq_zero fun i _ => by rw [heq i, mul_zero]
  have hM := hjPhi_sum H x (dx1 u x t)
  have hpsi : bernPsi u (x, t) = 1 / 2 * ∑ i : Fin n, (g i x) ^ 2 := rfl
  have hLap : ∑ j : Fin n, fderiv ℝ (fderiv ℝ (fun y => bernPsi u (y, t))) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
      ∑ i : Fin n, g i x * ∑ j : Fin n, fderiv ℝ (fderiv ℝ (g i)) x (EuclideanSpace.single j 1)
          (EuclideanSpace.single j 1) +
        ∑ i : Fin n, ∑ j : Fin n, (fderiv ℝ (g i) x (EuclideanSpace.single j 1)) ^ 2 := by
    simp only [hT2, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => (fderiv ℝ (g i) x (EuclideanSpace.single j 1)) ^ 2)]
    rw [Finset.sum_comm (f := fun j i => g i x * fderiv ℝ (fderiv ℝ (g i)) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))]
    exact add_comm _ _
  have hPhi : hjPhi H x (gradient (fun y => u (y, t)) x) -
      1 / 2 * H x (gradient (fun y => u (y, t)) x) ^ 2 =
      ∑ i : Fin n, g i x * fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x t))
        (EuclideanSpace.single i (1 : ℝ), 0) := by
    have : gradient (fun y => u (y, t)) x = rieszSymm n (dx1 u x t) := rfl
    rw [this]
    unfold hjPhi
    rw [hM]
    ring
  have hexp := (sum_alg (fun i => g i x)
    (fun i => deriv (fun s => dx1 u x s (EuclideanSpace.single i (1 : ℝ))) t)
    (fun i => ∑ j : Fin n, fderiv ℝ (fderiv ℝ (g i)) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1))
    (fun i => (dx2 u x t).flip (EuclideanSpace.single i (1 : ℝ)) (hjDrift H u x t))
    (fun i => fderiv ℝ (hamF H) (x, rieszSymm n (dx1 u x t))
      (EuclideanSpace.single i (1 : ℝ), 0)) ε lam).symm.trans hsum
  rw [hT1, hLap, hT3, hpsi]
  simp only at hexp
  linarith [hexp, hPhi]

/-- `(Δu)² ≤ n |D²u|²`: the diagonal of the Hessian in the Cauchy–Schwarz inequality. -/
theorem lap_sq_le {u : Eucl n × ℝ → ℝ} {t : ℝ} (hsm : ContDiff ℝ 2 (fun y => u (y, t)))
    (x : Eucl n) :
    (∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, t))) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)) ^ 2 ≤
      n * ∑ i : Fin n, ∑ j : Fin n,
        (fderiv ℝ (fun y => dx1 u y t (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1)) ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => fderiv ℝ (fderiv ℝ (fun y => u (y, t))) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg n))
  rw [(hasFDerivAt_dx1_dir hsm x (EuclideanSpace.single i (1 : ℝ))).fderiv]
  have := Finset.single_le_sum (f := fun j : Fin n =>
    (((dx2 u x t).flip (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single j 1)) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simpa [dx2] using this

/-- **Step 2 of Theorem 1.25, pointwise.**  For `t ∈ (0, T)`, with `ψ = ½ |Du|²`,
`b = D_pH(x, Du)`, `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p`,
`ψ_t - ε Δψ + b · Dψ + 2 λ ψ + Φ(x, Du) ≤ (u_t + λ u)²`.
Source: `chapter1-HJ.tex` lines 1346 to 1388, inequality `Lec 7-Bernstein-pt3` (`λ = 0`, `C` the
bound of `u_t²`).  Differences from the book: `H ∈ C³` with bounded derivatives, `u` a regular
solution (`IsRegularHJSolution`) so that all derivatives exist; the term `2 λ ψ` and `λ u` from the
zeroth-order term; the range of `ε` is `ε n ≤ 1` (the book states `ε ∈ (0, 1)` but uses
`ε < 1/n`, which is where this hypothesis enters: `bern_alg`). -/
theorem bernstein_pointwise (hn : 0 < n) (hε : 0 < ε) (hεn : ε * n ≤ 1) (hlam : 0 ≤ lam)
    (hH : IsBoundedHamiltonian 3 H) {T A0 A1 A2 : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ}
    (hu : IsRegularHJSolution ε lam H T u A0 A1 A2) {C0 C1 C2 : ℝ} (hb : HamBounds H A1 C0 C1 C2)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (x : Eucl n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    deriv (fun s => bernPsi u (x, s)) t -
        ε * ∑ j : Fin n, fderiv ℝ (fderiv ℝ (fun y => bernPsi u (y, t))) x
          (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun y => bernPsi u (y, t)) x (hjDrift H u x t) +
      2 * lam * bernPsi u (x, t) + hjPhi H x (gradient (fun y => u (y, t)) x) ≤
      (deriv (fun s => u (x, s)) t + lam * u (x, t)) ^ 2 := by
  have htI : t ∈ Ioc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
  have hid := bernstein_identity hn hε hlam hH hT hu hb hC1 hC2 x ht
  have heq := hu.eq (x, t) ⟨trivial, ht⟩
  simp only at heq
  have hlap := lap_sq_le (hu.smooth t htI) x
  have key := bern_alg (ε := ε) (N := (n : ℝ)) (Nat.cast_pos.mpr hn) hε hεn hlap
    (s := deriv (fun s => u (x, s)) t + lam * u (x, t))
    (H := H x (gradient (fun y => u (y, t)) x)) (by linarith [heq])
  linarith [hid, key]

end Pointwise

end PDEBase.Parabolic

end
