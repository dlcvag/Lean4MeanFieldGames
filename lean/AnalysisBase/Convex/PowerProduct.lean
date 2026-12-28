/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Convexity of a product of nonpositive powers

For exponents `a, b ≤ 0`, the map `(x, y) ↦ x ^ a * y ^ b` is convex on `(0, ∞)²`. On that set it
equals `exp (a * log x + b * log y)`, the exponential of a convex function, and the exponential is
convex and monotone.

* `AnalysisBase.Convex.convexOn_rpow_mul_rpow`: the statement for two factors.
* `AnalysisBase.Convex.convexOn_prod_rpow_pi`: the same for finitely many factors, on `(0, ∞)^ι`.

With a negative prefactor this gives joint concavity, for instance of the Epstein-Zin aggregator
`c ^ (1 - 1/ψ) * ((1 - γ) v) ^ (1 - θ)` when both exponents are negative.
-/

open Set

namespace AnalysisBase.Convex

/-- **Convexity of a finite product of nonpositive powers.** If every exponent `a i` is nonpositive,
`x ↦ ∏ i, x i ^ a i` is convex on `(0, ∞)^ι`. -/
theorem convexOn_prod_rpow_pi {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, a i ≤ 0) :
    ConvexOn ℝ {x : ι → ℝ | ∀ i, 0 < x i} (fun x => ∏ i ∈ s, x i ^ a i) := by
  have hset : {x : ι → ℝ | ∀ i, 0 < x i} = Set.pi univ fun _ => Ioi (0 : ℝ) := by
    ext x; simp
  have hcv : Convex ℝ {x : ι → ℝ | ∀ i, 0 < x i} := by
    rw [hset]; exact convex_pi fun _ _ => convex_Ioi 0
  refine ⟨hcv, ?_⟩
  intro x hx y hy t u ht hu htu
  have hmem := hcv hx hy ht hu htu
  have hmix : ∀ i, 0 < (t • x + u • y) i := hmem
  set g : (ι → ℝ) → ℝ := fun z => ∑ i ∈ s, a i * Real.log (z i) with hg
  have hprod : ∀ z : ι → ℝ, (∀ i, 0 < z i) → ∏ i ∈ s, z i ^ a i = Real.exp (g z) := by
    intro z hz
    rw [hg, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos (hz i), mul_comm]
  have hlog : g (t • x + u • y) ≤ t * g x + u * g y := by
    rw [hg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (hx i) (hy i) ht hu htu
    have := mul_le_mul_of_nonpos_left h (ha i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    nlinarith
  beta_reduce
  rw [hprod _ hmix, hprod _ hx, hprod _ hy]
  calc Real.exp (g (t • x + u • y)) ≤ Real.exp (t * g x + u * g y) := Real.exp_le_exp.2 hlog
    _ ≤ t • Real.exp (g x) + u • Real.exp (g y) := by
      simpa using convexOn_exp.2 (mem_univ (g x)) (mem_univ (g y)) ht hu htu

/-- **Convexity of `x ^ a * y ^ b` for `a, b ≤ 0`** on `(0, ∞)²`. -/
theorem convexOn_rpow_mul_rpow {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    ConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b) := by
  have h := convexOn_prod_rpow_pi (Finset.univ : Finset (Fin 2)) ![a, b]
    (fun i => by fin_cases i <;> simpa)
  let L : ℝ × ℝ →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi fun i => if i = 0 then LinearMap.fst ℝ ℝ ℝ else LinearMap.snd ℝ ℝ ℝ
  have hL : ∀ p : ℝ × ℝ, L p = ![p.1, p.2] := by
    intro p; ext i; fin_cases i <;> simp [L]
  have hc := h.comp_linearMap L
  refine (hc.subset ?_ ((convex_Ioi 0).prod (convex_Ioi 0))).congr ?_
  · rintro ⟨x, y⟩ ⟨hx, hy⟩ i
    rw [hL]
    fin_cases i <;> simpa using ‹_›
  · intro p _
    simp [hL, Fin.prod_univ_two]

end AnalysisBase.Convex
