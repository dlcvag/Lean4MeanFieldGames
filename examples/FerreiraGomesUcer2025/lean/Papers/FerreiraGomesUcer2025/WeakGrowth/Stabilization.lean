/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.WeakGrowth.Kernel
import Papers.FerreiraGomesUcer2025.WeakGrowth.Minimizer

/-! # Stabilization of the regularized Hamiltonian

Remark `observation` of Ferreira, Gomes and Üçer (paper, lines 1923–1941): since `α > 1`, the
subdifferential of the kernel `K(q) = |q| + |q|^α` at `0` is the closed unit ball. If
`|D_pH(x,p,m)| < M` and `ε < ε₀(M)`, then `D_pH(x,p,m) ∈ (1/ε) ∂K(0)`, so `q = 0` satisfies the
optimality inclusion `D_pH(x,p−q,m) ∈ (1/ε) ∂K(q)`; by uniqueness of the minimizer,
`q^ε(x,p,m) = 0`, and therefore `H^ε(x,p,m) = H(x,p,m)` and `D_pH^ε(x,p,m) = D_pH(x,p,m)`.

The paper's argument goes through the optimality inclusion (eq:inf-conv.diff-relation1). Here
the sufficiency half of that inclusion is proved directly where it is used: the supporting
hyperplane of `H(x,·,m)` at `p` (`rmk:cxty`) and the subgradient inequality of `K` at `0`
(`isSubgradient_kernel_zero`) add up to `H(x,p,m) ≤ H(x,p−q,m) + K(q)/ε` for every `q`
(`isMinimizer_zero_of_supporting`), and uniqueness (`eq_minimizer_of_isMinimizer`) gives
`q^ε = 0`.

## Norms

The kernel uses the Euclidean norm, whereas `‖·‖` on `Point d` is the supremum norm, in which
the weak-growth assumption bounds `D_pH`. With `|g| ≤ √d ‖g‖`, the threshold is
`ε₀(M) = 1/(√d M + 1)` (`stabilizationThreshold`), which depends only on `M` and `d`. The `+1`
keeps it positive and finite at `M = 0`; any `ε < ε₀` then has `ε √d M ≤ 1`. The paper's strict
inequality `|D_pH| < M` is weakened here to `‖D_pH‖ ≤ M`.

## The flux

The regularized flux `D_pH^ε` is defined in the packet `FGU-WG-REGULARITY` as
`D_pH(x, p − q^ε(x,p,m), m)` (roadmap, item 3). This file proves the identity that statement
needs, `D_pH(x, p − q^ε, m) = D_pH(x, p, m)` at a stabilized point, and the inclusion
`ε D_pH(x, p − q^ε, m) ∈ ∂K(q^ε)` there, without referring to `D_pH^ε` itself.

## Main declarations

* `stabilizationThreshold d M`: the threshold `ε₀(M) = 1/(√d M + 1)`.
* `isMinimizer_zero_of_supporting`: `0` minimizes the infimand when `ε|g| ≤ 1` for a
  supporting slope `g` of `h(·,m)` at `p`.
* `minimizer_eq_zero_of_supporting`, `ratInfConv_eq_self_of_supporting`: on a good slice,
  `q^ε = 0` and the regularized value is `h(p,m)`.
* `ae_regMinimizer_eq_zero`: for a.e. `x`, whenever `‖D_pH(x,p,m)‖ ≤ M` and
  `0 < ε < ε₀(M)`: `q^ε(x,p,m) = 0`, `H^ε(x,p,m) = H(x,p,m)` and
  `D_pH(x, p − q^ε(x,p,m), m) = D_pH(x,p,m)` (remark `observation`).
* `ae_isSubgradient_kernel_regMinimizer`: at such points, the optimality inclusion
  `ε D_pH(x, p − q^ε, m) ∈ ∂K(q^ε)` of (eq:inf-conv.diff-relation1).
-/

open Filter Set Topology

open StationaryMFGChallenge StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.WeakGrowth

variable {d : ℕ}

/-! ## The threshold -/

/-- The stabilization threshold `ε₀(M) = 1/(√d M + 1)` of remark `observation` (paper,
line 1931). It depends only on the bound `M` on the momentum derivative and the dimension. -/
noncomputable def stabilizationThreshold (d : ℕ) (M : ℝ) : ℝ := (√(d : ℝ) * M + 1)⁻¹

/-- The threshold is positive for `M ≥ 0`. -/
theorem stabilizationThreshold_pos {M : ℝ} (hM : 0 ≤ M) : 0 < stabilizationThreshold d M := by
  unfold stabilizationThreshold
  have : 0 ≤ √(d : ℝ) * M := mul_nonneg (Real.sqrt_nonneg _) hM
  positivity

/-- Below the threshold, `ε |g| ≤ 1` for every `g` with `‖g‖ ≤ M`: the inclusion
`g ∈ (1/ε) ∂K(0)` of remark `observation` (paper, lines 1931–1934). -/
theorem mul_euclNorm_le_one {M ε : ℝ} (hε : 0 < ε) (hεM : ε < stabilizationThreshold d M)
    {g : Point d} (hg : ‖g‖ ≤ M) : ε * euclNorm g ≤ 1 := by
  have hM : 0 ≤ M := (norm_nonneg g).trans hg
  have hs : 0 ≤ √(d : ℝ) * M := mul_nonneg (Real.sqrt_nonneg _) hM
  have hpos : 0 < √(d : ℝ) * M + 1 := by linarith
  have h1 : ε * (√(d : ℝ) * M + 1) < 1 := by
    have := mul_lt_mul_of_pos_right hεM hpos
    rwa [stabilizationThreshold, inv_mul_cancel₀ hpos.ne'] at this
  have h2 : euclNorm g ≤ √(d : ℝ) * M :=
    (euclNorm_le_sqrt_mul_norm g).trans
      (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _))
  have h3 : ε * euclNorm g ≤ ε * (√(d : ℝ) * M) := mul_le_mul_of_nonneg_left h2 hε.le
  nlinarith

/-- Below the threshold, `ε g` is a subgradient of the kernel at `0` for every `g` with
`‖g‖ ≤ M`, since `∂K(0)` is the closed Euclidean unit ball (paper, lines 1925 and 1931–1934). -/
theorem isSubgradient_kernel_zero_smul {α M ε : ℝ} (hα : α ≠ 0) (hε : 0 < ε)
    (hεM : ε < stabilizationThreshold d M) {g : Point d} (hg : ‖g‖ ≤ M) :
    IsSubgradient (kernel α) (ε • g) 0 := by
  apply isSubgradient_kernel_zero hα
  rw [euclNorm_smul, abs_of_pos hε]
  exact mul_euclNorm_le_one hε hεM hg

/-! ## One slice -/

section Slice

variable {h : Point d → ℝ → ℝ} {C α β ε : ℝ}

/-- The infimand at `q = 0` is the unregularized value `h(p, m)`. -/
theorem objective_zero (hα : α ≠ 0) (p : Point d) (m : ℝ) :
    objective h α ε p m 0 = h p m := by
  simp [objective, kernel_zero hα]

/-- `0` minimizes the infimand `q ↦ h(p−q,m) + K(q)/ε` when `h(·,m)` has a supporting slope
`g` at `p` with `ε |g| ≤ 1` (paper, lines 1931–1938): the supporting hyperplane gives
`h(p−q,m) ≥ h(p,m) − g·q`, and `εg ∈ ∂K(0)` gives `K(q)/ε ≥ g·q`. -/
theorem isMinimizer_zero_of_supporting (hα : α ≠ 0) (hε : 0 < ε) {p g : Point d} {m : ℝ}
    (hsupp : ∀ q, h p m + g ⬝ᵥ (q - p) ≤ h q m) (hg : ε * euclNorm g ≤ 1) :
    IsMinimizer h α ε p m 0 := by
  intro q
  rw [objective_zero hα]
  have hsub : IsSubgradient (kernel α) (ε • g) 0 := by
    apply isSubgradient_kernel_zero hα
    rwa [euclNorm_smul, abs_of_pos hε]
  have hK := hsub q
  rw [kernel_zero hα, sub_zero, smul_dotProduct, smul_eq_mul, zero_add] at hK
  have hK' : g ⬝ᵥ q ≤ kernel α q / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hH := hsupp (p - q)
  rw [show p - q - p = -q by abel, dotProduct_neg] at hH
  unfold objective
  linarith

/-- Stabilization of the minimizer on a good slice: if `h(·,m)` has a supporting slope `g` at
`p` with `ε |g| ≤ 1`, then `q^ε(p, m) = 0` (paper, line 1938, by uniqueness). -/
theorem minimizer_eq_zero_of_supporting (hh : SliceHyp h C α β) (hε : 0 < ε) {p g : Point d}
    {m : ℝ} (hm : 0 < m) (hsupp : ∀ q, h p m + g ⬝ᵥ (q - p) ≤ h q m)
    (hg : ε * euclNorm g ≤ 1) : minimizer h α ε p m = 0 :=
  (eq_minimizer_of_isMinimizer hh hε hm
    (isMinimizer_zero_of_supporting (by linarith [hh.hα]) hε hsupp hg)).symm

/-- Stabilization of the value on a good slice: under the hypotheses of
`minimizer_eq_zero_of_supporting`, the regularized value is `h(p, m)` (paper, line 1939). -/
theorem ratInfConv_eq_self_of_supporting (hh : SliceHyp h C α β) (hε : 0 < ε) {p g : Point d}
    {m : ℝ} (hm : 0 < m) (hsupp : ∀ q, h p m + g ⬝ᵥ (q - p) ≤ h q m)
    (hg : ε * euclNorm g ≤ 1) : ratInfConv h α ε p m = h p m := by
  rw [(ratInfConv_eq hh hε hm p).1, minimizer_eq_zero_of_supporting hh hε hm hsupp hg,
    objective_zero (by linarith [hh.hα])]

end Slice

/-! ## Almost every `x` -/

section AE

variable {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}

/-- Remark `observation` (paper, lines 1923–1941): for a.e. `x`, whenever
`‖D_pH(x,p,m)‖ ≤ M` and `0 < ε < ε₀(M) = 1/(√d M + 1)`, the minimizer vanishes,
`q^ε(x,p,m) = 0`, the regularized Hamiltonian is the original one, `H^ε(x,p,m) = H(x,p,m)`,
and the flux at the shifted momentum is the original one,
`D_pH(x, p − q^ε(x,p,m), m) = D_pH(x,p,m)`; the last is the paper's `D_pH^ε = D_pH`, with
`D_pH^ε(x,p,m) = D_pH(x, p − q^ε(x,p,m), m)` as the packet `FGU-WG-REGULARITY` defines it. -/
theorem ae_regMinimizer_eq_zero (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂Periodic.cubeMeasure d, ∀ M ε : ℝ, ∀ p m, 0 < m → 0 < ε →
      ε < stabilizationThreshold d M → ‖DpH x p m‖ ≤ M →
        regMinimizer H hweak.α ε x p m = 0 ∧
          regHamiltonian H hweak.α ε x p m = H x p m ∧
          DpH x (p - regMinimizer H hweak.α ε x p m) m = DpH x p m := by
  filter_upwards [ae_sliceHyp hmon hweak, SimplePower.hamiltonian_supporting hmon]
    with x hx hsupp
  intro M ε p m hm hε hεM hg
  have hle := mul_euclNorm_le_one hε hεM hg
  have hsupp' : ∀ q, H x p m + DpH x p m ⬝ᵥ (q - p) ≤ H x q m := fun q => hsupp p q m hm
  have hq : regMinimizer H hweak.α ε x p m = 0 :=
    minimizer_eq_zero_of_supporting hx hε hm hsupp' hle
  refine ⟨hq, ratInfConv_eq_self_of_supporting hx hε hm hsupp' hle, ?_⟩
  rw [hq, sub_zero]

/-- The optimality inclusion of (eq:inf-conv.diff-relation1) at a stabilized point: for a.e.
`x`, whenever `‖D_pH(x,p,m)‖ ≤ M` and `0 < ε < ε₀(M)`,
`ε D_pH(x, p − q^ε(x,p,m), m) ∈ ∂K(q^ε(x,p,m))` (paper, lines 1931–1938). -/
theorem ae_isSubgradient_kernel_regMinimizer (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂Periodic.cubeMeasure d, ∀ M ε : ℝ, ∀ p m, 0 < m → 0 < ε →
      ε < stabilizationThreshold d M → ‖DpH x p m‖ ≤ M →
        IsSubgradient (kernel hweak.α) (ε • DpH x (p - regMinimizer H hweak.α ε x p m) m)
          (regMinimizer H hweak.α ε x p m) := by
  filter_upwards [ae_regMinimizer_eq_zero hmon hweak] with x hx
  intro M ε p m hm hε hεM hg
  obtain ⟨hq, -, hD⟩ := hx M ε p m hm hε hεM hg
  rw [hD, hq]
  exact isSubgradient_kernel_zero_smul (by linarith [hweak.hα]) hε hεM hg

/-- Remark `observation` with one threshold for a family of points: for a.e. `x`, if the
momentum derivative is bounded by `M` on a set `S` of momenta and densities, then for every
`0 < ε < ε₀(M)` the regularized Hamiltonian equals `H` on `S`. -/
theorem ae_regHamiltonian_eqOn (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂Periodic.cubeMeasure d, ∀ (M ε : ℝ) (S : Set (Point d × ℝ)),
      (∀ pm ∈ S, 0 < pm.2 ∧ ‖DpH x pm.1 pm.2‖ ≤ M) → 0 < ε →
        ε < stabilizationThreshold d M →
          EqOn (fun pm : Point d × ℝ => regHamiltonian H hweak.α ε x pm.1 pm.2)
            (fun pm => H x pm.1 pm.2) S := by
  filter_upwards [ae_regMinimizer_eq_zero hmon hweak] with x hx
  intro M ε S hS hε hεM pm hpm
  exact (hx M ε pm.1 pm.2 (hS pm hpm).1 hε hεM (hS pm hpm).2).2.1

end AE

end Papers.FerreiraGomesUcer2025.WeakGrowth
