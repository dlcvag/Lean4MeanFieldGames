/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StaticViscosityTest
import PDEBase.HamiltonJacobi.StaticViscousRateCore

/-!
# The rate `√ε` of the vanishing viscosity limit for the static equation (Theorem 1.42)

Packet `TRAN-STATIC-VISCOUS`, item B, third file.  Theorem 1.42 of H. V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`Rate of convergence for static problem`,
`chapter1-HJ.tex`, lines 2113 to 2135, proof lines 2143 to 2226, Remark 1.43 at 2228 to 2240).

## Statement (`static_viscous_rate`)

Let `ε > 0`, let `H` be `L`-Lipschitz in `x` and in `p` on `ℝⁿ × B(0, G + 1)`, let
`w ∈ C²(ℝⁿ)` be bounded with `‖Dw‖ ≤ G` and `w + H(x, Dw) = ε Δw` everywhere, and let `u` be a
bounded continuous static viscosity solution of `u + H(x, Du) = 0` in `ℝⁿ` (the library's
`IsStaticViscositySolution`).  Then `|w - u| ≤ (n + L (G + 1)) √ε` on `ℝⁿ`.

## Route and closing of the formal points

* One direction is `static_rate_penalized` (the doubled function, its maximum, the classical
  second-order test, the viscosity supersolution test) followed by `δ → 0` and `α = √ε`
  (`static_rate_one_sided`).
* The other direction is the same argument applied to `-w`, `-u` and `H̃(x, p) = -H(x, -p)`; the
  subsolution property of `u` becomes the supersolution test of `-u` (the book: "by repeating the
  above").
* The maximum of the penalized function exists (the book: "we can assume"): the penalization
  `δ (μ(x) + μ(y))` makes it tend to `-∞`.
* `Δμ ≤ n` instead of the printed `Δμ ≤ 1`, and the bound of `|x_δ - y_δ|` through Remark 1.43, so
  that a Lipschitz bound for `u` is not needed: `u` only has to be continuous and bounded.
* `ε ∈ (0, 1)` of the book is not needed; `ε > 0` suffices.
-/

open InnerProductSpace Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

section Rate

variable {n : ℕ}

/-- The one-sided rate: `w - v ≤ (n + L (G + 1)) √ε` (`δ → 0` and `α = √ε` in
`static_rate_penalized`).  Source: `chapter1-HJ.tex`, lines 2205 to 2222. -/
theorem static_rate_one_sided {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε L G Cw Cv : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hHx : ∀ x y p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ G + 1 → |H x p - H y p| ≤ L * ‖x - y‖)
    (hHp : ∀ x p q : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ G + 1 → ‖q‖ ≤ G + 1 →
      |H x p - H x q| ≤ L * ‖p - q‖)
    {w v : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 2 w) (hwb : ∀ x, |w x| ≤ Cw)
    (hwg : ∀ x, ‖gradient w x‖ ≤ G)
    (hweq : ∀ x, w x + H x (gradient w x) ≤
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1))
    (hv : Continuous v) (hvb : ∀ y, |v y| ≤ Cv)
    (hvtest : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ → ∀ y,
      IsLocalMin (fun z => v z - φ z) y → 0 ≤ v y + H y (gradient φ y)) :
    ∀ x, w x - v x ≤ (n + L * (G + 1)) * Real.sqrt ε := by
  intro x
  have hα : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have h3 : ε / Real.sqrt ε = Real.sqrt ε := by
    rw [div_eq_iff hα.ne']
    exact (Real.mul_self_sqrt hε.le).symm
  have h4 : ε * n * (1 / Real.sqrt ε) = n * Real.sqrt ε := by
    have : ε * n * (1 / Real.sqrt ε) = n * (ε / Real.sqrt ε) := by ring
    rw [this, h3]
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ε * n + 2 * L + 2 * rateMu x := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    have := rateMu_nonneg x
    rw [hK]
    positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (1 / 2) (e / (K + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact lt_min (by norm_num) (by positivity)
  have hδ2 : δ ≤ 1 / 2 := by rw [hδdef]; exact min_le_left _ _
  have hδe : δ * K ≤ e := by
    have h1 : δ ≤ e / (K + 1) := by rw [hδdef]; exact min_le_right _ _
    calc δ * K ≤ e / (K + 1) * K := mul_le_mul_of_nonneg_right h1 hK0
      _ ≤ e := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  have key := static_rate_penalized hε hα hδ0 hδ2 hL hHx hHp hw hwb hwg hweq hv hvb hvtest x
  rw [hK] at hδe
  nlinarith

/-- **Theorem 1.42 of Tran's book** (rate `√ε` of the vanishing viscosity limit for the static
problem, by the doubling of variables).
Source: `chapter1-HJ.tex`, `Rate of convergence for static problem`, lines 2113 to 2135, proof
lines 2143 to 2226, Remark 1.43 at lines 2228 to 2240.

Let `ε > 0`; `H` is `L`-Lipschitz in `x` and in `p` for `‖p‖ ≤ G + 1`; `w ∈ C²(ℝⁿ)` is bounded with
`‖Dw‖ ≤ G` and solves `w + H(x, Dw) = ε Δw` pointwise; `u` is bounded and continuous and a static
viscosity solution of `u + H(x, Du) = 0` on `ℝⁿ` (`IsStaticViscositySolution`).  Then
`|w - u| ≤ (n + L (G + 1)) √ε`.

Differences from the book: the viscous solution and the gradient bound are hypotheses (the book
uses `u^ε` of `Lec10Svarepsilon`, with the coercivity `Lec7-coercivity of H`, whose gradient bound
is the exercise before Corollary 1.28); `H` is Lipschitz on `ℝⁿ × B(0, G + 1)` only; no
`BUC`/coercivity; the constant is explicit; `u` is not assumed Lipschitz; `ε ∈ (0, 1)` is not
needed. -/
theorem static_viscous_rate {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ε L G : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hHx : ∀ x y p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ G + 1 → |H x p - H y p| ≤ L * ‖x - y‖)
    (hHp : ∀ x p q : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ G + 1 → ‖q‖ ≤ G + 1 →
      |H x p - H x q| ≤ L * ‖p - q‖)
    {w u : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 2 w) (hwb : ∃ C, ∀ x, |w x| ≤ C)
    (hwg : ∀ x, ‖gradient w x‖ ≤ G)
    (hweq : ∀ x, w x + H x (gradient w x) -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = 0)
    (hu : Continuous u) (hub : ∃ C, ∀ x, |u x| ≤ C)
    (hsol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) :
    ∀ x, |w x - u x| ≤ (n + L * (G + 1)) * Real.sqrt ε := by
  obtain ⟨Cw, hCw⟩ := hwb
  obtain ⟨Cu, hCu⟩ := hub
  have hsub := (isStaticViscositySubsolution_iff_contDiff isOpen_univ hu.continuousOn).mp hsol.1
  have hsup := (isStaticViscositySupersolution_iff_contDiff isOpen_univ hu.continuousOn).mp hsol.2
  -- the upper bound `w - u ≤ C √ε`
  have hup := static_rate_one_sided hε hL hHx hHp hw hCw hwg (fun x => by linarith [hweq x])
    hu hCu (fun φ hφ y hmin => by simpa using hsup φ hφ y (mem_univ y) hmin)
  -- the lower bound, by the reflection `w ↦ -w`, `u ↦ -u`, `H̃(x, p) = -H(x, -p)`
  have hdown := static_rate_one_sided (H := fun x p => -H x (-p)) (w := fun x => -w x)
    (v := fun x => -u x) hε hL
    (fun x y p hp => by
      have := hHx x y (-p) (by simpa using hp)
      rw [show -H x (-p) - -H y (-p) = -(H x (-p) - H y (-p)) by ring, abs_neg]
      exact this)
    (fun x p q hp hq => by
      have := hHp x (-q) (-p) (by simpa using hq) (by simpa using hp)
      rw [show -H x (-p) - -H x (-q) = H x (-q) - H x (-p) by ring]
      rw [show (-q) - (-p) = p - q by abel] at this
      exact this)
    hw.neg (fun x => by rw [abs_neg]; exact hCw x)
    (fun x => by rw [gradient_neg_fun, norm_neg]; exact hwg x)
    (fun x => by
      rw [gradient_neg_fun, neg_neg]
      simp only [fderiv_fderiv_neg_fun, Finset.sum_neg_distrib, mul_neg]
      linarith [hweq x])
    hu.neg (fun x => by rw [abs_neg]; exact hCu x)
    (fun φ hφ y hmin => by
      have hφ' : ContDiff ℝ 1 (fun z => -φ z) := hφ.neg
      have hmax : IsLocalMax (fun z => u z - (fun z => -φ z) z) y := by
        filter_upwards [hmin] with z hz
        beta_reduce at hz ⊢
        linarith
      have h := hsub (fun z => -φ z) hφ' y (mem_univ y) hmax
      rw [gradient_neg_fun] at h
      beta_reduce at h ⊢
      linarith)
  intro x
  have h1 := hup x
  have h2 := hdown x
  rw [abs_le]
  constructor <;> linarith

end Rate

end PDEBase.HamiltonJacobi

end
