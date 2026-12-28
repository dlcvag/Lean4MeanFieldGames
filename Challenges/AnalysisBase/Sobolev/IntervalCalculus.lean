/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Sobolev Calculus on Bounded Intervals

Target statements for `AnalysisBase.Sobolev.IntervalCalculus`:

* `AnalysisBase.Sobolev.interval_sobolev_product_rule`
* `AnalysisBase.Sobolev.interval_sobolev_chain_rule`
* `AnalysisBase.Sobolev.interval_sobolev_zero_boundary`
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev

/-- **Corollary 8.10 (Brezis, p. 215)** on a bounded interval `(a, b)`: for `1 ≤ p ≤ ∞` and
`u, v ∈ W^{1,p}(a, b)` with weak derivatives `g, h`, the product `u v` belongs to `W^{1,p}(a, b)`
with weak derivative `g v + u h`, and for any continuous representatives `u_tilde, v_tilde` on
`[a, b]`, the integration by parts formula
`∫_y^x g v = u_tilde(x) v_tilde(x) - u_tilde(y) v_tilde(y) - ∫_y^x u h` holds for all
`x, y ∈ [a, b]`. -/
theorem interval_sobolev_product_rule {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g v h : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x)
    (hv : MemLp v p (volume.restrict (Set.Ioo a b)))
    (hh : MemLp h p (volume.restrict (Set.Ioo a b)))
    (hv_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, v x * deriv φ x = -∫ x in a..b, h x * φ x) :
    MemLp (fun x => u x * v x) p (volume.restrict (Set.Ioo a b)) ∧
    MemLp (fun x => g x * v x + u x * h x) p (volume.restrict (Set.Ioo a b)) ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, (u x * v x) * deriv φ x =
        -∫ x in a..b, (g x * v x + u x * h x) * φ x) ∧
    (∀ u_tilde v_tilde : ℝ → ℝ,
      ContinuousOn u_tilde (Set.Icc a b) →
      u =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde →
      ContinuousOn v_tilde (Set.Icc a b) →
      v =ᵐ[volume.restrict (Set.Ioo a b)] v_tilde →
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        ∫ t in y..x, g t * v t =
          u_tilde x * v_tilde x - u_tilde y * v_tilde y - ∫ t in y..x, u t * h t) := by
  sorry

/-- **Corollary 8.11 (Brezis, p. 215)** on a bounded interval `(a, b)`: for `1 ≤ p ≤ ∞`,
`u ∈ W^{1,p}(a, b)` with weak derivative `g`, and `G ∈ C¹(ℝ)`, the composition `G ∘ u` belongs to
`W^{1,p}(a, b)` with weak derivative `(G' ∘ u) g`. -/
theorem interval_sobolev_chain_rule {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g G : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x)
    (hG : ContDiff ℝ 1 G) :
    MemLp (fun x => G (u x)) p (volume.restrict (Set.Ioo a b)) ∧
    MemLp (fun x => deriv G (u x) * g x) p (volume.restrict (Set.Ioo a b)) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, G (u x) * deriv φ x =
        -∫ x in a..b, (deriv G (u x) * g x) * φ x := by
  sorry

/-- **Theorem 8.12 (Brezis, p. 217)** on a bounded interval `(a, b)`: for `1 ≤ p < ∞` and any
`u ∈ W^{1,p}(a, b)` with weak derivative `g` and continuous representative `u_tilde` on `[a, b]`,
`u_tilde(a) = 0 ∧ u_tilde(b) = 0` holds if and only if `(u, g)` is the `W^{1,p}(a, b)` limit of a
sequence of `C¹` functions with compact support in `(a, b)`. -/
theorem interval_sobolev_zero_boundary {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {u g u_tilde : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x)
    (hu_cont : ContinuousOn u_tilde (Set.Icc a b))
    (hu_ae : u =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde) :
    (u_tilde a = 0 ∧ u_tilde b = 0) ↔
      ∃ φ : ℕ → ℝ → ℝ,
        (∀ n, ContDiff ℝ 1 (φ n)) ∧
        (∀ n, HasCompactSupport (φ n)) ∧
        (∀ n, tsupport (φ n) ⊆ Set.Ioo a b) ∧
        Tendsto (fun n => eLpNorm (fun x => φ n x - u x) p (volume.restrict (Set.Ioo a b)))
          atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => deriv (φ n) x - g x) p (volume.restrict (Set.Ioo a b)))
          atTop (𝓝 0) := by
  sorry

end AnalysisBase.Sobolev
