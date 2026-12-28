/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.EuclideanLaplacian
import PDEBase.Elliptic.WeakMaximumPrinciple

/-!
# Classical weak maximum principle and Dirichlet uniqueness for harmonic functions

This file establishes the classical weak maximum principle and uniqueness for the classical
Dirichlet problem for harmonic functions on a nonempty bounded open subset `U ⊆ ℝⁿ` (`n > 0`),
following A. Friedman, *Foundations of Modern Analysis* (Dover, 1982), §4.9, Theorems 4.9.2 and
4.9.1 (printed p. 156, with standing definitions on p. 155).

Harmonicity on `U` is expressed via Mathlib's `InnerProductSpace.HarmonicOnNhd`. The weak maximum
principle is deduced from `PDEBase.Elliptic.weak_maximum_principle` after identifying Mathlib's
Laplacian `Δ u` on `EuclideanSpace ℝ (Fin n)` with the trace of the second Fréchet derivative
along the standard orthonormal basis. Uniqueness for the Dirichlet problem then follows directly
by applying `harmonic_weak_maximum_principle` to `u₁ - u₂` and `u₂ - u₁`.

## Main declarations

* `PDEBase.Elliptic.harmonic_weak_maximum_principle`: Friedman §4.9, Theorem 4.9.2, p. 156
  (`Harmonic-Weak-Maximum-Principle`).
* `PDEBase.Elliptic.harmonic_dirichlet_uniqueness`: Friedman §4.9, Theorem 4.9.1, p. 156
  (`Harmonic-Dirichlet-Uniqueness`).
-/

open Set Filter Topology InnerProductSpace Laplacian
open scoped BigOperators

namespace PDEBase.Elliptic

/-- **Weak maximum principle for harmonic functions**
(`Harmonic-Weak-Maximum-Principle`, A. Friedman, *Foundations of Modern Analysis*, §4.9,
Theorem 4.9.2, printed p. 156; standing definitions on printed p. 155).
Let `U ⊆ ℝⁿ` (`n > 0`) be a bounded nonempty open set, and let `u : ℝⁿ → ℝ` be harmonic on `U`
(`HarmonicOnNhd u U`) and continuous on `closure U`. Then `u` attains its maximum over `closure U`
at a point of `frontier U`, and `sSup (u '' closure U) = sSup (u '' frontier U)`.

Comparison with the source's wording:
* Friedman states §4.9 on a bounded domain `Ω ⊂ ℝⁿ` (`n ≥ 1` in the coordinate Laplacian and proof
  on pp. 155–156). Positive dimension `0 < n` and `U.Nonempty` are made explicit (for `n = 0` with
  `U = univ`, `frontier U = ∅` and both conclusions fail for `u = 1`; for `U = ∅`, boundary
  attainment fails and `sSup` evaluates to the default `0`), while connectedness of `Ω` is omitted
  because the statement and proof hold for every nonempty bounded open set.
* Harmonicity in `U` is written with Mathlib's `HarmonicOnNhd u U`
  (`∀ x ∈ U, ContDiffAt ℝ 2 u x ∧ Δ u =ᶠ[𝓝 x] 0`). Because `U` is open, this is equivalent to
  `u ∈ C²(U)` with `∑ᵢ ∂²u/∂xᵢ² = 0` throughout `U`, and depends only on the values of `u` on `U`
  (while `ContinuousOn u (closure U)` depends only on `closure U`), so typing `u` globally on `ℝⁿ`
  adds no hypothesis outside `closure U`.
* Friedman's equality `max_{Ω̄} u = max_{∂Ω} u` is expressed as the conjunction of boundary
  maximum attainment `∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y` and the real supremum identity
  `sSup (u '' closure U) = sSup (u '' frontier U)`, which are genuine maxima by compactness and
  nonemptiness of `closure U` and `frontier U`. -/
theorem harmonic_weak_maximum_principle {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HarmonicOnNhd u U)
    (huc : ContinuousOn u (closure U)) :
    (∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y) ∧
      sSup (u '' closure U) = sSup (u '' frontier U) := by
  have hwmp :=
    (weak_maximum_principle hn hU hUb hUne (a := fun _ i j => if i = j then (1 : ℝ) else 0)
      (b := fun _ _ => (0 : ℝ)) (θ := 1) one_pos (fun _ _ => continuousOn_const)
      (fun _ => continuousOn_const) ⟨1, fun _ _ i j => by split_ifs <;> norm_num⟩
      ⟨0, fun _ _ _ => by norm_num⟩ (fun _ _ i j => by simp [eq_comm])
      (fun _ _ ξ => by simp [sq]) hu.contDiffOn huc).1
  refine hwmp fun x hx => ?_
  have hlap : Δ u x = 0 := (hu x hx).2.self_of_nhds
  rw [laplacian_eq_sum_fderiv_euclidean] at hlap
  simp [hlap]

/-- **Uniqueness for the classical harmonic Dirichlet problem**
(`Harmonic-Dirichlet-Uniqueness`, A. Friedman, *Foundations of Modern Analysis*, §4.9,
Theorem 4.9.1, printed p. 156; standing definitions on printed pp. 155–156).
Let `U ⊆ ℝⁿ` (`n > 0`) be a bounded nonempty open set. If `u₁, u₂ : ℝⁿ → ℝ` are harmonic on `U`,
continuous on `closure U`, and agree on `frontier U`, then `u₁` and `u₂` agree throughout
`closure U`.

Comparison with the source's wording:
* As in `harmonic_weak_maximum_principle`, positive dimension `0 < n` and `U.Nonempty` are made
  explicit (`0 < n` prevents the `n = 0`, `U = univ` counterexample where `frontier U = ∅` and
  distinct constants vacuously agree on `frontier U`, while `U.Nonempty` reflects §4.9's standing
  domain hypothesis and ensures `frontier U` is nonempty), connectedness is not assumed, and
  harmonicity in the open set `U` is written with Mathlib's `HarmonicOnNhd`.
* Friedman formulates the Dirichlet problem (4.9.1)–(4.9.2) for a given continuous function `f` on
  `∂Ω` and states that it has at most one solution in `C²(Ω) ∩ C(Ω̄)`. Equating `u₁ = u₂` directly
  on `frontier U` is equivalent: if `u₁ = f = u₂` on `frontier U` then `u₁ = u₂` on `frontier U`,
  and conversely when `u₁ = u₂` on `frontier U` with `ContinuousOn u₁ (closure U)`, `f := u₁` is
  continuous on `frontier U ⊆ closure U` and serves as their common continuous boundary datum. -/
theorem harmonic_dirichlet_uniqueness {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : HarmonicOnNhd u₁ U) (hu₂ : HarmonicOnNhd u₂ U)
    (hu₁c : ContinuousOn u₁ (closure U)) (hu₂c : ContinuousOn u₂ (closure U))
    (hbd : ∀ x ∈ frontier U, u₁ x = u₂ x) :
    ∀ x ∈ closure U, u₁ x = u₂ x := by
  obtain ⟨y₁, hy₁, hmax₁⟩ :=
    (harmonic_weak_maximum_principle hn hU hUb hUne (hu₁.sub hu₂) (hu₁c.sub hu₂c)).1
  obtain ⟨y₂, hy₂, hmax₂⟩ :=
    (harmonic_weak_maximum_principle hn hU hUb hUne (hu₂.sub hu₁) (hu₂c.sub hu₁c)).1
  intro x hx
  have h₁ : u₁ x - u₂ x ≤ 0 := by
    have hle := hmax₁ x hx
    simp only [Pi.sub_apply, hbd y₁ hy₁, sub_self] at hle
    exact hle
  have h₂ : u₂ x - u₁ x ≤ 0 := by
    have hle := hmax₂ x hx
    simp only [Pi.sub_apply, hbd y₂ hy₂, sub_self] at hle
    exact hle
  linarith

end PDEBase.Elliptic
