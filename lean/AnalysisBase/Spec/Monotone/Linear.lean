/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: monotone linear operators, resolvents and Yosida approximations

Definitions only. This file is part of the trusted specification layer. Operators are unbounded
linear operators `A : H →ₗ.[ℝ] H` (`LinearPMap`) on a real inner product space `H`, following
Brezis 2011, Section 7.1, pp. 181–182.

## Main definitions

* `AnalysisBase.Monotone.IsMonotoneLinear`: `0 ≤ ⟪A v, v⟫` on `D(A)`.
* `AnalysisBase.Monotone.IsMaximalMonotoneLinear`: monotone, with `I + A` onto `H`.
* `AnalysisBase.Monotone.monotoneResolvent`: `J_λ = (I + λ A)⁻¹`, with the junk value `0` outside
  its domain of definition.
* `AnalysisBase.Monotone.yosidaApprox`: `A_λ = λ⁻¹ (I - J_λ)`.
-/

open Filter Set Topology
open scoped RealInnerProductSpace NNReal

namespace AnalysisBase.Monotone

/-- An unbounded linear operator `A : H →ₗ.[ℝ] H` on a real inner product space `H` is *monotone*
(or *accretive*) if `0 ≤ ⟪A v, v⟫` for every `v ∈ D(A)`.

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §7.1,
Definition, printed p. 181. -/
def IsMonotoneLinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) : Prop :=
  ∀ v : A.domain, 0 ≤ ⟪A v, (v : H)⟫

/-- An unbounded linear operator `A : H →ₗ.[ℝ] H` on a real inner product space `H` is *maximal
monotone* if it is monotone and `I + A` is surjective from `D(A)` onto `H`, i.e., for every
`f ∈ H` there exists `u ∈ D(A)` such that `u + A u = f`.

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §7.1,
Definition, printed p. 181. -/
def IsMaximalMonotoneLinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) : Prop :=
  IsMonotoneLinear A ∧ ∀ f : H, ∃ u : A.domain, (u : H) + A u = f

/-- The *resolvent* `J_λ = (I + λ A)⁻¹` of an unbounded linear operator `A : H →ₗ.[ℝ] H` on a real
inner product space `H` for `λ : ℝ`, bundled as a continuous linear operator `H →L[ℝ] H`.

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §7.1,
Definition, printed p. 182. When `0 < lam` and `I + lam • A` admits a continuous linear two-sided
inverse `J : H →L[ℝ] H` (which holds whenever `H` is complete and `A` is maximal monotone by
Proposition 7.1(c), and uniquely determines `J`), `monotoneResolvent A lam` is that inverse;
otherwise it takes the junk value `0`, matching `LinearPMap.adjoint` in Mathlib. All theorems
explicitly require `0 < lam` or take limits along `𝓝[>] (0 : ℝ)`. -/
noncomputable def monotoneResolvent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) (lam : ℝ) : H →L[ℝ] H :=
  open Classical in
  if h : 0 < lam ∧ ∃ J : H →L[ℝ] H,
      (∀ u : A.domain, J ((u : H) + lam • A u) = (u : H)) ∧
      (∀ f : H, ∃ u : A.domain, J f = (u : H) ∧ (u : H) + lam • A u = f)
  then h.2.choose
  else 0

/-- The *Yosida approximation* (or *regularization*) `A_λ = (1 / λ) (I - J_λ)` of an unbounded
linear operator `A : H →ₗ.[ℝ] H` on a real inner product space `H` for `λ : ℝ`, bundled as a
continuous linear operator `H →L[ℝ] H`.

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §7.1,
Definition, printed p. 182. Meaningful when `A` is maximal monotone and `0 < lam`; at `lam = 0`,
scalar inversion in `ℝ` yields `0`, and all theorems explicitly assume `0 < lam` or take limits
along `𝓝[>] (0 : ℝ)`. -/
noncomputable def yosidaApprox {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →ₗ.[ℝ] H) (lam : ℝ) : H →L[ℝ] H :=
  lam⁻¹ • (ContinuousLinearMap.id ℝ H - monotoneResolvent A lam)

end AnalysisBase.Monotone
