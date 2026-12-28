# Report for `SEMIGROUP-BASICS`: Contraction semigroups and their generators

## 1. What was stated and proved

All requested definitions and theorems from Lawrence C. Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`), Section 7.4.1 (printed pp. 434–439; PDF pp. 448–453), were stated in `docs/proposals/SEMIGROUP-BASICS.md` and proved without `sorry`, custom axioms, or metaprogramming across two modules in `namespace AnalysisBase.TimeSpaces`:

### `lean/AnalysisBase/TimeSpaces/ContractionSemigroup.lean`
- **`IsC0Semigroup`** (§7.4.1a, Definition (i) and conditions (4)–(6), printed pp. 434–435): strongly continuous (`C₀`) semigroup predicate on `S : ℝ → X →L[ℝ] X` (`S 0 = id`, `S (t + s) = (S t).comp (S s)` for `t, s ≥ 0`, and `ContinuousOn (fun t => S t u) (Ici 0)` for all `u : X`).
- **`IsContractionSemigroup`** (§7.4.1a, Definition (ii) and condition (7), printed p. 435): extends `IsC0Semigroup S` with the operator-norm bound `‖S t‖ ≤ 1` for `t ≥ 0`.
- **`semigroupGenerator`** (§7.4.1b, Definitions (8)–(9), printed p. 435): infinitesimal generator `A : X →ₗ.[ℝ] X` represented as a Mathlib `LinearPMap`, with domain `{u : X | ∃ v : X, Tendsto (fun t : ℝ => t⁻¹ • (S t u - u)) (𝓝[>] 0) (𝓝 v)}`.
- **`mem_semigroupGenerator_graph_iff`** (§7.4.1b, (8)–(9), printed p. 435): graph characterization `(u, v) ∈ (semigroupGenerator S).graph ↔ Tendsto (fun t : ℝ => t⁻¹ • (S t u - u)) (𝓝[>] 0) (𝓝 v)`.
- **`contractionSemigroup_differential_properties`** (**Section 7.4, Theorem 1**, printed p. 435): for `u : (semigroupGenerator S).domain`,
  1. for all `t ≥ 0`, `S t u ∈ D(A)` and `A (S t u) = S t (A u)` (assertions (i) and (ii));
  2. for all `t > 0`, `HasDerivAt (fun s => S s (u : X)) (A ⟨S t (u : X), ht⟩) t` (assertions (iii) and (iv), non-vacuously combining differentiability at `t > 0` with the value of the two-sided derivative).

### `lean/AnalysisBase/TimeSpaces/SemigroupGenerator.lean`
- **`semigroupGenerator_dense_and_isClosed`** (**Section 7.4, Theorem 2**, printed p. 436): for any contraction semigroup `S` on a real Banach space `X`, `Dense ((semigroupGenerator S).domain : Set X)` and `(semigroupGenerator S).IsClosed`.
- **`unboundedResolventSet`** (§7.4.1c, Definition (i), printed p. 437): resolvent set `{l : ℝ | Function.Bijective (l • A.domain.subtype - A.toFun)}` for `A : X →ₗ.[ℝ] X`.
- **`unboundedResolvent`** (§7.4.1c, Definition (ii), printed p. 437): bounded resolvent operator `R_λ = (λ I - A)⁻¹ : X →L[ℝ] X` on a real Banach space `X`, constructed via Mathlib's Closed Graph Theorem `ContinuousLinearMap.ofIsClosedGraph` when `A.IsClosed ∧ l ∈ unboundedResolventSet A` (and `0` otherwise).
- **`unboundedResolvent_spec`** (§7.4.1c, printed p. 437): two-sided inverse identities `(λ I - A) R_λ u = u` (`u : X`), `R_λ (λ u - A u) = u` (`u ∈ D(A)`), and commutation `A (R_λ u) = R_λ (A u)` (`u ∈ D(A)`).
- **`unboundedResolvent_sub_and_comm`** (**Section 7.4, Theorem 3(i)**, equations (12)–(13), printed p. 438): resolvent identity `R_l - R_m = (m - l) • (R_l.comp R_m)` and commutativity `R_l.comp R_m = R_m.comp R_l` for `l, m ∈ unboundedResolventSet A` and `hA : A.IsClosed`.
- **`semigroupGenerator_unboundedResolvent`** (**Section 7.4, Theorem 3(ii)**, equation (14), printed p. 438): for any contraction semigroup `S` on a real Banach space `X` and `l > 0`, `l ∈ unboundedResolventSet (semigroupGenerator S)`, `IntegrableOn (fun t : ℝ => Real.exp (-l * t) • S t u) (Ioi 0)` for all `u : X`, `unboundedResolvent (semigroupGenerator S) l u = ∫ t in Ioi (0 : ℝ), Real.exp (-l * t) • S t u`, and `‖unboundedResolvent (semigroupGenerator S) l‖ ≤ l⁻¹`.

## 2. What Mathlib and `lean/` already had

- **Pinned Mathlib (`v4.35.0`):**
  - `LinearPMap` (`X →ₗ.[ℝ] X`), `LinearPMap.graph`, and `LinearPMap.IsClosed` (`Mathlib/LinearAlgebra/LinearPMap.lean`, `Mathlib/Topology/Algebra/Module/LinearPMap.lean`), reused directly for unbounded generators and closedness as planned in `docs/UNBOUNDED_OPERATORS_PLAN.md`.
  - `ContinuousLinearMap.ofIsClosedGraph` (`Mathlib/Analysis/Normed/Operator/Banach.lean`), reused directly to construct `unboundedResolvent : X →L[ℝ] X`.
  - `hasDerivAt_iff_tendsto_slope_left_right`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `ContinuousLinearMap.intervalIntegral_comp_comm`, `ContinuousLinearMap.integral_comp_comm`, `intervalIntegral_tendsto_integral_Ioi`, `exp_neg_integrableOn_Ioi`, and `integral_exp_mul_Ioi`, reused in the proofs of Theorems 1–3.
  - Mathlib's `resolventSet` and `resolvent` (`Mathlib/Algebra/Algebra/Spectrum/Basic.lean`) apply only to elements of a unital ring/algebra (such as bounded operators `X →L[ℝ] X`), not to `LinearPMap`. Mathlib has no `C₀` / contraction semigroup definitions or Hille–Yosida / semigroup generator theory.
- **This repository (`lean/`):**
  - `lean/AnalysisBase/TimeSpaces/CauchyLipschitz.lean` establishes the `TimeSpaces` convention of representing `[0, ∞)` trajectories as total functions on `ℝ` constrained on `Ici (0 : ℝ)`.
  - `lean/AnalysisBase/FunctionalAnalysis/SpectrumBasics.lean` and `SelfAdjointSpectrum.lean` treat bounded operators only; no `LinearPMap` or semigroup declarations existed in `lean/`.
  - Note: `TauCeti` (pinned in the shared store) has its own `Semigroups` and `LinearPMap/Resolvent` developments, which were neither imported nor ported per `AGENTS.md` and `TASK.md` layering/dependency rules.

## 3. What is left out

Nothing from the task scope is left out: the definitions and all three target theorems (Section 7.4 Theorems 1, 2, and 3) are proved completely. (Section 7.4 Theorem 4, the Hille–Yosida generation converse, is a separate inventory row and outside this task.)

## 4. New public definitions requiring the owner's approval

All five new public definitions live in `lean/AnalysisBase/TimeSpaces/` (none under `Spec/`) and **require the owner's approval**:

1. `AnalysisBase.TimeSpaces.IsC0Semigroup` (`lean/AnalysisBase/TimeSpaces/ContractionSemigroup.lean`)
2. `AnalysisBase.TimeSpaces.IsContractionSemigroup` (`lean/AnalysisBase/TimeSpaces/ContractionSemigroup.lean`)
3. `AnalysisBase.TimeSpaces.semigroupGenerator` (`lean/AnalysisBase/TimeSpaces/ContractionSemigroup.lean`)
4. `AnalysisBase.TimeSpaces.unboundedResolventSet` (`lean/AnalysisBase/TimeSpaces/SemigroupGenerator.lean`)
5. `AnalysisBase.TimeSpaces.unboundedResolvent` (`lean/AnalysisBase/TimeSpaces/SemigroupGenerator.lean`)

## 5. Design choices and points for owner review

1. **Time parameter `ℝ` restricted to `Ici 0` vs `ℝ≥0`:** Typing `S : ℝ → X →L[ℝ] X` (with axioms on `t ≥ 0`, leaving `t < 0` unconstrained) matches `AnalysisBase.TimeSpaces.CauchyLipschitz` and avoids `ℝ≥0 ↔ ℝ` coercions in `HasDerivAt` and Bochner `∫` (since `ℝ≥0` is not a `NontriviallyNormedField`). Because `𝓝[>] (0 : ℝ)` and `Ioi (0 : ℝ)` only inspect `t > 0`, neither `semigroupGenerator S` nor any theorem depends on values of `S t` for `t < 0`.
2. **Omitting `[CompleteSpace X]` in `ContractionSemigroup.lean`:** Completeness of `X` is omitted in `IsC0Semigroup`, `IsContractionSemigroup`, `semigroupGenerator`, `mem_semigroupGenerator_graph_iff`, and Theorem 1 (`contractionSemigroup_differential_properties`), where completeness is not used, and included in `SemigroupGenerator.lean` (Theorems 2 and 3 and `unboundedResolvent`), where Bochner integration and the Closed Graph Theorem require `[CompleteSpace X]`, matching the convention in `CauchyLipschitz.lean`, `Annihilators.lean`, and `docs/UNBOUNDED_OPERATORS_PLAN.md`.
3. **Splitting Theorem 3 into `(i)` and `(ii)`:** Theorem 3(i) (`unboundedResolvent_sub_and_comm`) is stated for any closed operator `A : X →ₗ.[ℝ] X` on a Banach space `X` (matching Evans §7.4.1c, p. 437), so it applies both to `semigroupGenerator S` (via Theorem 2) and directly to closed operators in downstream proofs of Hille–Yosida (Theorem 4) before semigroup generation is established.

## 6. Verification

- `lake build AnalysisBase.TimeSpaces.ContractionSemigroup AnalysisBase.TimeSpaces.SemigroupGenerator check_axioms`: passed with 0 errors and 0 linter warnings.
- `lake exe check_axioms AnalysisBase.TimeSpaces.ContractionSemigroup AnalysisBase.TimeSpaces.SemigroupGenerator`: `check_axioms: OK (50 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (6888 declarations in 274 modules)`, `check_axioms: OK (6888 declarations)`, `coherence: 430 notes, 0 problems`).
