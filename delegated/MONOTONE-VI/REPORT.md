# MONOTONE-VI Task Report

## 1. Verification Status and Commands Run

All verification and static checks passed with zero errors, zero `sorry`s, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
git branch --show-current
# work/MONOTONE-VI

lake build AnalysisBase.Monotone.VariationalInequality Challenges.AnalysisBase.Monotone.VariationalInequality check_challenge check_axioms
lake exe check_challenge Challenges/AnalysisBase/Monotone/VariationalInequality.json
lake exe check_axioms AnalysisBase.Monotone.VariationalInequality
```

All four target theorems in `AnalysisBase.Monotone.VariationalInequality` passed `check_challenge`:
- `AnalysisBase.Monotone.exists_weak_vi_convexHull`
- `AnalysisBase.Monotone.exists_weak_vi`
- `AnalysisBase.Monotone.strong_vi_of_weak_vi`
- `AnalysisBase.Monotone.exists_strong_vi`

## 2. Mathlib Results Used

- **`Sion.exists_isSaddlePointOn` and `IsSaddlePointOn.le_of_mem_left`** (`Mathlib.Analysis.Convex.Sion`): Core finite-dimensional minimax step for weak variational inequalities on compact convex domains (`exists_weak_vi_finset_of_compact`).
- **`Set.Finite.isCompact_convexHull`** (`Mathlib.Analysis.Convex.Topology`): Norm-compactness of the convex hull of a finite set `F : Finset X` in `exists_weak_vi_convexHull`.
- **`IsCompact.inter_iInter_nonempty` and `isClosed_iInter`** (`Mathlib.Topology.Compactness.Compact`): Finite intersection property for the family of weakly closed solution sets `solSet A K v` inside the weakly compact slice `K_R_weak`.
- **`NormedSpace.isCompact_closure_of_isBounded`** (`Mathlib.Topology.Instances.RealVectorSpace` / weak topology): Eberlein-Šmulian / Bourbaki-Alaoglu weak compactness of the weak closure of a norm-bounded set in a reflexive real Banach space, using `hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)`.
- **`Convex.toWeakSpace_closure`** (`Mathlib.Analysis.Normed.Module.WeakDual`): Mazur's lemma identifying the weak closure of a norm-closed convex set `K ∩ Metric.closedBall 0 R` with its image under `toWeakSpace ℝ X`.
- **`WeakBilin.eval_continuous`** (`Mathlib.Topology.Algebra.Module.WeakBilin`): Continuity of evaluation `w ↦ φ (ofWeakSpace w)` on `WeakSpace ℝ X`, used to prove that `solSet A K v` is weakly closed.
- **`Filter.hasBasis_cobounded_norm`** (`Mathlib.Analysis.Normed.Group.Bounded`): Direct extraction of a coercivity radius `R` from the filter-tendsto formulation of `IsCoerciveOperator K A`.

## 3. Line Counts and Mathlib `v4.35.0` Compatibility

- **Source size:** 2,105 lines across 9 files in `delegated/MONOTONE-VI/source/` (`AbstractWeak.lean`: 345, `Coercive.lean`: 189, `CoerciveBound.lean`: 222, `FiniteConvexHullWeakVI.lean`: 563, `FiniteVI.lean`: 89, `HemicontUpgrade.lean`: 166, `Hemicontinuous.lean`: 145, `Operator.lean`: 150, `WeakTopology.lean`: 236).
- **Ported size:** 470 lines in a single self-contained file `lean/AnalysisBase/Monotone/VariationalInequality.lean` (all lines ≤ 100 columns; optional auxiliary modules `FiniteVI.lean` and `WeakCompactness.lean` were not needed). Private helper blocks are scoped inside `section ... end` so `variable {X : Type*}` does not shift the universe parameter `[u_1]` of the four target theorems.
- **What broke against Mathlib `v4.35.0`:**
  1. **`ContinuousSMul ?m ℝ` metavariable failure in `continuous_samplePayoff_right`:** In `v4.35.0`, applying `continuous_const.smul ...` to a term of type `X → ℝ` leaves the scalar action's base ring as an unresolved metavariable `?m`. Defining `samplePayoff` with real multiplication `lam i * (A (p i)) (p i - u)` and using `continuous_const.mul` resolved the elaboration failure cleanly.
  2. **Explicit scalar field in `Set.Finite.isCompact_convexHull`:** `F.finite_toSet.isCompact_convexHull` could not infer the intermediate field `𝕜` when the module scalar was `ℝ`; passing `(𝕜 := ℝ)` explicitly fixed it.
  3. **Deprecation of `stdSimplex` (`2026-08-29`):** `stdSimplex ℝ ι`, `convex_stdSimplex`, `isCompact_stdSimplex`, and `single_mem_stdSimplex` were deprecated in Mathlib `v4.35.0` in favor of the new structure `Convexity.StdSimplex`, whereas `Sion.exists_isSaddlePointOn` takes a `Set (ι → ℝ)`. A lightweight 18-line private `simplex ι : Set (ι → ℝ)` helper eliminated all deprecation warnings while preserving direct compatibility with `Sion.exists_isSaddlePointOn`.
  4. **Other Mathlib `v4.35.0` renamings/linters:** `continuous_finset_sum` → `continuous_finsetSum`; `ContinuousLinearMap.sub_apply` → `sub_apply`; `haveI` on `Prop` (`Nonempty ι`) → `have`.

## 4. Observations and Simplifications

- **Direct application of `exists_weak_vi_finset_of_compact` in `exists_weak_vi_convexHull`:** The source `FiniteConvexHullWeakVI.lean` constructed a second inner `convexHull ℝ G'` inside `convexHull ℝ F` and routed through the `FiniteConvexHullWeakVI X` typeclass (`FiniteVI.lean`). Since `C = convexHull ℝ (F : Set X)` is itself compact, convex, and nonempty, applying `exists_weak_vi_finset_of_compact` directly to `C` eliminated ~200 lines of redundant glue and removed the need for `FiniteVI.lean`.
- **Direct coercivity radius bound:** Replacing `Coercive.lean` (189 lines) and `CoerciveBound.lean` (222 lines) with a single 55-line `exists_radius_for_single_midpoint` directly from `IsCoerciveOperator` and `Filter.hasBasis_cobounded_norm.eventually_iff` eliminated ~350 lines of duplicate coercivity definitions and midpoint algebra.
- **3-line `exists_strong_vi`:** Combining `exists_weak_vi`, `hK_closed.closure_eq`, and `strong_vi_of_weak_vi` gave a 3-line proof of `exists_strong_vi`.

## 5. Unfinished Items

None. All four target theorems and all verification checks are complete.
