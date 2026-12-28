# Report: `BREZIS-UNBOUNDED-ADJOINT`

## 1. Summary of What Was Stated and Proved

All requested targets in `TASK.md`—including Brezis Proposition 2.17 with the graph-annihilator relation, Friedman's Theorem 4.7.1 (closability criterion), and Brezis Theorem 3.24 (reflexive biduality)—have been stated in `docs/proposals/BREZIS-UNBOUNDED-ADJOINT.md` and proved in Lean with zero `sorry`s and no custom axioms across two modules in `namespace AnalysisBase.FunctionalAnalysis`:

### `lean/AnalysisBase/FunctionalAnalysis/UnboundedAdjoint.lean`
1. **`banachAdjoint`** (Brezis, §2.6, printed pp. 43–44 — **new definition requiring owner approval**):
   - Constructs the Banach-space adjoint `(banachAdjoint A : StrongDual ℝ F →ₗ.[ℝ] StrongDual ℝ E)` of `A : E →ₗ.[ℝ] F`, with domain `{v : StrongDual ℝ F | Continuous ((v : F →L[ℝ] ℝ).toLinearMap.comp A.toFun)}` and `toFun` given by unique uniform-continuity extension (`ContinuousLinearMap.extend`) when `Dense (A.domain : Set E)` and `0` otherwise (mirroring Mathlib's `LinearPMap.adjoint` junk-value convention).
2. **`mem_banachAdjoint_domain_iff`** (Brezis, §2.6, printed p. 43):
   - Proves `v ∈ (banachAdjoint A).domain ↔ ∃ c ≥ 0, ∀ u : A.domain, |v (A u)| ≤ c * ‖(u : E)‖`.
3. **`banachAdjoint_apply_eq_and_unique`** (Brezis, §2.6, printed p. 44):
   - Under `Dense (A.domain : Set E)`, proves `(A* v) u = v (A u)` for all `u ∈ D(A)` and uniqueness of `A* v ∈ StrongDual ℝ E`.
4. **`toPMap_banachAdjoint_eq_precomp`** (Brezis, §2.6, Remark 16, printed pp. 44–45):
   - Proves that restricting `T : E →L[ℝ] F` to a dense submodule `p ≤ E` gives a `LinearPMap` whose Banach adjoint equals `(T.precomp ℝ).toLinearMap.toPMap ⊤`, and `‖T.precomp ℝ‖ = ‖T‖`.
5. **`mem_banachAdjoint_graph_iff` and `banachAdjoint_graph_skewSwap_eq_orthogonalBilin`** (Brezis, §2.6, printed p. 45):
   - Proves both the pointwise characterization `(v, f) ∈ (banachAdjoint A).graph ↔ ∀ u : A.domain, -f (u : E) + v (A u) = 0` and the submodule annihilator identity $\mathcal{I}[G(A^*)] = G(A)^\perp$ in `StrongDual ℝ (E × F)` via `LinearEquiv.skewSwap` and `ContinuousLinearMap.coprodEquiv`.
6. **`banachAdjoint_isClosed`** (**Brezis, Proposition 2.17**, printed p. 45):
   - Under `Dense (A.domain : Set E)`, proves `(banachAdjoint A).IsClosed`.
7. **`isClosable_iff_exists_least_closed_extension` and `isClosable_iff_tendsto_eq_zero`** (**Friedman, Definition 4.7.2 and Theorem 4.7.1**, printed p. 145):
   - Proves that `T.IsClosable` is equivalent to admitting a smallest closed linear extension (Friedman's Definition 4.7.2) and equivalent to the sequential criterion `∀ (u : ℕ → T.domain) (y : F), Tendsto (fun n => (u n : E)) atTop (𝓝 0) → Tendsto (fun n => T (u n)) atTop (𝓝 y) → y = 0`.

### `lean/AnalysisBase/FunctionalAnalysis/UnboundedAdjointReflexive.lean`
1. **`banachAdjoint_domain_dense_of_reflexive`** (Brezis, §2.6, Remark 15, printed p. 44 / Theorem 3.24, Part 1, printed p. 72):
   - Under `Dense (A.domain : Set E)`, `A.IsClosed`, and `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F)`, proves `Dense ((banachAdjoint A).domain : Set (StrongDual ℝ F))`.
2. **`banachAdjoint_bidual_graph_eq`** (Brezis, Theorem 3.24, Part 2 graph identity, printed p. 72):
   - Under reflexivity of both `E` and `F`, proves `(banachAdjoint (banachAdjoint A)).graph` equals the image of `A.graph` under `(NormedSpace.inclusionInDoubleDual ℝ E).prodMap (NormedSpace.inclusionInDoubleDual ℝ F)`.
3. **`banachAdjoint_bidual_eq`** (**Brezis, Theorem 3.24**, printed p. 72):
   - Combines norm density of `D(A*)`, domain characterization `u ∈ A.domain ↔ J_E u ∈ D(A**)`, and `banachAdjoint (banachAdjoint A) u'' = J_F (A u)`.

---

## 2. What Mathlib or the Library Already Had

- **Pinned Mathlib (`v4.35.0`):**
  - `LinearPMap` (`Mathlib/LinearAlgebra/LinearPMap.lean`), `Submodule.toLinearPMap`, and `Submodule.toLinearPMap_graph_eq` (used directly in the reverse direction of `isClosable_iff_tendsto_eq_zero`).
  - `LinearPMap.IsClosed`, `LinearPMap.IsClosable`, `LinearPMap.closure`, and `LinearPMap.isClosable_iff_exists_closed_extension` (`Mathlib/Topology/Algebra/Module/LinearPMap.lean`). Confirmed that Friedman's sequential closability criterion (`isClosable_iff_tendsto_eq_zero`) and the least-closed-extension characterization (`isClosable_iff_exists_least_closed_extension`) are **absent** from Mathlib (and from `TauCeti`).
  - `LinearPMap.adjoint` and `LinearPMap.adjoint_isClosed` (`Mathlib/Analysis/InnerProductSpace/LinearPMap.lean`) exist **only** for Hilbert/inner-product spaces (`[InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]`, returning `F →ₗ.[𝕜] E`). Banach-space unbounded adjoints (`StrongDual ℝ F →ₗ.[ℝ] StrongDual ℝ E`), Banach Proposition 2.17, and Theorem 3.24 are **absent** from Mathlib.
  - `LinearEquiv.skewSwap`, `ContinuousLinearMap.coprodEquiv`, `ContinuousLinearMap.extend`, `Submodule.orthogonalBilin`, `topDualPairing`, `exists_dual_vector`, and `NormedSpace.inclusionInDoubleDual`.
- **This repository (`lean/AnalysisBase/FunctionalAnalysis/`):**
  - `Annihilators.lean`: `dense_subspace_iff_forall_dual_eq_zero` (Brezis Corollary 1.8) and `orthogonalBilin_orthogonalBilin_eq_topologicalClosure` (Brezis Proposition 1.9), reused directly in `UnboundedAdjointReflexive.lean` to prove Theorem 3.24 cleanly without duplicating Hahn–Banach separation arguments.
  - `Reflexive.lean` and `Kakutani.lean`: establish the project's convention `Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)` for reflexivity.

---

## 3. What Is Left Out and Why

Nothing from `TASK.md` was left out: Proposition 2.17 (with the graph relation), Friedman's Theorem 4.7.1, and the optional Theorem 3.24 are all stated and proved. (Per `TASK.md`, challenges and vault notes were intentionally not created; Brezis Corollary 2.18 and unbounded Theorems 2.19–2.21 belong to separate downstream groups in `docs/UNBOUNDED_OPERATORS_PLAN.md`.)

---

## 4. New Definitions Requiring Owner Approval

1. **`AnalysisBase.FunctionalAnalysis.banachAdjoint`** (in `lean/AnalysisBase/FunctionalAnalysis/UnboundedAdjoint.lean`):
   ```lean
   noncomputable def banachAdjoint {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
       [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →ₗ.[ℝ] F) :
       StrongDual ℝ F →ₗ.[ℝ] StrongDual ℝ E
   ```
   - All helper lemmas used to build `banachAdjoint` are `private lemma`s (no auxiliary public or private `def`s), so `banachAdjoint` is the sole definition in the transitive definition closure of all statements in both modules.

---

## 5. Points for Owner Review / Nuances

1. **`CompleteSpace` hypotheses (`plan.md` §14 vs textbook standing assumptions):**
   - Following `docs/UNBOUNDED_OPERATORS_PLAN.md` (§3.1, §3.3, and §5.3) and `plan.md` §14 (*"Ask only for the structure the argument uses: a normed space for estimates, a Banach space where completeness is used"*), `UnboundedAdjoint.lean` (including Proposition 2.17 and Friedman's Theorem 4.7.1) and the two supporting lemmas in `UnboundedAdjointReflexive.lean` (`banachAdjoint_domain_dense_of_reflexive`, `banachAdjoint_bidual_graph_eq`) assume `[NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]` without `[CompleteSpace E] [CompleteSpace F]`, because completeness is not used anywhere in their proofs. Meanwhile, `banachAdjoint_bidual_eq` (Theorem 3.24) retains `[CompleteSpace E] [CompleteSpace F]` to match both Brezis's explicit theorem statement (*"Let $E$ and $F$ be two reflexive Banach spaces"*) and `UNBOUNDED_OPERATORS_PLAN.md` line 457 verbatim. If the owner prefers `[CompleteSpace E] [CompleteSpace F]` on Proposition 2.17 or Friedman Theorem 4.7.1 for literal textbook parity when writing challenges, adding those two typeclass brackets requires zero proof changes.
2. **Domain sequence typing in Friedman Theorem 4.7.1:**
   - Friedman writes "$x_n \in D_T$, $x_n \to 0$, $Tx_n \to y$ imply $y = 0$." Because `LinearPMap` applies to subtype elements `u : T.domain`, `isClosable_iff_tendsto_eq_zero` quantifies over `(u : ℕ → T.domain)` with `(u n : E) → 0` and `T (u n) → y`, avoiding existential domain witnesses in `T ⟨x n, hx n⟩`.
