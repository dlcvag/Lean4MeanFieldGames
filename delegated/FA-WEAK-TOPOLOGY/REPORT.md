# Report: FA-WEAK-TOPOLOGY

## Summary of Work

We stated and proved all four requested results from Chapter 3 of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, printed pp. 56–65) in `lean/AnalysisBase/FunctionalAnalysis/WeakTopologyBasics.lean` (namespace `AnalysisBase.FunctionalAnalysis`), with character-for-character matching signatures in `docs/proposals/FA-WEAK-TOPOLOGY.md`:

1. **`Weak-Topology-Basis` (Brezis, Lemma 3.1, printed p. 56)**:
   - `weakSpace_isTopologicalBasis`: proves that for any real seminormed space $E$, the finite intersections $\bigcap_{f \in F} \{x \in \mathrm{WeakSpace}\,\mathbb{R}\,E : f(x) \in U_f\}$ where $F \subset \mathrm{StrongDual}\,\mathbb{R}\,E$ is a `Finset` and $U_f \subset \mathbb{R}$ is open for all $f \in F$ form a `TopologicalSpace.IsTopologicalBasis` for `WeakSpace ℝ E`.
   - Proved from `isTopologicalBasis_pi` and `TopologicalSpace.IsTopologicalBasis.induced` via the evaluation embedding into $\mathrm{StrongDual}\,\mathbb{R}\,E \to \mathbb{R}$.

2. **`Finite-Dimensional-Weak-Eq-Norm` (Brezis, Proposition 3.6, printed p. 58)**:
   - `continuous_toWeakSpace_symm` and `finiteDimensional_weak_eq_norm`: proves that when `[FiniteDimensional ℝ E]`, the inverse map `(toWeakSpace ℝ E).symm : WeakSpace ℝ E → E` is continuous (by expanding in `Module.finBasis ℝ E` with continuous coordinate functionals `LinearMap.continuous_of_finiteDimensional`), the induced weak topology `TopologicalSpace.induced (toWeakSpace ℝ E) inferInstance` equals the norm topology `(inferInstance : TopologicalSpace E)`, and weak sequential convergence is equivalent to norm convergence.

3. **`WeakStar-Convergence-Properties` (Brezis, Proposition 3.13, printed p. 63)**:
   - `weakStar_convergence_properties`: proves all four parts (i)–(iv) of Brezis Proposition 3.13 for a sequence $(f_n)$ and limit $f_0$ in `StrongDual ℝ E` on a real Banach space $E$:
     - (i) equivalence of convergence in `WeakDual ℝ E` and pointwise convergence on $E$ (`tendsto_iff_forall_eval_tendsto_topDualPairing`);
     - (ii) strong convergence in `StrongDual ℝ E` implies weak convergence in `WeakSpace ℝ (StrongDual ℝ E)`, which in turn implies weak-$*$ convergence in `WeakDual ℝ E` (via `NormedSpace.inclusionInDoubleDual`);
     - (iii) operator-norm boundedness `Bornology.IsBounded (Set.range f)` (via `banach_steinhaus`) and sequential lower semicontinuity `‖f₀‖ ≤ liminf (fun n => ‖f n‖) atTop`;
     - (iv) convergence of the pairing `f n (u n) → f₀ x` whenever $f_n \stackrel{*}{\rightharpoonup} f_0$ and $u_n \to x$ strongly in $E$.

4. **`WeakStar-Hyperplane-Closed-Iff` (Brezis, Corollary 3.15, printed p. 65)**:
   - `weakStar_ker_isClosed_iff` and `weakStar_hyperplane_isClosed_iff`: proves that for any linear functional $\varphi : \mathrm{StrongDual}\,\mathbb{R}\,E \to_{\mathbb{R}} \mathbb{R}$, its kernel is weak-$*$ closed if and only if $\varphi$ is evaluation at some $x_0 \in E$ (combining `LinearMap.continuous_iff_isClosed_ker` on `WeakDual ℝ E` with `LinearMap.dualEmbedding_surjective (topDualPairing ℝ E)`), and for $\varphi \ne 0$ and $\alpha \in \mathbb{R}$, the affine hyperplane $\{f \in \mathrm{WeakDual}\,\mathbb{R}\,E : \varphi(f) = \alpha\}$ is weak-$*$ closed if and only if there exists $x_0 \in E$ with $x_0 \ne 0$ such that $\varphi(f) = f(x_0)$ for all $f \in \mathrm{StrongDual}\,\mathbb{R}\,E$.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.WeakTopologyBasics check_axioms` succeeded with no warnings or errors.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.WeakTopologyBasics` verified that all declarations depend only on `[propext, Classical.choice, Quot.sound]`.
- `python3 tools/mfg.py check` passed all gates.

## Notes and Observations

- No new definitions were required; all statements use Mathlib's existing types and predicates directly.
- Note that `Challenges/AnalysisBase/FunctionalAnalysis/WeakConvergence.lean` on `main` also states parts (iii) and (iv) of Proposition 3.13 as three separate theorems (`isBounded_range_of_weakStar_tendsto`, `norm_le_liminf_of_weakStar_tendsto`, and `tendsto_apply_of_weakStar_tendsto_of_tendsto`) targeting `AnalysisBase.FunctionalAnalysis.WeakConvergence`. In `WeakTopologyBasics.lean`, the corresponding helpers are marked `private` (`*_aux`) so there is no declaration name collision between modules, and `weakStar_convergence_properties` packages all four parts (i)–(iv) for the note `WeakStar-Convergence-Properties`.
