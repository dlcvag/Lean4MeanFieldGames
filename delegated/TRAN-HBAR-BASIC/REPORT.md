# Report: TRAN-HBAR-BASIC

## Summary

All five items are stated and proved, with no `sorry`, in
`lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean` (namespace `PDEBase.HamiltonJacobi`), with
the proposal `docs/proposals/TRAN-HBAR-BASIC.md`. Axioms of every public theorem: `propext`,
`Classical.choice`, `Quot.sound` only (checked with `#print axioms`).

## What was stated and proved

1. `exists_discounted_rate` (exercise `rate of convergence in cell problem`, lines 376-382): for
   every `p` there is `C ≥ 0` with `|λ w y + H̄ p| ≤ C λ` for every `λ > 0`, every bounded
   continuous viscosity solution `w` of `λ w + H(y, p + Dw) = 0`, and every `y`.
2. `exists_scaled_discounted_rate` (Corollary 4.6, lines 414-423): for such `w`,
   `x ↦ λ w(λ⁻¹ • x)` is a viscosity solution of `u + H(λ⁻¹ • x, p + Du) = 0` and
   `|u x + H̄ p| ≤ C λ` for all `x`.
3. `effectiveHamiltonian_rough_bounds` (lines 682-684): `⨅ y, H y p ≤ H̄ p ≤ ⨆ y, H y p`.
4. Theorem 4.9: `effectiveHamiltonian_coercive` (`∀ M, ∃ R, ∀ p, R ≤ ‖p‖ → M ≤ H̄ p`),
   `continuous_effectiveHamiltonian`, `lipschitzWith_effectiveHamiltonian`
   (`∀ y, LipschitzWith C (H y)` gives `LipschitzWith C H̄`).
5. Corollary 4.10: `lipschitzOnWith_effectiveHamiltonian` (`H y` Lipschitz on each closed ball with
   a constant independent of `y` gives `H̄` Lipschitz on each closed ball).

## Which comparison was used

Item 1 and parts (c) and Cor. 4.10 use comparison for the discounted equation: the private lemma
`discounted_comparison` divides by `λ` and applies `staticViscosity_comparison_of_lipschitz_right`
(`StaticComparisonLipschitz.lean`), as `CellProblem.lean` does for the cell comparison. The
supersolution there must be Lipschitz; in item 1 the `v^λ`-side that needs it is handled by a
private lemma showing a bounded continuous subsolution of the discounted equation is Lipschitz.

## What Mathlib or the library already had

`exists_discounted_solution` (existing solutions for the pairs in (c) and Cor. 4.10),
`isCellConstant_effectiveHamiltonian`, `effectiveHamiltonian_eq_of_isCellConstant`,
`IsPeriodicCoerciveHamiltonian.exists_lipschitz_of_subsolution`, the stability theorems and
`lipschitzWith_of_forall_isSupergradient_norm_le`. Mathlib's Arzelà-Ascoli
(`BoundedContinuousFunction.arzela_ascoli`) and `Filter.tendsto_of_subseq_tendsto`.

## Restated private lemmas (CellProblemExistence.lean not modified)

Cube lemmas, `exists_uniform_limit`, `bounded_of_periodic_fst`, the `sub_const` Fréchet
differential lemmas. New private lemmas: norm bounds `‖z‖ ≤ K` for super- and subgradients of a
`K`-Lipschitz function (used in the stability step of continuity; not in the library), the change
of variables for gradients, and the core perturbation lemma below.

## Steps and deviations from the book

- **Part (c) and Cor. 4.10 share one core lemma**
  (`effectiveHamiltonian_le_of_perturbation`): if `H(y, q+z) ≤ H(y, p+z) + a` whenever
  `H(y, p+z) ≤ H̄(p) + 1`, then `H̄ q ≤ H̄ p + a`. Proof as the book's (c): the solution at `p`
  minus `a/λ` is a subsolution at `q`, compare, multiply by `λ`, let `λ → 0` using item 1. The
  book's (c) assumes a global Lipschitz bound and says "immediate" for Cor. 4.10; the restriction
  to the region `H(y,p+z) ≤ H̄(p)+1` (where supergradients lie for small `λ`, by item 1) and the
  rough bounds and coercivity are what make the local case rigorous. The book compares both
  directions with a supersolution `u^λ + C|p-q|/λ`; here the symmetric inequality is obtained by
  swapping `p` and `q`.
- **Part (b)** follows the book (equi-Lipschitz by rough bounds and coercivity, Arzelà-Ascoli,
  stability), with two bookkeeping changes: the normalization is `w k 0 = 0` instead of
  `min v_k = 0` (the same misprint as row 28 of the misprint list, already treated this way in
  `CellProblemExistence.lean`), and a sequence `p_k → p` is handled through "every subsequence has
  a subsequence along which `H̄(p_k) → H̄(p)`" instead of a sequence with `H̄(p_k) → c`. The error
  term of the stability step is `sup |H(y,p+z) - H(y,p_k+z)|` over `‖z‖ ≤ K`, which tends to `0`
  by uniform continuity of `H` on `ℝⁿ × B̄(0, R)`.
- Items 1-2 are stated for every bounded continuous solution, not only the periodic one.

## What is left

Nothing.

## New definitions needing owner approval

None.

## Misprints and doubts

No new misprint found. Statement doubts: none known; the rough bounds use `⨅`/`⨆` over `ℝⁿ`, which
are true extrema because the ranges are bounded. No note, challenge or `Spec/` file was written.

## Compiling

`lake build` was not run (the clone has no build). The file compiles with no errors or warnings
via the slot against main's built files, with the invocation:

    python3 "<main>/tools/mfg.py" with-slot --purpose TRAN-HBAR-BASIC -- env \
      LEAN_PATH="<main>/.lake/build/lib/lean:$(ls -d <main>/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':')" \
      lean lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean

(`~/WorkLocal/lean4mfg/claude-scripts/hbar_build.sh`). `mfg.py check` not run, as
instructed.
