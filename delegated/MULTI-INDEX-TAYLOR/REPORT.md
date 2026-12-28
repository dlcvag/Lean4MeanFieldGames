# Report for `MULTI-INDEX-TAYLOR`

All 8 items in `delegated/MULTI-INDEX-TAYLOR/TASK.md` were formalized, proved, built, and
axiom-checked in `lean/AnalysisBase/Holder/MultiIndexTaylor.lean` (`namespace AnalysisBase.Holder`,
1,133 lines, 23 public declarations: 1 new public `def` and 22 public `theorem`s, with helper lemmas
kept `private`), with proposals in `docs/proposals/MULTI-INDEX-TAYLOR.md`.

## New Public Definition Requiring Owner Approval

- `AnalysisBase.Holder.multiIndexDeriv`
  (`lean/AnalysisBase/Holder/MultiIndexTaylor.lean`):
  ```lean
  noncomputable def multiIndexDeriv {d : ℕ} (α : Fin d →₀ ℕ)
      (u : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) : F :=
    iteratedFDeriv ℝ α.degree u x (fun i => EuclideanSpace.single (multiIndexTuple α i) (1 : ℝ))
  ```
  All other non-`theorem` definitions in the file (`multiIndexList`, `multiIndexTuple`, `tupleCount`)
  are `private`.

## What Was Stated and Proved

1. **Symmetry of `iteratedFDeriv` for `Cᵏ` functions:**
   - `iteratedFDeriv_comp_perm`: permutation invariance `iteratedFDeriv ℝ k u x (v ∘ σ) = iteratedFDeriv ℝ k u x v`
     for `ContDiffAt ℝ n u x` with `(k : WithTop ℕ∞) ≤ n` between arbitrary real normed spaces `E` and `F`.
   - `iteratedFDeriv_comp_eq_of_count_eq`: equality of `iteratedFDeriv ℝ k u x (e ∘ σ₁)` and
     `iteratedFDeriv ℝ k u x (e ∘ σ₂)` whenever fiber cardinalities match.
2. **The multi-index derivative `multiIndexDeriv`:**
   - `multiIndexDeriv` (definition), `multiIndexDeriv_eq_iteratedFDeriv` (invariance under tuple choice),
     `multiIndexDeriv_zero` (`∂^0 u(x) = u x`), `multiIndexDeriv_single_one` (`∂^{single i 1} u(x) = fderiv ℝ u x (EuclideanSpace.single i 1)`),
     and `contDiffAt_multiIndexDeriv` (`ContDiffAt` regularity propagation `m + |α| ≤ n`).
3. **Diagonal expansion:**
   - `iteratedFDeriv_diag_eq_sum_multiIndexDeriv`:
     `iteratedFDeriv ℝ k u x (fun _ => v) = ∑ α ∈ Finset.univ.finsuppAntidiag k, (α.multinomial : ℝ) • (∏ j, v j ^ α j) • multiIndexDeriv α u x`.
   - **Counting method used:** Compared `Fintype.sum_pow` and `Finset.sum_pow_eq_sum_piAntidiag`
     in `MvPolynomial (Fin d) ℕ` for `S = ∑ j : Fin d, MvPolynomial.X j`, then read off `(S ^ k).coeff α`
     via `MvPolynomial.coeff_sum`, `MvPolynomial.coeff_monomial`, and `Finsupp.multinomial_eq_of_support_subset`
     to equate the fiber cardinality `#{σ : Fin k → Fin d | tupleCount σ = α}` with `α.multinomial`.
4. **Linearity:**
   - `multiIndexDeriv_add`, `multiIndexDeriv_const_smul`, `multiIndexDeriv_linear_comb`.
5. **Composition:**
   - `multiIndexDeriv_single_add` (`∂^{single i 1 + β} u x = fderiv ℝ (multiIndexDeriv β u) x (EuclideanSpace.single i 1)`)
     and `multiIndexDeriv_add_index` (`∂^{α + β} u x = ∂^α (∂^β u) x`).
6. **Leibniz rule for a continuous bilinear map `B : F₁ →L[ℝ] F₂ →L[ℝ] G`:**
   - `multiIndexDeriv_bilinear` (product of binomial coefficients `(∏ j, (α j).choose (p.1 j))`)
     and `multiIndexDeriv_bilinear_factorial` (factorial form `(α! / (β! * γ!))`).
   - Both sum over `Finset.HasAntidiagonal.antidiagonal α` rather than unqualified `Finset.antidiagonal α`
     because with `import Mathlib` and `open Finset`, `Finset.antidiagonal` resolved to an
     `IsPWO`-based declaration rather than `Finsupp.instHasAntidiagonal`.
7. **Taylor's formula in multi-index form and `IntervalIntegrable` remainders:**
   - `taylorPoly_add_eq_sum_multiIndexDeriv`
   - `intervalIntegrable_multiIndexDeriv_remainder`, `intervalIntegrable_multiIndexDeriv_sub_remainder`
   - `sub_taylorPoly_eq_sum_integral_multiIndexDeriv` (`C^{n+1}` integral remainder)
   - `sub_taylorPoly_eq_sum_integral_sub_multiIndexDeriv` (`C^k`, `k ≥ 1`, subtracted integral remainder)
   - `sub_self_eq_sum_add_integral_multiIndexDeriv` (`u (x + v) - u x` form)
8. **Remainder norm bounds:**
   - `norm_sub_taylorPoly_le_sum_multiIndexDeriv_of_bound`
   - `norm_sub_taylorPoly_le_sum_multiIndexDeriv_sSup`

## Generalizations

- **Result 1** (`iteratedFDeriv_comp_perm` and `iteratedFDeriv_comp_eq_of_count_eq`) holds on arbitrary
  real normed spaces `E` and `F`, with `WithTop ℕ∞` smoothness order `(k : WithTop ℕ∞) ≤ n`.
- **Results 2–8** hold for any real normed codomain `F` (not only `F = ℝ`); `[CompleteSpace F]` is
  assumed only in `section Remainder` where interval integrals appear (`intervalIntegrable_*` itself
  does not require completeness). Results 4–6 use pointwise `ContDiffAt` hypotheses.

## What Mathlib, TauCeti, and the Library Already Had

- **Mathlib:** Has `ContDiffAt.isSymmSndFDerivAt` (order 2 only) and `ContDiffAt.iteratedFDeriv_comp_perm`
  (for analytic `ContDiffAt 𝕜 ω` functions only), `LineDeriv.iteratedLineDerivOp` (indexed by a tuple of
  directions rather than a `Finsupp` multi-index), and 1D `iteratedDeriv_mul` / `norm_iteratedFDeriv_le_of_bilinear`
  (no multivariable multi-index Leibniz formula). Provides the building blocks `iteratedFDeriv_succ_apply_left`,
  `fderiv_iteratedFDeriv`, `iteratedFDeriv_add_apply`, `iteratedFDeriv_const_smul_apply'`,
  `ContinuousLinearMap.fderiv_of_bilinear`, `Finsupp.degree`, `Finsupp.multinomial`, `Nat.multinomial_spec`,
  `Finset.finsuppAntidiag`, `Finsupp.instHasAntidiagonal`, `Fintype.sum_pow`, `Finset.sum_pow_eq_sum_piAntidiag`,
  `Finset.sum_fiberwise_of_maps_to`, and `ContinuousMultilinearMap.map_sum`.
- **TauCeti:** No multi-index derivative, `Cᵏ` `iteratedFDeriv` symmetry, or multivariable Leibniz rule found.
- **Library (`lean/`):**
  - `AnalysisBase.Holder.TaylorJets` (`lean/AnalysisBase/Holder/TaylorJets.lean`) provided `taylorPoly`,
    `taylorPoly_add`, `sub_taylorPoly_eq_integral`, and `integral_one_sub_pow`.
  - **Comparison with `AnalysisBase.FunctionalAnalysis.multiPartialDeriv`** (`lean/AnalysisBase/FunctionalAnalysis/Hypoelliptic.lean:63`):
    `multiPartialDeriv` has type `Fin n →₀ ℕ → (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ`
    and evaluates `iteratedFDeriv ℝ (α.sum fun _ k => k) u x (multiIndexBasisTuple α)`, where private
    `multiIndexBasisTuple` indexes into `(List.finRange n).flatMap fun j => List.replicate (α j) (EuclideanSpace.single j (1 : ℝ))`.
    When `F = ℂ`, `multiIndexDeriv α u x` agrees unconditionally with `multiPartialDeriv α u x`:
    `α.degree = α.sum fun _ k => k` definitionally, and `multiIndexBasisList α` equals
    `(multiIndexList α).map (fun j => EuclideanSpace.single j (1 : ℝ))` entry-by-entry (`List.flatMap_map` /
    `List.get_map`), so the two evaluations are equal without any smoothness hypothesis, and under
    `ContDiffAt` they also equate directly via `multiIndexDeriv_eq_iteratedFDeriv` without exporting `Hypoelliptic.lean`'s private helpers.
  - **Comparison with `AnalysisBase.Domains.partialDeriv`** (`lean/AnalysisBase/Spec/Domains/Torus.lean:31`):
    when `F = ℝ`, `multiIndexDeriv (Finsupp.single i 1) u x` equals `partialDeriv i u x` (`multiIndexDeriv_single_one`).
    (`AnalysisBase.Sobolev.iterPartialDeriv` in `lean/AnalysisBase/Sobolev/ClosableDifferentialOperator.lean:42`
    instead indexes recursively by `List (Fin n)`.)

## What Is Left and Notes

- None of items 1–8 was left out; all 23 public declarations in `docs/proposals/MULTI-INDEX-TAYLOR.md`
  were checked character-for-character against `lean/AnalysisBase/Holder/MultiIndexTaylor.lean`.
- `python3 tools/mfg.py preflight` passes with exit 0 and one non-blocking warning because
  `lean/AnalysisBase/Holder/MultiIndexTaylor.lean` has 1,133 lines (over ~1,000), kept in a single
  file per `TASK.md`.
- `FollandRealAnalysis` §8.1 printed pp. 235–236 and p. 239 (Exercises 1–2) were checked directly in
  `literature/books/foundations/Folland1999.txt`; `Die` (§§8.12, 8.14) was not present in `literature/`,
  and `pdftotext` was not installed to inspect `Evans2010.pdf`, so no unverified page numbers were cited for those two books.

## Verification

- `python3 tools/mfg.py with-slot --light --purpose "Build and axiom-check MultiIndexTaylor" -- sh -c 'lake build AnalysisBase.Holder.MultiIndexTaylor check_axioms && lake exe check_axioms AnalysisBase.Holder.MultiIndexTaylor'`:
  exited 0 (`Build completed successfully (9054 jobs).`, `check_axioms: OK (142 declarations)`), with
  no warnings on `MultiIndexTaylor.lean` other than the module-system import notice on `import Mathlib`.
- `python3 tools/mfg.py preflight`: exited 0 (`Pre-flight: no problems found`, 1 non-blocking >1,000-line length warning).
- `mfg.source_problems`, `mfg.import_problems`, `mfg.structure_problems`: all `[]`; forbidden-token grep clean.
- Signature consistency script verified all 24 `lean` blocks / 23 public declarations in `docs/proposals/MULTI-INDEX-TAYLOR.md` match `lean/AnalysisBase/Holder/MultiIndexTaylor.lean` verbatim.
