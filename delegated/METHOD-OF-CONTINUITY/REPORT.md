# Report: `METHOD-OF-CONTINUITY`

Task `METHOD-OF-CONTINUITY` on branch `work/METHOD-OF-CONTINUITY`.

## Summary of Deliverables

1. `lean/AnalysisBase/FunctionalAnalysis/MethodOfContinuity.lean` (246 lines, 6 public `theorem`s and 1 `private lemma`; 0 `sorry`) — formalizes the method of continuity (`GilTru`, §5.2, Theorem 5.2) and its continuous-linear-equivalence corollaries:
   - `AnalysisBase.FunctionalAnalysis.continuousLinearEquiv_of_surjective_of_norm_le`
   - `AnalysisBase.FunctionalAnalysis.surjective_add_of_norm_mul_lt_one`
   - `AnalysisBase.FunctionalAnalysis.method_of_continuity_surjective_iff`
   - `AnalysisBase.FunctionalAnalysis.method_of_continuity_surjective_iff_lineMap`
   - `AnalysisBase.FunctionalAnalysis.method_of_continuity_equiv_of_surjective`
   - `AnalysisBase.FunctionalAnalysis.method_of_continuity_equiv`
2. `docs/proposals/METHOD-OF-CONTINUITY.md` — proof-first proposal with unique non-colliding vault note names, readable mathematical statements, citations (`GilTru`, §5.2, Theorem 5.2), and character-for-character verbatim Lean signatures for all 6 public theorems.
3. `bibliography/proposed.bib` — untouched; existing key `GilTru` in `bibliography/mfgv10_nn.bib` covers the reference.

---

## Generalizations and Necessary Hypotheses

1. **Scalar field (`NontriviallyNormedField` / `RCLike`):**
   - `continuousLinearEquiv_of_surjective_of_norm_le` and `surjective_add_of_norm_mul_lt_one` hold over any `[NontriviallyNormedField 𝕜]`.
   - All four `method_of_continuity_*` theorems hold over `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`, using real interpolation `(1 - (t : 𝕜)) • L₀ + (t : 𝕜) • L₁` for `t ∈ [0, 1]`; for `𝕜 = ℝ`, `RCLike.ofReal_real_eq_id` is definitionally `id`).
2. **Omitting `[CompleteSpace F]` (and `[CompleteSpace E]` in the bounded-below equivalence):**
   - `continuousLinearEquiv_of_surjective_of_norm_le` uses `LinearEquiv.ofBijective` and `LinearEquiv.toContinuousLinearEquivOfBounds`, so it needs neither `[CompleteSpace E]` nor `[CompleteSpace F]`.
   - `surjective_add_of_norm_mul_lt_one` applies `ContractingWith` on the domain `E`, and therefore needs `[CompleteSpace E]` only (not `[CompleteSpace F]`). The same applies to all four `method_of_continuity_*` theorems.
3. **Where `(hC : 0 ≤ C)` is dropped vs genuinely needed:**
   - `method_of_continuity_surjective_iff` and `method_of_continuity_surjective_iff_lineMap` drop `0 ≤ C`: if `E` is subsingleton, surjectivity of both `L₀` and `L₁` holds iff every element of `F` equals `0`; if `E` is nontrivial, choosing `x₀ ≠ 0` and evaluating the a priori bound at `t = 0` forces `0 < C`.
   - In contrast, `(hC : 0 ≤ C)` is genuinely needed for `‖(e.symm : F →L[𝕜] E)‖ ≤ C` in `continuousLinearEquiv_of_surjective_of_norm_le`, `method_of_continuity_equiv_of_surjective`, and `method_of_continuity_equiv`, as well as in `surjective_add_of_norm_mul_lt_one`: on trivial spaces `E = F = PUnit` with `C = -1`, `∀ x, ‖x‖ ≤ (-1) * ‖L x‖` holds (`0 ≤ 0`) while `‖e.symm‖ = 0 ≰ -1` (and `(-1) * ‖P‖ < 1` would impose no bound on `‖P‖`).

---

## Search Findings: Mathlib, TauCeti, and Existing Library

- **Mathlib (`.lake/packages/mathlib`):** Already provides `LinearEquiv.ofBijective`, `LinearEquiv.toContinuousLinearEquivOfBounds`, `ContinuousLinearMap.opNorm_le_bound`, `ContractingWith`, `LipschitzWith.of_dist_le_mul`, `AffineMap.lineMap_apply_module`, `RCLike.norm_ofReal`, `exists_nat_one_div_lt`, and `ContinuousLinearEquiv.ofBijective`. It does not have the method of continuity.
- **TauCeti (`.lake/packages/TauCeti` at pin `1f9b4414`):** `TauCeti/Analysis/Normed/Operator/Surjective.lean` provides `TauCeti.isOpen_setOf_surjective` (requiring `[FiniteDimensional 𝕜 F]`) and `LinearMap.surjective_add_of_norm_le` (requiring `[CompleteSpace Y]` on the codomain); `TauCeti.Analysis.Normed.Operator.MethodOfContinuity` does not exist at this pin.
- **Existing `AnalysisBase.FunctionalAnalysis` modules:** `BanachComplements.lean`, `OpenMappingCorollaries.lean`, `ClosedRange.lean`, etc., do not contain the method of continuity.

---

## Omissions and Uncertainties

- **Omissions:** None. All targets in `TASK.md` are stated and proved with 0 `sorry`.
- **New public definitions:** None (all 6 public declarations are theorems).
- **Printed page number for `GilTru`:** `literature/` is empty in this clone, so citations give `GilTru`, §5.2, Theorem 5.2 without asserting an unverified printed page number.

---

## Verification Output

`python3 tools/mfg.py preflight` and targeted build / axiom check via `with-slot --light`:

```text
Pre-flight: no problems found. This doesn't compile anything: `mfg.py check` does.
...
⚠ [9053/9053] Built AnalysisBase.FunctionalAnalysis.MethodOfContinuity
warning: lean/AnalysisBase/FunctionalAnalysis/MethodOfContinuity.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
Build completed successfully (9053 jobs).
check_axioms: OK (9 declarations)
```

Proposal signature and note-name check (`docs/proposals/METHOD-OF-CONTINUITY.md`):

```text
Notes: 6 Unique: 6 Collisions: []
Blocks: 6 Mismatched: 0 []
Decls: 6 Unlisted: 0 []
Lines: 246
```
