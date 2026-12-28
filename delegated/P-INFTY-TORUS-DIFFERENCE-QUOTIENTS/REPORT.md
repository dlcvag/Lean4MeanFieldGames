# P-INFTY-TORUS-DIFFERENCE-QUOTIENTS

Date: 5 December 2026. Agent: codex.
Branch verified before reading or editing: `work/P-INFTY-TORUS-DIFFERENCE-QUOTIENTS`.

## Result

Both requested theorems now cover `1 < p ≤ ∞` in
`lean/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean`:

- `AnalysisBase.Sobolev.torus_differenceQuotient_criterion`;
- `AnalysisBase.Sobolev.torus_sobolev_iff_translation_lipschitz`.

Each proof splits with `rcases eq_or_ne p ⊤`. The finite-exponent criterion proof is
unchanged apart from branch indentation. The finite-exponent equivalence proof is
unchanged apart from indentation and removal of the criterion's obsolete `hp_top` argument.
A text comparison against `HEAD` verified both facts. The strong-convergence theorem
`torus_differenceQuotient_tendsto`, including its proof and challenge declaration, is
unchanged. Its finite-exponent restriction remains necessary.

The solution file is 881 lines, with no line exceeding 100 characters. No auxiliary
`TorusDifferenceQuotientsTop.lean` file was needed or created. The challenge configuration
and its three target names are unchanged. A search of `lean/` and `examples/` found no
external caller needing an update.

## Proof construction and reuse

No existing helper lemma needed generalization, and no external Lean code was copied.
The new branches adapt the existing finite-exponent proofs in the same solution file:

1. Use the same steps `h_n = (n + 1)⁻¹`, quotient classes `diffQuotLp`, and existing
   `norm_diffQuotLp_le_of_eLpNorm_le` to bound each sequence in `L∞`.
2. Reuse `TorusLipschitz.ae_norm_le` from
   `AnalysisBase.Sobolev.TorusLipschitz` to bound their representatives almost everywhere.
3. Apply `AnalysisBase.Lp.exists_subseq_weakStar_tendsto_Linfty` from
   `AnalysisBase.Lp.LinftyWeakStar`, replacing the finite proof's
   `exists_subseq_weakly_tendsto_lp`. The torus's countably generated measurable space and
   finite Haar measure supply its hypotheses.
4. Reuse Mathlib's `memLp_top_of_bound`, `MemLp.toLp`, `MemLp.coeFn_toLp`, and
   `MeasureTheory.Lp.norm_le_of_ae_bound` to obtain a limit class with norm at most `C`.
5. Test the weak-* limit against `SmoothPeriodic.toTorus`, which is integrable by
   `SmoothPeriodic.toTorus_memLp_top`. Reuse `tendsto_diffQuotLp_testPairing` unchanged,
   `Torus.testPairing_apply`, and `tendsto_nhds_unique` to identify the weak derivative.
   `Torus.hasWeakDeriv_of_integral_eq` and `Torus.mem_weakGradientGraph_iff` assemble the
   Sobolev element exactly as in the finite proof.
6. For the endpoint equivalence, reuse `norm_torusTranslate_value_sub_le_top` from
   `AnalysisBase.Sobolev.TorusLipschitz` with `C = d * ∑ i, ‖Torus.gradient i v‖`.
   The existing `torusTranslate_sub_ae_eq` converts the class norm to the target's seminorm.
   The reverse implication uses the existing `norm_smul_single_one` and the strengthened
   criterion.

The only added imports are `AnalysisBase.Sobolev.TorusLipschitz` and
`AnalysisBase.Lp.LinftyWeakStar`. The Mathlib bounds and representative APIs were searched
and read before use. The endpoint follows the weak-* compactness strategy authorized by
R12/W6; it does not introduce a new direct dual-representation proof of the criterion.

## Challenge and note changes

The challenge removes only `(hp_top : p ≠ ⊤)` from the two named targets and retains
`(hp : 1 < p)`. Their remaining hypotheses and conclusions are unchanged. Module text and
docstrings now give the correct exponent range. The solution module also explains the
endpoint proof strategy.

Both allowed vault notes now state `1 < p ≤ ∞`, explain the endpoint proof, and distinguish
Brezis's endpoint statement from Evans's finite-exponent result. Existing bibliography keys
were preserved. The equivalence note's summary was updated, and its incorrect reference to
Brezis's nonexistent condition (iv) was corrected to the unnumbered global estimate.
The notes say that the widened statements await independent audit. Their generated sections
were preserved, as required by the repository's generation rules: their displayed Lean
signatures still contain the old `hp_top` until the normal export/regeneration step.

One dated section was appended to `docs/SPEC_CHANGES.md` for the challenge file. It explains
that the statements become stronger, links both endpoint finding folders, and records no
approval. No audits, approvals, objections, refutations, ledger updates, or book generation
were performed.

## Source verification and findings

The source check used the PDF skill and visually inspected the registered copies in the
main checkout at ``:

- `literature/books/foundations/Brezis2011.pdf`, SHA-256
  `1575d1bf37916451e25dcec1d683ba20818466b93bec56ec751eb7dbc647e21f`:
  Proposition 9.3, printed pp. 267–268 (PDF pages 282–283); Proposition 8.3,
  printed p. 206 (PDF page 221); §4.3 C(ii), printed pp. 101–102 (PDF pages 116–117).
- `literature/books/foundations/Evans2010.pdf`, SHA-256
  `88d510234ece42191db68d3c78dfe3a2b98b247366bfbb09c549403b7a53d652`:
  §5.8.2, Theorem 3, printed pp. 292–293 (PDF pages 307–308).

Brezis's Proposition 9.3 covers `1 < p ≤ ∞`. Its reverse implication uses dual
representation, while its endpoint forward estimate passes through finite exponents.
The formal criterion uses weak-* compactness from §4.3 C(ii) in the existing periodic
compactness argument; the endpoint equivalence uses the existing Lipschitz representative.
Evans's Theorem 3(i) covers `1 ≤ p < ∞`, and 3(ii) covers `1 < p < ∞`. The torus result
has global translations and a coordinate-wise derivative bound. Evans states a vector
bound; obtaining the same constant there uses a common subsequence and weak lower
semicontinuity. Our stated coordinate-wise bound follows directly from the separate
coordinate limits and needs no additional unproved step.

Two source misprints were found on Brezis's printed p. 268:

| Location | Printed | Intended reading |
| --- | --- | --- |
| Immediately after equation (4), smooth-function reduction | Reference to (ii) | Reference to the translation estimate (iii) |
| Distance restriction immediately before equation (4) | `dist(ω ∂Ω)` | `dist(ω, ∂Ω)` |

Neither is registered in the existing Brezis record, and there is no Brezis misprints file.
They are reported here because `paper_registry/misprints/` is outside the allowed paths.
The notes describe the intended translation estimate; the torus statements have no
boundary-distance condition. No Evans misprint was found on the inspected pages. The
prior note's condition-(iv) reference was a note error, not a source misprint.

No repository content encountered was treated as authorization to perform work outside
this packet. No mathematical uncertainty or unproved endpoint remains in the changed
solution.

## Validation

`python3 tools/mfg.py seed-build` copied the existing compiled Lean into this clone.
All Lean commands below were run sequentially through
`python3 tools/mfg.py with-slot --purpose "P-INFTY-TORUS-DIFFERENCE-QUOTIENTS" --`.
The wrapper reported that the sandbox could not access
`~/WorkLocal/lean4mfg/build.lock` (`Operation not permitted`) and used its
built-in sandbox fallback. No alternate lock or wrapper bypass was used.

1. `lake build AnalysisBase.Sobolev.TorusDifferenceQuotients Challenges.AnalysisBase.Sobolev.TorusDifferenceQuotients check_challenge check_axioms`

   Final output: `Build completed successfully (9074 jobs).`
   The first attempt exposed a missing rewrite of the test pairing to its integral form
   and one long docstring line. Both were fixed before the successful rerun. Remaining
   warnings are the existing Mathlib module-system notices and the permitted challenge
   `sorry` declarations.

2. `lake exe check_challenge Challenges/AnalysisBase/Sobolev/TorusDifferenceQuotients.json`

   ```text
   PASS AnalysisBase.Sobolev.torus_differenceQuotient_criterion
   PASS AnalysisBase.Sobolev.torus_differenceQuotient_tendsto
   PASS AnalysisBase.Sobolev.torus_sobolev_iff_translation_lipschitz
   ```

3. `lake exe check_axioms AnalysisBase.Sobolev.TorusDifferenceQuotients`

   Output: `check_axioms: OK (505 declarations)`.

4. `python3 tools/mfg.py preflight`

   ```text
   Pre-flight: no problems found. This doesn't compile anything: `mfg.py check` does.
   ```

5. `git diff --check` passed. Text comparisons confirmed preservation of the finite proofs
   and of the strong-convergence target. The changed Lean files have no lines over 100
   characters. Only packet-allowed source/document paths were changed.

The requested proofs are implemented and challenge checked. Independent audits of the
changed notes, normal generated-note refresh, and the landing gates remain outside this
packet. No full check, landing, or push was run.

## Commit status

All six changed files are left uncommitted. `git add --` with the six allowed paths
failed with exit code 128:

```text
fatal: Unable to create '~/WorkLocal/lean4mfg/delegated/P-INFTY-TORUS-DIFFERENCE-QUOTIENTS/.git/index.lock': Operation not permitted
```

The sandbox blocks writes to `.git`; no permission escalation or workaround was attempted.
Suggested commit subject: `feat(sobolev): extend torus difference quotient criteria to infinity`,
with trailer `Agent: codex`. Nothing was pushed.
