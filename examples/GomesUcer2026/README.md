# GomesUcer2026

The companion package for Gomes and Üçer, *Existence and Structure for First-Order Time-Dependent Mean-Field Games with Local Couplings*. Its record is `paper_registry/GomesUcer2026.toml`, its notes are in `vault/Papers/GomesUcer2026/`, and "Paper packages" in section 2 of `plan.md` gives the rules.

| Path | Holds |
|---|---|
| `Challenges/Papers/GomesUcer2026/MainTheorems.lean` | The statement: every definition and the main theorems, in one file that imports Mathlib only |
| `Challenges/Papers/GomesUcer2026/Supplementary.lean` | Theorems showing that the definitions worded differently from the paper lose nothing, in one file that imports Mathlib only |
| `lean/Papers/GomesUcer2026/Spec/Definitions.lean`, `Spec/Supplementary.lean` | Identical copies of the definitions, for the proofs to use |
| `lean/Papers/GomesUcer2026/` | Proofs, which may use the Lean4MFG library |

Build it from this folder, after the library is built:

```bash
lake build
```

<!-- paper-status:start -->
## Status

Written by `python3 tools/mfg.py papers --write` from `docs/ledger.csv` and `paper_registry/GomesUcer2026.toml`: don't edit between the markers. The same facts are in `formalization.yaml`, for a program to read.

Of the 7 results tracked here, 7 are proved, 7 pass the comparison with the challenge, and 7 have an approved statement.

| Result | Lean declaration | Proof | Challenge comparison | Statement review | Correspondence with the paper |
|---|---|---|---|---|---|
| [The distributional Hamilton–Jacobi inequality and the pair of conditions](../../vault/Papers/GomesUcer2026/GU-Distributional-HJ-Equivalence.md) | `TimeDependentMFGChallenge.Supplementary.hjDistributional_iff` | Proved | pass | approved | not recorded |
| [The growth assumptions with the Euclidean norm suffice](../../vault/Papers/GomesUcer2026/GU-Euclidean-Growth-Suffices.md) | `TimeDependentMFGChallenge.Supplementary.exists_powerGrowth_of_euclidean` | Proved | pass | approved | not recorded |
| [MFG-solutions and VI-solutions are the same, with the integrability bounds](../../vault/Papers/GomesUcer2026/GU-MFG-Iff-VI.md) | `TimeDependentMFGChallenge.Supplementary.isMFGSolution_iff_isVISolution` | Proved | pass | approved | not recorded |
| [Maximal MFG-solutions (Theorem 1.8)](../../vault/Papers/GomesUcer2026/GU-Theorem-Maximal-U-Exists.md) | `TimeDependentMFGChallenge.Theorems.maximal_u_exists` | Proved | pass | approved | exact |
| [Existence of a maximal MFG-solution (Corollary 1.9)](../../vault/Papers/GomesUcer2026/GU-Theorem-Strong-Exists.md) | `TimeDependentMFGChallenge.Theorems.strong_exists` | Proved | pass | approved | exact |
| [Existence of VI-solutions (Theorem 1.5)](../../vault/Papers/GomesUcer2026/GU-Theorem-Weak-Exists.md) | `TimeDependentMFGChallenge.Theorems.weak_exists` | Proved | pass | approved | exact |
| [Equivalence of VI-solutions and MFG-solutions (Theorem 1.6)](../../vault/Papers/GomesUcer2026/GU-Theorem-Weak-Is-Strong.md) | `TimeDependentMFGChallenge.Theorems.weak_is_strong` | Proved | pass | approved | exact |

**Proof** says whether a proof with the challenge's exact name and statement compiles here, using no axiom but `propext`, `Classical.choice` and `Quot.sound`. **Challenge comparison** is `check_challenge`: the proved statement is the challenge's, which states its own definitions and imports Mathlib only. **Statement review** is the audit of the statement against the paper by model families that didn't write it (section 7 of `plan.md`). **Correspondence** is the registry's record: `exact`, `restricted`, `generalized` or `mismatch`.

The statements rest on 30 definitions of this package, 30 of them approved: `vault/Papers/GomesUcer2026/`.

### Findings about the source

`paper_registry/GomesUcer2026.toml` records 7 findings about the paper, 5 of them open. Misprints are in `paper_registry/misprints/GomesUcer2026.md`.

- `GU-EQUIVALENT-CONDITIONS` (source-error): Definition def:u-classes-at-given-m, lines 380 to 399
- `GU-STRONG-IS-WEAK-INTEGRABILITY` (source-error): Theorem strong.is.weak, proof at lines 566 to 593
- `GU-REMEDY-BOUND-QUANTIFIERS` (own-repair): Assumption onH.remedy-bound, lines 650 to 657 of main.tex, and its use in the proof of the cross estimate at lines 3000 to 3016
- `GU-TRIPLE-DEVIATION-QUANTIFIERS` (own-repair): Assumption onH.high-order-pm.has-no-tx, lines 714 to 722 of main.tex, and the proof of Lemma lem:highest-order-m.separated, lines 739 to 757
- `GU-MFG-SOLUTION-H-INTEGRABILITY` (deviation): Definition 1.1 (def.strong.sol), lines 257 to 264 of main.tex, and IsMFGSolution in Challenges/Papers/GomesUcer2026/MainTheorems.lean

### Check it yourself

From the top of the repository, once the pinned dependencies are in place (`docs/SETUP.md`):

```bash
python3 tools/mfg.py verify-paper GomesUcer2026
```

It builds this package against the library, compares each proved theorem with its challenge, and lists the axioms the proofs use. It changes no record.
<!-- paper-status:end -->

## From the paper's Theorem 1.8 to its checked proof

Theorem 1.8 of the paper says that, for a density, the admissible value functions have a largest element, and what that element satisfies. To follow it from the paper to the check:

1. **The statement in mathematics.** [Maximal MFG-solutions (Theorem 1.8)](../../vault/Papers/GomesUcer2026/GU-Theorem-Maximal-U-Exists.md): its Statement section is the theorem as formalized, and its Fidelity section says how that differs from the paper's wording.
2. **The statement in Lean.** `Challenges/Papers/GomesUcer2026/MainTheorems.lean`, the theorem `TimeDependentMFGChallenge.Theorems.maximal_u_exists`. The file imports Mathlib only and states every definition the theorem uses, so it can be read with nothing else open. Its proof there is `sorry`: the file is the contract.
3. **The proof.** `lean/Papers/GomesUcer2026/MainTheorems.lean` proves a theorem of the same name and statement, on the Lean4MFG library.
4. **Every qualification.** The table above gives the registry's correspondence for each result, "Where a statement differs from the paper" lists the recorded restrictions of the definitions and assumptions the theorem uses, and "Findings about the source" lists what was found in the paper itself.
5. **The check.** From the top of a checkout with the pinned dependencies in place (`docs/SETUP.md`):

   ```bash
   python3 tools/mfg.py verify-paper GomesUcer2026
   ```

   It builds this package, then prints one `PASS` line for each of the four theorems, `maximal_u_exists` among them, when the proved statement is the challenge's, and the result of the axiom check for the proofs. `check_challenge` loads the challenge and the proof separately and requires each target to be a theorem in both with an identical type, every constant its statement depends on to be identical in both, and the proof to use no axiom but `propext`, `Classical.choice` and `Quot.sound`.

The check was last run this way on the project's own machine, where the dependencies were already built. A build from an empty machine, with no shared store, is planned for the release and will be recorded in `docs/release/CLEAN_BUILD.md`.

## Background

The design choices, the stated divergences from the paper and the questions put to the authors are in `docs/drafts/GomesUcer2026/DESIGN.md`.
