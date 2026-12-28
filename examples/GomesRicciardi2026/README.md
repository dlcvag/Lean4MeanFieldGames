# GomesRicciardi2026

The companion package for Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with
Neumann Boundary Conditions* (ESAIM COCV 2026). The target is the rectangular theorem
`thm:mainalt` (existence of a weak solution on a box, and uniqueness of the density). "Paper
packages" in section 2 of `plan.md` gives the rules.

| Path | Holds |
|---|---|
| `Challenges/Papers/GomesRicciardi2026/MainTheorems.lean` | The statement: every definition and the two theorems, in one file that imports Mathlib only |
| `lean/Papers/GomesRicciardi2026/Spec/Definitions.lean` | A copy of those definitions, for the proofs to use |
| `lean/Papers/GomesRicciardi2026/` | Proofs, which may use the Lean4MFG library |

Build it from this folder, after the library is built:

```bash
lake build
```

<!-- paper-status:start -->
## Status

Written by `python3 tools/mfg.py papers --write` from `docs/ledger.csv` and `paper_registry/GomesRicciardi2026.toml`: don't edit between the markers. The same facts are in `formalization.yaml`, for a program to read.

Of the 2 results tracked here, 2 are proved, 2 pass the comparison with the challenge, and 2 have an approved statement.

| Result | Lean declaration | Proof | Challenge comparison | Statement review | Correspondence with the paper |
|---|---|---|---|---|---|
| [Existence of a weak solution on a box (Theorem thm:mainalt)](../../vault/Papers/GomesRicciardi2026/GR-Theorem-Mainalt-Existence.md) | `GomesRicciardiChallenge.thm_mainalt_existence` | Proved | pass | approved | exact |
| [Uniqueness of the density on a box (Theorem thm:mainalt)](../../vault/Papers/GomesRicciardi2026/GR-Theorem-Mainalt-Uniqueness.md) | `GomesRicciardiChallenge.thm_mainalt_uniqueness` | Proved | pass | approved | exact |

**Proof** says whether a proof with the challenge's exact name and statement compiles here, using no axiom but `propext`, `Classical.choice` and `Quot.sound`. **Challenge comparison** is `check_challenge`: the proved statement is the challenge's, which states its own definitions and imports Mathlib only. **Statement review** is the audit of the statement against the paper by model families that didn't write it (section 7 of `plan.md`). **Correspondence** is the registry's record: `exact`, `restricted`, `generalized` or `mismatch`.

The statements rest on 13 definitions of this package, 13 of them approved: `vault/Papers/GomesRicciardi2026/`.

### Examples and witnesses

- [`lean/Papers/GomesRicciardi2026/NonVacuity.lean`](lean/Papers/GomesRicciardi2026/NonVacuity.lean): The hypotheses of the rectangular theorem can all hold.

### Findings about the source

`paper_registry/GomesRicciardi2026.toml` records 10 findings about the paper, 10 of them open. Misprints are in `paper_registry/misprints/GomesRicciardi2026.md`.

- `GR-TERMINAL-TRACE` (source-error): Corollary cor:strong_grad, the terminal trace, lines 2010 to 2036
- `GR-FSTAR-STRICT-CONVEXITY` (source-error): Remark rem21, lines 633 and 637, against Remark rem23, lines 648 to 656
- `GR-LEM81-EXPONENT` (source-error): Lemma lem81, proof, lines 2250 to 2256
- `GR-HOLDER-UP-TO-BOUNDARY` (source-error): Lemma lem:holder, lines 1676 to 1727, and its uses at lines 1765, 1886 to 1890 and 1965 to 1968
- `GR-RELAXATION-FATOU` (source-error): Theorem thm:duality, proof, lines 1745 to 1763
- `GR-PERSPECTIVE-STRICT-CONVEXITY` (source-error): Proposition dualityB, proof, lines 1276 to 1285
- `GR-DUALITY-HYPOTHESES` (source-error): Theorem duality and Proposition dualityA, lines 1106 to 1268
- `GR-DUALITY-TEST-CLASS` (source-error): Proposition dualityA, proof, lines 1222 to 1236
- `GR-UNIQ-VAR3-SCOPE` (source-error): Theorem uniq_var3, lines 2276 to 2335
- `GR-COR-DUAL-FINITE-ACTION` (source-error): Corollary cor:dual, lines 1799 to 1840

### Check it yourself

From the top of the repository, once the pinned dependencies are in place (`docs/SETUP.md`):

```bash
python3 tools/mfg.py verify-paper GomesRicciardi2026
```

It builds this package against the library, compares each proved theorem with its challenge, and lists the axioms the proofs use. It changes no record.
<!-- paper-status:end -->

## Background

The two theorems are the paper's result on a box. The smooth-domain theorem `thm:main` is not formalized. `NonVacuity.lean` proves that the hypotheses of both theorems can all hold at once, for a corrected form of the paper's example.

The proof's departures from the printed argument, all accepted by the owner on 24 November 2026, are described in section B of `docs/GR_GU_QUESTIONS.md` and in the Fidelity sections of the two theorem notes.
