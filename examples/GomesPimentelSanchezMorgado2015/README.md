# GomesPimentelSanchezMorgado2015

The companion package for Gomes, Pimentel and Sánchez-Morgado, *Time-Dependent Mean-Field Games in the Subquadratic Case* (2015). Its record is `paper_registry/GomesPimentelSanchezMorgado2015.toml`, its notes are in `vault/Papers/GomesPimentelSanchezMorgado2015/`, and "Paper packages" in section 2 of `plan.md` gives the rules.

| Path | Holds |
|---|---|
| `Challenges/Papers/GomesPimentelSanchezMorgado2015/ParameterLemma.lean` | The statement of the parameter lemma: its two definitions and two targets, in one file that imports Mathlib only |
| `lean/Papers/GomesPimentelSanchezMorgado2015/Spec/Definitions.lean` | An identical copy of those definitions, for the proofs to use |
| `lean/Papers/GomesPimentelSanchezMorgado2015/ParameterLemma.lean` | The proofs of both targets |

Build it from this folder:

```bash
lake build
```

<!-- paper-status:start -->
## Status

Written by `python3 tools/mfg.py papers --write` from `docs/ledger.csv` and `paper_registry/GomesPimentelSanchezMorgado2015.toml`: don't edit between the markers. The same facts are in `formalization.yaml`, for a program to read.

Of the 2 results tracked here, 2 are proved, 2 pass the comparison with the challenge, and 2 have an approved statement.

| Result | Lean declaration | Proof | Challenge comparison | Statement review | Correspondence with the paper |
|---|---|---|---|---|---|
| [The parameter lemma (Lemma 2.1)](../../vault/Papers/GomesPimentelSanchezMorgado2015/GPSM15-Lemma-Parameters.md) | `SubquadraticMFGParameters.Theorems.admissible_of_lt_threshold` | Proved | pass | approved | restricted |
| [The threshold exceeds 2/(d-2)](../../vault/Papers/GomesPimentelSanchezMorgado2015/GPSM15-Remark-Threshold.md) | `SubquadraticMFGParameters.Theorems.two_div_lt_threshold` | Proved | pass | approved | generalized |

**Proof** says whether a proof with the challenge's exact name and statement compiles here, using no axiom but `propext`, `Classical.choice` and `Quot.sound`. **Challenge comparison** is `check_challenge`: the proved statement is the challenge's, which states its own definitions and imports Mathlib only. **Statement review** is the audit of the statement against the paper by model families that didn't write it (section 7 of `plan.md`). **Correspondence** is the registry's record: `exact`, `restricted`, `generalized` or `mismatch`.

The statements rest on 2 definitions of this package, 1 of them approved: `vault/Papers/GomesPimentelSanchezMorgado2015/`.

### Where a statement differs from the paper

- **techlemma**, [The parameter lemma (Lemma 2.1)](../../vault/Papers/GomesPimentelSanchezMorgado2015/GPSM15-Lemma-Parameters.md) (restricted): The formal statement covers exponents strictly below the displayed bound, where the paper claims a range reaching strictly above it. It also chooses beta_0 of Section 10 with the other parameters, takes the dimension real, and states the ranges of gamma and alpha that the paper leaves to its assumptions A7 and A4.
- **lines 527 to 532**, [The threshold exceeds 2/(d-2)](../../vault/Papers/GomesPimentelSanchezMorgado2015/GPSM15-Remark-Threshold.md) (generalized): The same inequality, for a real dimension greater than 2.

### Findings about the source

`paper_registry/GomesPimentelSanchezMorgado2015.toml` records 4 findings about the paper, 4 of them open. Misprints are in `paper_registry/misprints/GomesPimentelSanchezMorgado2015.md`.

- `SUB-A10-COMPUTATION` (source-error): Assumption A10, label alphaimp, lines 534 to 538, and Lemma techlemma, lines 516 to 525
- `SUB-LRSQC2-CONSTANT` (source-error): Lemma lrsqc2, lines 1598 to 1608
- `SUB-COR2SEC10-EXPONENT` (source-error): Corollary cor2sec10, lines 1850 to 1874
- `SUB-MHOLDER-MORREY` (source-error): Proposition mholder, lines 2239 to 2273

### Check it yourself

From the top of the repository, once the pinned dependencies are in place (`docs/SETUP.md`):

```bash
python3 tools/mfg.py verify-paper GomesPimentelSanchezMorgado2015
```

It builds this package against the library, compares each proved theorem with its challenge, and lists the axioms the proofs use. It changes no record.
<!-- paper-status:end -->

## Background

This package holds a parameter lemma of the paper and the remark after it: results toward the paper's existence theory, and not that theory. The paper proves Lemma 2.1 with Mathematica. The proof here is by hand, and is written out in `docs/drafts/2026-11-18-gpsm-lemma-2-1.md`, with the ways the statement differs from the paper.

Not here: the paper's main theorems and its assumptions A1 to A10, and the literal form of Lemma 2.1, which claims a bound strictly above the printed expression.
