# GomesPimentelSanchezMorgado2016

The companion package for Gomes, Pimentel and Sánchez-Morgado, *Time-Dependent Mean-Field Games in the Superquadratic Case* (2016). Its record is `paper_registry/GomesPimentelSanchezMorgado2016.toml`, its notes are in `vault/Papers/GomesPimentelSanchezMorgado2016/`, and "Paper packages" in section 2 of `plan.md` gives the rules.

| Path | Holds |
|---|---|
| `Challenges/Papers/GomesPimentelSanchezMorgado2016/ParameterLemma.lean` | The statement of the parameter lemma, in one file that imports Mathlib only |
| `lean/Papers/GomesPimentelSanchezMorgado2016/ParameterLemma.lean` | Its proof |

There is no `Spec/` folder yet, because the statement has no definitions of its own.

Build it from this folder:

```bash
lake build
```

<!-- paper-status:start -->
## Status

Written by `python3 tools/mfg.py papers --write` from `docs/ledger.csv` and `paper_registry/GomesPimentelSanchezMorgado2016.toml`: don't edit between the markers. The same facts are in `formalization.yaml`, for a program to read.

Of the 1 results tracked here, 1 are proved, 1 pass the comparison with the challenge, and 1 have an approved statement.

| Result | Lean declaration | Proof | Challenge comparison | Statement review | Correspondence with the paper |
|---|---|---|---|---|---|
| [The parameter lemma (Lemma 7.2)](../../vault/Papers/GomesPimentelSanchezMorgado2016/GPSM16-Lemma-Parameters.md) | `SuperquadraticMFGParameters.Theorems.exists_parameters` | Proved | pass | approved | restricted |

**Proof** says whether a proof with the challenge's exact name and statement compiles here, using no axiom but `propext`, `Classical.choice` and `Quot.sound`. **Challenge comparison** is `check_challenge`: the proved statement is the challenge's, which states its own definitions and imports Mathlib only. **Statement review** is the audit of the statement against the paper by model families that didn't write it (section 7 of `plan.md`). **Correspondence** is the registry's record: `exact`, `restricted`, `generalized` or `mismatch`.

### Where a statement differs from the paper

- **techlemma**, [The parameter lemma (Lemma 7.2)](../../vault/Papers/GomesPimentelSanchezMorgado2016/GPSM16-Lemma-Parameters.md) (restricted): The formal statement adds the hypothesis that alpha is positive, which the paper leaves to its assumption on the coupling and without which the lemma is false. The dimension is real.

### Findings about the source

`paper_registry/GomesPimentelSanchezMorgado2016.toml` records 3 findings about the paper, 3 of them open. Misprints are in `paper_registry/misprints/GomesPimentelSanchezMorgado2016.md`.

- `SUPER-DIMENSION` (source-error): Lemma techlemma, lines 1306 and 1340; the proof of uReg1, step 4, lines 1193 to 1207
- `SUPER-PRAM1-CITATION` (source-error): Proposition pram1, proof, line 1121
- `SUPER-A7-LOWER-BOUND` (source-error): Assumption A7, label superq, lines 376 to 382

### Check it yourself

From the top of the repository, once the pinned dependencies are in place (`docs/SETUP.md`):

```bash
python3 tools/mfg.py verify-paper GomesPimentelSanchezMorgado2016
```

It builds this package against the library, compares each proved theorem with its challenge, and lists the axioms the proofs use. It changes no record.
<!-- paper-status:end -->

## Background

This package holds a parameter lemma of the paper: a result toward the paper's existence theory, and not that theory. The proof follows the paper's three cases, and the statement adds the hypothesis that the coupling exponent is positive.

Not here: the paper's main theorem and its assumptions A1 to A10.
