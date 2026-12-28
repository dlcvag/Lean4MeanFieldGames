# FerreiraGomesUcer2025

The companion package for Ferreira, Gomes and Üçer, *Solving mean-field games with monotonicity methods in Banach spaces*. Its record is `paper_registry/FerreiraGomesUcer2025.toml`, its notes are in `vault/Papers/FerreiraGomesUcer2025/`, and "Paper packages" in section 2 of `plan.md` gives the rules.

| Path | Holds |
|---|---|
| `Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean` | The statement: every definition and the three main theorems, in one file that imports Mathlib only. It is `Challenge.lean` of the Palomar submission, `https://github.com/dlcvag/StationaryMFG-Palomar` at commit `580ce02`, byte for byte |
| `Challenges/Papers/FerreiraGomesUcer2025/Exact.lean` | The same three theorems in the paper's own terms, with `H` Lebesgue measurable and Euclidean norms, also importing Mathlib only |
| `lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`, `Spec/Exact.lean` | Identical copies of the definitions of the two files, for the proofs to use |
| `lean/Papers/FerreiraGomesUcer2025/` | Proofs, which may use the Lean4MFG library |

Build it from this folder, after the library is built:

```bash
lake build
```

`python3 tools/mfg.py book --paper FerreiraGomesUcer2025 --status-edition` prints this paper's own volume.

<!-- paper-status:start -->
## Status

Written by `python3 tools/mfg.py papers --write` from `docs/ledger.csv` and `paper_registry/FerreiraGomesUcer2025.toml`: don't edit between the markers. The same facts are in `formalization.yaml`, for a program to read.

Of the 7 results tracked here, 7 are proved, 7 pass the comparison with the challenge, and 7 have an approved statement.

| Result | Lean declaration | Proof | Challenge comparison | Statement review | Correspondence with the paper |
|---|---|---|---|---|---|
| [The Hamiltonian has a limit at zero density](../../vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Extended-Hamiltonian-Limit.md) | `StationaryMFGExact.tendsto_extendedH` | Proved | pass | approved | not recorded |
| [Strong solutions under congestion growth, in the exact form](../../vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Theorem-Congestion-Growth.md) | `StationaryMFGExact.exists_strongSolution_of_congestionGrowth` | Proved | pass | approved | exact |
| [Strong solutions under simple power growth, in the exact form](../../vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Theorem-Simple-Power-Growth.md) | `StationaryMFGExact.exists_strongSolution_of_powerGrowth` | Proved | pass | approved | exact |
| [Weak solutions under weak growth, in the exact form](../../vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Theorem-Weak-Growth.md) | `StationaryMFGExact.exists_weakSolution_of_weakGrowth` | Proved | pass | approved | exact |
| [Strong solutions under congestion growth](../../vault/Papers/FerreiraGomesUcer2025/FGU-Theorem-Congestion-Growth.md) | `StationaryMFGChallenge.Theorems.Congestion.thm_main_congestion_growth_paper` | Proved | pass | approved | not recorded |
| [Strong solutions under simple power growth](../../vault/Papers/FerreiraGomesUcer2025/FGU-Theorem-Simple-Power-Growth.md) | `StationaryMFGChallenge.Theorems.SimplePower.thm_main_simplePowerGrowth_paper` | Proved | pass | approved | not recorded |
| [Weak solutions under weak growth](../../vault/Papers/FerreiraGomesUcer2025/FGU-Theorem-Weak-Growth.md) | `StationaryMFGChallenge.Theorems.InfimalConvolution.thm_main_weak_power_growth_paper` | Proved | pass | approved | not recorded |

**Proof** says whether a proof with the challenge's exact name and statement compiles here, using no axiom but `propext`, `Classical.choice` and `Quot.sound`. **Challenge comparison** is `check_challenge`: the proved statement is the challenge's, which states its own definitions and imports Mathlib only. **Statement review** is the audit of the statement against the paper by model families that didn't write it (section 7 of `plan.md`). **Correspondence** is the registry's record: `exact`, `restricted`, `generalized` or `mismatch`.

The statements rest on 27 definitions of this package, 27 of them approved: `vault/Papers/FerreiraGomesUcer2025/`.

### Findings about the source

`paper_registry/FerreiraGomesUcer2025.toml` records 11 findings about the paper, 1 of them open. Misprints are in `paper_registry/misprints/FerreiraGomesUcer2025.md`.

- `FGU-CUBE-MODEL` (deviation): prob.smfg, the torus $\mathbb{T}^d$

### Check it yourself

From the top of the repository, once the pinned dependencies are in place (`docs/SETUP.md`):

```bash
python3 tools/mfg.py verify-paper FerreiraGomesUcer2025
```

It builds this package against the library, compares each proved theorem with its challenge, and lists the axioms the proofs use. It changes no record.
<!-- paper-status:end -->

## Background

The challenge is a verbatim copy of `Challenge.lean` of the Palomar submission (`https://github.com/dlcvag/StationaryMFG-Palomar`, commit `580ce02`), kept byte for byte. "Stationary MFG project" in its copyright header is Diogo Gomes's own work (owner's ruling of 4 December 2026).

The three theorems are also proved in the Palomar submission, whose proof hasn't been built or checked here. Its challenge builds here on the library's Mathlib pin, which differs from the submission's.

## What is still to do here

- **The comparator's file.** `comparator.json` is in the submission's repository, not here. `Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.json` has the same four keys.
