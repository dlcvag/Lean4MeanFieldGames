# AlmadehBakaryanGomesUcer2026

The companion package for Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*. Its record is `paper_registry/AlmadehBakaryanGomesUcer2026.toml`, its notes are in `vault/Papers/AlmadehBakaryanGomesUcer2026/`, and "Paper packages" in section 2 of `plan.md` gives the rules.

| Path | Holds |
|---|---|
| `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean` | The statement: every definition and the main theorems, in one file that imports Mathlib only |
| `lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean` | An identical copy of those definitions, for the proofs to use |
| `lean/Papers/AlmadehBakaryanGomesUcer2026/` | Proofs, which may use the Lean4MFG library |

Build it from this folder, after the library is built:

```bash
lake build
```

<!-- paper-status:start -->
## Status

Written by `python3 tools/mfg.py papers --write` from `docs/ledger.csv` and `paper_registry/AlmadehBakaryanGomesUcer2026.toml`: don't edit between the markers. The same facts are in `formalization.yaml`, for a program to read.

Of the 6 results tracked here, 6 are proved, 6 pass the comparison with the challenge, and 6 have an approved statement.

| Result | Lean declaration | Proof | Challenge comparison | Statement review | Correspondence with the paper |
|---|---|---|---|---|---|
| [The stationary example (Example 2.5)](../../vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Example-Stationary.md) | `RankingMFPChallenge.Theorems.example_stationary` | Proved | pass | approved | restricted |
| [Existence of weak solutions (Theorem 1.6)](../../vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Existence-Weak.md) | `RankingMFPChallenge.Theorems.existence_weak` | Proved | pass | approved | exact |
| [Linking Lemma, from the game to the potential (Lemma 2.4 (ii))](../../vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Linking-MFP-To-Potential.md) | `RankingMFPChallenge.Theorems.linking_mfp_to_potential` | Proved | pass | approved | exact |
| [Linking Lemma, from the potential to the game (Lemma 2.4 (i))](../../vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Linking-Potential-To-MFP.md) | `RankingMFPChallenge.Theorems.linking_potential_to_mfp` | Proved | pass | approved | exact |
| [Uniqueness for the associated problem (Theorem 1.2)](../../vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Uniqueness-Associated.md) | `RankingMFPChallenge.Theorems.uniqueness_associated` | Proved | pass | approved | exact |
| [Uniqueness for the ranking planning problem (Corollary 1.3)](../../vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Uniqueness-MFP.md) | `RankingMFPChallenge.Theorems.uniqueness_mfp` | Proved | pass | approved | exact |

**Proof** says whether a proof with the challenge's exact name and statement compiles here, using no axiom but `propext`, `Classical.choice` and `Quot.sound`. **Challenge comparison** is `check_challenge`: the proved statement is the challenge's, which states its own definitions and imports Mathlib only. **Statement review** is the audit of the statement against the paper by model families that didn't write it (section 7 of `plan.md`). **Correspondence** is the registry's record: `exact`, `restricted`, `generalized` or `mismatch`.

The statements rest on 17 definitions of this package, 17 of them approved: `vault/Papers/AlmadehBakaryanGomesUcer2026/`.

### Where a statement differs from the paper

- **ex:smooth_construction**, [The stationary example (Example 2.5)](../../vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Example-Stationary.md) (restricted): One explicit stationary instance of the construction, with T = 1, and not a statement of the paper: it is the non-vacuity check for the classical definitions.

### Examples and witnesses

- [`lean/Papers/AlmadehBakaryanGomesUcer2026/Example.lean`](lean/Papers/AlmadehBakaryanGomesUcer2026/Example.lean): Stationary smooth example for Ranking Mean-Field Planning Games.
- [The stationary example (Example 2.5)](../../vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Example-Stationary.md) (proved): For an explicit quadratic Hamiltonian and an affine density, the assumptions hold and an explicit potential is a classical solution of the associated problem. It concerns [Uniqueness for the associated problem (Theorem 1.2)](../../vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Uniqueness-Associated.md), [Linking Lemma, from the potential to the game (Lemma 2.4 (i))](../../vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Theorem-Linking-Potential-To-MFP.md).

### Findings about the source

`paper_registry/AlmadehBakaryanGomesUcer2026.toml` records 3 findings about the paper, 3 of them open. Misprints are in `paper_registry/misprints/AlmadehBakaryanGomesUcer2026.md`.

- `ABGU-HEMICONTINUITY-CITATION` (source-error): Theorem abstract existence theorem, lines 886 to 896
- `ABGU-POSITIVITY-WHERE` (deviation): Theorem uniq. assoc. prob., Corollary uniq. main prob., Lemma Linking Lemma and Definition def:weak_solution
- `ABGU-ESTIMATES-EPSILON-RANGE` (deviation): Proposition Estimates, lines 1206 to 1211, and its proof at lines 1255 and 1285

### Check it yourself

From the top of the repository, once the pinned dependencies are in place (`docs/SETUP.md`):

```bash
python3 tools/mfg.py verify-paper AlmadehBakaryanGomesUcer2026
```

It builds this package against the library, compares each proved theorem with its challenge, and lists the axioms the proofs use. It changes no record.
<!-- paper-status:end -->

## Background

The design choices, the stated divergences from the paper, the vacuity audit and the questions put to the owner, with the answers accepted on 19 November 2026, are in `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`.
