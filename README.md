# Lean4MFG

Lean4MFG is a [Lean 4](https://lean-lang.org) formalization of the analysis and partial differential equations that mean-field games rest on, built on [Mathlib](https://github.com/leanprover-community/mathlib4). It is organized as four libraries:

- `AnalysisBase`: measure theory and $L^p$ spaces, functional and convex analysis, monotone operators, Sobolev spaces, functions of bounded variation.
- `PDEBase`: elliptic, parabolic and other equations, and Hamilton–Jacobi theory.
- `NumericsBase`: numerical methods.
- `MFG`: mean-field game systems and their theory.

Lean4MFG is the project's short name. Its repository is [`Lean4MeanFieldGames`](https://github.com/dlcvag/Lean4MeanFieldGames).

Each formalized paper is its own Lake package under `examples/`, built against the libraries. Every top-level result has a note in an Obsidian vault, and a book of results is generated from the notes that pass review.

The project is under active development. Much of the analysis is proved, the PDE and mean-field game layers are smaller, and the paper packages are at different stages. Read the status of each result before relying on it.

## Three flagship theorems

These three results show what the paper packages prove. Each statement is a challenge that imports only Mathlib and TauCeti. The Lean proof matches it exactly. "Approved" means audited by independent AI systems, as defined below, and is not a refereed result. Status is as recorded in [docs/ledger.csv](docs/ledger.csv) on the release branch of `v0.1` on 27 December 2026.

### 1. Ranking planning problem: uniqueness and existence

Package `AlmadehBakaryanGomesUcer2026`. Challenge: [`examples/AlmadehBakaryanGomesUcer2026/Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`](examples/AlmadehBakaryanGomesUcer2026/Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean).

Take `T > 0`, a Hamiltonian `H(x, p)` on `[0,1] × ℝ` that is `C¹`, superlinear in `p` and strictly convex in `p` (with `D_pH` also `C¹`), and `C¹` boundary densities `m₀`, `m_T` on `[0,1]` that are positive and have integral 1.

- **Uniqueness.** Two classical solutions `(u₁, m₁)` and `(u₂, m₂)` of the planning problem on the closed rectangle, both with `m > 0`, have `m₁ = m₂`, and `u₁ = u₂ + c` for one constant `c`. Lean: `RankingMFPChallenge.Theorems.uniqueness_mfp`. Ledger: proof checked, challenge check pass, review approved.
- **Existence.** If `H` also satisfies two growth conditions on its Lagrangian (an upper bound on `D_vL` and a lower bound on `L`, each with exponents above 1), the associated problem for the potential `φ` has a weak solution of bounded variation. The solution is a weak solution of the potential problem, not a classical solution of the game. Lean: `RankingMFPChallenge.Theorems.existence_weak`. Ledger: proof checked, challenge check pass, review approved.

### 2. Variational-inequality characterization of Gomes–Üçer

Package `GomesUcer2026`. Challenge: [`examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/MainTheorems.lean`](examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/MainTheorems.lean).

The setting is the time-dependent mean-field game on the cylinder over the periodic unit cube in dimension `d ≥ 1`, with a Hamiltonian `H(t, x, p, m)` that is measurable in `(t, x)` and continuous in `(p, m)`. It is assumed monotone and to have power growth with exponents `α`, `β`. The theorems below use the paper's further assumptions on the Hamiltonian, which the notes list one by one. The Lean uses the cube model of the torus and bounded variation by witnesses, as the notes record.

- **Weak existence.** Under monotonicity, power growth, and either a Lagrangian lower bound or a strictly positive initial density, a solution of the variational inequality (a VI-solution) exists, with the paper's integrability bounds. Lean: `TimeDependentMFGChallenge.Theorems.weak_exists`.
- **Weak is strong.** Under a further assumption that the highest-order terms are free, a VI-solution with those bounds and the Hamilton–Jacobi upper bound is a solution of the mean-field game system. Lean: `TimeDependentMFGChallenge.Theorems.weak_is_strong`.
- **Maximal solution.** Under that assumption and two more, for a density `m` in `L^β` whose class of value functions is nonempty, there is a largest value function `u*`, and the value functions are exactly the subsolutions that agree with `u*` where `m > 0` and have the same initial trace on `{m₀ > 0}`. Under semi-strict monotonicity and a joint assumption, two such densities are equal almost everywhere. Lean: `TimeDependentMFGChallenge.Theorems.maximal_u_exists`. The same package also proves `strong_exists` (existence and maximality of a regular solution pair).

Ledger: all four are proof checked, challenge check pass, review approved.

### 3. Strong existence under congestion growth

Package `FerreiraGomesUcer2025`. Challenge: [`examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean`](examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean).

Take `d ≥ 1` and a periodic potential `V` in `L^{β̄'}` of the unit cube. Take a Hamiltonian `H(x, p, m)` with `D_pH` satisfying a monotonicity inequality in `(p, m)`, and the congestion growth bounds: an upper bound on `H(x, 0, m)`, an upper bound on `‖D_pH‖`, and a lower bound on `H`, each with explicit powers of `m` and `‖p‖`. A continuous flux `J` extending `D_pH` to zero mass is supplied. Then there are `m`, `u` and a gradient field `Du` forming a strong solution (a Hamilton–Jacobi condition and a transport condition) with `m ≥ 0` in `L^{β̄}` and `Du` the weak gradient of `u` in `L^{γ̄}`.

Lean: `StationaryMFGChallenge.Theorems.Congestion.thm_main_congestion_growth_paper`. Ledger: proof checked, challenge check pass, review approved.

## What "proved", "challenge checked" and "approved" mean

These are three separate claims, and a result can have any combination of them.

| Status | What it says |
|---|---|
| **Proved** | The Lean proof compiles, uses no `sorry` and only the axioms `propext`, `Classical.choice` and `Quot.sound`, and its declarations replay through Lean's kernel. This says nothing about whether the statement means what its source says. |
| **Challenge checked** | The proof proves a statement that was written independently in `Challenges/`. A library challenge imports only Mathlib and two small layers of the library, `Spec` for definitions and `Interface` for what a statement may use, and never reaches its own proof. A paper's challenge imports only Mathlib and TauCeti, never this library. The proof must match that statement exactly. This guards against proving a different statement from the one intended. |
| **Approved** | The note's statement was audited for fidelity to its source (a book or paper): does the Lean statement say what the mathematics says, with every hypothesis accounted for and no vacuous reading? A panel of audits does this, with a passing audit from every model family other than the one that wrote the statement. See section 7 of [plan.md](plan.md). |

**Approvals are agent audits.** They are not a person's review. The owner may also record a personal approval, and nothing waits for it. Treat "approved" as "audited by independent AI systems", which is useful evidence and not a refereed result. A statement can be approved and not yet proved, and a proof can be checked while its statement still awaits an audit.

**When the kernel replay and the axiom check run.** Lean's kernel checks every declaration when it is compiled. Independently, each change merged into `main` is replayed through the kernel for every module whose compiled content, or anything it depends on, is new, and the whole library is replayed from nothing daily and before each release. The check that no result uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound` runs on the same schedule. Each tagged release passes the full check, so nothing in a release rests on an earlier result of either one. Section 4 of [plan.md](plan.md) has the details.

[docs/ledger.csv](docs/ledger.csv) is the generated record of every result's status. Nobody edits it by hand. The book of results contains only the results admitted under section 3 of [plan.md](plan.md), and the definitions they use. The status edition of the book shows every result, labelled proved, in progress, queued or false.

## Current figures

On 27 December 2026, the ledger held about 1,880 notes. More than 1,460 are theorems, more than 1,440 of those have a checked proof, and more than 1,860 notes are approved. These figures are approximate. The live figures are in the "Current state" section of [AGENTS.md](AGENTS.md), which the command `python3 tools/mfg.py state` recomputes from the files without building anything, and in the ledger.

## Build

Prerequisites: Git, [elan](https://github.com/leanprover/elan) (which installs the pinned Lean), Python 3.11 or later, and about 45 GB of disk: the shared Mathlib store takes about 14 GB, a build of the libraries and challenges about 23 GB, and the paper packages about 4 GB. A LaTeX installation is needed only to build the book. The project reads Mathlib and TauCeti from one shared, read-only store outside the checkout, so a new machine creates that store once and then links to it. [docs/SETUP.md](docs/SETUP.md) has the steps.

With the store in place:

```bash
python3 tools/mfg.py link-store
python3 tools/mfg.py doctor
LEAN_NUM_THREADS=4 lake build
LEAN_NUM_THREADS=4 lake build Challenges
```

`LEAN_NUM_THREADS` limits how many files Lake compiles at once. Without it Lake uses every core, and on a machine with 16 cores and 48 GB of memory that build ran far into swap. Four jobs fit in 48 GB; raise the number if you have more memory.

Each paper package builds in its own folder, against the libraries:

```bash
cd examples/FerreiraGomesUcer2025 && LEAN_NUM_THREADS=4 lake build
```

To run every gate (builds, challenge comparison, kernel replay, record checks) and the tooling tests:

```bash
python3 tools/mfg.py check
python3 -m unittest discover -s tests
```

`check` is a full build of everything and is slow. Never run `lake update` or change `lean-toolchain`: the Mathlib pin moves only in a dedicated upgrade task. Run `python3 tools/mfg.py --help` for the commands.

## Layout

| Path | Contents |
|---|---|
| `lean/` | Library code: `AnalysisBase`, `PDEBase`, `NumericsBase`, `MFG`. No `sorry`. |
| `Challenges/` | Independent target statements that proofs are compared against |
| `examples/<Slug>/` | One Lake package per paper, with its own `lean/` and `Challenges/` |
| `vault/` | The Obsidian vault: one note per top-level result or definition |
| `book/` | The list of parts and chapters, and generated output |
| `bibliography/` | The canonical bibliography |
| `paper_registry/` | The papers and books being formalized, and `misprints/`, a list of misprints found in each source |
| `docs/ledger.csv` | Generated record of every result's status |
| `docs/` | Setup, design notes and proposals |
| `tools/`, `tests/` | The `mfg.py` tooling (standard-library Python) and its tests |
| `plan.md` | The plan and all the rules; it wins if anything conflicts |
| `pending_decisions.md` | The owner's recorded rulings on questions that came up, which notes and reviews cite by number (D1, R12). It is a working record of the private repository and is not part of the public release |
| `book.md` | The chapter map: where each kind of result belongs |

`lean/`, `Challenges/`, `vault/` and `book/` share one structure of parts and chapters, so a result has the same path at every level. The layers import in one direction: `AnalysisBase`, then `PDEBase`, `NumericsBase`, `MFG`, and then the papers. The library never imports a paper, and papers never import each other.

A paper's challenge stands alone: it states its own definitions and imports only Mathlib and TauCeti. Reusable mathematics a paper needs goes into the library.

## Dependencies and attribution

The Lean dependencies are Mathlib and [TauCeti](https://github.com/TauCetiProject/TauCeti), pinned in the checked-in manifests. Library statements reach them through an interface layer. Code is not copied out of Mathlib or TauCeti.

Some files were adapted from other projects, with their copyright lines kept and the changes stated in each file. [NOTICE.md](NOTICE.md) lists every adapted file with its source and license, and the ideas taken from other tooling. We thank Scott Armstrong, whose Lean repositories are a source of general theory here, and the authors of the Lean libraries this one stands on.

The code is released under the [Apache License 2.0](LICENSE). To cite the repository, use [CITATION.cff](CITATION.cff); GitHub's "Cite this repository" button reads it.

## Contributing

Contributions are welcome, from people and from coding agents. [CONTRIBUTING.md](CONTRIBUTING.md) says how to choose a task, how a change gets in, and what to run first. [AGENTS.md](AGENTS.md) holds the rules every contribution must follow, such as no `sorry` in the library and no changes to a challenge to make a proof work. If a statement looks false or misformalized, say so with a counterexample.

## Related work

[LeanMFG](https://github.com/Varifold-Lab/LeanMFG), by Varifold Lab, is an independent Lean 4 library for mean field games. It is computational: finite static and one-step games with exact rational arithmetic, and ports of numerical solvers. Lean4MFG is analytic: Sobolev spaces, elliptic and parabolic equations, existence and uniqueness for mean-field game systems, and formalized papers. The two projects share no code.

Scott Armstrong's Lean repositories formalize regularity theory for elliptic equations. [EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean) is a formalization of the regularity theory of divergence-form equations (Armstrong, Kuusi, Loher), and [DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi), by Scott Armstrong and Julia Kempe, of De Giorgi–Nash–Moser theory. His [page of Lean repositories](https://www.scottnarmstrong.com/lean-repositories/) lists these and others. With his agreement, Lean4MFG may adapt their code with attribution, and each adaptation gets a row in [NOTICE.md](NOTICE.md). `v0.1` contains no file adapted from them. Ideas from his [LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills) shaped this project's checks and audits, as NOTICE.md records.

[EllipticPDE](https://github.com/alejandro-soto-franco/EllipticPDE), by Alejandro Soto Franco, is a Lean 4 formalization of linear second-order elliptic equations: existence and uniqueness, the Gårding inequality, the Fredholm alternative, spectral compactness, interior H² regularity and interior Hölder continuity. Lean4MFG does not use it: it is not a dependency, and no code here comes from it. Code that an early version of this library ported from it was removed in November 2026 and proved again from other sources, as NOTICE.md records.
