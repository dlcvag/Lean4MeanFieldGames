# Lean4MFG v0.1 release notes

Every number below is from `docs/ledger.csv` on the commit of the branch `release/v0.1` from which `v0.1` is made. The owner froze the release on 27 December 2026, and the figures were recomputed on that commit the same day. The branch is commit `9d9170f76` of `main`, frozen for the release on 22 December 2026, with two additions, each merged from `main` by the owner's decision of its day: the proofs of Theorems E.3 and E.5 of Tran's book, which landed on `main` on 24 December and were merged from its commit `45e9eab6a` on 26 December; and the exact forms of the three theorems of `FerreiraGomesUcer2025` with the supplementary results of `GomesUcer2026`, which landed on 26 December and were merged from the commit `0eb480856` on 27 December, with six notes on Taylor polynomials that are outside the scope. Later changes to the branch are to documentation and to the wording of notes and remarks only: no Lean file, challenge, review or row of the ledger has changed since.

## What Lean4MFG v0.1 is

Lean4MFG is a [Lean 4](https://lean-lang.org) formalization of the analysis and partial differential equations that mean-field games rest on, built on [Mathlib](https://github.com/leanprover-community/mathlib4). It has four libraries (`AnalysisBase`, `PDEBase`, `NumericsBase`, `MFG`) and one Lake package for each formalized paper. Every top-level result has a note in an Obsidian vault, and a book of results is generated from the notes that pass review.

`v0.1` is the first organized version. It is a chosen scope, finished, and not everything: the rest of the repository is published with it as work in progress, and the status edition of the book marks it as such. `v0.1` covers 23 chapters and papers: seven of `AnalysisBase`, one of `NumericsBase`, five of `PDEBase`, five of `MFG`, and five papers. It also covers every numbered result of Tran's book *Hamilton–Jacobi Equations: Theory and Applications* (2021), stated in the library chapters where each belongs. The rest of `NumericsBase` and `MFG`, and the other chapters, are outside the scope.

A reusable `MFG` core, with one stationary existence-and-uniqueness theorem that a user can apply, is the aim of `v0.2`, not of `v0.1`. The milestones after it, and the foundation work planned beside them, sixteen tracks from elliptic and parabolic equations, viscosity solutions and stochastic calculus to optimal transport, finite-state games, numerical analysis and calculus on spaces of measures, are in [ROADMAP.md](../ROADMAP.md). What `v0.1` offers for mean-field games is the analysis underneath, five checked `MFG` chapters, and the paper packages.

## What is in the scope

The scope was chosen on 29 November 2026 and amended on 5, 7, 9 and 13 December (section 4 of [RELEASE_CHECKLIST.md](../RELEASE_CHECKLIST.md) and [scope.toml](scope.toml)). "Finished" means every note in a chapter is approved by its panel, none is stale, and no objection is left unanswered. A theorem in the scope may still be unproved. It then ships as an open target, with its challenge. The table counts every note (theorems and definitions). "Proved" counts theorems with a checked proof. "Not approved" counts notes that are pending or stale. Figures are from the ledger of the release branch on 27 December 2026: the commit `9d9170f76` frozen on 22 December, with the merges of 26 and 27 December.

| Part | Chapter or paper | Notes | Theorems | Proved | Approved | Not approved |
|---|---|---|---|---|---|---|
| AnalysisBase | BoundedVariation | 82 | 74 | 74 | 82 | 0 |
| AnalysisBase | FixedPoints | 4 | 4 | 4 | 4 | 0 |
| AnalysisBase | TimeSpaces | 19 | 15 | 15 | 19 | 0 |
| AnalysisBase | Convex | 177 | 159 | 159 | 177 | 0 |
| AnalysisBase | FunctionalAnalysis | 145 | 137 | 137 | 145 | 0 |
| AnalysisBase | Lp | 179 | 151 | 151 | 179 | 0 |
| AnalysisBase | Sobolev | 184 | 168 | 168 | 184 | 0 |
| NumericsBase | Schemes | 17 | 11 | 11 | 17 | 0 |
| PDEBase | Control | 84 | 55 | 53 | 84 | 0 |
| PDEBase | Elliptic | 22 | 21 | 21 | 22 | 0 |
| PDEBase | FokkerPlanck | 50 | 50 | 50 | 50 | 0 |
| PDEBase | HamiltonJacobi | 259 | 200 | 185 | 259 | 0 |
| PDEBase | Parabolic | 29 | 17 | 17 | 29 | 0 |
| MFG | LinearQuadratic | 18 | 18 | 18 | 18 | 0 |
| MFG | Systems | 12 | 5 | 5 | 12 | 0 |
| MFG | Weak | 9 | 5 | 5 | 9 | 0 |
| MFG | TimeDependentExistence | 3 | 3 | 3 | 3 | 0 |
| MFG | Uniqueness | 33 | 30 | 30 | 33 | 0 |
| Papers | AlmadehBakaryanGomesUcer2026 | 23 | 6 | 6 | 23 | 0 |
| Papers | AshrafyanGomes2026 | 76 | 32 | 32 | 76 | 0 |
| Papers | FerreiraGomesUcer2025 | 34 | 7 | 7 | 34 | 0 |
| Papers | GomesRicciardi2026 | 15 | 2 | 2 | 15 | 0 |
| Papers | GomesUcer2026 | 37 | 7 | 7 | 37 | 0 |
| | **Total on the release branch** | **1,511** | **1,177** | **1,160** | **1,511** | **0** |

In the scope on the release branch: 1,511 notes, 1,177 theorems, 1,160 of them with a checked proof, and all 1,511 notes approved, none stale. The seven open targets of 11 December are all proved: the six `BoundedVariation` theorems, among them `BD-Trace-Theorem` and `BD-Compact-Embedding`, and `FGU-Theorem-Weak-Growth`. Two of the nineteen open targets of the frozen commit, the representation formulas of Tran's Appendix E (`State-Constraint-Representation-Formula`, Theorem E.3, and `Dirichlet-Representation-Formula`, Theorem E.5), were proved on `main` on 24 December and are merged. Seventeen theorems in the scope are open targets, all from Tran's book, each stated with an approved note and a challenge and shipped without a proof:

- Chapter 1, rates for vanishing viscosity: `Static-Viscous-Rate-Adjoint-Method`, `Static-Viscous-Rate-Convex-Averages`.
- Chapter 6: `Optimal-Rate-Two-Dimensions` (Theorem 6.26).
- Chapter 7, Mather measures and the nonlinear adjoint method: `Closed-Minimizing-Is-Mather`, `Closed-Minimizing-Lipschitz-Graph`, `Viscous-Cell-Problem-Properties`, `Viscous-Adjoint-Mather-Measure`, `Viscous-Cell-Hessian-Adjoint-Bound`, `Regularized-Cauchy-Existence`, `Regularized-Cauchy-Gradient-Bound`, `Regularized-Cauchy-Closeness`, `Backward-Adjoint-Kernel-Existence`, `Backward-Adjoint-Mather-Measure`, `Stationary-Adjoint-Density-Existence`, `Mather-Measure-Comparison`.
- Appendix G, global characteristics: `Global-Characteristic-Bound`, `Global-Characteristic-Unit-Level`.

Notes in the book of results, over the whole repository: 1,813.

**`AshrafyanGomes2026` joins the scope, and its package has landed.** The paper is public as arXiv:2611.07837. Its second version, posted on 21 December 2026, is the revision the authors made after the formalization: the changes are to proofs and wording, or bring the statements to what the Lean already proved. The package was formalized from the authors' file of 29 November 2026, and the results that landed on 21 December from the revision, whose text is that of arXiv v2. The registry's source hash names the file of 29 November, against which the audits of the notes were recorded, and stays so for `v0.1`. The package landed on `main` on 10 December 2026. The ledger lists 76 notes: 44 definitions and 32 theorems, all 32 with a checked proof, and all 76 approved. The parts that were not stated on 11 December are now stated and proved: the results of Section 5, through the library's functions of bounded deformation, the minimality claims of Propositions 6.1 and 6.3 and the non-minimality of Section 6.4 (17 December), and the projection of Proposition 4.4 and equation (4.16) on any domain (20 December). Six more results landed on 21 December: the inclusion of the admissible class in the relaxed class and the Lebesgue decomposition of the relaxed energy (Section 5.1), the reduction of the total collision functional to `J` (Section 4.2), compactness with a fixed trace (Section 4.4), the radial flow of Proposition 6.1 in either direction, and the existence of a minimizer for the saddle problem on a disk (Section 6.4). The targets are in two challenge files: 13 main results, and 37 supplementary statements. No statement of the package is restricted relative to the paper: eighteen match it exactly and fourteen are generalized. The package's misprint list is `paper_registry/misprints/AshrafyanGomes2026.md`. A Palomar export of its 13 main results was made on 22 December 2026.

**All of Tran's *Hamilton–Jacobi Equations: Theory and Applications* joins the scope.** The owner decided on 13 December 2026 that every numbered result of the book that is not expository, and not already in Mathlib or TauCeti, is stated in `v0.1`, with an approved note and a challenge target, and that what is unproved at the freeze ships as an open target ([TRAN2021_PLAN.md](../TRAN2021_PLAN.md), section 18). The results stay in the library chapters, mostly `PDEBase/HamiltonJacobi` and `PDEBase/Control`; the standalone package `Books.Tran2021` waits for `v0.2`. On 27 December 2026, 240 theorems of the ledger cite the book (a result with several parts is often stated in several notes, and lemmas the book proves inside a proof have notes of their own), 223 of them have a checked proof, and all are approved. The 17 that are not proved are the open targets listed above. The formalization used the author's LaTeX source of 2020, and not the published volume, and we are grateful to Hung Tran for agreeing to this release. Where a formal statement had to choose a reading, the choice is recorded, in `paper_registry/misprints/Tran2021.md` for notation and in `paper_registry/Tran2021.toml` for points that bear on a statement, which stay open for the author to judge. Two examples: the Hopf formula (Theorem 3.14) is stated for every convex Lipschitz initial datum, which is what the book's proof gives, and Lemma 7.20 is stated in the form that its proof establishes, for the derivative at time 0. Theorems 7.19 and 7.21, whose proofs in the book use that lemma, keep the book's statements and are open targets, to be proved by another route.

Whole repository, 27 December 2026: 1,880 notes, 1,466 theorems, 1,447 of them with a checked proof, 1,866 notes approved and 14 pending. By part:

| Part | Notes | Theorems | Proof checked | Approved | Not approved |
|---|---|---|---|---|---|
| AnalysisBase | 1,053 | 926 | 926 | 1,040 | 13 pending |
| PDEBase | 470 | 360 | 343 | 470 | 0 |
| NumericsBase | 47 | 33 | 33 | 47 | 0 |
| MFG | 120 | 90 | 88 | 120 | 0 |
| Papers | 190 | 57 | 57 | 189 | 1 pending |

These are the figures in the "Current state" section of `AGENTS.md`, regenerated by `python3 tools/mfg.py state --write`.

Out of scope, published as work in progress: the Part I chapters Domains, Monotone and Transport, the Part II chapter Hyperbolic, `NumericsBase` except `Schemes`, the `MFG` chapters not listed above, and the two papers `GomesPimentelSanchezMorgado2015` and `GomesPimentelSanchezMorgado2016`.

## What the `MFG` chapters and the paper packages prove

This section says what each `MFG` chapter and each package states and proves, from the challenge files and the ledger (27 December 2026). "Approved" is as defined below.

**The `MFG` chapters.** `LinearQuadratic` (18 notes, all 18 theorems proved), `Systems` (12 notes, 5 theorems proved), `Weak` (9 notes, 5 theorems proved) and `Uniqueness` (33 notes, 30 theorems proved) have all notes approved.
- **`TimeDependentExistence` is not an existence result.** Its three notes are a priori energy estimates for given solutions of the time-dependent system. They say nothing about whether a solution exists.
- **`Uniqueness`.** Several of its theorems are project lemmas: variants of the Lasry–Lions arguments of their sources. Each note's Fidelity section lists the differences.

**Papers.**
- **`AlmadehBakaryanGomesUcer2026`.** Six theorems, all proved and approved: uniqueness for the ranking planning problem, existence of a weak solution of the associated potential problem, the two linking lemmas between the planning problem and the potential problem, uniqueness for the associated problem, and a stationary example.
- **`GomesUcer2026`.** Seven theorems, all proved and approved. The four main theorems: weak existence, weak solutions are strong, existence of a maximal value function, and existence of a strong solution pair. Three supplementary results, in a second challenge file, landed on 26 December: the distributional Hamilton–Jacobi inequality of Definition 1.1 is equivalent to the pair of conditions the package uses; MFG-solutions and VI-solutions are the same under the integrability bounds, as Definition 1.7 asserts; and Assumptions 2 to 6 as printed, with the Euclidean norm, imply the forms the main theorems use, which is a project lemma that the paper doesn't state.
- **`FerreiraGomesUcer2025`.** Seven theorems, all proved and approved. The three target theorems: strong existence under congestion growth, strong existence under simple power growth, and existence of a weak solution under weak growth (task `FGU-MAIN-WEAK`), which was an open target on 11 December. A second challenge file, `Exact.lean`, states the same three theorems in the paper's own terms, with a Lebesgue measurable Hamiltonian and Euclidean norms, and the limit of the Hamiltonian at zero density; all four landed on 26 December.
- **`GomesRicciardi2026`.** Two theorems, both proved and approved, and 15 notes in all. The package ships `thm:mainalt`, the rectangular theorem: existence of a weak solution on a box, and uniqueness of the density. It does not ship the paper's smooth-domain theorem `thm:main`, which is not formalized. The paper's misprints are in `paper_registry/misprints/GomesRicciardi2026.md`, and the departures from the printed proof that the owner accepted on 24 November 2026 are in section B of `docs/GR_GU_QUESTIONS.md` and in the Fidelity sections of the two theorem notes.
- **`AshrafyanGomes2026`.** Thirty-two theorems, all proved and approved, covering every section of the paper. See above.
- **`GomesPimentelSanchezMorgado2015` and `GomesPimentelSanchezMorgado2016`** (out of scope, work in progress). These two packages are parameter and threshold lemmas toward their papers. They are not existence theories. The 2015 package defines a threshold `T(γ, d)` and a set of admissible exponents, and proves that every `α` below the threshold is admissible and that `2/(d-2)` is below the threshold (for `d > 2`, `1 < γ < 2`). The 2016 package proves that, for `d > 2`, `0 ≤ μ < 1` and `0 < α < 2/(d(1+μ)-2)`, a list of auxiliary parameters satisfying the paper's inequalities exists. Neither package states or proves the paper's existence or regularity results.

**GPSM statements to re-audit.** The release plan said three statement reviews of the GPSM packages were stale. On 22 December the ledger shows no GPSM note stale: the 2015 definition `GPSM15-Admissible-Exponents` is pending, with a Codex objection of 28 November unanswered, and the other four GPSM notes are approved. Both packages are out of scope, so this does not block the release.

## How a result is checked

Three claims are kept apart, and a result can have any combination of them. The README defines them in full.

- **Proved.** The Lean proof compiles with no `sorry`. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are allowed, and the declarations replay through Lean's kernel. The library bans `native_decide`, `unsafe`, `extern`, `implemented_by` and metaprogramming, and a checker rejects them before compiling.
- **Challenge checked.** The proof proves a statement written independently in a file under `Challenges/`. A library challenge imports only Mathlib and two small layers of the library, `Spec` for definitions and `Interface` for what a statement may use, and never reaches its own proof. For a paper, the challenge states its own definitions and stands alone: it imports only Mathlib and TauCeti, never this library. A comparison tool checks that the proved statement matches the target, so a proof of a different statement is caught. A challenge is a contract: it is never weakened to make a proof work.
- **Approved.** The note's statement was audited for fidelity to its source, a book or a paper: does the Lean say what the mathematics says, with every hypothesis accounted for and no vacuous reading (for example `fderiv` is 0 where a function is not differentiable, and division by 0 is 0)? A panel of agent audits decides: a passing audit of the current version of the note from every model family except the family that wrote it. An audit is recorded against a fingerprint of the note and its Lean, and is refused if either changed since.

**"Approved" means audited by independent AI systems.** It is useful evidence and not a refereed result. A person's own approval is a separate record that the owner may add, and nothing waits for it, so `v0.1` does not require it. A statement can be approved and not yet proved, and a proof can be checked while its statement still awaits an audit. Each misprint found in a source is listed in `paper_registry/misprints/`, and the audits' written comparisons are in `reviews/`.

## Known limits

- **Stepping stones.** The note `Marcinkiewicz-Interpolation` proves only the diagonal case, and is marked as a stepping stone toward Folland's Theorem 6.28 (ruling R11). The full theorem, off-diagonal exponents included, is now proved and approved as `Marcinkiewicz-Interpolation-Theorem`; the diagonal note stays, as the stepping stone it says it is.
- **Open p = ∞ endpoints.** Several Lp and Sobolev results are proved only for finite exponents. They follow the owner's ruling R12 of 4 December 2026: drop `p ≠ ⊤` from the existing targets, each with a logged reason, once a branch proves both cases. Until then these notes are open at the endpoint.
- **Unproved theorems in the scope.** On the release branch, 1,177 theorems in the scope and 1,160 proved: the seventeen open targets, all from Tran's book, are named above. They ship with their challenges.
- **Pending and objected notes.** In the scope on the release branch, every note is approved and none is stale (27 December 2026). No objection is open against the current version of a note in the scope. Two objections recorded against the current versions of `Closable-Operator-Sequential-Criterion` and `Interval-Dirichlet-Classical-Regularity` (27 November) were answered by stating, in each note's Fidelity section, the restriction it raised: real scalars only, and the classical clause of Brezis's Proposition 8.16 only. Outside the scope, 14 notes are pending: 13 in `AnalysisBase` and `GPSM15-Admissible-Exponents`.
- **`MFG` and papers.** The `TimeDependentExistence` notes are estimates, not existence results. `GomesRicciardi2026` ships the rectangular theorem only.
- **A reusable `MFG` core** is the aim of `v0.2`, with one stationary existence-and-uniqueness theorem and two paper packages related to the library.
- **Tran's book in library form.** The book's results are in the library chapters, not in a package of their own, which waits for `v0.2`. Seventeen are open targets, and the readings chosen are recorded.
- **Deferred to `v0.2`.** The reusable `MFG` core above; a handful of attribution headers (`docs/release/ATTRIBUTION_AUDIT.md`); and an optional move of more cylinder trace definitions into `Spec` (R14). They are tasks under `tasks/`.
- **Reading status.** A formal statement can differ from its printed source where the source has a misprint; the notes say which reading is used.

## How to build

Read the [README](../../README.md) (section "Build") and [CLEAN_BUILD.md](CLEAN_BUILD.md). In outline, you need Git, elan, Python 3.11 or later and about 45 GB of disk, and the shared Mathlib store is created once. Then:

```bash
python3 tools/mfg.py link-store
python3 tools/mfg.py doctor
LEAN_NUM_THREADS=4 lake build
LEAN_NUM_THREADS=4 lake build Challenges
```

`LEAN_NUM_THREADS=4` keeps the build within 48 GB of memory; raise it if you have more.

Each paper builds in its own folder under `examples/`. `python3 tools/mfg.py check` runs every gate and is slow. Never run `lake update`: the Mathlib pin moves only in a dedicated upgrade. A clean build from an empty home was run on 26 December 2026, on a snapshot of the release branch, and passed after one step that `docs/SETUP.md` then lacked and now has: [CLEAN_BUILD_RUN_1.md](CLEAN_BUILD_RUN_1.md) records it. A second run on 27 December followed the corrected instructions and passed as written, in about three hours and 42 GB of disk: [CLEAN_BUILD_RUN_2.md](CLEAN_BUILD_RUN_2.md).

## License and attribution

The code is released under the Apache License 2.0 ([LICENSE](../../LICENSE)). Dependencies are Mathlib and TauCeti, pinned in the checked-in manifests, and reached through an interface layer. Nothing is copied out of them. Some files were adapted from other projects, with their copyright lines kept and the changes stated in each file. [NOTICE.md](../../NOTICE.md) lists each adapted file with its source and license. We thank Scott Armstrong, whose Lean repositories are a source of general theory here and may be adapted with attribution; `v0.1` contains no file adapted from them, and ideas from his tooling shaped the checks and audits. The README's "Related work" section names his repositories and the other Lean projects close to this one. To cite the repository, use [CITATION.cff](../../CITATION.cff).

## Contact and contributing

[CONTRIBUTING.md](../../CONTRIBUTING.md) says how to contribute. For other questions: diogo.gomes@kaust.edu.sa.
