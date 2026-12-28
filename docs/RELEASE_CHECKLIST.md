# Checklist for making the repository public

What must be true before `main` is published, and what a first organized version, `v0.1`, contains. It was written on 29 November 2026, when the repository was private. The figures below are from that day: recompute them with `python3 tools/mfg.py state` before acting on them.

Only the scope in section 4 has been chosen so far. Tick each item as it lands.

## 1. What must not be published

- [ ] **Every formalized paper has a public version.** Each record in `paper_registry/` whose `kind` is a paper names a public preprint (`arxiv`) or a publication. A paper that doesn't is a draft, and [DRAFT_PAPERS.md](DRAFT_PAPERS.md) says it doesn't belong here: either its authors post it first, or its package, notes, book chapter, registry record, tasks, delegated packets, reviews and design documents move to the private drafts repository. Its general mathematics stays in the library.
- [ ] **No source files.** No book or paper PDF has ever been committed: `literature/` is ignored, and the only PDF in the history is the project's own announcement. Check again with `git log --all --diff-filter=A --name-only --format= -- '*.pdf'`.
- [ ] **No secrets.** Run a secret scanner, such as gitleaks, over the whole history. Machine files (`~/WorkLocal/lean4mfg/budget.toml`, Codex and Antigravity configuration) live outside the repository and stay there.
- [ ] **No private correspondence.** The email drafts in `docs/drafts/` are untracked. Keep them out of any commit: never `git add -A` there.
- [ ] **Quotations stay short.** Notes, inventories and misprint lists quote only the symbols needed to identify a passage, never a sentence of a copyrighted source (section 10 of `plan.md`). Spot-check the inventories in `paper_registry/inventory/`.

## 2. What to tidy

- [ ] **Local paths.** 446 tracked files contain an absolute path into the owner's home folder, mostly `delegated/*/TASK.md` and `REPORT.md`. Replace them with paths relative to the repository, or with `~/WorkLocal/...`, by a script, and teach the packet generator to write relative paths.
- [ ] **Working files at the top level.** Move or remove notes kept for the agents, such as `docs/history/antigravity_comments.md` and `pending_decisions.md`, or say in the README what they are.
- [ ] **Agent traffic.** `delegated/` and `comms/` record how the work was done. Keep them, or archive the finished ones; `reviews/` is the evidence of what was checked and stays.
- [ ] **Commit identity.** The history's commits carry the owner's personal email address, which GitHub shows publicly. Either accept that, or publish from a fresh history (section 3) with a GitHub no-reply address.

## 3. How to publish

Recommended: clean the private repository first, then create the public repository from one snapshot commit of the cleaned `main`, make it the repository everyone works in, and archive the private one. This removes a moved draft and the email address from the published history without rewriting this one, which would need a force push. The cost is that the public repository has no history before the snapshot; the archived private one keeps it.

**Decided by the owner on 27 December 2026.** The public repository is named `Lean4MeanFieldGames`, and Lean4MFG stays the project's short name. It receives one snapshot commit for each release, made by `tools/release/snapshot.py`. The private repository keeps the name `Lean4MFG` and stays the place of work: it isn't archived, and no clone's remote changes. This replaces "make it the repository everyone works in, and archive the private one" above.

Alternative: change this repository's visibility. That publishes the whole history as it is, so it is possible only if section 1 holds for every commit, not just for `main`.

Either way:

- [ ] Update the remotes of every clone, worktree and delegated clone, and of the paper packages' Palomar exports.
- [ ] Turn on branch protection for `main` and continuous integration, from the untracked `docs/drafts/2026-11-18-ci.yml`.
- [ ] Check `CONTRIBUTING.md` against how outside contributions will actually arrive.

## 4. The first organized version, `v0.1`

Proofs aren't the bottleneck. On the evening of 29 November 2026, 644 of 804 theorems had checked proofs and 686 of 959 notes were approved, with 269 reviews pending and 4 stale. So `v0.1` is a chosen scope, finished, not everything. The rest of `main` is published with it, as work in progress, which the status edition marks as such.

- [x] **Choose the scope.** Proposed and accepted by the owner on 29 November 2026, and amended the same day to put GomesUcer2026 in place of the two GomesPimentelSanchezMorgado papers:

  **"Finished" means:** every note in the chapter is approved by its panel and none is stale, and no objection is left unanswered. A theorem in the scope may still be unproved. It then ships as an open target, with its challenge, and the status edition shows it as queued. `v0.1` doesn't wait for it.

  **In scope.** Figures are from `docs/ledger.csv` on 29 November 2026:

  | Part | Chapter or paper | Notes | Approved | Not yet approved | Theorems proved |
  |---|---|---|---|---|---|
  | I | BoundedVariation | 48 | 48 | 0 | 41 of 43 |
  | I | FixedPoints | 4 | 4 | 0 | 4 of 4 |
  | I | TimeSpaces | 14 | 13 | 1 | 6 of 10 |
  | I | Convex | 126 | 101 | 25 | 112 of 120 |
  | I | FunctionalAnalysis | 124 | 107 | 17 | 112 of 120 |
  | I | Lp | 134 | 102 | 32 | 124 of 129 |
  | I | Sobolev | 132 | 93 | 39 | 110 of 125 |
  | II | Control | 5 | 5 | 0 | 5 of 5 |
  | II | Elliptic | 18 | 16 | 2 | 18 of 18 |
  | II | FokkerPlanck | 11 | 8 | 3 | 11 of 11 |
  | II | HamiltonJacobi | 24 | 19 | 5 | 10 of 19 |
  | II | Parabolic | 17 | 12 | 5 | 6 of 13 |
  | III | AlmadehBakaryanGomesUcer2026 | 23 | 23 | 0 | 6 of 6 |
  | III | FerreiraGomesUcer2025 | 24 | 21 | 3 stale | 2 of 3 |
  | III | GomesUcer2026 | 32 | 23 | 9 | 0 of 4 on `main`; all 4 proved on the unlanded branch `land/gu` |
  | | **Total** | **736** | **595** | **141** | **567 of 630 on `main`** |

  The scope's remaining work is these 141 notes, and 115 of them carry an objection: 92 from Codex, 19 from Antigravity and 13 from Claude. So fixing the objections is most of the work.

  **Stretch goal: Chapter 1 of Tran's *Hamilton–Jacobi Equations* (2021)**, added by the owner on 29 November 2026. It joins the scope only if, by mid-December:
  1. the owner accepts the citekey `tranHamiltonJacobiEquationsTheory2021`, which is now only in `bibliography/proposed.bib`;
  2. the Chapter 1 Lean has landed (about 45 library files citing the book are already on `main`, from the delegated packets);
  3. each Chapter 1 result has a vault note, which none has on 29 November;
  4. those notes are approved by their panels.
  The first-order part comes first. The vanishing-viscosity part follows the route in `docs/TRAN2021_PLAN.md`, on the branch `claude/tran-hj-book-b40cc6`. The rest of the book stays out of `v0.1`.

  **Amended on 5 December 2026: four MFG chapters join the scope** (decision V5). LinearQuadratic, Systems, Weak and TimeDependentExistence: 19 theorem notes, each with a challenge, 15 approved on 5 December and 4 awaiting Claude's audit. The TimeDependentExistence notes are a priori energy estimates for given solutions of the time-dependent system. They are not existence results, and the release notes say so. The Uniqueness chapter stays out of `scope.toml`: its challenges land with batch D, and at the freeze the release notes name the Uniqueness notes approved by then, while the rest wait for `v0.2`.

  **Amended on 7 December 2026: the MFG Uniqueness chapter joins the scope** (decision V6). Its challenges landed with batch D on 6 December, and on 7 December all 32 of its notes were approved and all 29 of its theorems had checked proofs. Several are project lemmas: variants of the Lasry–Lions arguments of their sources, each with its differences listed in its note's Fidelity section, and the release notes say so. The owner confirmed on 10 December 2026 that the chapter is in the scope of `v0.1`.

  **Amended on 7 December 2026: the paper GomesRicciardi2026 joins the scope** (decision V7, the owner's). On 7 December all 15 of its notes were approved, none stale and none with an open objection, and both theorems of its challenge, `thm_mainalt_existence` and `thm_mainalt_uniqueness`, had checked proofs. It ships as the rectangular theorem `thm:mainalt` (existence of a weak solution on a box, and uniqueness of the density), not the paper's smooth-domain theorem `thm:main`, which isn't formalized; the release notes say so, and name the paper's misprint list (`paper_registry/misprints/GomesRicciardi2026.md`) and the departures from the printed proof that the owner accepted on 24 November 2026 (`docs/proposals/GR-SUMMARY.md`). Like the other papers, it gets a Palomar export before the tag.

  **Amended on 9 December 2026: the paper AshrafyanGomes2026 joins the scope** (the owner's decision, first given on 7 December and confirmed on 9 December). The paper is public as arXiv:2611.07837; the formalized source is the authors' later file of 29 November 2026, which the owner ruled to formalize, posting the corrections the formalization finds as a new arXiv version. Its package moved from the private drafts repository to the branch `feat/ashrafyan-gomes-2026` (45 notes, 14 of them theorems, all proved; 34 approved on 8 December), whose landing waits for its panels. Like every chapter, it is finished only when each note is approved and none is stale; a theorem without a proof ships as an open target. The results of Section 5 and the minimality claims of Propositions 6.1 and 6.3 are not stated (they need functions of bounded deformation), and the release notes say so. It gets a Palomar export before the tag. Notes still unapproved at the 20 December freeze ship as work in progress.

  **Amended on 13 December 2026: all of Tran's *Hamilton–Jacobi Equations* (2021) joins the scope** (the owner's decision of 13 December, replacing the Chapter 1 stretch goal above and the deferrals to `v0.2` in section 17 of `docs/TRAN2021_PLAN.md`). Every numbered definition, theorem, proposition, lemma and corollary of Chapters 1 to 8 and Appendices C to G that the inventory (`paper_registry/inventory/Tran2021.csv`) does not mark `expository`, `mathlib` or `tauceti` is stated, with a challenge target and a vault note, in the library chapters where it belongs (the library form of section 17). On 13 December about 60 of them were not yet stated, 29 of them in Chapter 7 (weak KAM theory, Mather measures and the Aubry set), whose new definitions are contracts for the owner's approval. Like every chapter, Tran is finished when each of its notes is approved and none is stale; a result without a proof ships as an open target, and the status edition shows it as queued. Theorem 3.14 ships with its finding `TRAN-THM-3-14-BOUNDED-CONVEX`. NumericsBase's `Schemes` chapter, which holds Tran's Section 3.5, joins `scope.toml` with it. The citekey `tranHamiltonJacobiEquationsTheory2021` must move from `bibliography/proposed.bib` to the canonical bibliography before the tag.

  **Out of scope for `v0.1`,** published as work in progress:
  - Part I: Domains (14 of 28 approved, 9 of 24 theorems proved), Monotone (22 of 39 approved, 12 of 32 proved) and Transport (none approved).
  - Part II: Hyperbolic (1 of 17 theorems proved).
  - NumericsBase, with 22 theorems and none proved.
  - MFG's other chapters: FiniteState, Potential and StationaryExistence.
  - The papers GomesPimentelSanchezMorgado2015 and GomesPimentelSanchezMorgado2016. On 29 November 2026 the owner put GomesUcer2026 first in their place.

  **Conditions on the papers.** GomesUcer2026's proofs are on the branch `land/gu`, which must land, with its library prerequisites, before the scope can count them; its 9 unapproved notes all carry Codex objections. The two GomesPimentelSanchezMorgado papers ship as work in progress, but they are published and their registry records name no arXiv number or publication, which section 1 requires, so those fields are still filled. FerreiraGomesUcer2025's third theorem ships as an open target unless it lands first. Its Palomar export, like AlmadehBakaryanGomesUcer2026's, is refreshed before the tag.
- [ ] **Fix the objections in the scope.** Every objection is fixed in its note or Lean, or answered with a recorded ruling.
- [x] **Clear the scope's review queue.** Every note in the scope is approved by its panel, and none is stale. On 27 December 2026 the ledger of `release/v0.1` lists 1,511 notes in the scope, all approved and none stale.
- [ ] **Pass every gate.** `python3 tools/mfg.py check`, `python3 -m unittest discover -s tests`, `python3 tools/mfg.py coherence` and `python3 tools/mfg.py state --check` all pass on the commit to be tagged.
- [ ] **Audit the project.** Run the project-audit skill, and fix or record what it finds about the vault, book, challenges and Lean disagreeing.
- [ ] **Make it readable for outsiders.** The README says what the project is, how to build it, and what "proved", "challenge checked" and "approved" mean, and that approvals are by panels of agent audits.
- [ ] **Build the book.** `python3 tools/mfg.py book --all` builds the book and status editions with no warnings.
- **Frozen by the owner on 27 December 2026.** `release/v0.1` takes no more changes for `v0.1`. The release notes are final, and the snapshot for the public repository is made from the frozen commit. The Palomar exports of the paper packages are not refreshed for `v0.1`: that waits for `v0.2`.
- [ ] **Tag and release.** Tag `v0.1`, and attach the book PDF and a copy of `docs/ledger.csv` to the GitHub release.
