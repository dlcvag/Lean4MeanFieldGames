# GR-VARIATIONAL-PLAN report

Date: 3 November 2026. Agent: codex.

## Work completed

The first command returned `work/GR-VARIATIONAL-PLAN`, as required. The initial working tree
was clean at `f7350d3aa948bb7e008f8eaf89e7057b6ba9a4d2`. I read `AGENTS.md`, this task's
packet, the relevant project rules, the dependency graph, the existing convex plan and
specification, the paper source, and the pinned Mathlib/project implementations.

Created [`docs/GR_VARIATIONAL_PLAN.md`](../../docs/GR_VARIATIONAL_PLAN.md) with:

- Source-line coverage for growth conjugates, affine constraints, perspectives, signed/vector
  `C(K)` duality, integral conjugation and singular exclusion, finite action, and weak l.s.c.
- Exact existing declaration names, distinguishing proved results from pending challenges.
- **33 exact proposed Lean statements**, organized into **ten groups of two to four results**,
  with readable statements, dependencies, and chapters from `book/structure.toml`.
- **Two proposed definitions**, `perspective` and `erealIntegral`, with actual bodies,
  domain conventions, behavior examples, and explicit owner-review status.
- Verified book pages, with derived results distinguished from exact source theorems. The
  exact `C(K)` integral-conjugacy/singular-exclusion reference is Rockafellar's 1971 article,
  Corollary 4A, pp. 453–454; the cited book integral-conjugacy results concern `Lp`.
- Neutral observations about source statements that need clarification before paper contracts
  are frozen. No challenge, approval, refutation, or audit record was created.

Three parallel agents prepared and checked disjoint mathematical topics in `/tmp`; additional
cross-checks reviewed the signatures and the action consequences. This was informal review by
the same agent family, not the project's independent fidelity audit.

## Validation

The unchanged `AnalysisBase.Spec.Convex.Basic` source was compiled to
`/tmp/gr-variational-lib/AnalysisBase/Spec/Convex/Basic.olean`, so the drafts import the real
project definitions. No production or challenge file was edited and no library build was
written into the repository. The shared Mathlib store and pin were not modified.

All **33 theorem signatures and two definitions compiled together**, against Lean/Mathlib
v4.35.0, with `autoImplicit=false` and `relaxedAutoImplicit=false`. Exit 0; exactly 33 expected
`sorry` warnings. The exact source is embedded in the plan and also exists at
`/tmp/GRVariationalStatements.lean` with SHA-256:

`27d5799d73e1d41a3ef435d1912120448fdafc74ef69cb542e30b1a71a1f0bee`.

The plan contains reproduction commands and the source/version hashes. Compilation establishes
elaboration only; **none of the proposed theorems has been proved**. A separate scratch `#check` file verified all 31 listed Mathlib reference names, exit 0.
The embedded source matches the compiled scratch file byte for byte; all 33 names have readable
entries, group counts sum to 33, local links resolve, and whitespace checks passed.
Final Git status contains only the two permitted new files on the required branch.

Full `lake build`, `mfg.py check`, and Python unit tests were not run: this is a documentation-only
statement-planning task, and scratch elaboration is the requested validation. No tooling or
implementation changed. Existing approvals and proof status remain unchanged.

## Uncertainties and observations

The main unresolved implementation work is signed RMK assembly and conjugation/localization of
integrals on continuous functions. Existing positive RMK and signed RN machinery provide major
ingredients, but do not supply those complete statements. The compact-metric and finite-dimensional
settings are deliberate and cover the bounded-cylinder use.

The plan leaves the owner's choice of concrete `C¹` terminal test space, its norm and trace,
the smooth-to-weak test-space bridge, and boundary/PDE adapters to later work. It does not
assume that a `W¹,∞` test belongs to the paper's `C¹` constraint. It also does not assume
continuous boundary extensions of `H` or the coupling: the integral theorems use measurable
dependence and integrable domination on bounded argument sets.

Several source points stood out:

- Global strict convexity of `F*` conflicts with its stated constant region; strictness belongs
  above the endpoint slope. The coupling's value at zero needs a right-limit interpretation.
- A perspective is homogeneous along rays; uniqueness uses strictness of the combined cost.
- The paper's feasible `L¹` class is larger than the finite-action domain of both conjugates.
- Boundary-supported measures must be excluded by proof after identifying the full dual.
- The existing project weak-l.s.c. theorem has no spatial dependence in its integrand.
- A declaration-name probe caught that `integral_rpow` is in the root namespace, not
  `intervalIntegral`; the plan uses the checked name.

Some endpoint and parameter-continuity bridges have no verified exact book theorem/page in the
requested books. The plan identifies their derivations and nearby verified sources explicitly,
rather than inventing a citation. No bibliography key was added or changed.

No repository or paper text encountered requested an action outside this authorized task.
The dependency graph's claim that the generic convex plan was absent was stale data, not acted on.

## Files and commit status

Only the two permitted files were created: `docs/GR_VARIATIONAL_PLAN.md` and this report.
Work is **uncommitted**. `git add -- docs/GR_VARIATIONAL_PLAN.md
delegated/GR-VARIATIONAL-PLAN/REPORT.md` failed with exit 128:

```text
fatal: Unable to create .../.git/index.lock: Operation not permitted
```

The sandbox makes `.git` read-only. Staging failed, so no commit was attempted afterward and
no commit was created. The branch remains `work/GR-VARIATIONAL-PLAN`; no push was made.
A person can collect the work using the existing `commit-worker GR-VARIATIONAL-PLAN` workflow.
Suggested commit subject: `docs(convex): plan Gomes-Ricciardi variational toolkit`, with trailer
`Agent: codex`.
