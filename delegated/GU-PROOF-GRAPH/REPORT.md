# GU-PROOF-GRAPH report

Completed 3 November 2026 on `work/GU-PROOF-GRAPH`.

The first command was `git branch --show-current`; it returned the required branch. I read
`AGENTS.md`, the delegated task and the applicable parts of `plan.md`, then continued the
interrupted run's untracked graph files. The pre-existing modification to
`delegated/GU-PROOF-GRAPH/TASK.md` was left untouched.

## Delivered

- `paper_registry/analysis/GomesUcer2026-graph.md`: 403 nodes, covering all 252 active labels,
  standing conventions, substantive unlabelled steps and external toolkit/citation boundaries.
  Each has a paraphrase, kind, chapter and disposition. Added exact theorem closures, conditional
  and alternative-route semantics, an infrastructure work order, all 25 `SOURCE_GAP` discussions,
  author observations, concrete code evidence and a comparison with the earlier scoping table.
- `paper_registry/analysis/GomesUcer2026-graph.csv`: 836 prerequisite-to-dependent edges with
  `from,to,kind,where,note`. The two `or` edges are the alternative lower-bound proofs feeding
  `prop:uinitial.lower`; the remaining edges are `and`.
- This report.

The source is the requested `main.tex`, read at
`literature/papers/GomesUcer2026/main.tex`.
It has 3,879 lines and SHA-256
`892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`.
This agrees with the earlier report and the interrupted inventory. `appendices.tex` was excluded.
The inspected project HEAD is `3fd7ddb0e5e9ccefd788cdb58d4111f7d7816ff7` at Lean/Mathlib v4.35.0.

## What was checked

Standard-library Python checks passed for:

- All 247 ordinary active labels and five nested `myulabel` labels occurring in the node inventory
  at the exact source declaration lines; comments and the macro parameter `#2` were excluded.
- Unique inventory IDs; all CSV endpoints resolving; exact five-column schema; valid edge kinds
  and nonempty notes; source ranges within the file; no duplicate rows and no directed cycles.
- Chapter paths matching `book/structure.toml` or the registered paper slug, valid dispositions,
  all 41 citation keys inventoried, and one review entry for each of the 25 `SOURCE_GAP` nodes.
- Full closure computation, including pruning either OR branch. The union-of-routes sizes,
  including each target, are 112 for base weak existence, 116 with its conditional fifth-bound
  proof, 134 for weak-to-strong, 221 for both maximality clauses and 303 for strong existence.
  The two maximality items separately have 187 and 174 nodes. Their closures and the route counts
  are recorded in the graph document, with a reproducible computation.

Parallel read-only source reviews covered all mathematical source ranges and the corresponding
existing edges. The continuation added 15 edges and four nodes, including missing explicit
integrability inputs, a BV smooth-product obligation, a fixed-shift quantifier adapter, and Mathlib measurability/decomposition
boundaries. It also corrected the Schur-complement disposition to Mathlib and removed unnecessary
dual separability from the regularized-space requirements. Local Mathlib and selected project
and sibling declaration signatures were inspected; siblings and the shared Mathlib store were
not modified.

## What compiled, and what is only judged

**Nothing was compiled in this task.** No Lean code or theorem statement was created. No Lean,
challenge, TeX or full repository build was run; the changes are analysis documents and CSV data.
The Python checks establish structural consistency only. Existing Lean declarations were read,
not independently replayed or audited. The graph, placement choices, missing-infrastructure
judgments and mathematical observations are informal source analysis, not formal certificates.

The principal findings are:

- `prop:regularized-solutions` is the first substantive paper theorem needing no BV. It needs
  monotonicity and power growth but neither lower-bound alternative. The existing project VI
  theorem is reusable after affine/interface adaptation.
- `weak.is.strong` and both maximality clauses are independent of the existence construction.
  Strong existence needs the conditional fifth bound and one of the lower-bound alternatives.
- The finite-valued reading of `lub-lemma` fails for constant functions `n`. An extended-real
  convention or finiteness hypothesis resolves this; the maximality application has a separate
  finiteness argument. This is not a Lean refutation.
- The sentence at source line 401 needs the extra fifth-bound assumption when inferring nonempty
  `𝒰(m)`. The equivalence within the definition itself is supported by the standing context at
  line 379, correcting the earlier scoping report's concern.
- The weighted-time argument needs explicit extended-integral bookkeeping before finiteness is
  concluded. The later cross-density argument already states the relevant convention; no
  infinity-minus-infinity defect was found when its expressions remain grouped.

## Limits, surprises and remaining work

The requested graph pilot is complete at the informal source-analysis level. No formalization,
author adjudication or formal fidelity review was attempted. The cited AFP/Bogachev proofs and
their exact source correspondence, the published/arXiv version, the old appendix and the
Ferreira–Gomes–Tada source were not checked. Those are outside this task's source scope.
Mathlib searches do not certify absence of differently named results; sibling signatures do not
certify a port or exact equivalence. There is no measured port-cost estimate.

The most useful surprises were how much of the earlier table is now stale (project VI, scalar
Lp/reflexivity and torus infrastructure exist; BV has a chapter), how limited some sibling
Hamiltonian signatures are, and how many apparent paper defects are resolved by its explicit
conventions. The genuinely separate BV obligations remain the largest infrastructure block.

No instruction outside the delegated task was encountered in the inspected source or evidence.
No approval, audit or refutation command was run, and no bibliography key was invented.

## Git status

The three permitted deliverables are left **uncommitted**: this sandbox makes `.git` read-only,
and the delegated task explicitly requests leaving the work uncommitted in that case. No commit
was attempted and nothing was pushed. The pre-existing `TASK.md` modification is not part of
these changes. The final changes are limited to the three permitted paths. The report was initially written at
the repository root and moved to its required delegated path before delivery.
