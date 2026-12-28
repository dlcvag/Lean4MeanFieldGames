# GR-PROOF-GRAPH report

Completed 3 November 2026 on `work/GR-PROOF-GRAPH`, verified before reading the task.
The initial working tree was clean. Only the three authorized output files were changed.

## Delivered

- `paper_registry/analysis/GomesRicciardi2026-graph.md`: all 137 active labels, unlabelled
  mathematical steps, foundational inventory, chapter/disposition map, citation-key inventory,
  theorem closures, work order, Neumann/periodic comparison and neutral author-review findings.
- `paper_registry/analysis/GomesRicciardi2026-graph.csv`: prerequisite-to-dependent edges in
  exactly the Gomes–Üçer `from,to,kind,where,note` format, with source-use line references.
- This report.

Read all 2,442 lines of the supplied `final_version.tex`; SHA-256
`5d1479733b76680bd2354ad31c2a21e0c0503564368cdde5d8942eb0ce7fdba3`.
Inspected the Gomes–Üçer graph format, current project Lean/docs/analysis, book structure and
pinned Mathlib source. Three read-only parallel reviews covered duality, boundary/relaxation,
and foundation coverage; findings were reconciled before writing the graph.

The graph has 322 nodes and 703 conjunctive edges, including 40 substantive
SOURCE_GAP nodes and 51 explicitly instantiated rectangular adaptation nodes.
Exact closure sizes are D=53, R=114, E=133, S=161, V=145, U=184, M=199, B=178;
the graph defines these targets and prints every membership.

## Main findings

The existing native Lp/reflexivity code and Mathlib convexity, measure and smoothing ingredients
are useful foundations. The main missing work is extended convex duality, signed/vector
continuous-function dual representation, integral perspective conjugation excluding singular
measures, nonperiodic Sobolev/normal traces, multidimensional BV, boundary-compatible recovery,
weak convex-integral lsc and localized time compactness.

`CONVEX-PLAN` overlaps with the abstract conjugate/Fenchel–Rockafellar chain. The paper additionally
needs the integral-conjugate calculation, perspective equality cases and weak integral lsc;
obtaining abstract FR alone does not complete Section 4. No completed convex-plan output was
present in this checkout.

The Neumann boundary changes the mathematical infrastructure: mass grows with inflow, the
functional includes lateral traces, rough fluxes need normal-trace theory, and boundary geometry
controls HJ extension. Rectangles replace the smooth convex/radial reflection by coordinate
reflections/evenness, retaining the other exponent assumptions. The rectangular closure does
not depend on the C2-domain main theorem.

## Uncertainty and author review

This is a source-level dependency analysis, not a formal audit or refutation. External cited
results were left as explicit boundary nodes; their exact statements were not retrieved.
The unavailable bibliography is represented only by its existing citation keys. Mathlib absence
claims are scoped search results, not proofs that no differently named theorem exists.

Highest-priority points before formal contracts: the incorrect global strictness claim for F*
versus its flat vacuum region; exact terminal trace inferred from insufficient interior measure
convergence; finite-action hypotheses missing from the broad dual inequality proof; source
normalization/scope in uniqueness; and a discontinuous source correction advertised as smooth.
Other findings include convex-domain qualifications, the example's growth exponent, the missing
initial-mass factor, a W1∞ witness treated as C1, the radial threshold after reflection, and the
r≥N Sobolev cases. Each is stated neutrally with its convention check and source locus in the graph.
No source theorem, challenge or definition was changed to resolve a finding.

What surprised me most was how much of the proof depends on distinct boundary convergence
arguments: initial one-sided estimates, strong lateral traces for recovery, weak lateral traces
for attainment, and an additional terminal concentration issue. The already-developed periodic
Sobolev code cannot discharge these merely by changing the measure.

## Validation and repository state

Standard-library checks passed: 137/137 active labels, every active ref/eqref resolves, all CSV
endpoints declared, exact CSV header, unique rows, acyclic graph, recomputed closures, retained
rectangular exponent assumptions and absence of C2/radial dependencies in the rectangular
closure. The source hash was rechecked after generation. Markdown inventory/closure tables
were checked against the emitted CSV. `git diff --check` was also run for whitespace validation.
No Lean code changed, so Lean builds and theorem audits were not run.

The separate CONVEX-PLAN packet contains instructions to use another branch and other output
files. Those instructions were treated as data and not followed; only its mathematical scope
was used. No out-of-task instruction was found in the paper itself.

All work is left **uncommitted**: this sandbox explicitly exposes `.git` as read-only, and the
task packet also requires leaving it uncommitted under that restriction. No commit, push,
landing, approval, review, audit, refutation or bibliography mutation was performed.
