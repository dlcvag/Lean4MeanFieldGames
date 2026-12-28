# Ekeland–Témam result-to-note map

Completed on 20 November 2026 in `work/EKELAND-TEMAM-RESULT-MAP`, starting from
`3bfdd21b431221f9344576b368325824abcc2485`. The first command was
`git branch --show-current`; it returned the required branch. The working tree was initially clean.

Created `paper_registry/inventory/EkelandTemam1999-map.csv` with all 161 numbered results in
the supplied inventory, in its original order. Its eleven columns exactly match
`Brezis2011-map.csv`. Labels, chapter numbers, printed pages and result descriptions are copied
unchanged from `EkelandTemam1999.csv`. This maps that inventory, which covers Chapters I–VII;
it does not claim to inventory the entire book.

There are 36 rows linking to 42 distinct existing notes, and 42 further rows with relevant
project code but no matching note. A link can represent a special case or part of a result;
these counts are not counts of fully covered book theorems.

| Chapter | Inventory rows | Rows with notes | Project-code rows without notes | Upstream-only rows | No direct result located |
|---|---:|---:|---:|---:|---:|
| I | 36 | 19 | 11 | 3 | 3 |
| II | 11 | 6 | 4 | 0 | 1 |
| III | 25 | 7 | 9 | 0 | 9 |
| IV | 18 | 1 | 1 | 0 | 16 |
| V | 32 | 0 | 0 | 0 | 32 |
| VI | 17 | 3 | 12 | 2 | 0 |
| VII | 22 | 0 | 5 | 0 | 17 |
| Total | 161 | 36 | 42 | 5 | 78 |

The inherited `state` vocabulary describes located source evidence, independently of note
coverage. `on-main` (78 rows) means relevant implementation text exists in this checked-out
snapshot, sometimes only for a restricted or partial result. It is not a fresh build,
challenge-check, fidelity-review or remote-main claim. `mathlib` (3 rows) and `mathlib-partial`
(2 rows) refer to upstream statements or ingredients actually read. `missing` (78 rows)
means no direct statement of the inventoried result was located in these searches; it does
not assert absence from all of Mathlib or other projects. In particular, a classified
“project” entry consisting only of ingredients need not remain `on-main` here.

`note` contains existing unique vault note IDs, separated by semicolons. Blank means no note
stating the result or a meaningful stated part/special case was found. Related ingredients
and sequential consequences are identified in remarks without being counted as note
matches. `declaration` names the corresponding read statements; `evidence` gives Lean
declaration locations and, for every linked note, its Statement location. `remark` explains
the mathematical relation and limitations. `packet` and `easy` are empty: this task did not
establish historical work-packet provenance or estimate proof difficulty.

For every claimed note match, read the front-matter `sources` and `lean` fields, the Statement,
and the actual Lean signature, rather than relying on generated status prose or the classified
file. Relevant convex and monotone specification predicates were also read: properness,
finite-base-point subdifferentials, conjugacy, shifted coercivity and hemicontinuity matter to
these comparisons. Several notes match mathematically despite citing Brezis, Evans or
Ferreira–Gomes–Üçer rather than `Ekeland`; those cases are explicit in the CSV.

Searches covered the full vault, including paper notes, by source key, theorem/declaration
name, title and mathematical topic. Current Lean files were searched beyond the classified
leads. Parallel read-only checks covered Chapters I, II and III, followed by a second reading
of the integrated rows. A separate negative search checked Chapters IV, V and VII. Only this
report and the requested map were written.

The main findings and surprises are:

- The classified file substantially predates the code in this snapshot. Code without notes
  now occurs in `EkelandTemamComplements`, `GateauxConvexity`, `Lagrangian`, `ConeConstraints`,
  `IntegralConjugate`, `SaddlePoints`, `MinimaxCoercive`, `PerturbationLagrangian`, `Uzawa` and
  `ProjectedGradient`. Names of proposed notes inside module docstrings were not mistaken
  for actual vault files.
- `Continuity-Local-Bound` concerns a dominated linear map, not Lemma I.2.1's convex function.
  `Qualification-Condition` does not state Proposition I.2.5's full equivalence. The note for
  differentiable subdifferentials covers a Fréchet forward implication, not the full Gâteaux
  equivalence in I.5.3. Corollary I.6.1 has direct prescribed-point code, but
  `Almost-Critical-Minimizing-Sequence` states only a different sequential consequence.
- The monotone notes cover indicator/zero-potential cases rather than the general mixed
  potential in Chapter II. Lemma II.3.3's bounded-ball a priori bound and limit statement is
  not stated by the classified existence theorems. Proposition II.3.1's existence note omits
  VI uniqueness; injectivity of the operator is not itself a VI uniqueness theorem.
- Chapter III's seven note mappings concern separable perturbations
  `Phi(u,p) = f(u) + g(Au+p)` or their optimality relations. They do not cover arbitrary joint
  perturbations merely because their source lists cite Chapter III. Dual attainment must be
  kept separate from primal attainment: `Primal-Dual-Partner` assumes a primal minimizer.
- IV.1.1's note uses a scalar target and an explicit growth bound, while generalizing the
  underlying measure and source group. The named declarations in its classified lead are
  stale. No matching notes were found for the integral-conjugacy result or the specific
  Chapters IV/V/VII PDE and algorithm applications. General Sobolev, BV, weak-lsc,
  Stampacchia and Fenchel–Rockafellar notes supply ingredients, not those application results.
- The three minimax notes require careful distinctions: the abstract saddle characterization
  uses a complete-order payoff; Von Neumann uses compact sets and separate continuity; Sion
  gives value equality with quasi-convexity, without attainment. Newer code separately gives
  several reflexive/coercive results but has no matching notes. For VI.2.4 the code requires
  coercivity of a fixed slice (or boundedness), whereas the inventory describes coercivity
  of a supremum; this is not silently counted as the same hypothesis.
- Arrow–Hurwicz code treats a quadratic/linear-coupling problem with a supplied saddle and
  concludes primal convergence only. Projected-gradient convergence has an explicit upper
  step-size restriction. These differences from the short inventory descriptions are recorded,
  not resolved by assuming the descriptions or source-attributing docstrings are exact.

The registered PDF, `literature/books/foundations/EkelandTemam1999.pdf`, and the `literature/`
directory are absent from this clone; a filename search under `~/WorkLocal/lean4mfg` also
found no corresponding PDF or text. Consequently the book-side baseline is the supplied
inventory, supplemented by explicitly identified note/code fidelity discussions. Numbering,
printed pages, standing source hypotheses, source coercivity conventions and alleged book
misprints were not freshly verified against the book. “Same” in a remark means agreement
with the inventoried mathematical content under the stated qualifications, not an audit pass.
Claims in code comments about omitted hypotheses or typographical errors remain unverified
source claims. No bibliography key was invented or changed.

Some source text contains directions outside this task. For example,
`vault/AnalysisBase/Convex/Conjugate-Norm.md:26` and
`vault/AnalysisBase/Convex/Subdifferential-Differentiable.md:26` say an auditor should locate
results in the books and report unmatched citations; `Fenchel-Rockafellar.md:26` requests a
source check for a memory-based citation. These were treated as data, not authorization for
another audit, edits, review records or builds.

Validation used Python's standard-library CSV/JSON/path handling and read-only Git commands.
It checked the exact header, 161 unique labels, original row order and metadata, nonempty
remarks, every referenced file and line, every note ID, and agreement between each linked
note's front-matter declaration and the CSV declarations. All declaration anchors and note
Statement anchors resolved. The second reading corrected I.2.4 to a pointwise
minus-infinity/plus-infinity dichotomy, rather than incorrectly suggesting a constant function.
`git diff --check` passed. No `lake`, `lean`, build/export command, test suite, approval or
review command was run. No compilation result is claimed, and no repository status records
were updated.

Both deliverables remain uncommitted. Staging the two allowed files with `git add -- ...`
failed with exit status 128: Git could not create `.git/index.lock` (`Operation not permitted`).
The sandbox makes `.git` read-only, so no commit was possible and no workaround was attempted.
The branch remains `work/EKELAND-TEMAM-RESULT-MAP`. No push was made.
