# CYLINDER-RELLICH-CONTRACT report

Date: 2026-11-10

## Completed

The first command was `git branch --show-current`; it returned
`work/CYLINDER-RELLICH-CONTRACT`. The working tree was initially clean.

Created all four requested contract files:

- `vault/AnalysisBase/Sobolev/Cylinder-Rellich-Subsequence.md`, for
  `AnalysisBase.Sobolev.cylinder_rellich_subsequence`.
- `vault/AnalysisBase/Sobolev/Cylinder-Rellich-Strong-Weak-Limit.md`, for
  `AnalysisBase.Sobolev.cylinder_rellich_strong_weak_limit`.
- `Challenges/AnalysisBase/Sobolev/CylinderRellich.lean`, with those two names and
  signatures copied exactly from the proved module, each with a `sorry` proof.
- `Challenges/AnalysisBase/Sobolev/CylinderRellich.json`, listing both targets and
  solution module `AnalysisBase.Sobolev.CylinderRellich`.

Both notes have JSON-valued front matter, `authored_by: ["codex"]`, the four required
sections, no task field, and no generated section. Their Statements link to
`Cylinder-Measure` and `Cylinder-Sobolev-Space`, which cover the project definitions
in the signatures. Both bibliography keys already exist in the canonical bibliography.

No proof, specification, interface, existing challenge, ledger, or review record changed.
Only the five permitted files, including this report, were added.

## Scope and omissions

Both proposed results are proved and have notes and challenge targets. No requested
result was omitted, and neither signature needs a definition outside the allowed
specification/interface imports.

The module also proves `AnalysisBase.Sobolev.cylinder_rellich_compact`. It is used in
the proof ideas but was not made a third challenge target: the proposal and packet
name only the two subsequence contracts and allow no separate compactness note path.
The other proof helpers remain outside this contract.

## Fidelity findings

- The Statements retain positive time length, the exact exponent ranges, arbitrary
  natural dimension including zero, real almost-everywhere classes, the maximum graph
  norm, and one strictly increasing subsequence. The joint statement quantifies over
  every continuous real linear functional on the whole graph. It imposes no boundary
  condition and makes no weak-* substitution.
- These are adaptations and combined consequences of the cited Euclidean results,
  not verbatim textbook statements about a periodic cylinder. The notes record the
  measure, norm, geometry, and embedding-range differences.
- The proposal cites Evans Appendix D, Theorem 3, printed p. 639. In the cited second
  edition, the reference is Appendix D.4, Theorem 3, printed p. 723. Page 639 is from
  the first edition. The new note uses p. 723; the proposal is outside the write scope.
- Value compactness remains true at `p = infinity`; the finite-exponent restriction
  in the proved subsequence declaration is a proof-route limitation. The note
  explains the Arzela-Ascoli argument, and a separate endpoint proof remains future
  work under plan section 14. The existing signature was preserved.
- The full weak graph conclusion fails in general at the endpoints. The notes explain
  the time-ramp obstruction at `p = 1` and the Rademacher-primitive obstruction at
  `p = infinity`. Both already occur for time-only functions, including dimension zero.
- No vacuity or false-statement issue was found in either requested declaration.

## Source checks and remaining uncertainty

Checked source text for Brezis Theorem 9.16, printed p. 285 (proof continues on p. 286),
Proposition 9.1, printed p. 264, and Theorem 3.18, printed p. 69, in the
[Brezis book PDF](https://www.math.utoronto.ca/almut/Brezis.pdf).
Checked Evans section 5.7, Theorem 1, printed p. 286, the remark on printed p. 289,
and Appendix D.4, Theorem 3, printed p. 723, in the
[second-edition book transcription](https://djvu.online/file/0lRTzc2Jm2Ibe).
The [older-edition PDF](https://math24.wordpress.com/wp-content/uploads/2013/02/partial-differential-equations-by-evans.pdf)
accounts for the proposal's p. 639 citation.

Visual inspection of the source-book pages was unavailable: web screenshots were
disabled, PDF fetches failed or exceeded tool limits, and shell DNS was blocked.
Evans OCR ambiguously renders some endpoint inequality symbols; the independent
Brezis text and the mathematical endpoint arguments support the distinctions in the
notes. These source checks and the second-agent read-through are authoring checks,
not a recorded cross-family fidelity audit. The normal landing and review gates
remain to be run by the parent workflow.

## Validation

- Ran only `lake build Challenges.AnalysisBase.Sobolev.CylinderRellich` as the Lean
  build command. It passed. Warnings were the two intentional target `sorry`s and
  Mathlib's module-system advisory, also emitted for imported dependencies.
- Compared each challenge signature with the production declaration character for
  character: both matched. Checked the target/configuration correspondence, permitted
  axioms, allowed imports, and transitive project imports: the challenge does not reach
  its solution module.
- Used the project's note parser and Statement checker to validate front matter,
  required sections, bibliography keys, resolved links, and printable Statement syntax.
- Converted the actual Statements with the project's LaTeX converter, compiled a
  temporary sample with pdfLaTeX, and visually inspected both target pages. The final
  sample has no LaTeX warnings or overfull boxes. Temporary preview files are outside
  the repository.
- A separate read-only agent checked the notes against the signatures, the proof ideas,
  and the endpoint examples and found no further changes needed.
- No broad library build, `mfg.py check`, `mfg.py refresh`, audit, approval, landing,
  or push was run. No out-of-task instruction was encountered in the source material.

## Commit status

The work is uncommitted. The attempt to stage the four contract files failed with
`fatal: Unable to create .../.git/index.lock: Operation not permitted`.
The sandbox therefore blocks the requested commit. All five files remain available
on `work/CYLINDER-RELLICH-CONTRACT` for the parent workflow to collect; nothing was pushed.

Suggested commit message: `feat(sobolev): add cylinder Rellich public contracts`,
with trailer `Agent: codex`.
