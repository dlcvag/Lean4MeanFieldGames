# GT-RESULT-MAP report

Date: 2026-11-20. Branch: `work/GT-RESULT-MAP`, confirmed by the first command.
Read-only baseline: `37292753ae4eebe51faf48c02813dc6e83c2c10e`.

Created `paper_registry/inventory/GilbargTrudinger2001-map.csv` with all 312 inventory rows, in their original order. It uses exactly the eleven columns of `Brezis2011-map.csv`. Original labels, chapters and pages are unchanged, including the 24 `Result` labels and their blank pages. `name` contains a short proposed identity, not the garbled OCR opening. The original inventory remains the source for those openings.

The map is a reading-based correspondence assessment, not a coverage certification, proof check or fidelity audit. A candidate match can be a restricted result, a generalization requiring specialization, or only part of a source theorem. None is promoted to reviewed or challenge-checked status by this work.

| State | Rows | Meaning in this map |
|---|---:|---|
| `note-match` | 13 | A vault statement supplies a plausible special case, generalization or partial result; the precise relationship is in `remark`. |
| `related-note` | 8 | Notes exist, but geometry, scalars or conclusions prevent direct inclusion; these are not resolving matches. |
| `lean-only` | 23 | Relevant production signatures were read, but no vault note naming them was found; some are only special cases or analogues. |
| `missing` | 268 | No corresponding vault statement was found in this search. This does not assert that no implementation exists anywhere. |

Twenty distinct notes occur in the `note` column (26 note references). The `packet` column is populated only from a matched note's actual `task` field. `easy` is intentionally blank: this task does not assess proof difficulty. The state vocabulary describes this mapping exercise; the column layout follows the Brezis map, but its proof-status meanings are not silently reused.

I read `AGENTS.md`, the task and the applicable organization, coverage, note and delegation rules in `plan.md`. Searches covered vault filenames, titles, `sources`, Statements and relevant declaration names; only three vault notes cite `GilTru`. For each linked note, the front matter, Statement and relevant Fidelity text were read, followed by the actual production Lean declaration or challenge target. The reviewers also inspected the periodic weak-gradient definitions, operator sign conventions and interval weak-solution setting. Reference paths and declaration lines appear in `evidence`; notes without a GT citation are matched by mathematical comparison, not attributed to GT through their bibliography fields.

Three read-only parallel reviews covered chapters 2–3, chapter 7, and chapters 8–9. A further pass checked uncertain titles in the other chapters. Final independent rereads of the chapter 7 and chapter 8–9 entries checked scope and status wording. No reviewer changed files.

Every row begins its remark with `ID=...`. `OCR` means the surviving inventory words support the proposed identity; it does not verify omitted hypotheses. `memory` or `memory/context` explicitly marks use of remembered book organization or a contextual reconstruction beyond those words. There are 299 such rows. `note-citation` marks the three explicit GT label citations in the maximum-principle notes. `online-OCR` marks additional OCR evidence, including a correction of an initial guess for 17.5. All source correspondences remain book-unverified; no scan was compared with the registered source hash.

The [publisher's book page](https://link.springer.com/book/10.1007/978-3-642-61798-0) was consulted for chapter organization. Targeted checks of an [online reproduction of the book's OCR](https://djvu.online/file/jxRRleAzbYjsl) supplied supplementary evidence for missing labels and ambiguous titles. That reproduction is not a verified publisher copy or an independent page-image check. The report and table reproduce only short result identities, not full source statements. Previously memory-based identifications retain their memory flags even when later corroborated. In particular, all original placeholders remain explicitly **UNVERIFIED**:

2.1, 4.11, 5.8, 6.1, 6.8, 7.1, 7.4, 7.6, 7.8, 7.11, 7.18, 7.21, 7.23, 8.5, 8.13, 8.15, 8.16, 8.21, 8.25, 9.2, 9.8, 9.14, 17.5, 17.27.

The later chapters often have only a hypothesis fragment in the inventory. For those rows the proposed name identifies a likely result family; the exact variant, coefficient assumptions, exponent ranges and conclusion remain unresolved. Such entries are marked accordingly, rather than presented as recovered statements. The placeholders need priority checking against the actual book; chapter 9.12 and 9.23 are also especially uncertain. Nothing in this report validates the OCR inventory's completeness.

The main findings and surprises were:

- The three classical elliptic notes support five chapter 2–3 rows. For GT 3.1–3.3 they impose stronger coefficient regularity/uniform ellipticity while allowing broader dimension and domain assumptions. The uniqueness note supplies only the uniqueness part of 3.3; the sign of the operator and zeroth-order coefficient must be reversed.
- Chapter 5 supplies useful matches outside the chapters highlighted by the task: the real reflexive-space subsequence theorem generalizes Hilbert weak compactness, and Stampacchia gives an informal specialization to the presumed Lax–Milgram placeholder. The complex convex-projection note is only a related analogue. Several Fredholm and adjoint results exist without notes.
- Most Sobolev candidates are periodic or cylinder analogues. Genuine smooth-function portions include compactly supported C1 Sobolev and Morrey estimates, and same-exponent compactness on boxes. These do not supply the full arbitrary-domain weak-Sobolev theorems.
- `Torus-Rellich-Subsequence` and `Torus-Sobolev-Translation-Estimate` point to targets with `sorry` in `Challenges/AnalysisBase/Sobolev/TorusRellich.lean`; the map explicitly marks them challenge-only within their mixed rows. The differently named private translation lemma does not implement the note's named target.
- Chapter 8 has no resolving vault matches. The classical weak maximum principle is not the maximum principle for weak solutions. Interval elliptic existence, comparison and H2 regularity are recorded only as unnoted one-dimensional results. The box integration-by-parts note and abstract complex Lax–Milgram note were read and rejected as matches for general weak elliptic existence.
- The chapter 9 maximum-principle note link gives only the homogeneous classical part of the ABP conclusion, with no forcing estimate. Classical uniqueness supplies a restricted case of strong-solution uniqueness. These partial matches must not be counted as full chapter 9 coverage.
- Theorem 7.10's page 162 and Theorem 8.1's page 217 appear to come from cross-references rather than statements. The map preserves both values; 7.10 has a supplementary OCR suggestion of p.155, while the suggested location of 8.1 near p.179 is explicitly memory-only.

Validation used read-only Python standard-library checks: exact schema; 312 unique labels; identical row order, chapters and pages; nonempty names/evidence/identification flags; all 24 placeholders still unverified with blank pages; all linked notes present; all 55 declaration references consistent with the notes' `lean` fields where applicable and with declarations in the cited source files; and source line references in bounds. This is data integrity validation, not the repository test suite or a Lean check.

No `lake`, `lean`, `mfg.py`, build, export, audit, approval, review or test-suite command was run. No notes, challenge statements, generated records, bibliography keys or dependencies were changed. The only authored files are the map and this report. No instruction in the consulted source material asked for action outside this task. Nothing was pushed or landed on main.

Commit status: **uncommitted**. Attempting to stage exactly the two authorized files with `git add` failed: `Unable to create .git/index.lock: Operation not permitted`. The sandbox makes `.git` read-only. No commit was attempted after staging failed, no permission escalation or alternate Git directory was used, and nothing was pushed. Both files remain available on `work/GT-RESULT-MAP` for the authorized commit-worker workflow.
