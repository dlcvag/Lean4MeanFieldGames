# FRIEDMAN-RESULT-MAP report

Completed on 2026-11-20 in `work/FRIEDMAN-RESULT-MAP`, based on commit
`6203a584013ed24d038c08df6bd69bf606eb8d65`. The first command confirmed the required
branch. Only `paper_registry/inventory/Friedman1982-map.csv` and this report were
created.

The map contains all 250 inventory results, in their original order, with unchanged
labels, chapter numbers, pages and names. It uses exactly the eleven columns of
`Brezis2011-map.csv`. There are 36 rows with a note relationship, involving 35
distinct notes and 35 distinct target declarations. These are not 36 fully covered
or newly proved book results.

| Book chapter | Results | Special case | More general | Partial | No note found |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 16 | 0 | 0 | 0 | 16 |
| 2 | 61 | 8 | 0 | 2 | 51 |
| 3 | 28 | 1 | 0 | 2 | 25 |
| 4 | 69 | 8 | 2 | 5 | 54 |
| 5 | 19 | 2 | 0 | 0 | 17 |
| 6 | 57 | 3 | 0 | 3 | 51 |
| Total | 250 | 22 | 2 | 12 | 214 |

The `state` column describes the relationship to a vault statement, rather than
the implementation states used in the Brezis map. `special-case` identifies a
specific restriction, with any additional generality or equivalent formulation
explained in `remark`. `more-general` means the note includes the inventory result
under the substitutions recorded there. `partial` identifies a component, one
direction, weaker conclusion, or a representation requiring further assembly.
No row is claimed to be an unqualified `same-result`. `no-note` means no matching
vault statement was found; it does not mean the theorem is absent from Lean or
Mathlib. Related constructions are explained in remarks without populating `note`.

Note identifiers follow the Brezis map's stem convention; `evidence` gives full
paths and line numbers. `declaration` contains only the targets named by those
notes' `lean` front matter. `packet` copies existing note task identifiers where
present, and makes no claim about task completion. `easy` is blank throughout:
proof difficulty was outside this assignment. For unmapped rows, evidence points
to the classified inventory lead and records the vault statement search.

I read the task, AGENTS.md and the applicable plan rules, inspected the reference
map, and checked every inventory description. Three parallel read-only chapter
reviews searched vault filenames, titles, summaries, declarations and topic text.
For each populated mapping, the review read the note's `sources`, `lean`, Statement
and relevant Fidelity text, and the actual production or challenge signature,
including its hypotheses. The final pass checked the assembled rows and their
references. Searches included Lp, functional analysis, convexity, Sobolev spaces,
bounded variation, domains, monotone operators, PDE and paper notes. A whole-vault
source scan found no explicit Friedman citation; the matches are mathematical
comparisons, not claimed citations of Friedman by the notes. Existing bibliography
keys are copied verbatim, including the distinct `evansgariepy` and
`evansgariepy2015` keys.

Several findings materially affect how the map should be read:

- Theorems 4.9.1 and 4.9.2 have more general elliptic uniqueness and maximum-principle
  notes. Their Laplacian cases are obtained by choosing identity principal
  coefficients and zero lower-order terms.
- Theorem 2.4.3's subsequence note assumes convergence in measure to a supplied
  limit. It does not prove the inventory's Cauchy-in-measure existence theorem or
  state almost uniform convergence. The note itself records this difference.
- Theorem 2.13.1's signed decomposition notes use finite-total-variation signed
  measures. They do not cover all sigma-finite signed measures in the inventory.
- Theorem 2.16.3 has only a partial cylinder slicing statement. Its target is in
  `Challenges/AnalysisBase/BoundedVariation/Sectional.lean:65`, with `sorry` at
  line 84, and no production declaration was found. The note labels it queued.
  Its presence in this map records a statement, not an implementation.
- Corollaries 4.14.4 and Theorem 4.14.6 have real, unique, norm-preserving Lp
  representation statements, but the cited targets do not state the linear
  isometric equivalence itself. The scalar restriction and p=1 endpoint are
  explicit in the map. Theorem 6.2.7 similarly has an operator form of complex
  Lax-Milgram rather than the full sesquilinear-form representation statement.
- Lemma 6.4.7 is not matched merely because a note is called
  `Hilbert-Basis-Countable`. Its Statement asserts existence of one countable basis,
  not countability of every given basis. A suitable local helper exists at
  `HilbertBasisCountable.lean:30`, but is not that note's target.
- Some classified local leads are stale or unlocated: `exists_subseq_dominated_convergence`,
  `uniformIntegrable_singleton`, `norm_lpPairing_eq`, `lpDualIsometrySigmaFinite`
  and `l1DualIsometrySigmaFinite`. The named functional-analysis reflexivity-isometry
  theorem was also not found; a private helper exists in `Lp/SequenceSpaces.lean`.
  Actual current note targets were used instead. In particular, extracting a
  dominated subsequence from strong convergence is not dominated convergence.

The comparison assumes the descriptions and numbering in `Friedman1982.csv` are
the requested targets. I did not inspect the original book or reverify the
classified file's upstream Mathlib claims. Thus this is not a source fidelity
audit. Where the inventory leaves scalar fields or standing hypotheses implicit,
the map conservatively records real-only or complex-only scope rather than
asserting that this is Friedman's exact convention. Elementary reformulations
(normalizing a functional, compact-ball criteria, taking a displayed conjunct,
or specializing p=2) are identified as reading-level comparisons, not new compiled
corollaries. The final independent comparison added the Euclidean real-function
cases of Corollaries 2.10.2 and 2.10.3 by the endpoint Holder estimate, explicitly
recording the finite-norm/measurability conversion to integrability and, for
2.10.3, the constant second factor on a finite-measure set.
Missing-note judgments remain search findings; obscure equivalent
formulations could require further mathematical investigation.

Validation used Python's standard-library CSV parser and read-only source checks.
It confirmed the exact reference header, 250 unique rows in source order,
unchanged source fields, eleven well-formed fields per row, valid relation values,
matching note/declaration/task bindings, and existing evidence paths with correct
Statement or theorem lines. No Lean, Lake, mfg build/export commands, or test suite
were run. No implementation, challenge-check, kernel-replay or fidelity-review
status was advanced. The requested plain CSV and two-file scope take precedence
over workbook-generation defaults; no spreadsheet workbook or support files were
created. No out-of-task instructions were encountered in the data read.

Commit status: left uncommitted on `work/FRIEDMAN-RESULT-MAP`. The local staging
attempt failed because the sandbox refused creation of `.git/index.lock`
(`Operation not permitted`). No permission bypass was attempted and nothing was
pushed. Suggested commit message: `docs(inventory): map Friedman results to vault
notes`, with trailer `Agent: codex`.
