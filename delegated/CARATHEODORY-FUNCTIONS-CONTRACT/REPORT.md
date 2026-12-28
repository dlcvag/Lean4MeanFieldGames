# CARATHEODORY-FUNCTIONS-CONTRACT report

Date: 2026-11-10. Agent: codex.

## Scope and deliverables

The first command was `git branch --show-current`; it returned
`work/CARATHEODORY-FUNCTIONS-CONTRACT`. The initial working tree was clean.
Read `AGENTS.md`, this packet's `TASK.md`, the relevant project rules, the
proposal, the production module, and the note/challenge examples.

Created these three notes, each with the required JSON-valued front matter,
`authored_by: ["codex"]`, and Statement, Why it matters, Proof idea, and Fidelity
sections, without a task field or generated sections:

- `vault/AnalysisBase/Lp/Caratheodory-Jointly-Measurable.md`, for
  `AnalysisBase.Lp.caratheodory_jointly_measurable`.
- `vault/AnalysisBase/Lp/Scorza-Dragoni.md`, for
  `AnalysisBase.Lp.scorza_dragoni`.
- `vault/AnalysisBase/Lp/Caratheodory-Infimum-Measurable.md`, for
  `AnalysisBase.Lp.caratheodory_infimum_measurable`.

Created `Challenges/AnalysisBase/Lp/CaratheodoryFunctions.lean` and its `.json`.
The challenge imports only Mathlib, uses namespace `AnalysisBase.Lp`, copies
all three production signatures verbatim, and gives each a `sorry` proof.
The configuration lists all three targets and the production solution module.

No proposed headline result was omitted: all three are proved. Private helper
lemmas were left out because they are internal, not headline results. Every
signature uses only Mathlib definitions, so no project-definition links or
additional Spec/Interface definitions were needed. Both source keys, `Ekeland`
and `evansgariepy2015`, already exist. No existing challenge or proof was changed.

## Source verification and corrections

Read the actual source PDFs, including visual inspection of the relevant printed
pages, with parallel read-only checks of source fidelity and contract semantics:

- Ekeland–Temam, *Convex Analysis and Variational Problems* (1999), Chapter VIII,
  printed pp. 231–237 (PDF pp. 246–252), local file
  `<books folder>/Ekeland_Temam_Convex_analysis(1999).pdf`.
- Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition (2015), §1.2, Theorem 1.14, printed pp. 21–22 (PDF pp. 37–38), local
  file `literature/books/foundations/EvansGariepy2015.pdf`.

The proposal and production docstrings were useful starting points but contain
source descriptions that should not be repeated unchanged:

1. Scorza–Dragoni's `MeasurableSet Ω` means Borel measurability for the canonical
   Euclidean measurable space, not arbitrary completed Lebesgue measurability.
   The first-variable sections are Borel measurable on all of Euclidean space,
   and second-variable continuity holds at every base point, even outside Ω.
   The note states those exact hypotheses.
2. Ekeland–Temam Proposition 1.1, printed p. 234, says that a Carathéodory
   function is a normal integrand. It is not literally the joint-measurability
   statement proved here. The source allows extended-real values, an open
   Euclidean base with Lebesgue measure, a Borel parameter subset, and continuity
   only almost everywhere. Its normal-integrand definition uses a Borel
   representative. The note distinguishes that from actual product measurability
   of the original real-valued function over an arbitrary measurable base.
3. The unnumbered Scorza–Dragoni theorem, printed p. 235, is an equivalence
   formulated locally on each compact subset of an open domain, with loss at
   most ε. Lean gives the forward continuity conclusion on a compact subset of
   an entire finite-measure Borel set, with loss strictly less than ε, for a
   globally defined real-valued function and the whole Euclidean parameter
   space. These differences are explicit in Fidelity.
4. Ekeland–Temam Theorem 1.2, printed pp. 236–237, already assumes a fixed compact
   set. The proposal's attribution to a varying feasible multifunction is
   incorrect. Its measurable-selector theorem concerns normal integrands;
   measurability of the minimum is explicitly deduced just after its proof on
   printed p. 237. The note cites both the theorem and that consequence.
5. Evans–Gariepy Theorem 1.14 is Lusin's theorem, not Scorza–Dragoni. It supports
   the proof method. The private helper specializes its measure to Lebesgue
   measure and uses Borel measurability, while generalizing the target to a
   second-countable topological space. This distinction is in Fidelity.

## Checks

- `lake build Challenges.AnalysisBase.Lp.CaratheodoryFunctions` succeeded.
  The expected three `sorry` warnings appeared, along with Mathlib's advisory
  warning about its module-system import. This was the only Lean build run;
  no library build, `mfg.py check`, or `mfg.py refresh` was run.
- A Python standard-library check compared all three challenge signatures
  byte-for-byte with production and checked the target list, module names,
  imports, placeholder count, and 100-column Lean line limit.
- The project's `project.parse_note_text`, `project.bibliography_keys`,
  `book.check_statement`, and `book.statement_to_latex` passed for all three
  notes. These were read-only checks, with Python bytecode writing disabled.
  A leading vertical bar in the Scorza–Dragoni display initially triggered the
  Markdown table detector; using LaTeX `\lvert` and `\rvert` fixed it.
- No full book or PDF was generated. No audit or human approval was recorded;
  the later landing gates and independent fidelity review remain responsible
  for their normal checks.

## Remaining observations

The source's measurable-selector theorem prints an equality for all base
points, even though its normal-integrand definition only imposes regularity
almost everywhere and earlier arguments change representatives. The note
records this tension rather than silently changing the printed conclusion.
Resolving the source's convention is left to the later fidelity audit. It does
not create an ambiguity in the Lean contract, whose hypotheses and conclusions
hold at every base point. Nonemptiness, compactness, and continuity ensure the
real infimum is a finite attained minimum, without a default-value problem.

No file or source examined appeared to instruct work outside this task. Changes
are confined to the six allowed files; no proof, proposal, bibliography,
generated ledger, review record, or shared dependency was edited. Nothing was
pushed or landed on main.

## Commit status

All six files remain uncommitted. Staging the six allowed paths with `git add`
failed because the sandbox could not create `.git/index.lock`:
`Operation not permitted`. No commit was attempted after that failure, and no
permission bypass was attempted.

Suggested commit message: `docs(lp): add Caratheodory function contracts`, with
the trailer `Agent: codex`.
