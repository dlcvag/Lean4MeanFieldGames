# Fidelity comparison: Non-Lebesgue-Measurable-Set

Auditor: codex (OpenAI), 2026-12-04. Independent source-first audit.

## Source premises and quantifiers (written before opening the note or Lean)

Source: Avner Friedman, Foundations of Modern Analysis (Dover, 1982),
Theorem 1.6.1, printed pp. 14-15 (PDF page 11), with Sections 1.4-1.6,
printed pp. 11-14. The registry citekey is
`friedmanFoundationsModernAnalysis1982`, present in `bibliography/proposed.bib`.
The PDF was read from the main checkout's `literature/books/foundations/Friedman1982.pdf`;
its SHA-256 matches the registry:
`1a205ffba93cfc75bcfae4bdc3878e220d2f33454dbd31c6bca6b75ff6d41e00`.

The ambient set is the real line, with Lebesgue outer measure constructed from
open intervals and their lengths. Lebesgue measurable means measurable for the
complete measure obtained by the Caratheodory construction, not merely Borel.
There are no input sets or hypotheses. The assertion is existential: there is a
subset F of the real line which is not Lebesgue measurable. Classical choice is
used to select representatives modulo rational translation. In the printed
proof these representatives are chosen in [0,1/2]; this is a construction, not
an additional hypothesis of the theorem. The witness depends on the choice of
representatives, and no canonical set is asserted. Countability of the rationals,
translation invariance, and positive measure of an interval yield the contradiction
if the representative set is assumed measurable.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Existential `s : Set ℝ` | source | The subset of the real line in Theorem 1.6.1. |
| Fixed real Borel measurable-space and Lebesgue `volume` instances | standing | Section 1.6 fixes Lebesgue measure; completion is expressed explicitly by the predicate. |
| Conclusion `¬ NullMeasurableSet s volume` | source | Nonmeasurability for completed Lebesgue measure. |

There are no theorem parameters or hypotheses and no project-defined structure
fields in the statement. The quantified set is a conclusion witness, not an
assumed nonmeasurable set. The private rational-equivalence setoid occurs only in
the proof, not in the statement's definition closure.

## Source against note; note against Lean

The Statement accurately gives the completed-measure assertion, including its
equivalent characterization by a Borel set modulo a Lebesgue null set. It does
not substitute the substantially weaker assertion that a non-Borel set exists.
The source citation and page are correct. The empty `sources` metadata is not a
missing citation here: Fidelity supplies the exact key, book and theorem, which
were checked against the registered local scan.

The production target and independent challenge have identical explicit
signatures: `∃ s : Set ℝ, ¬ NullMeasurableSet s volume`. There are no implicit
hypotheses that restrict the witness. The extra production corollary asserting
non-Borel measurability is not substituted for the audited target.

Definition checks (for the upstream predicate used by this theorem): body PASS;
carrier/type PASS; independence of representatives PASS; characterization PASS;
arbitrary-choice independence PASS. Specifically,
`Mathlib/MeasureTheory/Measure/NullMeasurable.lean:91` defines null measurability
using the eventually measurable space for `ae volume`.
`Mathlib/MeasureTheory/MeasurableSpace/EventuallyMeasurable.lean:44` defines its
sets by existence of a Borel set agreeing almost everywhere. Thus it is exactly
the completion, not an unrelated predicate consistent with the wording. The
carrier is an ordinary set of reals, not an equivalence class with a selected
representative. No choice or fallback appears in the predicate. Classical choice
in the proof constructs the existential Vitali set; canonicity is neither stated
nor needed, and every choice satisfying the representative conditions works.

The private setoid has relation x-y in Q and genuine reflexivity, symmetry and
transitivity fields. Its quotient selects one element per rational coset in
[0,1/2]. These are proof-internal constructions, not extra assumed fields.
The proof uses null-measurable countable additivity for the disjoint translates,
then countable subadditivity for their rational translates covering the line.
This establishes precisely the source's stronger completed-measure assertion.

## Vacuity, dependencies, readability, and traps

No premises can make the implication vacuous. The construction supplies a
nonempty witness in classical mathematics. There is no integral, derivative,
conditional zero value or division in the statement. The proof's translations
use 1/(k+2), whose denominators are positive for every natural k; no division by
zero is involved. No parameter-dependent estimate or uniform constant is
promised. The sole witness can depend on classical representative choices, as in
the source.

The statement is short and readable and is the full printed existence theorem.
It does not claim that every non-Borel set is non-Lebesgue-measurable. The known
compact-support, scalar L-infinity duality, vector-valued regularity, and L1 weak
compactness traps are not invoked.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` was attempted without `--write`. It stopped
before emitting statement warnings: `PermissionError` opening the shared
`~/WorkLocal/lean4mfg/memory.lock`. Consequently this audit does not
claim a successful coherence run or a mechanically verified absence of warnings.
The manual check of the signature and the definition-warning rule in
`tools/coherence.py:533` finds no project-defined constant or bundle in this
statement's closure, hence no local nullary Prop definition to hide an assumed
theorem. The rational setoid and classical choice are proof-only. No other
system's comparison was read. No build, audit-record command, or writing git
command was run.

Verdict: PASS

The source, note and challenge agree on existence of a set nonmeasurable for
completed Lebesgue measure, and the production statement preserves that meaning.
The coherence execution limitation above is reported separately from this
mathematical fidelity verdict.
