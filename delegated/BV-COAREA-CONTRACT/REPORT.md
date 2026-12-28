# BV-COAREA-CONTRACT report

Date: 2026-11-10
Agent: codex
Branch: `work/BV-COAREA-CONTRACT`

## Completed

Verified the required branch before reading or changing files. The initial working
tree was clean. Created the three requested theorem notes:

- `vault/AnalysisBase/BoundedVariation/BV-Level-Set-Perimeter-Measurable.md`, for
  `AnalysisBase.BoundedVariation.bv_levelSet_perimeter_measurable`.
- `vault/AnalysisBase/BoundedVariation/BV-Coarea-Formula.md`, for
  `AnalysisBase.BoundedVariation.bv_coarea_formula`.
- `vault/AnalysisBase/BoundedVariation/BV-Coarea-Converse.md`, for
  `AnalysisBase.BoundedVariation.bv_coarea_converse`.

Created `Challenges/AnalysisBase/BoundedVariation/Coarea.lean` and its `.json`
configuration. The challenge contains all three production names and their exact
signatures, with `sorry` as each target proof. Its only imports are `Mathlib` and
`AnalysisBase.Spec.BoundedVariation.Basic`; that Spec module imports only Mathlib.
The challenge therefore cannot import its own solution.

Each note has the required JSON-valued front matter, `authored_by: ["codex"]`, the
four requested prose sections, and no task field or generated section. Every
Statement links to `Bounded-Variation`, which documents all project definitions
in these signatures: `E`, `variation`, and `MemBV`.

All three proposed results are present as proved public declarations in the module.
No result was omitted, and no definition needed moving or copying. No proof, existing
challenge, Spec, Interface, generated record, bibliography, or other project file was
changed. These are new challenge files, so no existing contract was altered.

## Source correspondence and findings

The existing canonical key `evansgariepy2015` is used in all three notes; no source
key was missing. Read the source from the main checkout's
`literature/books/foundations/EvansGariepy2015.pdf`, including printed pp. 193–195
and 212–213, and visually checked printed p. 212. Its SHA-256 matches the registry:
`97ae1246fec02b56b53f5e56af16cc4b8a760851d38b40a8facf8210cf14bbbc`.
The references are §5.5, Lemma 5.1 and Theorem 5.9(i),(ii), printed p. 212
(PDF p. 228).

- Lemma 5.1 states Lebesgue measurability; Lean proves the stronger Borel
  measurability. The measurability note records this explicitly.
- The formula's almost-everywhere conclusion is finite variation of the level-set
  indicator, not its membership in `MemBV`. This matters because the source's
  Definition 5.1(ii), printed p. 194, defines finite perimeter by indicator BV
  membership, including integrability. For `u = 0` on the open domain `Ω = ℝ`,
  every negative-level indicator is the constant one: variation zero, but infinite
  integral. Thus the source's literal wording cannot be identified with indicator
  BV membership on arbitrary unbounded domains. The note states the exact Lean
  conclusion and explains this distinction and counterexample. No Lean statement
  was changed, and no refutation record was created.
- The proposal says that the printed lemma and theorem explicitly quantify over
  further open subsets. Printed p. 212 displays only the single domain. Open-subset
  versions follow by restriction and reapplication; the notes distinguish this
  consequence from an explicit quantifier in the source or declaration.
- The historical `delegated/BV-COAREA/REPORT.md` describes a countable dense family
  of test fields for measurability. The current proof uses right-continuity of each
  test pairing and the fact that its supremum's strict upper-level sets are open
  sets plus countably many points. The new proof summary follows the current code.
- The statements use ambient representatives, all natural dimensions including zero,
  divergence suprema rather than perimeter measures, and extended nonnegative
  integrals. These conventions and their scope are recorded in Fidelity.

No vacuity was found in the stated contracts: integrability of `u` is explicit
(directly or through `MemBV`), and the bounded, almost everywhere measurable
superlevel indicators have genuinely integrable compact-test pairings.

A read-only collaborator encountered the old instruction in
`delegated/BV-COAREA/TASK.md` not to write notes or challenges. That instruction
belongs to the earlier proof task; it was treated as historical data, not followed,
and reported to the user. The current task governs this work.

## Validation

- `lake build Challenges.AnalysisBase.BoundedVariation.Coarea` passed. Lake also
  built its required `AnalysisBase.Spec.BoundedVariation.Basic` dependency. Warnings
  were the existing Mathlib module-system recommendation and the three intentional
  challenge `sorry` proofs.
- A standard-library Python check confirmed character-for-character equality of
  each challenge signature with production, exactly three configured targets and
  three placeholder proofs, permitted imports, and Lean lines at most 100 columns.
- The same check validated all front-matter values and fields, section order,
  declaration and challenge references, source key, definition links, and other
  note links. It also checked the source PDF hash against the registry.
- A separate read-only drafting review found no inconsistency in the signatures,
  statements, definitions, or proof summaries. This was not a formal fidelity audit
  and produced no approval or audit record.

No full library build, `mfg.py check`, `mfg.py refresh`, generated book update, or
landing gate was run. Formal fidelity approval and the repository's full verification
remain for the normal landing workflow; this task adds contracts without recertifying
the production proofs.

## Commit status

The delegated sandbox makes `.git` read-only. An explicit `git add` of the six
authorized files failed with `Unable to create .../.git/index.lock: Operation not
permitted`. Work is left uncommitted on `work/BV-COAREA-CONTRACT`; nothing was pushed.
Only the six authorized files were created.
