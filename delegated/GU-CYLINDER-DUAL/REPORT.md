# GU-CYLINDER-DUAL report

Date: 4 November 2026. Branch: `work/GU-CYLINDER-DUAL`.

## Work

- Preserved the early plan's B2 signature in namespace `AnalysisBase.Sobolev`:
  `existsUnique_cylinder_coefficient_functional`.
- Constructed its bounded functional by composing native scalar `lpPairing` maps with
  the existing product, derivative, and initial-trace maps, then summing and subtracting.
  Hölder integrability justifies splitting the displayed integral; uniqueness is extensional.
- Added a companion quantitative operator-norm estimate using the maximum product/graph
  norms and the existing explicit slice-trace estimate. The coefficient norms are native
  norms of `MemLp.toLp` classes, so the statement includes the endpoint exponents.
- Proposed both note names, readable statements, exact Lean signatures, and source
  references in `docs/proposals/GU-CYLINDER-DUAL.md`.

No new public definition is introduced. No vector pairing copy is needed because the
spatial coefficient array pairs with scalar derivative coordinates. No challenge, vault
note, specification, interface, bibliography, or approval record was changed.

## Fidelity and prerequisites

The source is `gomesExistenceStructureFirstOrder2026`, `main.tex`, equation `defA`
(lines 1461–1466), its following unlabelled proposition (1468–1470), and the
well-definedness argument (1472–1483), particularly the bounded linear estimate
(1482–1483). These results extract its coefficient-assembly step; they do not claim to
prove the nonlinear Hamiltonian coefficient bounds or the paper's MFG theorem.

The construction works on the full Sobolev graph. Restriction to the terminal subspace
used in the paper cannot increase its norm. The norm estimate uses the library's maximum
norms; it does not assert equality with the paper's usual Sobolev norm. Uniqueness is for
the functional, not for its coefficient representation.

The trace definitions remain in production code, and `Interface/Sobolev.lean` does not
expose them. Their reviewed `Spec/`/`Interface/` exposure remains a prerequisite for
independent challenges. The early plan describes that future promotion and creation of
notes at lines 856–859, outside this packet. This text was treated as prerequisite data,
not authorization to edit those files. No suspicious agent-directed source text was found.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- `lake build AnalysisBase.Sobolev.CylinderDual check_axioms`: passed (9,066 jobs).
  The only new-file warning is the repository-wide Mathlib module-system import warning.
- `lake exe check_axioms AnalysisBase.Sobolev.CylinderDual`: passed,
  `check_axioms: OK (594 declarations)` including imported project declarations.
- Both proposed signatures were compared character for character with their Lean
  declarations; the existence signature was also compared with early-plan B2. All match.
- All Lean lines are at most 100 columns; the file has 182 lines.
- `python3 -m unittest discover -s tests`: passed, 361 tests (627.587 seconds).
- `python3 tools/mfg.py check` in the temporary snapshot: passed, exit 0.
  It built all production libraries, Challenges, and checker targets; kernel replay
  passed for 1,313 declarations in 56 modules (36 seconds); the full axiom check
  passed for 1,313 declarations; both book PDFs built; coherence checked 173 notes
  with 0 problems.

Because `mfg.py check` calls `refresh` and rewrites generated notes and the ledger,
its full run uses `/private/tmp/GU-CYLINDER-DUAL-check-me73qqln`, a temporary local
snapshot. All 111 Lean/tool source files were byte-compared with this checkout before
that run, and the same read-only Mathlib packages and compiled dependency cache were
used. Generated files stay in the snapshot, preserving the three-file edit limit.
Its log is `/private/tmp/GU-CYLINDER-DUAL-check.log`.

Verified Lean source SHA-256:
`8152d1cef2fe2b5a29ee869ddb1ae0e40cf08329f248d2aed62d785c90b41118`.

## Remaining review

No mathematical obstruction or unproved target remains in this packet. Independent
fidelity review and promotion of the statements/trace interface are still future work;
this internal read-only review is not a recorded project audit.

## Commit

The work is **uncommitted**. Attempting to stage exactly the three allowed files failed:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox makes `.git` read-only. No workaround, commit, or push was attempted after
that refusal. The branch remains `work/GU-CYLINDER-DUAL`. Suggested commit message:

```text
feat(sobolev): prove cylinder coefficient functional and norm bound

Agent: codex
```
