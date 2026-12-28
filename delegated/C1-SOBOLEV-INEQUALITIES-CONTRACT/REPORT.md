# C1-SOBOLEV-INEQUALITIES-CONTRACT report

Date: 2026-11-10. Author: codex.

The first command, `git branch --show-current`, returned
`work/C1-SOBOLEV-INEQUALITIES-CONTRACT`. The working tree was initially clean.
Read `AGENTS.md`, this packet's `TASK.md`, the relevant rules in `plan.md`, the
proposal, the production module, and existing note/challenge examples.

## Delivered

Added all four requested theorem notes under `vault/AnalysisBase/Sobolev/`:

- `Gagliardo-Nirenberg-Sobolev-C1.md` for
  `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_c1`.
- `Sobolev-Bounded-Support-C1.md` for
  `AnalysisBase.Sobolev.sobolev_bounded_support_c1`.
- `Sobolev-Interpolated-C1.md` for
  `AnalysisBase.Sobolev.sobolev_interpolated_c1`.
- `Poincare-Bounded-Support-C1.md` for
  `AnalysisBase.Sobolev.poincare_bounded_support_c1`.

Added `Challenges/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean` and its JSON
configuration. All four target signatures are copied exactly from the
production module, in `AnalysisBase.Sobolev`, with `sorry` only in the target
proofs. The challenge imports only Mathlib. Its configuration names the four
targets and solution module `AnalysisBase.Sobolev.SobolevInequalitiesC1`.

Each note has the required JSON-valued front matter, `authored_by: ["codex"]`,
the four required sections, and no task field or generated sections. No
signature uses a project-defined predicate, so no project-definition links or
Spec/Interface changes are needed. Existing notes are linked where relevant in
the explanatory sections.

No result was omitted: the module proves all four proposed headline results,
and all their signatures are available from Mathlib alone. Both cited keys,
`evansPartialDifferentialEquations2010` and
`brezisFunctionalAnalysisSobolev2010`, exist in the canonical bibliography.
No bibliography entry is missing.

## Fidelity findings

- The statements describe globally continuously differentiable real-valued
  functions with compact **topological** support. For bounded-domain results,
  that closed support must be contained in the open set. The notes do not
  replace this condition by almost-everywhere vanishing or a weak trace.
- The bounded-domain declarations fix the whole set before choosing their
  constants. The proposal and proof comments describe stronger dependence only
  on its measure or diameter, and the proofs do construct such constants, but
  this uniformity is not part of the theorem signatures. The Statements say
  dependence on the set; the Fidelity sections explain the distinction.
- The first three results force finite exponents and dimension at least two.
  Poincaré includes finite exponents at least one and dimension one, and its
  explicit positive-dimension hypothesis excludes the genuine counterexample
  given by the constant one function on the one-point space in dimension zero.
- The derivative is measured in the Euclidean operator norm, equal to the
  Euclidean gradient norm. Continuous differentiability and compact support
  make the extended norms finite and the derivative genuine; the Sobolev
  conjugate denominator is positive under the stated hypotheses.
- Evans, §5.6.1, Theorem 1, printed p. 277, supplies the compactly supported
  classical GNS statement. Theorem 3 begins on printed p. 279 and continues on
  p. 280; its bounded-domain statement covers the full zero-boundary Sobolev
  class. These page references were checked against the
  [searchable transcription of the original Evans scan](https://djvu.online/file/0lRTzc2Jm2Ibe).
- Brezis, Theorem 9.9, printed p. 278; Corollary 9.10, printed p. 281; and
  Corollary 9.19, printed p. 290, cover full Sobolev spaces. The notes explicitly
  record their restriction here to compactly supported classical functions.
  Brezis's Sobolev norm on printed p. 263 uses a sum of coordinate derivative
  norms, so the interpolation note records the equivalent-norm change absorbed
  in the unspecified constant. These references were checked against the
  [Brezis book PDF](https://www.math.utoronto.ca/almut/Brezis.pdf).
- The proposal's auxiliary reference to Brezis Corollary 9.14, pp. 284–285,
  concerns a different extension-domain embedding with boundary regularity and
  a full Sobolev norm. The bounded-support note instead cites Evans Theorem 3,
  which matches the zero-boundary setting. Brezis Remark 20, equation (30),
  printed p. 290, is also a closer gradient-only comparison than Corollary 9.14.

## Validation

Successfully ran the sole requested Lean build:

```text
lake build Challenges.AnalysisBase.Sobolev.SobolevInequalitiesC1
```

It completed with exit code 0. Warnings were the four intentional target
`sorry` proofs and Mathlib's suggestion to add a module-system header.
No second Lean build ran concurrently. No bare library build, `mfg.py check`,
`mfg.py refresh`, audit, approval, landing, or generated-ledger update was run.

Standard-library Python checks verified exact signature text against the
production module, challenge configuration coverage, the Mathlib-only import,
the four target-only `sorry` proofs, and Lean lines at most 100 columns. The
project's existing note parser and book converter accepted all four notes'
front matter and Statement sections. Required sections, source keys, and all
note links were checked. A read-only second review found no material
English-to-Lean mismatch. This is drafting verification, not a recorded
cross-family fidelity audit. No proof or existing challenge was changed.

## Remaining limitations and delivery

Source verification used extracted book text, not page-image inspection.
Brezis's standalone gradient-norm normalization was not located explicitly;
the notes identify the formal Euclidean norm and do not claim a sharp source
constant. Equivalent coordinate norms change only the allowed constant. The
Statements passed the LaTeX converter; no book PDF was generated in this task.
The landing gates and later formal reviews remain responsible for their usual
checks and generated status records.

Only the seven allowed files were added. No out-of-task instructions were
encountered in the repository data that was read.

Work is **uncommitted**: staging the new contract files failed because the
sandbox refused creation of `.git/index.lock` with `Operation not permitted`
(exit code 128). No push was attempted. Suggested commit message:

```text
docs(sobolev): add C1 inequality notes and challenges

Agent: codex
```
