# BV-B0 report

## Second attempt — 4 November 2026

Agent: Codex. Branch: `work/BV-B0`.
Baseline: `31cf733335cbbc314f7b4fd591d786b980b574b7`.

### Outcome

Completed both remaining targets, `memBV_iff_gradient` and `gradient_unique_mass`,
with their exact proposed signatures. All ten results from the first attempt are
retained, with their signatures and proof bodies unchanged. The production module
has twelve public results and contains no admitted proof or new public definition.
The proposal now records both targets as proved and preserves the first attempt's
representation discussion as historical context.

The new private sharp representation lemma constructs D with `HasBVGradient Ω u D`
and `D.variation univ ≤ variation Ω u`. It uses the following verified bridges:

- The negative divergence pairing is a bounded linear functional on the subspace
  of compactly supported C¹ fields inside Ω. Derivative-product integrability is
  explicit, and the bound uses the existing variational supremum.
- Hahn–Banach extends this functional with the same norm. Positive extension on
  position × closed Euclidean unit ball converts it to a positive scalar functional.
- Mathlib's Riesz–Markov theorem gives a positive measure whose total mass is bounded
  by the original variation. Weighting by the ball coordinate and mapping to position
  gives a vector measure with the same bound.
- A vector-density integration identity follows from simple-function approximation
  and dominated convergence. Restricting to Ω preserves the scalar test identities
  and supplies zero variation on its complement.
- The existing variation upper bound and uniqueness then give the equivalence and
  exact mass equality. No intermediate result assumes either requested conclusion.

No challenge, note, approval, source definition, bibliography entry, or dependency was
changed. No code from `work/GR-SIGNED-RIESZ` was imported or copied. The existing BV
Spec definitions were used unchanged under this task's authorization; their owner
approval remains separate.

### Mathematical review and surprises

The sharp positive-extension argument makes a separate smooth approximation limit
unnecessary. Support-preserving smooth and unit-field approximation were checked in
scratch work but are not needed by the delivered proof. This avoids any loss from
summing coordinate masses. The closed unit ball also handles dimension zero without
an extra nonemptiness assumption.

The positive functional on bounded continuous functions is represented only on its
compactly supported restriction. Possible mass at infinity causes no issue: the
finite representing measure needs a mass upper bound, and every BV test has compact
support. The compact ball fibre preserves compact support after lifting.

Mathlib lacked a directly usable vector-density integration theorem at this pin;
the private simple-approximation proof supplies it with explicit integrability and
variation domination. Independent read-only reviews of the lifting, restriction,
and final composition found no missing support, finiteness, or non-vacuity assumption.
No counterexample or unusable definition was found.

No inspected repository source requested action outside the delegated scope.
Only the three authorized delivery paths were changed.

### Verification and delivery

The branch check printed `work/BV-B0`, and the starting tree was clean.

| Check | Result |
|---|---|
| `python3 tools/mfg.py doctor` | Passed |
| Required targeted build and `check_axioms` executable | Passed |
| Targeted axiom check | 124 declarations OK |
| Full `python3 tools/mfg.py check` | Passed, exit 0 |
| Full kernel replay | 1,378 declarations in 56 modules OK |
| Full axiom check | 1,378 declarations OK |
| Coherence | 173 notes, zero problems |
| `python3 -m unittest discover -s tests` | 361 tests passed |
| Exact proposed/proved signatures | All twelve match character for character |
| Prior public signatures and proof bodies | All ten unchanged |
| Whitespace and line lengths | Clean; every delivery line is at most 100 columns |

The full gate runs in `/private/tmp/bv-b0-second-validation`, an isolated clone with
byte-identical delivery source and the same read-only Mathlib store. The check
regenerates notes, ledger, queue, and book output, so these generated files remain
in that validation clone. Its existing build cache was copied using APFS cloning;
Lake checks dependencies and source hashes, and the full gate replays the declarations.
The run uses `LEAN_NUM_THREADS=2 LEAN4MFG_JOBS=1`.

Logs: `/private/tmp/bv-b0-second-targeted.log`, `/private/tmp/bv-b0-second-axioms.log`,
`/private/tmp/bv-b0-second-check.log`, and `/private/tmp/bv-b0-second-tests.log`.
The targeted build emits only the existing Mathlib module-system advisory.
Both book PDFs were generated successfully in the validation clone.
The exact validated Lean source SHA-256 is
`71677b59038f20f6caa0776c7aaaab2f8e97e0d59b10b1374f90096b58f7ae40`.

The work is **uncommitted**. Staging exactly the three authorized files failed with
`Unable to create .../.git/index.lock: Operation not permitted` (exit 128).
The sandbox makes `.git` read-only; no bypass was attempted. No push or landing was
performed. The final branch check still printed `work/BV-B0`.
Suggested commit: `feat(bv): complete sharp derivative representation`, with trailer
`Agent: codex`.

## First attempt (preserved account)

The first attempt below was subsequently committed as `277119c`. Its incomplete status
and sandbox delivery note describe that earlier attempt.

Date: 4 November 2026. Agent: Codex. Branch: `work/BV-B0`.
Baseline: `53b20d9f7c21e85fff824c851e6d528ac760a8bc`.

### Outcome

Partial completion, as permitted by the packet. The full original targets are preserved
in `docs/proposals/BV-B0.md`, with exact signatures, proposed note names, readable
statements, and source correspondence. No challenge, note, approval, bibliography entry,
or public definition was added or changed.

The production module proves ten public results:

- `variation_congr_ae`, `memBV_congr_ae`, `hasBVGradient_congr_ae`: invariance of
  variation, BV membership, and the derivative relation under a.e. equality.
- `variation_le_gradient_mass`: the isotropic variational supremum is bounded by the
  Euclidean vector derivative's variation mass.
- `memBV_of_hasBVGradient`: the measure-to-BV implication of the planned equivalence.
- `gradient_unique`: uniqueness on open domains, including the ambient zero extension.
- `signedMeasure_decomposition`, `signedMeasure_decomposition_unique`,
  `signedMeasure_decomposition_null`: the canonical finite signed-measure split,
  uniqueness, and inheritance of variation-null sets.
- `HasBVGradient.coord_decomposition`: the split for each BV gradient coordinate,
  with both components still zero outside the domain. Coordinate zero in dimension
  `d + 1` supplies the time-derivative adapter.

Four private lemmas establish the vector-field pairing and smooth-test separation.
The uniqueness proof uses smooth cutoffs and regularity of finite variation measures.
The mass bound uses the Euclidean inner-product pairing, not a sum of coordinate masses.
The ac density's integrability and singularity are explicit in the decomposition results.

### Remaining work and uncertainty

`memBV_iff_gradient` and `gradient_unique_mass` are proposed but not proved or declared
in production. The missing pieces are existence of a representing finite vector measure
from the supremum definition and the reverse mass inequality. No theorem was weakened
or supplied with an assumption that asserts either missing conclusion.

A sharp representation lemma producing D with `HasBVGradient Ω u D` and
`D.variation univ ≤ variation Ω u` would complete both targets using the present
upper bound and uniqueness. Mathlib's positive scalar Riesz–Markov API is relevant,
but searches found no directly applicable sharp signed/vector-functional representation.
Smooth approximation with simultaneous support and Euclidean unit-norm control is
another necessary bridge for an independent mass characterization.

A further reuse search found the sibling `GR-SIGNED-RIESZ` implementation of scalar
signed and coordinate Riesz representation on compact metric spaces. Its production
module is not in this branch. It is useful for the next step, but still leaves the
open-domain extension and sharp Euclidean vector-variation identity. The proposal
records its declaration names and locations; no sibling code was copied or imported.

The definitions appear usable; no false or vacuous statement was found. Their owner
approval remains a separate project requirement. This task used them unchanged under
the explicit delegated authorization and did not record an audit or approval.

### Sources and surprises

The plan cites the 1992 Evans–Gariepy edition, but that local PDF has been replaced by
the 2015 revision. The proposals use the existing key `evansgariepy2015`: Definition
5.1 on p. 194, Theorem 5.1 on pp. 194–195, coordinate decomposition and variation
remarks on pp. 196–197, and Theorem 1.31 on p. 52. These pages were extracted and
visually checked. Local PDF page numbers are printed page numbers plus 16.

Mathlib's existing signed-measure API supplied the decomposition and uniqueness;
the coordinate application needed a short domination argument for its variation.
No separate anisotropic BV or cylinder definition was introduced.

No source inspected contained an instruction requiring action outside this packet.
Setup commands and plans for other batches were treated as reference data.

### Verification and delivery

The initial branch check printed `work/BV-B0`; the initial working tree was clean.
The final branch check also printed `work/BV-B0`.

All final checks passed:

| Check | Result |
|---|---|
| `python3 tools/mfg.py doctor` | Passed |
| `lake build AnalysisBase.BoundedVariation.DerivativeInterface check_axioms` | Passed |
| `lake exe check_axioms AnalysisBase.BoundedVariation.DerivativeInterface` | 66 declarations OK |
| `python3 tools/mfg.py check` in the isolated validation clone | Passed, exit 0 |
| Full kernel replay | 1,321 declarations in 56 modules OK |
| Full axiom check | 1,321 declarations OK |
| Coherence | 173 notes, zero problems |
| `python3 -m unittest discover -s tests` in the validation clone | 361 tests passed |
| Exact proposed/proved signature comparison | All ten match character for character |
| Whitespace and line lengths | Clean; every delivery line is at most 100 columns |

The full gate built both book PDFs in the validation clone. The targeted build emitted
only the standard advisory about importing Mathlib without the module-system header,
also emitted by the existing Spec file. No proof or linter error remained.

`mfg.py check` regenerates notes, ledger, queue, and book output. To respect the
three-file restriction, its full run uses `/private/tmp/bv-b0-validation`, an isolated
clone of this branch with the exact authorized files overlaid and the same read-only
Mathlib store. Generated changes from that check are not copied back.
The final full gate used `LEAN_NUM_THREADS=2 LEAN4MFG_JOBS=1`; earlier concurrent
validation attempts were interrupted because of memory pressure, then rerun to completion.
Existing project build artifacts were reused, with Lake checking their source/dependency
hashes and the full gate replaying the production declarations through the kernel.

Validation logs from this run are `/private/tmp/bv-b0-targeted.log`,
`/private/tmp/bv-b0-check.log`, and `/private/tmp/bv-b0-tests.log`.

Only the three authorized paths are delivery changes. No push or landing was performed.
The work is **uncommitted**: `git add` for exactly those paths failed with
`Unable to create .../.git/index.lock: Operation not permitted` (exit 128).
The sandbox makes `.git` read-only. No attempt was made to bypass it.
Suggested commit message: `feat(bv): prove finite derivative interface adapters`,
with trailer `Agent: codex`.
