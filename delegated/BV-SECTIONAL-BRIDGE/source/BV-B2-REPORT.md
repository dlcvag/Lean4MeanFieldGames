# BV-B2 report

Date: 4 November 2026. Agent: Codex. Branch: `work/BV-B2`.
Baseline commit: `0da9268408d6913dd67ac5ba64f28cbb6f3cb93a`.

## Outcome

Partial B2 implementation, with all four full targets proposed and one fully proved:

| Full B2 target | Result |
|---|---|
| Interval distributional BV ↔ normalized representative | Exact signature proposed; full equivalence remains unproved. Three normalization/Stieltjes lemmas proved. |
| Almost-everywhere spatial W¹,¹ sections | Proved, with one exceptional null set for all tests and coordinates. |
| Jointly measurable temporal slicing and signed reconstruction | Exact signature proposed; general result remains unproved. Measurable signed slices and rectangle reconstruction proved for Borel integrable densities. |
| Equality of integrated sectional and time variation | Exact signature proposed; general signed-kernel result remains unproved. Exact equality on every measurable rectangle proved for integrable densities. |

The six public theorems in `lean/AnalysisBase/BoundedVariation/Sectional.lean` are:

- `bv_exists_right_continuous_representative`
- `bv_rightLim_vectorMeasure`
- `bv_vectorMeasure_eq_of_ae_eq`
- `spatial_weakDeriv_sections`
- `time_density_slicing`
- `time_density_variation`

`docs/proposals/BV-B2.md` supplies note names, readable statements, numbered source/page
references, exact signatures, and individual proof statuses. The five supporting statements
are explicitly separate from the four full targets. No unproved theorem appears in production.

## Definitions and proof method

Only the Euclidean BV definitions and existing torus/cylinder Sobolev predicates are exposed
by the specified files in this checkout. The planned `HasIntervalDerivative`,
`HasAnisotropicBV`, and `essentialVariation` are absent. Their required clauses are written
explicitly in the full proposals, so no new public definition is used or introduced.
The interval proposal is formulated for a supplied signed derivative on ℝ. Conversion from
`MemBV` on `EuclideanSpace ℝ (Fin 1)` still requires the representation/transport bridge.

No private copy of a B0 theorem was needed. The private lemmas here concern right-limit
uniqueness, the common exceptional set, fixed-test spatial slicing, and density/Fubini
adapters. They do not assume any missing B0 theorem.

The scalar results reuse Mathlib's countability of BV discontinuities, right-limit BV
normalization, interval Stieltjes formulas, and exact open-interval variation theorem.
A.e. equality is dense for Lebesgue measure; uniqueness of one-sided limits then gives
Stieltjes invariance.

For spatial sections, separated cylinder tests and the fundamental lemma first yield each
fixed-test equation. Continuous test residuals act on the separable space L¹ × L¹. The open
sets on which they are nonzero admit a countable subcover, producing a common exceptional
null set without an uncountable intersection of full-measure sets. A finite intersection
then handles all spatial coordinates. Vector-section integrability is included explicitly.

The density results use native `Measure.withDensityᵥ`, measurable integrability sets, Fubini,
and `Measure.variation_withDensityᵥ`. The native zero fallback on nonintegrable sections is
accounted for explicitly and occurs only on a null set. All displayed Bochner integrals have
genuine integrability proofs. These results do not identify a singular time derivative.

## What remains uncertain or unfinished

The three unproved full contracts have elaborated statements and mathematical source
comparisons, but no completed Lean proof or recorded independent fidelity audit. In particular:

- The interval equivalence needs the distributional/Stieltjes integration-by-parts adapter,
  reconstruction from a finite signed derivative, and essential-variation minimization.
- The source's approximate-continuity-partition essential variation is not separately encoded;
  no formal equivalence to that definition is claimed.
- General temporal slicing needs a jointly Borel normalized representative and a measurable
  family of signed slice derivatives with reconstruction, including singular time measures.
- General variation reconstruction needs a signed-kernel argument beyond the density case.

The 1992 Evans–Gariepy scan was inspected at the locations cited in the proposals. Cylinder,
normalization, signed-kernel, and rectangle statements are labelled adaptations, not literal
restatements of the book. Only the existing key `evansgariepy` is cited.

## Surprises and behavior checks

An isolated unit spike has pointwise variation 2 but zero distributional derivative and zero
a.e. class. Thus measure mass must be compared with normalized or essential variation.
Also, the function that jumps from 0 to 1 exactly at T is right-continuous and constant on the
exterior half-lines, but its Stieltjes measure charges T while the interior class is zero.
The full normalization proposal therefore includes continuity at T as well as constant
extension. These examples explain the specifications; they are not claimed as separately
formalized counterexamples in this task.

Mathlib's Fubini method names require care: spatial sections use `prod_right_ae`, while time
sections use `prod_left_ae`. The final code has the corresponding directions.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- All four full target signatures: elaborated in a temporary scratch file, with proof
  placeholders confined to that file outside the repository.
- All six proved public signatures: exact text matches against the proposal verified.
- Lean source: 318 lines, no line longer than 100 columns, no new public definitions.
- `lake build AnalysisBase.BoundedVariation.Sectional check_axioms`: passed. The only
  diagnostic is the existing project-wide advisory about importing Mathlib's module system.
- `lake exe check_axioms AnalysisBase.BoundedVariation.Sectional`: passed (540 declarations).
- `python3 tools/mfg.py check`: passed on the temporary validation copy. Kernel replay
  passed for 1,322 declarations in 56 modules; the full axiom check passed for 1,322
  declarations; coherence reported 173 notes and 0 problems. Both book PDFs built.
  Full log: `/private/tmp/bvb2-full-check.log`.
- `python3 -m unittest discover -s tests`: passed (361 tests).

The full checker calls `refresh`, which rewrites generated notes, ledger and book files.
To respect the three-file boundary, it is run on an isolated copy at
`/private/tmp/bv-b2-check-sgnyhnyc`, with the same tracked sources and the exact new Lean file
and proposal. Its generated records are not copied back. The shared Mathlib store remains
read-only and the pin is unchanged. The Lean file and proposal were compared byte-for-byte
with the validation copy. The Lean file SHA-256 is
`f6e4088b48c9bc3c2fa33e30f96034945a466fbfe5f9caee35f0aab9799ab266`.

## Scope and delivery

The only source/document changes are the three allowed files; builds generated ignored artifacts. No challenge, vault note, review,
ledger, bibliography, dependency pin, budget file, or shared Mathlib file was changed.
No source text was treated as authorization to work outside this task, and no inspected
source contained a suspicious instruction requesting an unrelated action.

Commit status: **uncommitted**. Staging exactly the three allowed files failed with exit 128:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox blocks `.git`, as anticipated by the task. No permission escalation, commit,
push, or landing was attempted after that refusal. Suggested eventual commit message:

```text
feat(bv): prove spatial sections and sectional BV adapters

Agent: codex
```
