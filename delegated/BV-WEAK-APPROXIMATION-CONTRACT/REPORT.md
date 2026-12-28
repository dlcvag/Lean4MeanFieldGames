# BV-WEAK-APPROXIMATION-CONTRACT report

Date: 2026-11-10
Branch verified before other repository work: `work/BV-WEAK-APPROXIMATION-CONTRACT`.

## Delivered

- Added `vault/AnalysisBase/BoundedVariation/BV-Strict-Convergence-Weak-Derivatives.md` for `AnalysisBase.BoundedVariation.strict_convergence_weak_derivatives`, the module's sole public theorem. The Statement includes every hypothesis, integrability, and convergence against continuous compactly supported ambient vector fields. It links `Bounded-Variation` and `BV-Derivative` and contains only the required front matter and authored sections.
- Added `Challenges/AnalysisBase/BoundedVariation/WeakApproximation.lean` with that theorem's signature copied exactly and `sorry` as its proof. Its imports are Mathlib and `AnalysisBase.Spec.BoundedVariation.Basic`; all project definitions needed by the signature are available in that Spec module.
- Added `Challenges/AnalysisBase/BoundedVariation/WeakApproximation.json` with the single target, the existing solution module, and the three permitted axioms.

## Omitted result

Did not create `vault/AnalysisBase/BoundedVariation/BV-Smooth-Weak-Derivative-Approximation.md` or a challenge target for `smooth_weak_derivative_approximation`. The proposal explicitly marks it as proposed, and the production module has no declaration of that name. The task requires notes only for proved results. No result was excluded because of an unavailable definition.

## Fidelity and findings

- Checked the existing `evansgariepy2015` bibliography key and the registered revised-edition PDF. The source comparison used rendered printed pp. 202–203 (PDF pp. 218–219); the PDF's SHA-256 matches its registry entry. Theorem 5.4 is stated on p. 202 and proved on pp. 202–203. It treats the smooth strict approximants provided by Theorem 5.3, pp. 199–202.
- The Lean result generalizes the convergence argument to an arbitrary strict BV sequence with explicitly supplied derivative measures. The note records this distinction, the ambient zero extension of the measures, the unrestricted ambient compact supports of the pairing fields, explicit integrability, function representatives, and dimension zero. It makes no smooth-approximation existence claim or classical-gradient pairing claim.
- The production module's introduction also describes a conclusion about classical gradient pairings for smooth approximants, but no such public theorem is present. This is a documentation discrepancy; the proof module was left unchanged as required.
- No apparent false or vacuous statement was found during contract preparation. This authoring review is not a recorded fidelity audit or an approval. No source or repository data encountered instructed work outside the task.

## Validation

- Passed `lake build Challenges.AnalysisBase.BoundedVariation.WeakApproximation`. This was the only Lean build command. Lake also built the imported BV Spec module as a dependency. Warnings concerned the existing Mathlib module-system convention and the challenge's intended `sorry`.
- A read-only Python check confirmed the challenge signature matches the production signature byte-for-byte; the public theorem list and JSON target list agree; Lean lines are at most 100 columns; front matter values are valid JSON with the required fields and no `task`; the four required sections, definition links and bibliography key resolve; and the proposed smooth note is absent.
- A separate read-only review of the draft found no contract or note mismatch. No proof files, existing challenges, definitions, generated sections, ledger entries or review records were changed. No full library build, refresh, check, landing or push was run. The landing workflow still needs to run its normal gates and subsequent reviews.

## Commit status

The attempt to stage the four new files with `git add` failed with `Unable to create .../.git/index.lock: Operation not permitted`. The sandbox blocks writes to `.git`, so no commit was created and all four files are left uncommitted on `work/BV-WEAK-APPROXIMATION-CONTRACT`. Nothing was pushed.

Suggested commit message: `feat(bv): add strict derivative convergence contract`, with trailer `Agent: codex`.
