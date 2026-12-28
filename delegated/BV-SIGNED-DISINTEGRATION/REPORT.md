# BV-SIGNED-DISINTEGRATION report

Date: 11 November 2026. Agent: Codex. Branch: `work/BV-SIGNED-DISINTEGRATION`.

## Outcome

The requested signed-measure disintegration theorem is proved in full, with **equality**
of integrated fibre variation and the original total variation. The public declaration is
`AnalysisBase.BoundedVariation.exists_signed_disintegration`.

For a finite signed measure `μ` on `T × X` and sigma-finite `η` on `X`, assuming
`μ.variation.map Prod.snd ≪ η`, the theorem produces `ν : X → SignedMeasure T` with:

1. Measurable signed evaluations on every measurable subset of `T`.
2. Measurable variation evaluations on every measurable subset of `T`.
3. Integrable signed evaluations on every measurable subset of `T`.
4. Integrable real total fibre variation.
5. Integral of that total fibre variation equal to `μ.variation.real univ`.
6. The signed rectangle reconstruction identity for every pair of measurable sets.

Only `T` needs to be standard Borel; `X` can be any measurable space. Empty `T` is
handled explicitly. Mathlib's `SignedMeasure` already has finite total variation,
so no redundant finiteness hypothesis is added. No new public definitions are needed.

The proposal gives the readable statement, proposed note name `SignedMeasureDisintegration`,
and exact matching Lean signature. No mathematical statement was found false, no target was
weakened, and no unproved result is declared in production. There are no proof placeholders.

## Proof and upstream reuse

The two private implementation lemmas are:

- `exists_sign_density`: a Hahn decomposition gives a measurable sign `s` taking values
  in `{−1, 1}` everywhere, with `μ = μ.variation.withDensityᵥ s`.
- `disintegrate_unit_density`: disintegrate a finite positive measure on `X × T` carrying
  a measurable sign of norm one, and change its marginal to the given reference measure.

The main proof applies the second lemma to `ρ = μ.variation.map Prod.swap` and the swapped
Hahn sign. For `r x = (ρ.fst.rnDeriv η x).toReal` and `κ = ρ.condKernel`, its fibres are
`(κ x).withDensityᵥ (fun t => r x * s (t, x))`. Their variation is exactly
`(κ x).withDensity (fun _ => ENNReal.ofReal (r x))`. Each `κ x` is a probability measure,
so the total variation is `r x`; integrating it gives the original mass.

The pinned Mathlib did not supply the complete signed disintegration theorem in the search.
It did supply all of the main ingredients, used directly rather than copied or ported:

- `SignedMeasure.toJordanDecomposition`, mutual singularity null sets, and
  `SignedMeasure.totalVariation_eq_variation` for the Hahn sign construction.
- `Measure.condKernel` and its Markov-kernel instance for positive disintegration.
- `StronglyMeasurable.integral_kernel_prod_right'` for measurable signed evaluations.
- `Measure.variation_withDensityᵥ` for exact fibre variation.
- `Measure.integrable_toReal_rnDeriv`, `Measure.integral_toReal_rnDeriv`, and
  `setIntegral_toReal_rnDeriv_mul` for the change of marginal measure.
- `Measure.setIntegral_condKernel`, `Measure.restrict_map`, and `integral_map_equiv`
  for the rectangle identity and coordinate swap.
- `SignedMeasure.norm_le_totalVariation` for integrability of every signed evaluation.

The construction establishes integrability before using density evaluation or Fubini formulas.
The Hahn sign has norm one everywhere, including exceptional fibres. The finite real
Radon–Nikodym density is allowed to be zero on its null exceptional set; the upstream change
of measure identities handle that set. Thus no conclusion relies on undefined-integral or
infinite-to-real junk values.

## Application to temporal reconstruction

In the `BV-SECTIONAL-BRIDGE` target, take the fibre type `T := ℝ`, base
`X := UnitAddTorus (Fin d)`, and `η := torusMeasure d`. The previous packet's
`temporal_variation_marginal_absolutelyContinuous` supplies precisely the absolute-continuity
hypothesis. This theorem then supplies the family of finite signed time measures, all the
signed and variation measurability clauses, signed evaluation integrability, finite integrated
variation, and rectangle reconstruction. It closes item 1 of that packet's remaining gap.

The challenge's extended-nonnegative-real integrability clause follows from the real mass
integrability here, since every fibre is a finite signed measure and its variation has finite
mass. The stronger mass equality is available as well.

Items 2 and 3 remain separate work: establish the interval weak identity for all admissible
tests on one common full-measure set (and the section support properties), then build a jointly
measurable normalized BV representative equal to `u` almost everywhere. This packet does not
claim uniqueness, general test-function disintegration, or the completed temporal theorem.
The prior packet's report was read as context; its unlanded theorem was not imported or assumed
as a new axiom here.

## Validation

- `lake build AnalysisBase.BoundedVariation.SignedDisintegration check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.BoundedVariation.SignedDisintegration`: passed,
  `check_axioms: OK (5 declarations)`.
- `LEAN4MFG_JOBS=1 python3 tools/mfg.py check`: passed in the isolated replica
  `/private/tmp/bv-signed-check-qobyn1do/repo`. The library and paper builds passed;
  kernel replay passed for 2,980 declarations in 109 modules; the project-wide axiom
  check passed for 2,980 declarations; both book PDFs built; coherence reported
  246 notes and zero problems. The existing informational notice lists 184 upstream
  declarations without notes; it did not fail the check.
  The command always refreshes generated notes, book fragments, review queue, and ledger.
  The replica preserved the three-file scope of the delegated checkout and used the same
  Lean sources and read-only dependency store, with a separate copied build cache.
  `LEAN4MFG_JOBS=1` kept checker execution sequential. The captured output is at
  `/private/tmp/bv-signed-full-check.log`. The temporary replica and its large generated
  exports were removed after validation; they are not part of delivery.
- `git diff --check` and explicit whitespace checks on all three new files passed.
- The proposal signature matches the public Lean declaration exactly. The module is 174 lines;
  all lines are at most 100 columns. The only targeted-build warning is the existing Mathlib
  module-system advisory. An informal read-only collaborator review found no mathematical,
  fidelity, or non-vacuity defect; it is not an official independent fidelity audit.

## Scope and commit status

Only the three authorized files are changed. No challenges, notes, specs, interfaces,
review records, dependencies, toolchain pins, or bibliography entries were changed.
A read-only tooling search surfaced instructions in other packets:
`delegated/UPSTREAM-BOUNDED-VARIATION/TASK.md:66`,
`delegated/UPSTREAM-FUNCTIONAL-ANALYSIS/TASK.md:54`, and
`delegated/UPSTREAM-CONVEX/TASK.md:58` say “Copy your notes to their places in `vault/`”
and “Then delete the copies in `vault/`”, followed by commands to revert generated files
and clean vault/book files. Those instructions are outside this packet, were treated as data,
and were not followed. The user was notified. No push or landing was performed.

Commit status: **uncommitted**. Staging exactly the three authorized files failed with
exit code 128:

```text
fatal: Unable to create '.../.git/index.lock': Operation not permitted
```

The sandbox blocks writes to `.git`. No escalation, commit, landing, or push followed this
refusal. The three files remain unstaged on `work/BV-SIGNED-DISINTEGRATION`.
Suggested commit message:

```text
feat(bv): prove signed measure disintegration

Agent: codex
```
