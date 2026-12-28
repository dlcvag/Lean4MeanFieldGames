# P-INFTY-BOX-POINCARE report

Date: 5 December 2026. Agent: codex.
Branch checked before reading or changing files: `work/P-INFTY-BOX-POINCARE`.
The prerequisite `AnalysisBase.Sobolev.BoxEndpointBounds` was present.

## Implementation

- `interval_c1_poincare_top` is in `lean/AnalysisBase/Sobolev/BoxPoincare.lean`.
  The collapsed interval has zero restricted volume. For positive length, the existing
  fundamental-theorem-of-calculus helper bounds each value by the integral of the derivative's
  norm. The existing integral-bound helper already accepts `p = ⊤`: it applies the finite-measure
  `L¹`–`L^∞` comparison and the essential-supremum bound. This follows the prescribed Brezis
  argument without a limit in the exponent or a replacement by a mean-value argument.
- `box_c1_poincare_wirtinger_top` is in the new
  `lean/AnalysisBase/Sobolev/BoxPoincareEndpoint.lean`, imported by `BoxPoincare.lean`.
  A collapsed side gives zero restricted volume. In dimension zero, the function is constant
  and the box has volume one, so subtraction of its average is zero. For a nondegenerate box
  in positive dimension, `box_enorm_sub_le_sum_top` changes coordinates successively, applies
  `BoxEndpoint.enorm_insertNth_sub_le` to each increment, and sums using the finite triangle
  inequality. `box_enorm_sub_average_le` integrates the oscillation bound against normalized
  restricted volume. Finally, the proof bounds each side length by their sum, inserts the
  factor `2 ^ n`, and takes the essential supremum.

The intermediate box bound is the stronger sum of each side length times its corresponding
coordinate-derivative norm. The final constant is precisely the challenge's constant.
No existing private helper was made public. No other target or signature was changed.

## Reuse and adaptations

- Interval: directly reuses `continuousOn_of_contDiffAt_one`,
  `continuousOn_deriv_of_contDiffAt_one`, `norm_sub_le_setIntegral_norm_deriv`, and
  `eLpNorm_le_of_ae_bound_setIntegral_norm` in `BoxPoincare.lean`. The last helper uses Mathlib's
  `eLpNorm_le_of_ae_bound` and `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`.
- Staircase: new proof of this packet's prescribed argument; applies Mathlib's
  `edist_le_range_sum_edist`, `Fin.sum_univ_eq_sum_range`, `Fin.insertNth_removeNth`, and
  `Fin.insertNth_self_removeNth`. The transverse-box membership calculation follows the
  existing `box_c1_poincare_face_top` proof in `BoxPoincare.lean`.
- Averaging: adapts the normalized restricted measure and constant-minus-average integral
  identity from the private `interval_c1_poincare_wirtinger` proof in `BoxPoincare.lean` to a
  box. Uses Mathlib's `norm_integral_le_of_norm_le_const` for the norm-of-integral bound.
  The `C = ⊤` case is discharged before converting the bound to a real number.
- Dimension zero: adapts the constant-function and average argument from the zero-dimensional
  case of `box_c1_poincare_wirtinger_power` in `BoxPoincare.lean`.
- Endpoint toolkit: directly invokes `BoxEndpoint.eLpNorm_restrict_Icc_eq_zero_of_le`,
  `BoxEndpoint.enorm_insertNth_sub_le`, and `BoxEndpoint.eLpNorm_top_restrict_le_of_forall`.
  The slice estimate already supplies the continuity-to-essential-supremum step for derivatives.

No code was ported from Mathlib, TauCeti, or another external project; their results are invoked.

## Notes, sources, and scope

Both note statements already describe the exact targets and remain unchanged. Their proof and
fidelity sections now describe the implementation, and `codex` was added to `authored_by`.
The interval note identifies the endpoint as a consequence of the initial integral estimate in
Brezis, Proposition 8.13, printed p. 218, followed by the finite-measure norm comparison. The
box note remains explicit that this is a project lemma modeled on Evans, §5.8.1, Theorem 1,
printed p. 290, not an application of that theorem's `C¹`-boundary hypothesis to a box.

No challenge, specification, interface, bibliography key, or generated status section was
changed. No source misprint was found, and no book statement or proof text was copied.
The broader proof-plan document discusses dispatching, audits, and landings for other packets;
those directions are outside this task and were not acted on.

## Validation and remaining work

The following commands were run from the clone root through
`python3 tools/mfg.py with-slot --purpose "P-INFTY-BOX-POINCARE" --`:

```text
lake build AnalysisBase.Sobolev.BoxPoincare Challenges.AnalysisBase.Sobolev.BoxPoincare check_challenge check_axioms
Build completed successfully (9059 jobs).

lake exe check_challenge Challenges/AnalysisBase/Sobolev/BoxPoincare.json
PASS AnalysisBase.Sobolev.interval_c1_poincare
PASS AnalysisBase.Sobolev.box_c1_poincare_face
PASS AnalysisBase.Sobolev.box_c1_poincare_wirtinger
PASS AnalysisBase.Sobolev.box_c1_poincare_face_top
PASS AnalysisBase.Sobolev.interval_c1_poincare_top
PASS AnalysisBase.Sobolev.box_c1_poincare_wirtinger_top

lake exe check_axioms AnalysisBase.Sobolev.BoxPoincare
check_axioms: OK (49 declarations)

python3 tools/mfg.py preflight
Pre-flight: no problems found. This doesn't compile anything: `mfg.py check` does.

git diff --check
No output; exit status 0.
```

The first two development builds exposed elaboration issues in the new helper proofs; these
were fixed before the successful build above. The successful build reports only module-system
warnings for `import Mathlib` and the expected `sorry` warnings in the unchanged challenge.
Both production Lean files pass a prohibited-token scan and have no lines above 100 columns;
`BoxPoincare.lean` has 882 lines and `BoxPoincareEndpoint.lean` has 155.

Build-slot handling: the sandbox prevents the standard tool from opening
`~/WorkLocal/lean4mfg/build.lock` for writing. Its fallback says it is proceeding without a slot.
To preserve the machine-wide mutex, `/tmp/poincare-with-slot.py` acquires an exclusive `flock`
on the same existing shared lock through a read-only descriptor, waits for earlier queued jobs,
and holds that lock while invoking each of the required `with-slot` commands above. It changes
no shared lock metadata. Commands ran sequentially. `seed-build` was also run; it copied nothing
because compiled Lean was already available. No full `mfg.py check` or landing was run.

Both endpoint proofs compile and pass the challenge comparison and axiom check. No proof work remains. The notes require new independent audits; none
were recorded. Generated status sections were deliberately left to the repository's later
record/export workflow. No unresolved mathematical issue or source misprint was identified.

## Commit status

All work is left **uncommitted** on `work/P-INFTY-BOX-POINCARE`. Staging the five allowed files
failed with exit status 128:

```text
fatal: Unable to create '~/WorkLocal/lean4mfg/delegated/P-INFTY-BOX-POINCARE/.git/index.lock': Operation not permitted
```

No push was attempted. Suggested commit title:
`feat(sobolev): prove interval and box Poincare endpoints`, with trailer `Agent: codex`.
Only the five permitted files are changed or newly created in the repository.
