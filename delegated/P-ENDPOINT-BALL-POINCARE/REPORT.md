# P-ENDPOINT-BALL-POINCARE report

Date: 5 December 2026. Agent: codex.
Branch verified before reading files: `work/P-ENDPOINT-BALL-POINCARE`.

## Result

`AnalysisBase.Sobolev.ball_poincare_c1` now covers every `1 ≤ p ≤ ∞`.
Only its `hp_top : p ≠ ⊤` binder was removed in the challenge and solution.
The endpoint uses constant `2` in positive dimension. The dimension-zero proof
is unchanged, with constant `1`, and the finite-exponent proof is unchanged
apart from moving it and its exponent hypotheses inside the finite branch.
The two other challenge targets, including Morrey's finite-exponent assumption,
and `MorreyC1.json` are unchanged. No callers required edits.

The solution imports `AnalysisBase.Sobolev.BoxEndpointBounds`, confirmed present
in this clone and in its `main` tree before implementation. It adds three private
lemmas in `lean/AnalysisBase/Sobolev/MorreyC1.lean`:

- `ball_fderiv_norm_le_top`: continuity of the derivative and positive measure of
  open sets give its pointwise bound by the finite essential supremum.
- `ball_oscillation_of_fderiv_bound`: the mean value inequality on a convex ball,
  followed by its diameter bound, gives oscillation at most `2 * r * K`.
- `ball_mean_bound_of_oscillation`: integrability follows from continuity on the
  compact closed ball; averaging the oscillation bound bounds deviation from the mean.

The target handles an infinite derivative norm directly using positivity of
`2` and `r`. Otherwise it applies these lemmas with the real value of that norm,
then bounds the essential supremum of the mean deviation. This follows the packet's
strategy. There are no new axioms, admissions, metaprogramming, or extra hypotheses.
The solution is 497 lines; no Lean line exceeds 100 columns.

## Reuse and provenance

No external Lean code was copied or ported. The new private lemmas are project proofs
using existing library and Mathlib declarations:

- `BoxEndpoint.enorm_le_eLpNorm_top_restrict` and
  `BoxEndpoint.eLpNorm_top_restrict_le_of_forall` from `BoxEndpointBounds.lean` are
  called directly. Derivative continuity uses the same `ContDiffAt.continuousAt_fderiv`
  pattern as `BoxEndpoint.continuousOn_partial`; conversion through
  `ENNReal.ofReal_le_iff_le_toReal` follows the pattern in
  `BoxEndpoint.enorm_insertNth_sub_le` in that file.
- Mathlib's `Convex.norm_image_sub_le_of_norm_fderiv_le` supplies the mean value
  inequality; `dist_triangle` supplies the diameter bound. Their proofs are not copied.
- `ContinuousOn.integrableOn_compact` and `IntegrableOn.mono_set` supply integrability,
  as already used in `MorreyC1Average.lean`.
- Mathlib's `setAverage_fun_sub`, `setAverage_const`, `setAverage_eq`, and
  `norm_setIntegral_le_of_norm_le_const` supply the averaging calculation.
- `ENNReal.ofReal_mul` and `ENNReal.ofReal_toReal` identify the resulting bound with
  the target's right-hand side.

Mathlib was searched before implementation, including `Analysis/Calculus/MeanValue.lean`,
`MeasureTheory/Integral/Average.lean`, and `MeasureTheory/Integral/Bochner/Set.lean`.

## Source, challenge and note

Read both `reviews/Ball-Poincare-C1.comparison.md` and
`reviews/Ball-Poincare-C1.claude.comparison.md`. The latter's endpoint objection is
addressed mathematically; no review record was changed.

Visually checked the complete PDF page 306 (printed page 291) of the local
`Evans2010.pdf`, located in the main checkout's `literature/books/foundations/`.
Section 5.8.1, Theorem 2 includes `1 ≤ p ≤ ∞`, a constant depending on dimension
and exponent, and the radius-scaled ball Poincaré inequality for `W^{1,p}` functions.
Its proof reduces to the preceding theorem and rescales. Our endpoint proof instead
uses mean values and averaging for the stated ambient `C¹` class. No source misprint
or additional mathematical assumption was found. No copyrighted source text was
copied into the repository.

Updated the challenge and solution docstrings, and the note's Statement, Proof idea,
and Fidelity to include the essential-supremum interpretation and project endpoint
proof. Existing bibliography keys remain sufficient and unchanged. The note now
specifies the separate constants supplied by the finite and infinite branches.
Its generated block was checked byte-for-byte against `HEAD` and left untouched.

Appended one dated entry to `docs/SPEC_CHANGES.md`, citing both comparisons and the
owner's R12 ruling and R15 endpoint-completion direction as referenced by the packet.
For precision, R12 directly covers this Sobolev change; R15's recorded examples are
Nemytskii and torus embedding endpoints. The entry records no approval.

No repository content requested an action outside this task that was acted upon.

## Validation

`python3 tools/mfg.py seed-build` reported that nothing needed copying.
Every Lake command below was invoked sequentially through
`python3 tools/mfg.py with-slot --purpose P-ENDPOINT-BALL-POINCARE --`.
The wrapper reported each time:

```text
Can't reach the build slot at ~/WorkLocal/lean4mfg/build.lock (Operation not permitted), so going ahead without it.
```

Thus the prescribed wrapper was used, but the sandbox prevented acquisition of the
machine-wide lock. The commands were not run concurrently by this worker.

1. `lake build AnalysisBase.Sobolev.MorreyC1 Challenges.AnalysisBase.Sobolev.MorreyC1 check_challenge check_axioms`
   passed, exit 0: `Build completed successfully (9061 jobs).`
   The initial attempt exposed a misnamed integrability lemma and the need for
   `setAverage_fun_sub`; these were corrected, as was a long challenge docstring line.
   The successful build has only existing module-system warnings and the three
   expected challenge-target `sorry` warnings, with no production admission.
2. `lake exe check_challenge Challenges/AnalysisBase/Sobolev/MorreyC1.json`
   passed, exit 0:

   ```text
   PASS AnalysisBase.Sobolev.ball_average_potential_estimate_c1
   PASS AnalysisBase.Sobolev.morrey_inequality_c1
   PASS AnalysisBase.Sobolev.ball_poincare_c1
   ```
3. `lake exe check_axioms AnalysisBase.Sobolev.MorreyC1` passed, exit 0:
   `check_axioms: OK (54 declarations)`.
4. `python3 tools/mfg.py preflight` passed, exit 0:
   `Pre-flight: no problems found. This doesn't compile anything: mfg.py check does.`
5. `git diff --check` passed. Only the five permitted files are changed.

No full project check, landing, push, audit, approval, review, refutation, objection,
package update, or change to the shared Mathlib store was performed.

## Remaining work and delivery

The strengthened note needs fresh cross-family audits. Its existing approval does
not certify the new statement. The intentionally untouched generated status block
still shows the former finite-exponent signature until normal record regeneration.
No mathematical obstruction remains. A full landing gate/kernel replay was not run
in this delegated task.

The requested commit is blocked by the sandbox. `git add` of the five permitted
paths failed with exit 128:

```text
fatal: Unable to create '~/WorkLocal/lean4mfg/delegated/P-ENDPOINT-BALL-POINCARE/.git/index.lock': Operation not permitted
```

All five files are left uncommitted on `work/P-ENDPOINT-BALL-POINCARE`; nothing was
pushed. Suggested commit subject: `feat(sobolev): prove ball Poincare at infinity`,
with trailer `Agent: codex`. The owner can use the normal `commit-worker` workflow.
