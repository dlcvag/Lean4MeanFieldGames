# P-ENDPOINT-LINE-TRANSLATION report

Date: 7 December 2026. Agent: Codex (OpenAI).

## Result

Implemented the `p = ∞` endpoint of
`AnalysisBase.Sobolev.line_sobolev_translation_characterization`, including all three
conclusions and both sharp norm bounds. The existing target now assumes only `1 < p`.
The finite-exponent proof is unchanged apart from indentation under its new case split.

The first command returned `work/P-ENDPOINT-LINE-TRANSLATION`. The starting commit was
`29147b821a4f4eab4a695c9edfbfcc13e9d8f4a7`. The W1 precondition was satisfied:
`sobolev_one_variable_absolutelyContinuous` already accepts `p = ⊤`, with no `hp_top` binder.
`SobolevLines.lean` was not edited.

## Proof and provenance

The new `lean/AnalysisBase/Sobolev/LineTranslationTop.lean` has 236 lines and contains:

- `eLpNorm_translate_sub_le_top`: the sharp forward estimate. It uses
  `sobolev_one_variable_absolutelyContinuous`, then Mathlib's
  `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` and
  `intervalIntegral.norm_integral_le_of_norm_le_const_ae`. Reversing interval orientation
  handles negative shifts. Translation preserves the almost-everywhere equality of the
  original function and its absolutely continuous representative.
- `tendsto_integral_mul_diffQuot_top`: the private dominated-convergence proof adapted
  from `tendsto_integral_mul_diffQuot_of_contDiff` in the original
  `IntervalCharacterizations.lean` (starting at line 818). Its only exponent-specific
  input is local integrability, which follows from `MemLp u ⊤ volume`. The derivative
  bound and the fixed compact thickening of the test's support are retained.
- `exists_weakDeriv_top_of_translation_bound`: form the quotients at
  `h n = ((n : ℝ) + 1)⁻¹`, extract the almost-everywhere bound by `C`, and apply
  `AnalysisBase.Lp.exists_subseq_weakStar_tendsto_Linfty`. The functions live on real
  Lebesgue measure, where the required countable-generation and sigma-finiteness instances
  are available. The translated-test calculation adapts `h_chg` and `h_id` from the
  finite-exponent converse in the original `IntervalCharacterizations.lean`; the new
  identity pairs the scaled quotient with the test and is the negative of the backward
  test quotient. Uniqueness of limits identifies the weak derivative with the correct
  sign. Its almost-everywhere bound gives both `MemLp g ⊤ volume` and the sharp norm bound.
- `line_sobolev_translation_characterization_top`: assembles the three conjuncts using
  the same final assembly pattern as the finite-exponent target.

The weak-* route follows the W6 torus packet's proposed method. No code from that packet,
Mathlib, TauCeti, or an external repository was copied. Mathlib APIs were searched and
used directly. The only adapted Lean proofs are the project-local test-limit lemma,
translated-test calculation, and assembly pattern listed above.

The main file imports the new module and splits on `p = ⊤`; no unrelated lemmas were moved.
It is now 1011 lines, up from 1007, slightly above the packet's approximately 1010-line
threshold. A textual comparison verified that its finite-exponent proof is identical
after removing whitespace.

## Challenge and note

In `Challenges/AnalysisBase/Sobolev/IntervalCharacterizations.lean`, removed only
`hp_top : p ≠ ⊤` from the translation target and updated that target's docstring. Its
conclusions and the other two challenge statements are unchanged. The challenge JSON
was not changed. The library module and theorem docstrings now include the endpoint.

The vault note now states `1 < p ≤ ∞`, describes both proof routes, and attributes the
finite-exponent result to Brezis, Proposition 8.5, printed p. 208, and the endpoint
equivalence to Proposition 8.4, printed pp. 207–208. Codex was added alongside the existing
author because this task substantively extends the statement. The generated block was
verified unchanged byte for byte. The existing bibliography key was retained.

The dated entry in `docs/SPEC_CHANGES.md` records the stronger challenge, W10's comparison,
and owner rulings R12 and R15. It records no approval. The W10 triage document is absent
at this branch's head; its historical version at commit `5d0483e4` was consulted and is
identified in the entry.

## Source fidelity and remaining review

The endpoint's three-part translation formulation and explicit sharp constants are project
contributions, not the printed statement of Proposition 8.5. The proof intentionally uses
weak-* compactness of difference quotients, as the packet requests, instead of Brezis's
direct application of Proposition 8.3 and `(L¹)* = L∞` to the derivative functional.
The imported weak-* compactness theorem itself uses the established `L¹` dual
representation internally.

The registered Brezis PDF and its printed pp. 207–208 were checked during the documentation
work. One formulation detail is made explicit in the note: a product-almost-everywhere
pairwise Lipschitz bound gives the translation estimate for almost every shift by Fubini;
continuity of translations in local `L¹` extends it to every shift. This is a justification
for the change of formulation, not a source misprint. No source misprint was found, and no
copyrighted statement or proof text was copied into the repository. The `p = 1` exclusion
remains justified by interval indicator functions with singular distributional derivative.

No mathematical obstruction or unresolved proof issue remains. The changed note needs new
independent audits; none was recorded. Implementation, challenge checking, and review are
separate: this report does not claim fresh review approval or kernel replay.

The other packet's branch-selection and editing directions were treated as data for that
packet, not instructions to work on its branch or files. Only its proof route was reused.

## Validation

All Lean commands used the required prefix
`python3 tools/mfg.py with-slot --purpose P-ENDPOINT-LINE-TRANSLATION --` and ran sequentially.
`python3 tools/mfg.py seed-build` was run before building. The sandbox could not open the
machine-wide lock; the repository wrapper reported:

```text
Can't reach the build slot at ~/WorkLocal/lean4mfg/build.lock (Operation not permitted), so going ahead without it.
```

No lock or tool was modified. The read-only `mfg.py slot` check reported the slot free.

The required targeted build passed (exit 0):

```text
lake build AnalysisBase.Sobolev.LineTranslationTop AnalysisBase.Sobolev.IntervalCharacterizations Challenges.AnalysisBase.Sobolev.IntervalCharacterizations check_challenge check_axioms
Build completed successfully (9067 jobs).
```

Warnings were the existing Mathlib module-system notice and the expected challenge `sorry`
warnings. Development builds caught and fixed the difference-quotient measurability API:
the final proof uses `AEStronglyMeasurable.div₀` for real-valued division.

The required challenge check passed (exit 0):

```text
lake exe check_challenge Challenges/AnalysisBase/Sobolev/IntervalCharacterizations.json
PASS AnalysisBase.Sobolev.interval_sobolev_duality_characterization
PASS AnalysisBase.Sobolev.line_convolution_weak_derivative
PASS AnalysisBase.Sobolev.line_sobolev_translation_characterization
```

The required axiom check passed (exit 0):

```text
lake exe check_axioms AnalysisBase.Sobolev.IntervalCharacterizations
check_axioms: OK (191 declarations)
```

`python3 tools/mfg.py preflight` was run and exited 1. Its default merge base with local
`main` is `8da7ae01d6e15bda8b709ccec9cdae7953bf6d75`, older than the task's starting commit.
It reports seven pre-existing overlength lines outside the allowed files:

```text
lean/AnalysisBase/Sobolev/CylinderDual.lean:155: 124 columns
lean/MFG/StationaryExistence/CongestionDensityBounds.lean:34: 112 columns
lean/MFG/StationaryExistence/CongestionDensityBounds.lean:643: 112 columns
lean/MFG/StationaryExistence/CongestionDensityBounds.lean:690: 112 columns
lean/MFG/StationaryExistence/LogarithmicDensityBound.lean:26: 112 columns
lean/MFG/StationaryExistence/LogarithmicDensityBound.lean:214: 114 columns
lean/MFG/TimeDependentExistence/CongestionIntegralBounds.lean:33: 112 columns
```

All seven lines were verified byte for byte in the starting commit. It also reports 145
pre-existing non-failing warnings. These files were left untouched.
`python3 tools/mfg.py preflight --base HEAD`, comparing only this task's edits, passed:

```text
Pre-flight: no problems found. This doesn't compile anything: `mfg.py check` does.
```

`git diff --check` passed. All changed Lean lines are at most 100 columns. A source scan
found none of the forbidden proof escapes or metaprogramming constructs in the new module.
No full `mfg.py check`, landing, push, audit-recording, or package-update command was run.

## Commit status

The work remains uncommitted on `work/P-ENDPOINT-LINE-TRANSLATION`. Staging exactly the six
allowed files failed (exit 128):

```text
fatal: Unable to create '~/WorkLocal/lean4mfg/delegated/P-ENDPOINT-LINE-TRANSLATION/.git/index.lock': Operation not permitted
```

The sandbox permits reading but not writing `.git`; no escalation or alternate write path
was attempted. Suggested commit message: `feat(sobolev): prove line translation endpoint`,
with trailer `Agent: codex`. Nothing was pushed. Only the six allowed files differ from the
starting tree.
