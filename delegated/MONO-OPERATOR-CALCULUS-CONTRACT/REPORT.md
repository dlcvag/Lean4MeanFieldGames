# Report: `MONO-OPERATOR-CALCULUS-CONTRACT`

## Notes and challenges written

### Challenge module and configuration
- `Challenges/AnalysisBase/Monotone/OperatorCalculus.lean`
- `Challenges/AnalysisBase/Monotone/OperatorCalculus.json`

### Vault notes (12)
1. `vault/AnalysisBase/Monotone/Monotone-Operator-Restriction.md` (`AnalysisBase.Monotone.IsMonotoneOperator.mono`)
2. `vault/AnalysisBase/Monotone/Monotone-Operator-Sum.md` (`AnalysisBase.Monotone.IsMonotoneOperator.add`)
3. `vault/AnalysisBase/Monotone/Monotone-Operator-Nonnegative-Multiple.md` (`AnalysisBase.Monotone.IsMonotoneOperator.smul`)
4. `vault/AnalysisBase/Monotone/Hemicontinuous-Operator-Restriction.md` (`AnalysisBase.Monotone.IsHemicontinuousOperator.mono`)
5. `vault/AnalysisBase/Monotone/Hemicontinuous-Operator-Sum.md` (`AnalysisBase.Monotone.IsHemicontinuousOperator.add`)
6. `vault/AnalysisBase/Monotone/Hemicontinuous-Operator-Scalar-Multiple.md` (`AnalysisBase.Monotone.IsHemicontinuousOperator.smul`)
7. `vault/AnalysisBase/Monotone/Norm-Continuity-Implies-Hemicontinuity.md` (`AnalysisBase.Monotone.isHemicontinuousOperator_of_continuousOn`)
8. `vault/AnalysisBase/Monotone/Coercive-Operator-Plus-Monotone.md` (`AnalysisBase.Monotone.IsCoerciveOperator.add_monotone`)
9. `vault/AnalysisBase/Monotone/Coercive-Operator-Positive-Multiple.md` (`AnalysisBase.Monotone.IsCoerciveOperator.smul`)
10. `vault/AnalysisBase/Monotone/Coercive-Operator-On-Bounded-Set.md` (`AnalysisBase.Monotone.isCoerciveOperator_of_isBounded`)
11. `vault/AnalysisBase/Monotone/Monotone-Operator-Coercive-Regularization.md` (`AnalysisBase.Monotone.IsMonotoneOperator.add_smul_coercive`)
12. `vault/AnalysisBase/Monotone/Regularized-Strong-Variational-Inequality.md` (`AnalysisBase.Monotone.exists_strong_vi_regularized`)

## Results left out

None. Every result proposed in `docs/proposals/MONO-OPERATOR-CALCULUS.md` is proved in `lean/AnalysisBase/Monotone/OperatorCalculus.lean`, and every signature depends only on `Mathlib` and `AnalysisBase.Spec.Monotone.Basic`.

## Sources

`sources` is left empty (`[]`) in all 12 notes because these are standard elementary operator-calculus lemmas formulated specifically for this project's `AnalysisBase.Spec.Monotone.Basic` predicates (total maps `X → StrongDual ℝ X`, arbitrary nonconvex subsets `D`, and the restricted cobounded filter `Bornology.cobounded X ⊓ 𝓟 D`), with no single textbook source.

## Challenge builds run

- Built `Challenges.AnalysisBase.Monotone.OperatorCalculus` via `lake build Challenges.AnalysisBase.Monotone.OperatorCalculus` (succeeded with only the expected `sorry` warnings on the 12 challenge declarations).
- Validated note front matter, `Statement` Markdown/LaTeX constraints, `[[...]]` links, and challenge JSON targets against `tools/project.py` and `tools/book.py`.

## Corrections to drafts and points to note

- **Draft statements claiming more than the Lean types (`Coercive-Operator-Plus-Monotone`, `Coercive-Operator-Positive-Multiple`).** The drafts in `source/notes/` stated in `## Statement` that $A + B$ and $cA$ are coercive *with the same base point as $A$*. However, `IsCoerciveOperator D (A + B)` and `IsCoerciveOperator D (c • A)` existentially quantify the base point and do not assert that every base point of $A$ works in the theorem type. Removed the extra claim from `## Statement` so it matches the Lean signature strictly, and recorded the reused base point in `## Proof idea` and `## Fidelity`.
- **Potential `coherence.py` check on notes without `task`.** Following `TASK.md`, the `task` field was omitted from all 12 notes. While reading `tools/coherence.py` (lines 233–253), I noticed that `if not task: problems.append("a stated target has no task")` currently runs inside `elif challenge or task:` even when `evidence == "proof checked"` (whereas section 4 of `plan.md` says a proved result does not need a task). Flagging this in case `land` hits that check on proof-first contract packets.
