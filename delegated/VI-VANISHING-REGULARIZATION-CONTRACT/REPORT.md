# Report: `VI-VANISHING-REGULARIZATION-CONTRACT`

## Notes and challenges written

### Challenge module and configuration
- `Challenges/AnalysisBase/Monotone/VanishingRegularization.lean`
- `Challenges/AnalysisBase/Monotone/VanishingRegularization.json`

### Vault notes (7)
1. `vault/AnalysisBase/Monotone/Weak-VI-Of-Strong-VI.md` (`AnalysisBase.Monotone.weak_vi_of_strong_vi`)
2. `vault/AnalysisBase/Monotone/IsMonotoneOperator-Add-Smul.md` (`AnalysisBase.Monotone.IsMonotoneOperator.add_smul`)
3. `vault/AnalysisBase/Monotone/Weak-VI-Of-Regularized-Weak-VI.md` (`AnalysisBase.Monotone.weak_vi_of_regularized_weak_vi`)
4. `vault/AnalysisBase/Monotone/Weak-VI-On-TestSet-Of-Regularized-Weak-VI.md` (`AnalysisBase.Monotone.weak_vi_on_testSet_of_regularized_weak_vi`)
5. `vault/AnalysisBase/Monotone/Weak-VI-Of-Regularized-Strong-VI.md` (`AnalysisBase.Monotone.weak_vi_of_regularized_strong_vi`)
6. `vault/AnalysisBase/Monotone/Exists-Weak-VI-Of-Regularized-Strong-VI.md` (`AnalysisBase.Monotone.exists_weak_vi_of_regularized_strong_vi`)
7. `vault/AnalysisBase/Monotone/Exists-Strong-VI-Of-Regularized-Strong-VI.md` (`AnalysisBase.Monotone.exists_strong_vi_of_regularized_strong_vi`)

## Results left out

None. All seven public theorems proposed in `docs/proposals/VI-VANISHING-REGULARIZATION.md` are proved in `lean/AnalysisBase/Monotone/VanishingRegularization.lean` (the helper `mem_of_weakly_tendsto_isClosed_convex` in that file is `private`), and their signatures depend only on `Mathlib` and `AnalysisBase.Spec.Monotone.Basic`.

## Sources

`sources` is left empty (`[]`) in all seven notes because these are standard abstract vanishing-regularization and Minty limit lemmas written specifically as new library infrastructure (`source = "new"` in `VI-VANISHING-REGULARIZATION.toml`) with no single textbook source.

## Challenge builds run

- Waited for a concurrent `FGU-SP-EXTENSION` build/export on the machine to finish, then ran `lake build Challenges.AnalysisBase.Monotone.VanishingRegularization` (succeeded cleanly with only the expected `sorry` warnings on the 7 challenge declarations).
- Validated note front matter, `Statement` Markdown/LaTeX constraints, `[[...]]` links, and challenge JSON targets against `tools/project.py` and `tools/book.py`.

## Points to note

- **Inline ambient binders vs file-level `variable` block.** `lean/AnalysisBase/Monotone/VanishingRegularization.lean` declares `variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]` at file level, whereas `Challenges/AnalysisBase/Monotone/VanishingRegularization.lean` places `{X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]` inline on each theorem per `AGENTS.md`. Because `X` is the sole universe-polymorphic type parameter and every theorem mentions `StrongDual ℝ X` (which pulls in both instances), both elaborate to the identical binder prefix `.{u_1} {X : Type u_1} [NormedAddCommGroup X] [NormedSpace ℝ X]`.
- **Self-contained statement for `Exists-Strong-VI-Of-Regularized-Strong-VI`.** Where the proposal abbreviated its statement by referring back to `exists_weak_vi_of_regularized_strong_vi`, the vault note writes out all hypotheses and conclusions in full mathematical language without Lean names.
- **Note without `task` in `coherence.py`.** As noted in `MONO-OPERATOR-CALCULUS-CONTRACT`, `task` was omitted from front matter per `TASK.md`; `tools/coherence.py` lines 251–252 currently checks `if not task:` whenever `challenge` is set, which may need `if evidence == "stated" and not task:` when landing proof-first contract packets.
