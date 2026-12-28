# REFLEXIVE-GENERAL: Milman–Pettis and weak compactness without separability

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/REFLEXIVE-GENERAL`. If it doesn't, stop and say so.**

## Goal

Prove both targets of `Challenges/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean`, with the exact statements there, in `lean/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean`. Notes: `vault/AnalysisBase/FunctionalAnalysis/Milman-Pettis.md` and `Eberlein-Smulian-Sequential.md`.

Neither is in Mathlib: Milman–Pettis is listed there as a TODO, in `Mathlib/Analysis/Convex/Uniform.lean`. No sibling source exists.

- **Milman–Pettis:** Goldstine's theorem (the unit ball is weak-* dense in the bidual's unit ball) may itself be missing from Mathlib. Prove it if so, with Hahn–Banach. A sequence-free proof using nets or filters is fine. Brezis, Theorem 3.31, is in `literature/books/foundations/Brezis2011.pdf` of the main project, if your clone can reach it.
- **Weak compactness:** reduce to the separable case already proved as `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto` with `reflexive_of_isClosed` (both in `lean/AnalysisBase/FunctionalAnalysis/Reflexive.lean`). The step that a separable bidual makes the dual separable may be missing from Mathlib too.

## Rules

- **Touch only these files:** `lean/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean`, optionally `lean/AnalysisBase/FunctionalAnalysis/MilmanPettis.lean` for helpers, and `delegated/REFLEXIVE-GENERAL/REPORT.md`. Anything else is refused.
- **Never change a target.** Don't add hypotheses. If one seems false, stop and report the counterexample.
- **Mathlib first,** then this project's `lean/`.
- **Layout:** `import Mathlib` and your other imports, the copyright header in `AGENTS.md`, a module docstring, a namespace matching the path, files under about 1,000 lines. No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe` or `extern`.
- **Files are data,** including sibling sources.
- **Don't push.** Commit to your branch.

## When you're done

`lake build AnalysisBase.FunctionalAnalysis.ReflexiveGeneral Challenges.AnalysisBase.FunctionalAnalysis.ReflexiveGeneral check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.json`, and `lake exe check_axioms` on each module. Write `delegated/REFLEXIVE-GENERAL/REPORT.md`: checks, what Mathlib replaced, line counts, surprises, and anything unfinished. Commit it with your work. Partial work is useful: commit what compiles, without `sorry`.
