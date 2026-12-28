# WEAK-CONVERGENCE

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/WEAK-CONVERGENCE`. If it doesn't, stop and say so.**

## Goal

Prove every target in `Challenges/AnalysisBase/FunctionalAnalysis/WeakConvergence.lean`, with the exact statements there, in `lean/AnalysisBase/FunctionalAnalysis/WeakConvergence.lean`: weakly and weak-* convergent sequences (Brezis, Propositions 3.5 and 3.13). Notes are in `vault/AnalysisBase/FunctionalAnalysis/`. The statements use only Mathlib.

Use the uniform boundedness principle in Mathlib (`banach_steinhaus`, or `WithSeminorms`/`isBounded` variants) applied to the canonical images of `u n` in the bidual, which act on the Banach space `StrongDual ℝ E`; `NormedSpace.inclusionInDoubleDual` is an isometry. For the norm bounds, use `exists_dual_vector''` or the norm-as-supremum lemmas (`ContinuousLinearMap.opNorm_le_bound`, `norm_le_dual_bound`).

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If a target is false as stated, stop and report the counterexample rather than proving something else.

## Rules

- **Touch only:** `lean/AnalysisBase/FunctionalAnalysis/WeakConvergence.lean` and `delegated/WEAK-CONVERGENCE/REPORT.md`.
- **Never change a target.** Partial work is useful: prove what you can, and report the rest.
- **Mathlib first.** `import Mathlib` and your other imports, the copyright header in `AGENTS.md`, a module docstring, namespace `AnalysisBase.FunctionalAnalysis`, under about 1,000 lines (split helpers into private sections if needed, and say if a second file would help). No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.FunctionalAnalysis.WeakConvergence Challenges.AnalysisBase.FunctionalAnalysis.WeakConvergence check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/FunctionalAnalysis/WeakConvergence.json` and `lake exe check_axioms AnalysisBase.FunctionalAnalysis.WeakConvergence`. Write `delegated/WEAK-CONVERGENCE/REPORT.md`.
