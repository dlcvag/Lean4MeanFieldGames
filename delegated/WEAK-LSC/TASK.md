# WEAK-LSC

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/WEAK-LSC`. If it doesn't, stop and say so.**

## Goal

Prove `lintegral_le_liminf_of_weakly_tendsto` from `Challenges/AnalysisBase/Convex/WeakLowerSemicontinuity.lean`, with the exact statement there, in `lean/AnalysisBase/Convex/WeakLowerSemicontinuity.lean`. Note: `vault/AnalysisBase/Convex/Weak-LSC-Convex-Integral.md`.

Mathlib may lack Mazur's lemma in the form needed: `Convex.toWeakSpace_closure` (the weak closure of a convex set equals its norm closure) is a good route. Then use an almost everywhere convergent subsequence of convex combinations, Fatou (`lintegral_liminf_le`), and convexity of $f$. Treat an unbounded weight by monotone truncation if needed.

## Rules

- **Touch only:** `lean/AnalysisBase/Convex/WeakLowerSemicontinuity.lean` and `delegated/WEAK-LSC/REPORT.md`.
- **Never change a target.** If one seems false, stop and report the counterexample.
- **Mathlib first.** `import Mathlib`, the copyright header in `AGENTS.md`, a module docstring, a namespace matching the path, under about 1,000 lines. No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch.

## When you're done

`lake build AnalysisBase.Convex.WeakLowerSemicontinuity Challenges.AnalysisBase.Convex.WeakLowerSemicontinuity check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Convex/WeakLowerSemicontinuity.json` and `lake exe check_axioms AnalysisBase.Convex.WeakLowerSemicontinuity`. Write `delegated/WEAK-LSC/REPORT.md` and commit it with your proof.
