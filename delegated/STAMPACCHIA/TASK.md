# STAMPACCHIA

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/STAMPACCHIA`. If it doesn't, stop and say so.**

## Goal

Prove `existsUnique_stampacchia` from `Challenges/AnalysisBase/Monotone/Stampacchia.lean`, with the exact statement there, in `lean/AnalysisBase/Monotone/Stampacchia.lean`. Note: `vault/AnalysisBase/Monotone/Stampacchia.md`.

Mathlib has the projection onto a closed convex set in a Hilbert space (look for `exists_norm_eq_iInf_of_complete_convex` and `norm_eq_iInf_iff_real_inner_le_zero`), Riesz (`InnerProductSpace.toDual`), the Banach fixed point theorem (`ContractingWith`) and `IsCoercive`. Brezis's proof is Theorem 5.6.

## Rules

- **Touch only:** `lean/AnalysisBase/Monotone/Stampacchia.lean` and `delegated/STAMPACCHIA/REPORT.md`.
- **Never change a target.** If one seems false, stop and report the counterexample.
- **Mathlib first.** `import Mathlib`, the copyright header in `AGENTS.md`, a module docstring, a namespace matching the path, under about 1,000 lines. No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch.

## When you're done

`lake build AnalysisBase.Monotone.Stampacchia Challenges.AnalysisBase.Monotone.Stampacchia check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Monotone/Stampacchia.json` and `lake exe check_axioms AnalysisBase.Monotone.Stampacchia`. Write `delegated/STAMPACCHIA/REPORT.md` and commit it with your proof.
