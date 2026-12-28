# WEAK-CLOSURE

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/WEAK-CLOSURE`. If it doesn't, stop and say so.**

## Goal

Prove every target in `Challenges/AnalysisBase/FunctionalAnalysis/WeakClosure.lean`, with the exact statements there, in `lean/AnalysisBase/FunctionalAnalysis/WeakClosure.lean`: Mazur's lemma and weak lower semicontinuity of convex functions (Brezis, Exercise 3.4 and Corollary 3.9). Notes are in `vault/AnalysisBase/FunctionalAnalysis/`. The statements use only Mathlib.

Mathlib has Brezis's Theorem 3.7, that a convex set has the same closure in the weak and norm topologies: `Convex.toWeakSpace_closure` in `Mathlib/Analysis/LocallyConvex/WeakSpace.lean`. Weak convergence here is stated through functionals, so first show that `toWeakSpace ℝ E (u n)` converges to `toWeakSpace ℝ E x` in `WeakSpace ℝ E` (its topology is induced by evaluation at functionals). For the tail form, apply the closure theorem to the convex hull of each tail and pick a point within `1 / (n + 1)`. For the initial form, reindex: each convex combination uses finitely many terms. For lower semicontinuity, sublevel sets of a convex lower semicontinuous function are convex and closed, hence weakly closed.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If a target is false as stated, stop and report the counterexample rather than proving something else.

## Rules

- **Touch only:** `lean/AnalysisBase/FunctionalAnalysis/WeakClosure.lean` and `delegated/WEAK-CLOSURE/REPORT.md`.
- **Never change a target.** Partial work is useful: prove what you can, and report the rest.
- **Mathlib first.** `import Mathlib` and your other imports, the copyright header in `AGENTS.md`, a module docstring, namespace `AnalysisBase.FunctionalAnalysis`, under about 1,000 lines (split helpers into private sections if needed, and say if a second file would help). No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.FunctionalAnalysis.WeakClosure Challenges.AnalysisBase.FunctionalAnalysis.WeakClosure check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/FunctionalAnalysis/WeakClosure.json` and `lake exe check_axioms AnalysisBase.FunctionalAnalysis.WeakClosure`. Write `delegated/WEAK-CLOSURE/REPORT.md`.
