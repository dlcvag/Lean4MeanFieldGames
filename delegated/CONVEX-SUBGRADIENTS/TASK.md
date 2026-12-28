# CONVEX-SUBGRADIENTS

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/CONVEX-SUBGRADIENTS`. If it doesn't, stop and say so.**

## Goal

Prove every target in `Challenges/AnalysisBase/Convex/Subgradients.lean`, with the exact statements there, in `lean/AnalysisBase/Convex/Subgradients.lean`: interior subgradients and local Lipschitz bounds. The definitions are in `lean/AnalysisBase/Spec/Convex/Basic.lean`: import it, and never redefine anything. Notes are in `vault/AnalysisBase/Convex/`.

Read `docs/CONVEX_DUALITY_PLAN.md` first: it explains the conventions (functions into `EReal`, convexity as `ConvexOn` of the real values on the finite domain, and properness), what Mathlib already has, and what to reuse. The ChatGPT-prepared lecture notes at `literature/notes/ConvexDuality/convex_duality_lecture.tex` contain complete proofs to follow. `AnalysisBase.Convex.exists_subgradient_of_continuousAt` and `eq_iSup_affine_minorants` are already proved in `lean/AnalysisBase/Convex/Duality.lean`, and the conjugate calculus in `lean/AnalysisBase/Convex/Conjugate.lean` and `Interfaces.lean` may land soon: import what's on main, and if something you need isn't there yet, prove a private copy and say so.

**`EReal` arithmetic is the main trap:** `⊤ - ⊤` and `⊥ + ⊤` have fixed values in Lean that may differ from a textbook's convention. Check each step, and if a target is false because of such a convention, stop and report the counterexample rather than proving something else.

## Rules

- **Touch only:** `lean/AnalysisBase/Convex/Subgradients.lean` and `delegated/CONVEX-SUBGRADIENTS/REPORT.md`.
- **Never change a target or definition.** Partial work is useful: prove what you can, and report the rest.
- **Mathlib first.** `import Mathlib` and your other imports, the copyright header in `AGENTS.md`, a module docstring, namespace `AnalysisBase.Convex`, under about 1,000 lines (split helpers into private sections if needed, and say if a second file would help). No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.Convex.Subgradients Challenges.AnalysisBase.Convex.Subgradients check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Convex/Subgradients.json` and `lake exe check_axioms AnalysisBase.Convex.Subgradients`. Write `delegated/CONVEX-SUBGRADIENTS/REPORT.md`.
