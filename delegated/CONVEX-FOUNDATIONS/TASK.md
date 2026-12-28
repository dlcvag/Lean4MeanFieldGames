# CONVEX-FOUNDATIONS: subgradients and Fenchel–Moreau

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/CONVEX-FOUNDATIONS`. If it doesn't, stop and say so.**

## Goal

Prove both targets of `Challenges/AnalysisBase/Convex/Duality.lean`, with the exact statements there, in `lean/AnalysisBase/Convex/Duality.lean`. Notes: `vault/AnalysisBase/Convex/Subgradient-At-Continuity.md` and `Fenchel-Moreau.md`. These start the convex duality chain the owner has made the first priority.

Mathlib has geometric Hahn–Banach (`geometric_hahn_banach_open`, `geometric_hahn_banach_point_closed` and relatives, which need `LocallyConvexSpace`: a normed space is one), and `ConvexOn.locallyLipschitzOn`, but no subgradient, conjugate or Fenchel–Moreau theorem. A full proof of each is in the lecture notes at `literature/notes/ConvexDuality/convex_duality_lecture.tex` (the interior subgradient theorem, and biconjugation including vertical separators), which you can follow.

## Rules

- **Touch only:** `lean/AnalysisBase/Convex/Duality.lean` and `delegated/CONVEX-FOUNDATIONS/REPORT.md`.
- **Never change a target.** If one seems false, stop and report the counterexample.
- **Mathlib first.** `import Mathlib`, the copyright header in `AGENTS.md`, a module docstring, namespace `AnalysisBase.Convex`, under about 1,000 lines. No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch.

## When you're done

`lake build AnalysisBase.Convex.Duality Challenges.AnalysisBase.Convex.Duality check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Convex/Duality.json` and `lake exe check_axioms AnalysisBase.Convex.Duality`. Write `delegated/CONVEX-FOUNDATIONS/REPORT.md` and commit it with your proofs.
