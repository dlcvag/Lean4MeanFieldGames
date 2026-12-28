# RADON-RIESZ

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/RADON-RIESZ`. If it doesn't, stop and say so.**

## Goal

Prove every target in `Challenges/AnalysisBase/FunctionalAnalysis/RadonRiesz.lean`, with the exact statements there, in `lean/AnalysisBase/FunctionalAnalysis/RadonRiesz.lean`: the Radon–Riesz property of uniformly convex spaces, and its case of $L^p$. Notes are in `vault/AnalysisBase/FunctionalAnalysis/`. The statements use only Mathlib.

Brezis's proof of Proposition 3.32: normalize, so that $\Vert x\Vert = 1$ and $\Vert u_n\Vert \to 1$; if $u_n \not\to x$, uniform convexity gives $\Vert (u_n + x)/2\Vert \le 1 - \delta$ along a subsequence, contradicting weak lower semicontinuity of the norm, since $(u_n + x)/2 \rightharpoonup x$. Weak lower semicontinuity is `AnalysisBase.FunctionalAnalysis.norm_le_liminf_of_weakly_tendsto`, proved by Antigravity on `work/WEAK-CONVERGENCE` and not yet on main: prove a private copy (it's Hahn–Banach, `exists_dual_vector`), and say so. The `Lp` case uses the instance `UniformConvexSpace (Lp ℝ p μ)` from `lean/AnalysisBase/Lp/ClarksonSecond.lean`.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If a target is false as stated, stop and report the counterexample rather than proving something else.

## Rules

- **Touch only:** `lean/AnalysisBase/FunctionalAnalysis/RadonRiesz.lean` and `delegated/RADON-RIESZ/REPORT.md`.
- **Never change a target.** Partial work is useful: prove what you can, and report the rest.
- **Mathlib first.** `import Mathlib` and your other imports, the copyright header in `AGENTS.md`, a module docstring, namespace `AnalysisBase.FunctionalAnalysis`, under about 1,000 lines (split helpers into private sections if needed, and say if a second file would help). No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.FunctionalAnalysis.RadonRiesz Challenges.AnalysisBase.FunctionalAnalysis.RadonRiesz check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/FunctionalAnalysis/RadonRiesz.json` and `lake exe check_axioms AnalysisBase.FunctionalAnalysis.RadonRiesz`. Write `delegated/RADON-RIESZ/REPORT.md`.
