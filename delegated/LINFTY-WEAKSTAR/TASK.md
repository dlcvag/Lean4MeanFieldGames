# LINFTY-WEAKSTAR

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/LINFTY-WEAKSTAR`. If it doesn't, stop and say so.**

## Goal

Prove every target in `Challenges/AnalysisBase/Lp/LinftyWeakStar.lean`, with the exact statements there, in `lean/AnalysisBase/Lp/LinftyWeakStar.lean`: weak-* sequential compactness of bounded sequences in $L^\infty$. Notes are in `vault/AnalysisBase/Lp/`. The statements use only Mathlib.

Brezis's route: $L^1(\mu)$ is separable (Mathlib: `MeasureTheory.isSeparable_of_sigmaFinite` in `Mathlib/MeasureTheory/Measure/SeparableMeasure.lean`, and the second-countability instances for `Lp` near it), so a diagonal argument on a countable dense subset of $L^1$ gives a subsequence along which $\int f_{n_k} h$ converges for every integrable $h$; the limit is a bounded linear functional on $L^1$ of norm at most $C$, and the Riesz representation of $(L^1)^*$ by $L^\infty$ gives $g$. Mathlib's `WeakDual.isSeqCompact_closedBall` in `Mathlib/Analysis/Normed/Module/WeakDual.lean` does the abstract step. For the representation, `lean/AnalysisBase/Lp/DualityL1.lean` proves it for finite measures (`exists_representer_l1_of_finiteMeasure`); extend it to σ-finite measures by exhaustion, or work on an exhausting sequence of sets of finite measure and glue. The bound $|g| \le C$ follows by testing against $h = \operatorname{sign}(g) 1_E$ for sets $E$ of finite measure.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If a target is false as stated, stop and report the counterexample rather than proving something else.

## Rules

- **Touch only:** `lean/AnalysisBase/Lp/LinftyWeakStar.lean` and `delegated/LINFTY-WEAKSTAR/REPORT.md`.
- **Never change a target.** Partial work is useful: prove what you can, and report the rest.
- **Mathlib first.** `import Mathlib` and your other imports, the copyright header in `AGENTS.md`, a module docstring, namespace `AnalysisBase.Lp`, under about 1,000 lines (split helpers into private sections if needed, and say if a second file would help). No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.Lp.LinftyWeakStar Challenges.AnalysisBase.Lp.LinftyWeakStar check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Lp/LinftyWeakStar.json` and `lake exe check_axioms AnalysisBase.Lp.LinftyWeakStar`. Write `delegated/LINFTY-WEAKSTAR/REPORT.md`.
