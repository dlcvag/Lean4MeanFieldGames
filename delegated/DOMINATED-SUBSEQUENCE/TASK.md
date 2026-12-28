# DOMINATED-SUBSEQUENCE

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/DOMINATED-SUBSEQUENCE`. If it doesn't, stop and say so.**

## Goal

Prove every target in `Challenges/AnalysisBase/Lp/DominatedSubsequence.lean`, with the exact statements there, in `lean/AnalysisBase/Lp/DominatedSubsequence.lean`: dominated subsequences of sequences converging in $L^p$ (Brezis, Theorem 4.9). Notes are in `vault/AnalysisBase/Lp/`. The statements use only Mathlib.

Brezis's proof: pass to a subsequence with $\Vert f_{n_{k+1}} - f_{n_k}\Vert_p \le 2^{-k}$, and set $h = |f_{n_1}| + \sum_k |f_{n_{k+1}} - f_{n_k}|$, which is in $L^p$ by Minkowski and monotone convergence. Mathlib's proof of completeness of `Lp` (`MeasureTheory.Lp.ae_tendsto_of_cauchy_eLpNorm` and the lemmas near it in `Mathlib/MeasureTheory/Function/LpSpace/Complete.lean`) does most of this. The case $p = \infty$ is easy: take $h = |f_0| + 1$ after discarding finitely many terms.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If a target is false as stated, stop and report the counterexample rather than proving something else.

## Rules

- **Touch only:** `lean/AnalysisBase/Lp/DominatedSubsequence.lean` and `delegated/DOMINATED-SUBSEQUENCE/REPORT.md`.
- **Never change a target.** Partial work is useful: prove what you can, and report the rest.
- **Mathlib first.** `import Mathlib` and your other imports, the copyright header in `AGENTS.md`, a module docstring, namespace `AnalysisBase.Lp`, under about 1,000 lines (split helpers into private sections if needed, and say if a second file would help). No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.Lp.DominatedSubsequence Challenges.AnalysisBase.Lp.DominatedSubsequence check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Lp/DominatedSubsequence.json` and `lake exe check_axioms AnalysisBase.Lp.DominatedSubsequence`. Write `delegated/DOMINATED-SUBSEQUENCE/REPORT.md`.
