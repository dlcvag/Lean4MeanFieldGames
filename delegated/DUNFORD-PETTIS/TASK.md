# DUNFORD-PETTIS

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/DUNFORD-PETTIS`. If it doesn't, stop and say so.**

## Goal

Prove every target in `Challenges/AnalysisBase/Lp/DunfordPettis.lean`, with the exact statements there, in `lean/AnalysisBase/Lp/DunfordPettis.lean`: the sequential Dunford–Pettis theorem and strong convergence from weak and almost-everywhere convergence in $L^1$. Notes are in `vault/AnalysisBase/Lp/`. The statements use only Mathlib.

Brezis, Problem 23 (`literature/books/foundations/Brezis2011.pdf`, printed pp. 466–469), outlines proofs. A route that avoids the weak topology on `L¹`: truncate, `T_k f_n = max (-k) (min k (f n))`, restrict to an exhausting sequence of sets of finite measure, use weak sequential compactness in `L²` (already proved: `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`, and `L^p` reflexivity in `lean/AnalysisBase/Lp/`), take a diagonal subsequence, and control the errors uniformly with uniform integrability and tightness. For strong convergence, Egorov's theorem (`MeasureTheory.tendstoUniformlyOn_of_ae_tendsto`) with uniform integrability of a weakly convergent sequence, or Vitali's theorem (`MeasureTheory.tendsto_Lp_finite_of_tendsto_ae` and its relatives) on sets of finite measure.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If a target is false as stated, stop and report the counterexample rather than proving something else.

## Rules

- **Touch only:** `lean/AnalysisBase/Lp/DunfordPettis.lean` and `delegated/DUNFORD-PETTIS/REPORT.md`.
- **Never change a target.** Partial work is useful: prove what you can, and report the rest.
- **Mathlib first.** `import Mathlib` and your other imports, the copyright header in `AGENTS.md`, a module docstring, namespace `AnalysisBase.Lp`, under about 1,000 lines (split helpers into private sections if needed, and say if a second file would help). No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.Lp.DunfordPettis Challenges.AnalysisBase.Lp.DunfordPettis check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Lp/DunfordPettis.json` and `lake exe check_axioms AnalysisBase.Lp.DunfordPettis`. Write `delegated/DUNFORD-PETTIS/REPORT.md`.
