# LP-AE-LIMITS

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/LP-AE-LIMITS`. If it doesn't, stop and say so.**

## Goal

Prove every target in `Challenges/AnalysisBase/Lp/AeLimits.lean`, with the exact statements there, in `lean/AnalysisBase/Lp/AeLimits.lean`: almost-everywhere limits of bounded sequences in $L^p$ and the Brezis–Lieb lemma. Notes are in `vault/AnalysisBase/Lp/`. The statements use only Mathlib.

Brezis, Exercises 4.16 and 4.17 (`literature/books/foundations/Brezis2011.pdf`, printed p. 123). For 4.16: Fatou gives $f_0 \in L^p$; by reflexivity every subsequence has a weakly convergent subsequence (`AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive` and $L^p$ reflexivity in `lean/AnalysisBase/Lp/`), and its weak limit equals $f_0$ almost everywhere by Mazur's lemma (convex combinations of tails converge strongly, hence almost everywhere along a subsequence, and also converge to $f_0$ almost everywhere). Alternatively, Egorov's theorem on sets of finite measure plus Hölder on the small remainder. For Brezis–Lieb: the elementary inequality $||a+b|^p - |a|^p - |b|^p| \le \varepsilon |a|^p + C_\varepsilon |b|^p$ and dominated convergence, as in the standard proof. The last target follows from Brezis–Lieb.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If a target is false as stated, stop and report the counterexample rather than proving something else.

## Rules

- **Touch only:** `lean/AnalysisBase/Lp/AeLimits.lean` and `delegated/LP-AE-LIMITS/REPORT.md`.
- **Never change a target.** Partial work is useful: prove what you can, and report the rest.
- **Mathlib first.** `import Mathlib` and your other imports, the copyright header in `AGENTS.md`, a module docstring, namespace `AnalysisBase.Lp`, under about 1,000 lines (split helpers into private sections if needed, and say if a second file would help). No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.Lp.AeLimits Challenges.AnalysisBase.Lp.AeLimits check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Lp/AeLimits.json` and `lake exe check_axioms AnalysisBase.Lp.AeLimits`. Write `delegated/LP-AE-LIMITS/REPORT.md`.
