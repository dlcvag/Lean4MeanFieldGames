# VALLEE-POUSSIN

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/VALLEE-POUSSIN`. If it doesn't, stop and say so.**

## Goal

Prove every target in `Challenges/AnalysisBase/Lp/ValleePoussin.lean`, with the exact statements there, in `lean/AnalysisBase/Lp/ValleePoussin.lean`: the de la Vallée-Poussin criterion and its converse. Notes are in `vault/AnalysisBase/Lp/`. The statements use only Mathlib.

Brezis, Problem 23, part D (`literature/books/foundations/Brezis2011.pdf`, printed pp. 468–469). For the criterion: given $M$, pick $t_0$ with $G(t) \ge M t$ for $t \ge t_0$, so $\int_{|f| > t_0} |f| \le C / M$; then use `MeasureTheory.unifIntegrable_of` or `uniformIntegrable_of` in Mathlib, which reduce to exactly such tail bounds. For the converse, build $G$ piecewise linear from the tail integrals $\sup_i \int_{|f_i| > t} |f_i|$, as in the standard proof, or with $G(t) = \int_0^t g$ for a nondecreasing step function $g \to \infty$ chosen from those tails; add $t$ to make it strictly increasing.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If a target is false as stated, stop and report the counterexample rather than proving something else.

## Rules

- **Touch only:** `lean/AnalysisBase/Lp/ValleePoussin.lean` and `delegated/VALLEE-POUSSIN/REPORT.md`.
- **Never change a target.** Partial work is useful: prove what you can, and report the rest.
- **Mathlib first.** `import Mathlib` and your other imports, the copyright header in `AGENTS.md`, a module docstring, namespace `AnalysisBase.Lp`, under about 1,000 lines (split helpers into private sections if needed, and say if a second file would help). No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.Lp.ValleePoussin Challenges.AnalysisBase.Lp.ValleePoussin check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Lp/ValleePoussin.json` and `lake exe check_axioms AnalysisBase.Lp.ValleePoussin`. Write `delegated/VALLEE-POUSSIN/REPORT.md`.
