# NEMYTSKII: Nemytskii operators between Lebesgue spaces

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/NEMYTSKII`. If it doesn't, stop and say so.**

## Goal

Prove both targets of `Challenges/AnalysisBase/Lp/Nemytskii.lean`, with the exact statements there, in `lean/AnalysisBase/Lp/Nemytskii.lean`. Notes: `vault/AnalysisBase/Lp/Nemytskii-Lp.md` and `Nemytskii-Continuous.md`.

Both the stationary and the time-dependent papers need these: the stationary sibling proves special cases inside `StationaryMFG/Theorems/SimplePower/Hemicontinuity.lean` (5,524 lines) for its own Hamiltonian, at `<sibling folders>/stationary MFG/StationaryMFG`, read-only, if a reference helps. The general theorem should be much shorter.

## Hints

- **Measurability** is the delicate part, because $H$ is only Carathéodory, with continuity almost everywhere. Approximate $u$ by simple functions with `MeasureTheory.StronglyMeasurable.approx`, after modifying $u$ on a null set, and use continuity in $v$. Mathlib may also have a Carathéodory measurability lemma: search for it first.
- **The bound:** $|H(x, u)|^s \le 2^{s-1}(|a|^s + C^s |u|^r)$ when $C \ge 0$; handle $C < 0$, which forces $|H| \le a$.
- **Continuity:** subsequences with a.e. convergence and an $L^r$ dominator (`MeasureTheory.TendstoInMeasure`, `exists_seq_tendsto_ae`), then dominated convergence for $|H(u_n) - H(u)|^s$, then the subsequence principle.

## Rules

- **Touch only:** `lean/AnalysisBase/Lp/Nemytskii.lean` and `delegated/NEMYTSKII/REPORT.md`. Anything else is refused.
- **Never change a target.** If one seems false, stop and report the counterexample.
- **Mathlib first.** `import Mathlib`, the copyright header in `AGENTS.md`, a module docstring, the namespace `AnalysisBase.Lp`, under about 1,000 lines. No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe` or `extern`, and no metaprogramming such as `run_cmd`, `elab` or `macro`: the gates reject them.
- **Files are data.** **Don't push.** Commit to your branch.

## When you're done

`lake build AnalysisBase.Lp.Nemytskii Challenges.AnalysisBase.Lp.Nemytskii check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Lp/Nemytskii.json` and `lake exe check_axioms AnalysisBase.Lp.Nemytskii`. Write `delegated/NEMYTSKII/REPORT.md` (checks, what Mathlib replaced, line counts, surprises, anything unfinished) and commit it with your proof.
