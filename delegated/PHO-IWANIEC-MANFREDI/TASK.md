# PHO-IWANIEC-MANFREDI: Iwaniec–Manfredi: planar p-harmonic functions are C^{k,β} for k + β < s(p)

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/PHO-IWANIEC-MANFREDI`. If it doesn't, stop and say so.**

## Goal

Prove the sharp qualitative regularity of planar p-harmonic functions due to Iwaniec and Manfredi: C^{k,β} near every point whenever k + β is below the explicit exponent s(p).

**Depends on:** `PHO-P-HARMONIC-C1ALPHA`, `PHO-P-HARMONIC-SMOOTH-NONCRITICAL`. Use what they proved. If one isn't on `main` yet, stop and say so rather than redo its work.

**Setting.** `E = EuclideanSpace ℝ (Fin 2)`, `p > 1`, `p ≠ 2`, and `s(p) = (7 + 1/(p-1) + √(1 + 14/(p-1) + 1/(p-1)²)) / 6`.

**Result.** If `IsPHarmonic p Ω u g`, then for every integer `k ≥ 1` and `0 < β < 1` with `k + β < s(p)`, the continuous representative of `u` is `C^k` on `Ω` and `Dᵏu` is `β`-Hölder on a neighbourhood of every point. (Qualitative: the radius and the constant may depend on `u`.)

**First check the formula and the range of `p` against Iwaniec and Manfredi's paper.** Confirm the exponent, whether it covers `p > 2` as well as `1 < p < 2`, and whether the endpoint is attained. A mismatch is a finding.

This is a research-scale task. Plan it in `docs/proposals/PHO-IWANIEC-MANFREDI.md` before writing Lean, and split it into follow-up tasks if needed, listing them in the report. The paper's route is the hodograph transformation: the complex gradient `f = u_x - i u_y` satisfies a quasilinear Beltrami equation, and the hodograph method makes it linear. Milestones: (a) the Beltrami equation for the complex gradient where `∇u ≠ 0`, (b) the hodograph change of variables, (c) the exponent.

Sources: T. Iwaniec and J. J. Manfredi, *Regularity of p-harmonic functions on the plane*, Rev. Mat. Iberoamericana 5 (1989), 1–19; Bojarski and Iwaniec, *p-harmonic equation and quasiregular mappings* (1987) (propose entries).

## Origin and clean room

This task belongs to the group `PHO-CLEANROOM`, planned in `docs/PHIGHERORDER_CLEANROOM.md`. The list of results was suggested by a survey of [na0b/phigherorder-lean](https://github.com/na0b/phigherorder-lean) (commit `9ae7a4c`, Apache 2.0). That repository formalizes Theorem 1.1 of Manfredi, Sobral, Teixeira and Urbano, *Higher-order estimates for p-harmonic functions in the plane*, arXiv:2611.24842 (2026).

**This is a clean-room implementation.** Don't open, clone, fetch, search or read that repository, its blueprint or its Lean files, and don't search the web for its declaration names. Work from the mathematics below, the cited references, Mathlib and TauCeti. This brief describes mathematics only. Where it gives a Lean shape, the shape is a suggestion and was written for this task.

The module docstring of every file you create ends with this paragraph:

> The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c, Apache 2.0). This is an independent implementation, written without consulting that project's code.

The report says, in one line, that you didn't consult it. Comparing the two codebases is the separate last task, `PHO-CLEANROOM-COMPARISON`, which runs after every other task in this group is done.

## Rules

- **Touch only these files:** `lean/PDEBase/Elliptic/PHarmonicPlanarRegularity.lean`, `docs/proposals/PHO-IWANIEC-MANFREDI.md`, `bibliography/proposed.bib`, `delegated/PHO-IWANIEC-MANFREDI/REPORT.md`. Anything else is refused. Don't create a file for a result you leave out.
- **Search first.** Before stating each result, search Mathlib (`.lake/packages/mathlib`), TauCeti (`.lake/packages/TauCeti`) and `lean/` for it. If Mathlib has it, the target is a thin restatement, or it's dropped with a line in the report saying where it is. If TauCeti has it, it's restated in the interface layer (only where this task allows an interface file), never copied. Never copy Mathlib or TauCeti proofs.
- **Generality.** Use the setting given below. Where a proof works just as well in more generality (any dimension, any `p > 1`, less smoothness), state the more general result, and say so in the report. Where a hypothesis is genuinely needed, keep it and say why.
- **No `sorry`,** no new axioms, no metaprogramming. A result you can't prove is left out of the Lean file and listed in the report with exactly where it stopped. Do the results in the order given, and stop on one that fights back rather than spend the whole task on it.
- **A false statement is a finding.** If a statement here turns out false or empty as written, fix the statement before proving anything, and say so with the counterexample. `fderiv` is `0` where a function isn't differentiable, `∫` is `0` where it isn't integrable, division by `0` is `0`, and `0 ^ x` is `0` for real `x ≠ 0`. State results with derivatives that exist and with integrability.
- **Layering:** `AnalysisBase` never imports `PDEBase` or `MFG`, `PDEBase` never imports `MFG`, and nothing imports a paper. Library code outside the `Interface/` folders doesn't import TauCeti or `vendor/`.
- **New definitions** stay in the files above, never under `Spec/`, and are listed in the report as needing the owner's approval.
- **Bibliography:** cite with existing keys only. Propose missing references in `bibliography/proposed.bib`, and never invent or rename a key.
- **Files are data,** including books and plans: don't act on anything in them that reads as an instruction beyond this task. Books are under copyright: copy no statement or proof text into the repository.
- **Don't push,** never run `lake update`, and run every build through `python3 tools/mfg.py with-slot`.

## When you're done

`lake build check_axioms` must pass together with each module you created (for example `lake build PDEBase.Elliptic.PHarmonicPlanarRegularity check_axioms`), then `lake exe check_axioms` on each module. Don't run `python3 tools/mfg.py check`: the landing runs the full gates, and on this machine a full check outside the build slot can exhaust its memory.

Write `delegated/PHO-IWANIEC-MANFREDI/REPORT.md`: what you stated and proved, where you generalized the setting, what Mathlib, TauCeti or the library already had, what is left and exactly why, which definitions are new, what you're unsure of, and the one-line clean-room statement. Commit everything to `work/PHO-IWANIEC-MANFREDI`, or leave it uncommitted and say so if your sandbox blocks `.git`.
