# FGU-AUDIT-FIX

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/FGU-AUDIT-FIX`. If it doesn't, stop and say so.**

## Goal

On 3 November a Codex fidelity audit failed the Ferreira–Gomes–Üçer statements: the challenge `Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean`, the definitions in `lean/Papers/FerreiraGomesUcer2025/Spec/` and their 22 notes in `vault/Papers/FerreiraGomesUcer2025/`. Each note's written comparison is `reviews/FGU-<name>.comparison.md`. Read them all, with the source `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, and fix the statements so that they say what the paper says.

The failures include, among others:

- an unexplained `Fact (0 < d)` hypothesis;
- integrals that Lean silently sets to zero when the integrand isn't integrable, so that the weak-solution inequality can hold as `0 ≤ 0` (the counterexample in `reviews/FGU-Weak-Solution.comparison.md`); state integrability, or restrict the data so that it follows, the way the paper does;
- strong-solution clauses that don't rule out spurious gradients.

Fix the root causes in the definitions, then the theorems and notes that use them. Where a comparison's verdict is wrong, say why in the report rather than changing the statement. Never add a hypothesis the paper doesn't have, or weaken a conclusion, just to make something provable. Where the paper itself is ambiguous or wrong, keep the most faithful form, and record it in the note as a point for the author.

## Rules

- **Touch only** the files in `delegated/FGU-AUDIT-FIX/packet.toml`. Log every change to a definition or target in `docs/SPEC_CHANGES.md`, with its reason and the comparison it answers. Never edit `reviews/`.
- Keep `PilotPort.lean` and `PilotReprove.lean` compiling; change them only as far as the definitions force.
- The challenge imports only Mathlib, `Spec/` and `Interface/`. No `sorry` outside the challenge, no `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build Papers Challenges.Papers.FerreiraGomesUcer2025.MainTheorems` and `python3 tools/mfg.py check` must pass. Write `delegated/FGU-AUDIT-FIX/REPORT.md`, with one line per comparison: fixed (how), or disputed (why). A second audit, by another model family, follows.
