# GU-GAMMA-POWER

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/GU-GAMMA-POWER`. If it doesn't, stop and say so.**

## Goal

State and prove deliverable group(s) P1-P4 of the plan at `~/WorkLocal/lean4mfg/delegated/GU-EARLY-PLAN/docs/GU_EARLY_PLAN.md`: the gamma-power map. That plan was written by an earlier Codex task and isn't on `main` yet, so read it at that absolute path. Its final section lists the exact compiled statements in the scratch namespace; use them, renamed into the namespace below, keeping every binder and hypothesis. Also read its "points for the owner": where a point changes what a statement should say, follow the plan's recommended form and say so in the report.

- **`continuous_norm_rpow_smul`, `norm_norm_rpow_smul`, `inner_norm_rpow_smul_sub_nonneg`, `inner_norm_rpow_smul_sub_lower_bound`**: challenge `Challenges/AnalysisBase/Convex/GammaPower.lean` with its `Challenges/AnalysisBase/Convex/GammaPower.json`, proofs in `lean/AnalysisBase/Convex/GammaPower.lean` (namespace `AnalysisBase.Convex`), and notes `vault/AnalysisBase/Convex/Continuous-Norm-Rpow-Smul.md`, `vault/AnalysisBase/Convex/Norm-Norm-Rpow-Smul.md`, `vault/AnalysisBase/Convex/Inner-Norm-Rpow-Smul-Sub-Nonneg.md`, `vault/AnalysisBase/Convex/Inner-Norm-Rpow-Smul-Sub-Lower-Bound.md`.

The challenge file imports only Mathlib, `AnalysisBase.Spec.*` and `AnalysisBase.Interface.*`, ends each target in `sorry`, and has a module docstring citing the source. Copy the JSON format from an existing challenge, such as `Challenges/AnalysisBase/Lp/AeLimits.json`. The production file copies each challenge signature exactly. Each note follows `vault/_templates/Theorem.md`, with `review: agent`, and gives the readable statement, the source (book and paper line numbers from the plan; never invent a bibliography key) and the Lean name.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If something you need is in another pending packet and not on main, prove a private copy and say so. If a statement turns out false or vacuous as planned, don't weaken it to make a proof work: state the corrected form with the counterexample in the report and in the note.

## Rules

- **Touch only** the files named above and `delegated/GU-GAMMA-POWER/REPORT.md`.
- **Mathlib first.** The copyright header in `AGENTS.md`, a module docstring, under about 1,000 lines per file. No `sorry` outside challenges, no `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them. Never change `Spec/` or `Interface/`.
- **Partial work is useful:** state everything, prove what you can, and report the rest.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.Convex.GammaPower Challenges.AnalysisBase.Convex.GammaPower check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Convex/GammaPower.json`, `lake exe check_axioms AnalysisBase.Convex.GammaPower`, and `python3 tools/mfg.py check`. Write `delegated/GU-GAMMA-POWER/REPORT.md`.
