# GR-SIGNED-RIESZ

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/GR-SIGNED-RIESZ`. If it doesn't, stop and say so.**

## Goal

State and prove deliverable group(s) G7 of the plan at `~/WorkLocal/lean4mfg/delegated/GR-VARIATIONAL-PLAN/docs/GR_VARIATIONAL_PLAN.md`: the signed riesz representation on c(k). That plan was written by an earlier Codex task and isn't on `main` yet, so read it at that absolute path. Its final section lists the exact compiled statements in the scratch namespace; use them, renamed into the namespace below, keeping every binder and hypothesis. Also read its "points for the owner": where a point changes what a statement should say, follow the plan's recommended form and say so in the report.

- **`signed_riesz_representation`, `signed_riesz_norm`, `coordinate_riesz_representation`, `coordinate_signed_integral_exists`**: challenge `Challenges/AnalysisBase/FunctionalAnalysis/SignedRiesz.lean` with its `Challenges/AnalysisBase/FunctionalAnalysis/SignedRiesz.json`, proofs in `lean/AnalysisBase/FunctionalAnalysis/SignedRiesz.lean` (namespace `AnalysisBase.FunctionalAnalysis`), and notes `vault/AnalysisBase/FunctionalAnalysis/Signed-Riesz-Representation.md`, `vault/AnalysisBase/FunctionalAnalysis/Signed-Riesz-Norm.md`, `vault/AnalysisBase/FunctionalAnalysis/Coordinate-Riesz-Representation.md`, `vault/AnalysisBase/FunctionalAnalysis/Coordinate-Signed-Integral-Exists.md`.

The challenge file imports only Mathlib, `AnalysisBase.Spec.*` and `AnalysisBase.Interface.*`, ends each target in `sorry`, and has a module docstring citing the source. Copy the JSON format from an existing challenge, such as `Challenges/AnalysisBase/Lp/AeLimits.json`. The production file copies each challenge signature exactly. Each note follows `vault/_templates/Theorem.md`, with `review: agent`, and gives the readable statement, the source (book and paper line numbers from the plan; never invent a bibliography key) and the Lean name.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If something you need is in another pending packet and not on main, prove a private copy and say so. If a statement turns out false or vacuous as planned, don't weaken it to make a proof work: state the corrected form with the counterexample in the report and in the note.

## Rules

- **Touch only** the files named above and `delegated/GR-SIGNED-RIESZ/REPORT.md`.
- **Mathlib first.** The copyright header in `AGENTS.md`, a module docstring, under about 1,000 lines per file. No `sorry` outside challenges, no `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them. Never change `Spec/` or `Interface/`.
- **Partial work is useful:** state everything, prove what you can, and report the rest.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.FunctionalAnalysis.SignedRiesz Challenges.AnalysisBase.FunctionalAnalysis.SignedRiesz check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/FunctionalAnalysis/SignedRiesz.json`, `lake exe check_axioms AnalysisBase.FunctionalAnalysis.SignedRiesz`, and `python3 tools/mfg.py check`. Write `delegated/GR-SIGNED-RIESZ/REPORT.md`.
