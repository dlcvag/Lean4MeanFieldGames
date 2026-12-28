# GU-VI-DUAL

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/GU-VI-DUAL`. If it doesn't, stop and say so.**

## Goal

State and prove deliverable group(s) V1-V2 and B1 (not B2, which needs the cylinder in Spec) of the plan at `~/WorkLocal/lean4mfg/delegated/GU-EARLY-PLAN/docs/GU_EARLY_PLAN.md`: affine variational inequalities and the vector pairing bound. That plan was written by an earlier Codex task and isn't on `main` yet, so read it at that absolute path. Its final section lists the exact compiled statements in the scratch namespace; use them, renamed into the namespace below, keeping every binder and hypothesis. Also read its "points for the owner": where a point changes what a statement should say, follow the plan's recommended form and say so in the report.

- **`exists_strong_vi_affine`, `isCoerciveOperator_of_rpow_lower_bound`**: challenge `Challenges/AnalysisBase/Monotone/AffineVariationalInequality.lean` with its `Challenges/AnalysisBase/Monotone/AffineVariationalInequality.json`, proofs in `lean/AnalysisBase/Monotone/AffineVariationalInequality.lean` (namespace `AnalysisBase.Monotone`), and notes `vault/AnalysisBase/Monotone/Exists-Strong-Vi-Affine.md`, `vault/AnalysisBase/Monotone/IsCoerciveOperator-Of-Rpow-Lower-Bound.md`.
- **`norm_inner_lpPairing_le`**: challenge `Challenges/AnalysisBase/Lp/VectorPairing.lean` with its `Challenges/AnalysisBase/Lp/VectorPairing.json`, proofs in `lean/AnalysisBase/Lp/VectorPairing.lean` (namespace `AnalysisBase.Lp`), and notes `vault/AnalysisBase/Lp/Norm-Inner-LpPairing-Le.md`.

The challenge file imports only Mathlib, `AnalysisBase.Spec.*` and `AnalysisBase.Interface.*`, ends each target in `sorry`, and has a module docstring citing the source. Copy the JSON format from an existing challenge, such as `Challenges/AnalysisBase/Lp/AeLimits.json`. The production file copies each challenge signature exactly. Each note follows `vault/_templates/Theorem.md`, with `review: agent`, and gives the readable statement, the source (book and paper line numbers from the plan; never invent a bibliography key) and the Lean name.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If something you need is in another pending packet and not on main, prove a private copy and say so. If a statement turns out false or vacuous as planned, don't weaken it to make a proof work: state the corrected form with the counterexample in the report and in the note.

## Rules

- **Touch only** the files named above and `delegated/GU-VI-DUAL/REPORT.md`.
- **Mathlib first.** The copyright header in `AGENTS.md`, a module docstring, under about 1,000 lines per file. No `sorry` outside challenges, no `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them. Never change `Spec/` or `Interface/`.
- **Partial work is useful:** state everything, prove what you can, and report the rest.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.Monotone.AffineVariationalInequality Challenges.AnalysisBase.Monotone.AffineVariationalInequality AnalysisBase.Lp.VectorPairing Challenges.AnalysisBase.Lp.VectorPairing check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Monotone/AffineVariationalInequality.json`, `lake exe check_axioms AnalysisBase.Monotone.AffineVariationalInequality`, `lake exe check_challenge Challenges/AnalysisBase/Lp/VectorPairing.json`, `lake exe check_axioms AnalysisBase.Lp.VectorPairing`, and `python3 tools/mfg.py check`. Write `delegated/GU-VI-DUAL/REPORT.md`.
