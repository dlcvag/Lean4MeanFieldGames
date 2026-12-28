# GR-AFFINE-POWER

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/GR-AFFINE-POWER`. If it doesn't, stop and say so.**

## Goal

State and prove deliverable group(s) G1 and G2 of the plan at `~/WorkLocal/lean4mfg/delegated/GR-VARIATIONAL-PLAN/docs/GR_VARIATIONAL_PLAN.md`: affine constraints and conjugates of powers. That plan was written by an earlier Codex task and isn't on `main` yet, so read it at that absolute path. Its final section lists the exact compiled statements in the scratch namespace; use them, renamed into the namespace below, keeping every binder and hypothesis. Also read its "points for the owner": where a point changes what a statement should say, follow the plan's recommended form and say so in the report.

- **`affine_constraint_conjugate`, `affine_constraint_proper_closed_convex`**: challenge `Challenges/AnalysisBase/Convex/AffineConstraint.lean` with its `Challenges/AnalysisBase/Convex/AffineConstraint.json`, proofs in `lean/AnalysisBase/Convex/AffineConstraint.lean` (namespace `AnalysisBase.Convex`), and notes `vault/AnalysisBase/Convex/Affine-Constraint-Conjugate.md`, `vault/AnalysisBase/Convex/Affine-Constraint-Proper-Closed-Convex.md`.
- **`conjugate_norm_rpow`, `conjugate_power_bounds`, `conjugate_halfLine_power_bounds`, `conjugate_halfLine_threshold`**: challenge `Challenges/AnalysisBase/Convex/PowerConjugate.lean` with its `Challenges/AnalysisBase/Convex/PowerConjugate.json`, proofs in `lean/AnalysisBase/Convex/PowerConjugate.lean` (namespace `AnalysisBase.Convex`), and notes `vault/AnalysisBase/Convex/Conjugate-Norm-Rpow.md`, `vault/AnalysisBase/Convex/Conjugate-Power-Bounds.md`, `vault/AnalysisBase/Convex/Conjugate-HalfLine-Power-Bounds.md`, `vault/AnalysisBase/Convex/Conjugate-HalfLine-Threshold.md`.

The challenge file imports only Mathlib, `AnalysisBase.Spec.*` and `AnalysisBase.Interface.*`, ends each target in `sorry`, and has a module docstring citing the source. Copy the JSON format from an existing challenge, such as `Challenges/AnalysisBase/Lp/AeLimits.json`. The production file copies each challenge signature exactly. Each note follows `vault/_templates/Theorem.md`, with `review: agent`, and gives the readable statement, the source (book and paper line numbers from the plan; never invent a bibliography key) and the Lean name.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If something you need is in another pending packet and not on main, prove a private copy and say so. If a statement turns out false or vacuous as planned, don't weaken it to make a proof work: state the corrected form with the counterexample in the report and in the note.

## Rules

- **Touch only** the files named above and `delegated/GR-AFFINE-POWER/REPORT.md`.
- **Mathlib first.** The copyright header in `AGENTS.md`, a module docstring, under about 1,000 lines per file. No `sorry` outside challenges, no `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them. Never change `Spec/` or `Interface/`.
- **Partial work is useful:** state everything, prove what you can, and report the rest.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.Convex.AffineConstraint Challenges.AnalysisBase.Convex.AffineConstraint AnalysisBase.Convex.PowerConjugate Challenges.AnalysisBase.Convex.PowerConjugate check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Convex/AffineConstraint.json`, `lake exe check_axioms AnalysisBase.Convex.AffineConstraint`, `lake exe check_challenge Challenges/AnalysisBase/Convex/PowerConjugate.json`, `lake exe check_axioms AnalysisBase.Convex.PowerConjugate`, and `python3 tools/mfg.py check`. Write `delegated/GR-AFFINE-POWER/REPORT.md`.
