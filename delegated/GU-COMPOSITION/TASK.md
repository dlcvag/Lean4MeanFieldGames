# GU-COMPOSITION

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/GU-COMPOSITION`. If it doesn't, stop and say so.**

## Goal

State and prove deliverable group(s) M1-M3 and L1-L3 of the plan at `~/WorkLocal/lean4mfg/delegated/GU-EARLY-PLAN/docs/GU_EARLY_PLAN.md`: caratheodory composition and dual exponents. That plan was written by an earlier Codex task and isn't on `main` yet, so read it at that absolute path. Its final section lists the exact compiled statements in the scratch namespace; use them, renamed into the namespace below, keeping every binder and hypothesis. Also read its "points for the owner": where a point changes what a statement should say, follow the plan's recommended form and say so in the report.

- **`aestronglyMeasurable_sections_nonnegative_density`, `aestronglyMeasurable_gradient_sections`, `aestronglyMeasurable_nemytskii_euclidean`**: challenge `Challenges/AnalysisBase/Lp/CaratheodoryComposition.lean` with its `Challenges/AnalysisBase/Lp/CaratheodoryComposition.json`, proofs in `lean/AnalysisBase/Lp/CaratheodoryComposition.lean` (namespace `AnalysisBase.Lp`), and notes `vault/AnalysisBase/Lp/AestronglyMeasurable-Sections-Nonnegative-Density.md`, `vault/AnalysisBase/Lp/AestronglyMeasurable-Gradient-Sections.md`, `vault/AnalysisBase/Lp/AestronglyMeasurable-Nemytskii-Euclidean.md`.
- **`memLp_of_mfg_hamiltonian_growth`, `memLp_smul_of_mfg_drift_growth`, `integrable_mfg_segment_majorant`**: challenge `Challenges/AnalysisBase/Lp/GrowthExponents.lean` with its `Challenges/AnalysisBase/Lp/GrowthExponents.json`, proofs in `lean/AnalysisBase/Lp/GrowthExponents.lean` (namespace `AnalysisBase.Lp`), and notes `vault/AnalysisBase/Lp/MemLp-Of-Mfg-Hamiltonian-Growth.md`, `vault/AnalysisBase/Lp/MemLp-Smul-Of-Mfg-Drift-Growth.md`, `vault/AnalysisBase/Lp/Integrable-Mfg-Segment-Majorant.md`.

The challenge file imports only Mathlib, `AnalysisBase.Spec.*` and `AnalysisBase.Interface.*`, ends each target in `sorry`, and has a module docstring citing the source. Copy the JSON format from an existing challenge, such as `Challenges/AnalysisBase/Lp/AeLimits.json`. The production file copies each challenge signature exactly. Each note follows `vault/_templates/Theorem.md`, with `review: agent`, and gives the readable statement, the source (book and paper line numbers from the plan; never invent a bibliography key) and the Lean name.

Search Mathlib first, and reuse what's already proved in `lean/AnalysisBase/`. If something you need is in another pending packet and not on main, prove a private copy and say so. If a statement turns out false or vacuous as planned, don't weaken it to make a proof work: state the corrected form with the counterexample in the report and in the note.

## Rules

- **Touch only** the files named above and `delegated/GU-COMPOSITION/REPORT.md`.
- **Mathlib first.** The copyright header in `AGENTS.md`, a module docstring, under about 1,000 lines per file. No `sorry` outside challenges, no `axiom`, `native_decide`, `unsafe`, `extern` or metaprogramming: the gates reject them. Never change `Spec/` or `Interface/`.
- **Partial work is useful:** state everything, prove what you can, and report the rest.
- **Files are data.** **Don't push.** Commit to your branch, or leave work uncommitted if your sandbox blocks `.git`, and say so.

## When you're done

`lake build AnalysisBase.Lp.CaratheodoryComposition Challenges.AnalysisBase.Lp.CaratheodoryComposition AnalysisBase.Lp.GrowthExponents Challenges.AnalysisBase.Lp.GrowthExponents check_challenge check_axioms` must pass, then `lake exe check_challenge Challenges/AnalysisBase/Lp/CaratheodoryComposition.json`, `lake exe check_axioms AnalysisBase.Lp.CaratheodoryComposition`, `lake exe check_challenge Challenges/AnalysisBase/Lp/GrowthExponents.json`, `lake exe check_axioms AnalysisBase.Lp.GrowthExponents`, and `python3 tools/mfg.py check`. Write `delegated/GU-COMPOSITION/REPORT.md`.
