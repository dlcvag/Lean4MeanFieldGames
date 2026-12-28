# CONVEX-PLAN report

Completed 3 November 2026 on `work/CONVEX-PLAN`. The first command confirmed that exact
branch. Read `AGENTS.md`, the delegated task, the governing plan (especially section 14),
the inventory, pinned Mathlib sources, project code, and the lecture/paper sources.

## Deliverables

* `paper_registry/inventory/ConvexDualityLecture-classified.csv`: all 35 original rows and
  five source columns preserved, plus status, exact declaration names, chapter, and confidence.
  Totals: 5 Mathlib, 11 partly Mathlib, 19 missing, 0 project. All 32 named Mathlib references
  resolve at the pin. Partial matches and the empty `where` fields for missing results are
  explained in the plan.
* `docs/CONVEX_DUALITY_PLAN.md`: source/version evidence, exact Mathlib coverage limits,
  four proposed definitions, 42 exact theorem statements with readable counterparts,
  small deliverable groups, paper line citations, prior-code reuse candidates, and neutral
  source observations. The complete compiled scratch code is embedded for reproducibility.
* This report.

No Lean proof or challenge was added. No approvals, audits, refutations, registry updates,
ledger generation, landings, or pushes were performed. No instruction-like source material
asking for action outside this delegated task was encountered.

## Verification

* `lake env lean /private/tmp/convex-plan.JJy9uR/Statements.lean`: exit 0. All four definitions
  and 42 theorem signatures elaborate with `import Mathlib` and `autoImplicit false` on
  Lean v4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
  Only the expected 42 `sorry` warnings remain. This is signature checking, not proof checking.
* `lake env lean /private/tmp/convex-plan.JJy9uR/ReferenceChecks.lean`: exit 0; 32 distinct
  CSV references checked with `#check`, following source comparison.
* Standard-library Python checks passed: original inventory fields/rows unchanged; permitted
  enum values and chapter names; all proposed theorem names have readable statements;
  the embedded Lean block is byte-identical to the compiled scratch source; recorded hashes
  match all three local literature sources.
* Statement-source SHA-256:
  `583d1e33307c4f133ea1a07cd70337081b9b80e1e514e6684ad5b70ddf6ad6d4`.
* Repository scope and whitespace checks were run on the final files. A full library build
  and Python tooling test suite were not needed for this documentation/inventory-only task;
  the required new signature checks were performed directly outside the repository.

## Uncertainty and notable findings

* No Fenchel conjugate, Fenchel–Moreau, subdifferential, or infimal-convolution API was found
  in this Mathlib pin. The real-valued affine-envelope results are useful but are not the
  lecture's extended-valued theorem. Search absence is not a global statement about Mathlib.
* `EReal` has no real scalar-action instance at the pin. The drafts therefore use existing
  `ConvexOn` on the finite domain and a proposed real-epigraph equivalence, without inventing
  a new scalar instance or convexity predicate.
* The new definitions remain proposals requiring the owner's review before implementation.
  Compilation does not establish mathematical truth, fidelity, proof cost, or approval.
  A separate agent reviewed the central mathematical signatures; this was informal review,
  not a recorded or cross-family audit.
* The sum-conjugacy exercise at lecture lines 1695–1718 appears to omit finite value at its
  continuity point. The plan supplies a singleton-indicator counterexample and a proposed
  clarification. The main FR theorem already includes the missing condition.
* Weak-star l.s.c. needs the topological statement; the lecture's closed-sublevel proof
  supports it. `toReal` differentiation needs a finite neighborhood. Both are explicit.
* Epsilon-subgradients and the full norm-power/subgradient example are classified but deferred;
  they are not claimed as exact compiled targets for this first main chain.
* The paper applications still require their concrete function spaces, estimates, coercivity,
  and parameter dependence. Existing StationaryMFG code was inspected for reuse but not built.

## Git disposition

Only the three authorized files were changed. Work is **left uncommitted** because this
session's sandbox explicitly makes `.git` read-only; the task also instructs leaving work
uncommitted in that case. No attempt was made to bypass that restriction. Nothing was pushed.
