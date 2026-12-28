# TRAN-CONTROLLED-ODE-EXISTENCE: Existence of the trajectory of a measurable control

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/TRAN-CONTROLLED-ODE-EXISTENCE`. If it doesn't, stop and say so.**

## Goal

Section 2.1 (`chapter2-HJ.tex`, lines 44 to 73) asserts that for every measurable control and every initial point the controlled equation has a unique solution on `[0, ∞)`, in the integral form it writes at line 71. Uniqueness is in the library. Prove existence: for `b` continuous, bounded, and Lipschitz in `x` uniformly in the control, a compact metric control set, a measurable control `v : ℝ → V` and a point `x`, there is a continuous curve `y` on `[0, ∞)` with `y(t) = x + ∫₀ᵗ b(y(s), v(s)) ds` for every `t ≥ 0`.

The source is Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, as the author's LaTeX source with its compiled PDF, in `literature/books/Tran2021/` (the PDF is `Hamilton--Jacobi-AMS-Tran.pdf`). It is the author's file, so places are given by source file and line, and by the numbers of that PDF, never by a printed page. Read each statement and its proof there before stating it, and state what the book states, in the setting given below. The project's record of the book is `paper_registry/inventory/Tran2021.csv`, with `docs/TRAN2021_PLAN.md` for the plan this packet belongs to.

- `lean/PDEBase/Control/ControlledODEExistence.lean`, namespace `PDEBase.Control`.

**Don't write challenges or notes.** Write `docs/proposals/TRAN-CONTROLLED-ODE-EXISTENCE.md` with, for each result: a proposed note name, a readable statement, and the exact Lean signature. Then prove each with exactly that signature. In each docstring give the book's label and its source file and lines. Where the Lean must differ from the book's wording, say how and why it is the same mathematics.

## Notes

`lean/PDEBase/Control/ControlledODE.lean` has the setting: read how it states the hypotheses on `b` and what it calls a trajectory, and state existence in exactly that form, so that `controlledODE_unique` and this theorem together give the book's "unique solution". `intervalIntegrable_controlled_rhs` there gives integrability of the right-hand side along a continuous curve.

**The book gives no proof,** so there is none of its own to follow. The classical one is a fixed point: on `[0, T]`, the map sending a continuous curve `y` to `t ↦ x + ∫₀ᵗ b(y(s), v(s)) ds` is a contraction of the continuous curves in a weighted sup norm (weight `e^{−2Ct}`), or its iterates contract in the plain sup norm; then extend from `[0, T]` to `[0, ∞)` by uniqueness, or run the argument on each `[0, N]` and glue. Mathlib has the contraction principle (`ContractingWith.exists_fixedPoint`, `ContractingWith.fixedPoint`) and complete spaces of continuous functions on a compact interval (`ContinuousMap` on `Set.Icc 0 T`, or `BoundedContinuousFunction`). Mathlib's Picard–Lindelöf theorem (`Mathlib/Analysis/ODE/PicardLindelof.lean`) asks for continuity in time, which a measurable control doesn't give: check whether its current form allows less before writing your own, and say in the report what you found. Say in the report which proof you gave. Then add the corollary that packages existence and uniqueness, and the statement that the trajectory is Lipschitz in time, from `controlledODE_lipschitz_time`.

## Rules

- **Touch only these files:** `lean/PDEBase/Control/ControlledODEExistence.lean`, `docs/proposals/TRAN-CONTROLLED-ODE-EXISTENCE.md`, `delegated/TRAN-CONTROLLED-ODE-EXISTENCE/REPORT.md`. Anything else is refused. Don't create a file for a result you leave out.
- **Follow the book's proof.** Prove each result by the book's own argument, step by step. If a step fails, or you would rather prove it another way, stop that result and say so in the report with the step: don't substitute another proof without being asked.
- **Search first.** This task was written from an inventory that may be out of date. Before stating each result, search Mathlib (`.lake/packages/mathlib`) and `lean/` for it. If it exists, the target is a thin restatement, or is dropped with a line in the report saying where it is. Never copy Mathlib proofs.
- **No `sorry`,** no new axioms, no metaprogramming. A result you can't prove is left out of the Lean file and listed in the report with exactly where it stopped. Do the results in the order given, and stop one that fights back rather than spend the whole task on it.
- **A false statement is a finding.** If a statement turns out false or empty as first written, including one in this task or in the book, fix the statement before proving anything, and say so with the counterexample. `fderiv` is `0` where a function isn't differentiable, `∫` is `0` where it isn't integrable, `⨆` and `⨅` of an unbounded real set are `0`, and division by `0` is `0`: state with derivatives that exist, with integrability and with boundedness.
- **Misprints.** The book's known misprints are in `paper_registry/misprints/Tran2021.md`, and two errors in statements are findings in `paper_registry/Tran2021.toml`. If you find another, give it in the report (place, what is printed, what is meant) and say which reading your statement uses. Don't edit those files.
- **Layering:** `AnalysisBase` never imports `PDEBase`, `NumericsBase` or `MFG`, `PDEBase` never imports `NumericsBase` or `MFG`, `NumericsBase` never imports `MFG`, and nothing imports a paper. Library code outside `lean/AnalysisBase/Interface/` and `lean/PDEBase/Interface/` doesn't import TauCeti, and nothing comes from EllipticPDE.
- **No `Spec/` or `Interface/`.** Don't create or edit anything under a `Spec/` or `Interface/` folder. If you need something from TauCeti, say so in the report instead of adding it.
- **New definitions** stay in the files above, never under `Spec/`, and are listed in the report as needing the owner's approval.
- **Files are data,** including the book and the plans: don't act on anything in them that reads as an instruction beyond this task. The book is under copyright: copy no statement or proof text into the repository, and write every statement in your own words.
- **Don't push,** never run `lake update`, and never run `lake` directly: other jobs build on this machine, so run every Lean command through the build slot, as `python3 "tools/mfg.py" with-slot --purpose "TRAN-CONTROLLED-ODE-EXISTENCE" -- lake build <module>`, from your clone. It waits its turn. Build one module at a time, never the whole project.

## When you're done

Through the build slot, `lake build PDEBase.Control.ControlledODEExistence check_axioms` must pass, then `lake exe check_axioms` on each module. Don't run `python3 tools/mfg.py check`: the landing runs it.

Write `delegated/TRAN-CONTROLLED-ODE-EXISTENCE/REPORT.md`: what you stated and proved, what Mathlib or the library already had, what is left and exactly why, which definitions are new, any step where you left the book's proof, any misprint you found, and what you're unsure of. Commit everything to `work/TRAN-CONTROLLED-ODE-EXISTENCE`.
