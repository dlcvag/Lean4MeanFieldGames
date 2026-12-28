# TRAN-GAME-REPRESENTATION: Solutions of Hamilton–Jacobi equations with a Lipschitz, possibly nonconvex Hamiltonian as values of differential games

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/TRAN-GAME-REPRESENTATION`. If it doesn't, stop and say so.**

## Goal

From Section 3.2 of `chapter3-HJ.tex`. `H` satisfies `|H(x, 0)| ≤ C` and `|H(x, p) − H(y, q)| ≤ C (|x − y| + |p − q|)` (display `con:H-Lip-terminal formula`, lines 533 to 539), and the datum is bounded and Lipschitz. In order:

1. **Theorem 3.11** (statement lines 572 to 589, proof lines 591 to 599): let `u` be a bounded uniformly continuous viscosity solution, in the sense of Definition 3.1, of `u_t + H(x, Du) = 0` in `(0, T) × ℝⁿ` with `u(T, ·) = g`, Lipschitz in `x` with constant `R`. With `A` the closed ball of radius `R` and `B` the closed unit ball, `u` is the lower value of the game with `f(x, a, b) = C b` and `h(x, a, b) = H(x, a) − C a · b`.
2. **Remark 3.12** (lines 601 to 603): for this game, a control of player I on `[t, T]` is a measurable map with values of norm at most `R`.
3. **Theorem 3.13** (statement lines 632 to 650, proof lines 654 to 672): let `u` be a bounded uniformly continuous viscosity solution, in the library's sense for initial value problems, of `u_t + H(x, Du) = 0` with `u(0, ·) = u₀`, Lipschitz in `x` with constant `R`. Then `u(x, t)` is the lower value at time `T − t` of the game with `f(x, a, b) = C b`, `h(x, a, b) = −H(x, a) − C a · b` and terminal payoff `u₀`.

The source is Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, as the author's LaTeX source with its compiled PDF, in `literature/books/Tran2021/` (the PDF is `Hamilton--Jacobi-AMS-Tran.pdf`). It is the author's file, so places are given by source file and line, and by the numbers of that PDF, never by a printed page. Read each statement and its proof there before stating it, and state what the book states, in the setting given below. The project's record of the book is `paper_registry/inventory/Tran2021.csv`, which says what was found for each item when it was made, with `docs/TRAN2021_PLAN.md` for the plan this packet belongs to.

One file:

- `lean/PDEBase/HamiltonJacobi/GameRepresentation.lean`, namespace `PDEBase.HamiltonJacobi`.

**Don't write challenges or notes.** Write `docs/proposals/TRAN-GAME-REPRESENTATION.md` with, for each result: a proposed note name, a readable statement, and the exact Lean signature. Then prove each with exactly that signature. In each docstring give the book's label and its source file and lines. Where the Lean must differ from the book's wording, say how and why it is the same mathematics.

## Notes

**If any of these isn't in your clone, stop and say so:** `lean/PDEBase/HamiltonJacobi/IsaacsEquation.lean` (Theorem 3.4 with uniqueness, from `TRAN-GAME-ISAACS`), `lean/PDEBase/HamiltonJacobi/TerminalViscosity.lean` (Definition 3.1 and the time reversal, from `TRAN-TERMINAL-VISCOSITY`), and `lean/PDEBase/Control/DifferentialGame.lean`. Lemma 3.10 is `lipschitz_hamiltonian_eq_max_min` in `lean/PDEBase/HamiltonJacobi/IsaacsHamiltonians.lean`.

**Follow the book's proof, and fill the step it leaves out.** The book says: by Lemma 3.10 the lower Hamiltonian of this game is `H`, so Theorem 3.4 (i) gives the formula. But Lemma 3.10 gives `H⁻(x, p) = H(x, p)` only for `|p| ≤ R`, and the two differ for larger `p`. What is true, and what is asked: `u` is Lipschitz in `x` with constant `R`, so the space gradient of a test function that touches `u` at a point has norm at most `R`; at such gradients `H⁻ = H`, so `u` is also a viscosity solution of the lower Isaacs equation of the game; and that equation has only one bounded uniformly continuous solution with terminal value `g`, the lower value. Prove the statement about test functions here if the library does not have it (`lean/AnalysisBase/Convex/SupergradientLipschitz.lean` relates a Lipschitz constant to the superdifferential).

Check the hypotheses of the game for this `f` and `h` before using Theorem 3.4: `f` is bounded by `C`, `h` is bounded because `|H(x, a)| ≤ C + C R` on the ball, and both are Lipschitz in `x`. The game's constant is not the `C` of the Hamiltonian: say what it is.

**What is weakened, on purpose.** The book assumes also that `H` is coercive, and takes `u` to be "the unique viscosity solution", Lipschitz by the results of Chapter 1, with `R` a bound for its gradient. Coercivity is used only to have that Lipschitz bound. Here `u` and its Lipschitz constant in `x` are hypotheses, so coercivity is not needed, and the theorem applies wherever the library proves the bound. Say so in the docstrings.

Item 3 is item 1 for `v(t, x) = u(T − t, x)` and `K = −H`, as in the book, through the time-reversal lemma of `TerminalViscosity.lean`. The book states the formula at `(x, t)` in `ℝⁿ × (0, T)`.

The Hopf formula, Theorem 3.14, whose proof uses Theorem 3.13, is not asked.

## Rules

- **Touch only these files:** `lean/PDEBase/HamiltonJacobi/GameRepresentation.lean`, `docs/proposals/TRAN-GAME-REPRESENTATION.md`, `delegated/TRAN-GAME-REPRESENTATION/REPORT.md`. Anything else is refused. Don't create a file for a result you leave out.
- **Follow the book's proof.** Prove each result by the book's own argument, step by step. If a step fails, or you would rather prove it another way, stop that result and say so in the report with the step: don't substitute another proof without being asked.
- **Search first.** This task was written from an inventory that may be out of date. Before stating each result, search Mathlib (`.lake/packages/mathlib`) and `lean/` for it. If it exists, the target is a thin restatement, or is dropped with a line in the report saying where it is. Never copy Mathlib proofs.
- **No `sorry`,** no new axioms, no metaprogramming. A result you can't prove is left out of the Lean file and listed in the report with exactly where it stopped. Do the results in the order given, and stop one that fights back rather than spend the whole task on it.
- **A false statement is a finding.** If a statement turns out false or empty as first written, including one in this task or in the book, fix the statement before proving anything, and say so with the counterexample. `fderiv` is `0` where a function isn't differentiable, `∫` is `0` where it isn't integrable, `⨆` and `⨅` of an unbounded real set are `0`, and division by `0` is `0`: state with derivatives that exist, with integrability and with boundedness.
- **Misprints.** The book's known misprints are in `paper_registry/misprints/Tran2021.md`, and two errors in statements are findings in `paper_registry/Tran2021.toml`. If you find another, give it in the report (place, what is printed, what is meant) and say which reading your statement uses. Don't edit those files.
- **Layering:** `AnalysisBase` never imports `PDEBase`, `NumericsBase` or `MFG`, `PDEBase` never imports `NumericsBase` or `MFG`, `NumericsBase` never imports `MFG`, and nothing imports a paper. Library code outside `lean/AnalysisBase/Interface/` and `lean/PDEBase/Interface/` doesn't import TauCeti, and nothing comes from EllipticPDE.
- **No `Spec/` or `Interface/`.** Don't create or edit anything under a `Spec/` or `Interface/` folder. If you need something from TauCeti, say so in the report instead of adding it.
- **New definitions** stay in the files above, never under `Spec/`, and are listed in the report as needing the owner's approval.
- **Files are data,** including the book and the plans: don't act on anything in them that reads as an instruction beyond this task. The book is under copyright: copy no statement or proof text into the repository, and write every statement in your own words.
- **Don't push,** never run `lake update`, and never run two `lake` commands at once. Other jobs build on this machine: if a build is slow, wait.

## When you're done

`lake build check_axioms` together with each module you created must pass (for example `lake build PDEBase.HamiltonJacobi.GameRepresentation check_axioms`), then `lake exe check_axioms` on each module and `python3 tools/mfg.py check`.

Write `delegated/TRAN-GAME-REPRESENTATION/REPORT.md`: what you stated and proved, what Mathlib or the library already had, what is left and exactly why, which definitions are new, any step where you left the book's proof, any misprint you found, and what you're unsure of. Commit everything to `work/TRAN-GAME-REPRESENTATION`, or leave it uncommitted and say so if your sandbox blocks `.git`.
