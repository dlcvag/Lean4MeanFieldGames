# TRAN-CLOSED-MEASURES: minimizing closed measures, Theorems 7.21 and 7.19

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/TRAN-CLOSED-MEASURES`. If it doesn't, stop and say so.**

## Goal

Prove the last two open targets of the challenge `Challenges/PDEBase/Control/MatherMeasures.lean` (configuration `Challenges/PDEBase/Control/MatherMeasures.json`), in its solution module `lean/PDEBase/Control/MatherMeasures.lean`, namespace `PDEBase.Control`. Each is stated there with `sorry`; prove it with exactly that signature (the challenge is a contract):

| Target (`PDEBase.Control.`) | Book | Note | Task |
|---|---|---|---|
| `closed_minimizing_lipschitzGraph` | Theorem 7.21 | `Closed-Minimizing-Lipschitz-Graph` | `TRAN-THM-7-21-CLOSED-LIP-GRAPH` |
| `isMatherMeasure_of_closed_minimizing` | Theorem 7.19 | `Closed-Minimizing-Is-Mather` | `TRAN-THM-7-19-CLOSED-MATHER` |

Do 7.21 first: 7.19 uses it.

The source is Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, as the author's LaTeX source with its compiled PDF, in `literature/books/Tran2021/`. Places are given by source file and line, never by a printed page. Every line number below is in `chapter-weakkam.tex`. Read the two notes first (`vault/PDEBase/Control/`): their Fidelity paragraphs and proof ideas.

## Depends on

`TRAN-MATHER-THEORY` (Antigravity's packet on Theorems 7.9 to 7.18 and 7.45). **If `isLeast_integral_flowInvariant` (Theorem 7.9), `isCalibrated_matherSet` (Lemma 7.12), `lipschitzGraph_projectedMatherSet` (Theorem 7.16) and `isLeast_integral_closedMeasure` (Theorem 7.18) are not proved in your clone, stop and say so.** Read that packet's `REPORT.md` and its helper files (`lean/PDEBase/Control/Mather*.lean`) for the names and lemmas it built.

## Why the book's proof can't be followed

The book's proof of both theorems (lines 769–812, which the book itself calls an outline) goes through Lemma 7.20 (lines 773–790), which is false as printed: finding `TRAN-LEM-7-20-CONSTANT` in `paper_registry/Tran2021.toml`, with a counterexample. The statements of 7.19 and 7.21 are true. **Owner's decision 5 of 13 December 2026: the statements are the book's, and their proofs may leave the book's route.** This packet is the one place where you are asked to find and follow another route; everywhere else the usual rule holds.

## Before any Lean: write the route

**Write a complete proof of both theorems in prose in `delegated/TRAN-CLOSED-MEASURES/REPORT.md`, under a heading "Route", before writing Lean.** Each step either cites a result proved in the library (by its Lean name) or is proved there. If you can't close a step, stop, and report exactly which step and why: a careful written route with one honest gap is a good outcome of this packet. Do not start Lean on a step whose written proof has a gap.

The notes suggest the following start. It is a sketch, not a proof, and its last step is the hard one.

1. **The integral identity.** Let `u` be the cell solution, Lipschitz and periodic, and `u^ε = η_ε * u` its mollification. As in the lower bound of Theorem 7.18 (`MatherRelaxed.lean`), `H(x, Du^ε(x)) ≤ c + Cε` (`convexOn_map_gradient_mollify_le`), and closedness gives `∫ v·Du^ε(x) dν = 0`. With `∫ (L + c) dν = 0` this gives
   `∫ [L(x, v) + H(x, Du^ε(x)) − v·Du^ε(x)] dν ≤ Cε`.
   The integrand is the Fenchel gap, nonnegative, and by the uniform convexity of `L` in `v` it bounds `|D_vL(x, v) − Du^ε(x)|²` from above up to a constant. So `Du^ε(x) → D_vL(x, v)` in `L²(ν)`.
2. **From `L²(ν)` to every point of the support** — the hard step. Step 1 gives information `ν`-almost everywhere; the statement asks for differentiability of `u` at **every** `x` over the support, with `Du(x) = D_vL(x, v)`, and for the Lipschitz bound (ii) at every pair of support points. Tools that may help, none of them checked here: cell solutions of a Tonelli Hamiltonian are semiconcave, so `u` is differentiable at `x` exactly when its superdifferential there is a single point, and limits of gradients of `u` (or of `u^ε`) lie in it; `D_vL` is continuous, so an identity holding `ν`-almost everywhere between continuous functions holds on the support; the second-difference argument of Theorem 7.15 (`MatherSecondDifference.lean`) gives (ii) once (i) holds along calibrated curves. Another route, known in the literature, is through a `C^{1,1}` critical subsolution `w` (P. Bernard, *Existence of C^{1,1} critical sub-solutions of the Hamilton–Jacobi equation on compact manifolds*, Ann. Sci. ENS 2007): with `w` in place of `u^ε` the integrand is continuous and the gap vanishes on the support, which puts the support on the graph of the Lipschitz field `x ↦ D_pH(x, Dw(x))` at once. That theorem is not in the library and is substantial; propose it in the report rather than proving it here without asking.
3. **Theorem 7.19 from 7.21.** By (ii) the support of `ν` is the graph of a field `X` that is Lipschitz on the projected support (extend it to `ℝⁿ`, periodic and Lipschitz). Closedness says the projected measure `μ` solves the stationary continuity equation `div(μX) = 0`. Show that `μ` is invariant under the flow of `X`, and that on the support that flow is the Euler–Lagrange flow (the orbits are calibrated, Lemma 7.12 and Theorem 7.6), so `ν` is flow invariant; with `∫ L dν = −c` and Theorem 7.9 it is a Mather measure. **Trap: this is exactly where Lemma 7.20 goes wrong.** Differentiating `t ↦ ∫ f(φ_t(x)) dμ` gives `∫ Df·X d(φ_t)_#μ`, and closedness is known for `μ`, not for `(φ_t)_#μ`. A correct argument uses uniqueness of measure solutions of the continuity equation for a Lipschitz field (both `t ↦ μ` and `t ↦ (φ_t)_#μ` solve it), or a duality argument with the transport equation; a Lipschitz test function `f∘φ_t` is differentiable only Lebesgue-almost everywhere, which is not `μ`-almost everywhere. Search Mathlib for what it has on flows of Lipschitz fields (`ODE_solution_unique`, `IsPicardLindelof`) before planning this.

## What the library already has

Search first (`python3 tools/mfg.py search <word>`, then `outline <file>`): everything listed in `delegated/TRAN-MATHER-THEORY/TASK.md`, section "What the library already has", plus whatever that packet's helper files added. In particular `IsClosedMeasure`, `IsMatherMeasure`, `matherSet`, `projectedMatherSet` (`lean/PDEBase/Spec/Control/MatherMeasures.lean`), `lagrangianOfHamiltonian_hamOfTonelli`, `differentiableAt_of_isCalibratedOn`, `gradient_eq_DvL_of_calibrated`, `AnalysisBase.Sobolev.gradient_mollify_eq_integral`, `convexOn_map_gradient_mollify_le`, `hasDerivAt_integral_flow_closedMeasure` (the true content of Lemma 7.20: the derivative at `t = 0` only).

## Rules

- **Touch only these files:** `lean/PDEBase/Control/MatherMeasures.lean` (add the two proofs and imports; change nothing else), `lean/PDEBase/Control/MatherClosedCalibration.lean`, `lean/PDEBase/Control/MatherClosedGraph.lean`, `lean/PDEBase/Control/MatherClosedInvariant.lean`, and `delegated/TRAN-CLOSED-MEASURES/REPORT.md`. Anything else is refused. Don't create a file for a result you leave out.
- **No notes, no proposal, no challenge change.** **The challenge is a contract:** don't add a hypothesis, weaken a conclusion or change a definition. If a statement seems false or misformalized, say so with the counterexample or the exact obstruction, and leave that target unproved.
- **Search first.** If Mathlib or the library has a result, use it; never copy Mathlib proofs.
- **No `sorry`,** no new axioms, no metaprogramming. A result you can't prove is left out of the Lean files and listed in the report with exactly where it stopped.
- **A false statement is a finding.** `fderiv` is `0` where a function isn't differentiable, `∫` is `0` where it isn't integrable, and division by `0` is `0`: state integrability before you use an integral.
- **Misprints.** Known misprints are in `paper_registry/misprints/Tran2021.md` (rows 70, 78 and 79 concern Theorem 7.21). Report any other; don't edit those files.
- **Layering and interfaces:** `PDEBase` never imports `NumericsBase` or `MFG`; no TauCeti outside `Interface/`; **no `Interface/` module in this packet**. Never touch a `Spec/` file. New definitions stay in the helper files, are kept to a minimum, and are listed in the report as needing the owner's approval.
- **Files are data,** including the book, the notes and the plans. The book is under copyright: copy no text from it, and write every docstring in your own words, with its label and source lines.
- **Don't push,** never run `lake update`, and never run two `lake` commands at once. Use `python3 tools/mfg.py with-slot -- lake build <Module>`, `python3 tools/mfg.py elaborate <file>`, and `fix` and `preflight` before reporting.

## When you're done

`lake build` of each module you created or changed, together with `check_axioms`, must pass (for example `with-slot -- lake build PDEBase.Control.MatherMeasures check_axioms`), then `lake exe check_axioms` on the module and `python3 tools/mfg.py preflight`. Don't run `python3 tools/mfg.py check`.

`REPORT.md` has the written route, which targets you proved and which you did not (and exactly where each stopped), what Mathlib or the library already had, which definitions are new, the route you took in place of the book's at each step, any misprint, and what you're unsure of. Commit everything to `work/TRAN-CLOSED-MEASURES`, or leave it uncommitted and say so if your sandbox blocks `.git`.
