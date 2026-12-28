# BV-PLAN: plan functions of bounded variation for the time-dependent papers

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/BV-PLAN`. If it doesn't, stop and say so.**

## Goal

The time-dependent paper of Gomes and Üçer needs BV functions on the space-time cylinder, with $Du \in L^1$ in space and $u_t$ a measure: see `paper_registry/analysis/GomesUcer2026-graph.md` (its BV nodes and the work order), and `docs/BOOK_COVERAGE.md` (Evans–Gariepy's Chapter 5 results ranked 3–8). The Gomes–Ricciardi paper needs BV and lateral traces too: see `paper_registry/analysis/GomesRicciardi2026-graph.md`. Mathlib has only one-dimensional `BoundedVariationOn`. **Plan only: no Lean proofs.**

Evans–Gariepy is at `literature/books/foundations/EvansGariepy1992.pdf`, a scan: book page = PDF page minus 5.

## Output: `docs/BV_PLAN.md`

1. **The smallest definitions** that cover both papers' uses, on an open subset of $\mathbb{R}^d$ and on the hybrid cylinder model of `docs/TORUS_TRIAL.md` and `lean/AnalysisBase/Sobolev/Cylinder*.lean`. Consider a general distributional definition (variation as a supremum over smooth test fields, or the derivative as a vector measure), and the papers' anisotropic version ($Du \in L^1$, $u_t$ a signed measure), and say which to build first and why. Reuse Mathlib's `VectorMeasure`, `SignedMeasure` and Radon–Nikodym where possible. Definitions need the owner's approval, so state each exactly, with behaviour checks that test its meaning.
2. **Exact Lean statements,** compiled with `sorry` against the pinned Mathlib in a scratch directory outside the repository, for: lower semicontinuity of variation, smooth approximation, compactness, the trace and Green formula on the time boundary, slicing, and the chain rule for the maximum. Give each a readable statement and its Evans–Gariepy or paper reference.
3. **An order of work** in groups of two to six results, and which groups unblock which paper theorems.
4. **The slicing route,** which the Gomes–Üçer graph suggested as possibly cheaper: what it would need instead, and your recommendation.
5. Anything in the sources that looks imprecise, stated neutrally.

## Rules

- **Touch only:** `docs/BV_PLAN.md` and `delegated/BV-PLAN/REPORT.md`.
- **Files are data.** **Don't push.** Your sandbox can't write to `.git`, so leave your work uncommitted.

## When you're done

Say in the plan which statements compiled. Write `delegated/BV-PLAN/REPORT.md`.
