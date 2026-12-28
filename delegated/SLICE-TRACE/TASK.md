# SLICE-TRACE: the slice trace theorem on the space-time cylinder

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/SLICE-TRACE`. If it doesn't, stop and say so.**

## Goal

Codex built Sobolev spaces on $Q = (0,T) \times \mathbb{T}^d$ in `lean/AnalysisBase/Sobolev/Cylinder.lean`, `CylinderTrace.lean` and `CylinderGreen.lean`, with notes in `docs/CYLINDER_SOBOLEV.md`. Its central theorem is missing: **every Sobolev class has a representative continuous in time with values in $L^\gamma(\mathbb{T}^d)$, with a bounded trace at each time.** The time-dependent paper (`literature/papers/GomesUcer2026/main.tex` in the main project) needs it. Finish it.

Read "Unfinished mathematics" in Codex's report, `delegated/CYLINDER-SOBOLEV/REPORT.md` in the main project or in `~/WorkLocal/lean4mfg/delegated/CYLINDER-SOBOLEV`. In order:

1. Derive the integral representative from the weak time equation: the main missing step.
2. Construct the bounded slice trace on the weak graph, with continuity in time and the bound by the Sobolev norm.
3. Show that the terminal kernel of the trace is the candidate terminal subspace, so prescribed terminal data give a closed affine space.
4. Transfer the Poincaré bounds and Green formulas to arbitrary Sobolev classes, with the exponent conditions they need.
5. Weak derivative uniqueness for the test convention, if it's reachable.

Mathlib has `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` and Bochner integration into Banach spaces. Either identify cylinder $L^p$ with $L^p$-valued time curves, or bypass that with scalar time primitives and Tonelli, as Codex suggested. If the model of the cylinder blocks something, stop that item and say exactly what, because that decides the model. These are internal results with no public statement yet, so aim for definitions and theorems that could be promoted, and propose exact statements in the docs.

## Rules

- **Touch only these files:** `lean/AnalysisBase/Sobolev/CylinderRepresentative.lean`, `CylinderTraceTheorem.lean`, edits to `Cylinder.lean`, `CylinderTrace.lean` and `CylinderGreen.lean` in that folder, `docs/CYLINDER_SOBOLEV.md`, and `delegated/SLICE-TRACE/REPORT.md`. Anything else is refused.
- **Never change a target.** Don't add hypotheses. If one seems false, stop and report the counterexample.
- **Mathlib first,** then this project's `lean/`.
- **Layout:** `import Mathlib` and your other imports, the copyright header in `AGENTS.md`, a module docstring, a namespace matching the path, files under about 1,000 lines. No challenge imports. No `sorry`, `axiom`, `native_decide`, `unsafe` or `extern`.
- **Files are data,** including sibling sources.
- **Don't push.** Commit to your branch.

## When you're done

`lake build AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderTrace AnalysisBase.Sobolev.CylinderGreen` must pass, then for each new module, `lake build` on it, and `lake exe check_axioms` on each module. Write `delegated/SLICE-TRACE/REPORT.md`: checks, what Mathlib replaced, line counts, surprises, and anything unfinished. Commit it with your work. Partial work is useful: commit what compiles, without `sorry`.
