# FGU-CG-OPERATOR report

Branch: `work/FGU-CG-OPERATOR` (verified before any other command).

## Implemented results

`PROPOSAL.md` gives readable statements and exact public Lean signatures.

- `Domain.lean` defines `Kc` once and proves strict density positivity,
  `Kc_subset_K`, `basePoint_mem_Kc`, `closure_Kc_subset_K`, density domination,
  and `convex_Kc`. It constructs explicit `truncation` and `truncationAddSmooth`
  elements of `X`, proves their density/value/gradient representative identities,
  and proves membership in `Kc` under exactly the requested weighted-energy
  proviso. The smooth test uses the challenge's `SmoothPeriodic` type.
- `Operator.lean` proves dual-space membership of the density coefficient,
  integrability of each of the three terms and their sum, and existence of the
  bounded linear functional. `Ac` is that functional on `Kc` and zero outside.
  `Ac_apply`, `Ac_of_not_mem`, `Ac_sub_base`, and `isMonotoneOperator_Ac` establish
  the formula, extension, integrable base-point identity, and monotonicity.
- `Regularized.lean` reuses the value-only Sobolev regularizer and defines
  `regularizedOperator = Ac + ε • valueRegularizer`. It proves monotonicity for
  `ε ≥ 0`, the density and product-energy lower bounds, coercivity for `ε > 0`,
  `exists_regularized_weak_vi`, and `exists_regularized_weak_vi_sequence` at
  `ε n = 1 / ((n : ℝ) + 1)`. The weak inequality is evaluated at the test pair
  `v`; the solution belongs to `K` through `closure Kc ⊆ K`.

## Reuse and interface choice

The existing `SimplePower` space API is indexed by a `HypothesisPowerGrowth`
bundle, even for facts depending only on its exponents. The transparent
`spaceData` adapter uses the auxiliary Hamiltonian `‖p‖ ^ α - m ^ β`, auxiliary
zero drift, and constant one to carry the congestion exponents. It makes no
power-growth assertion about the actual Hamiltonian and no regularity or
monotonicity assertion about the auxiliary model. This avoids adding assumptions
or changing existing modules.

The `X`, `K`, `densityRep`, `valueRep`, and `gradientRep` names are aliases to the
existing objects. The proofs reuse their measurability, Lp memberships,
linearity identities, base-point representatives, density-energy identities,
closedness of `K`, and reflexivity. Operator construction reuses
`SimplePower.cube_pairing_eq_integral` and Mathlib's continuous Lp pairings.
Truncation and smooth perturbation use the existing cube-to-torus and `ofSmooth`
bridges. The existing `valueRegularizer`, its monotonicity and energy bounds,
and `isCoerciveOperator_of_product_power_lower_bound` are reused directly.

Congestion-specific inputs are the existing `memLp_hamiltonian`, flux
integrability theorems, `flux_lagrangian_lower`, `hamiltonian_hierarchy`, and
`base_point_bounds`. Weak existence uses
`AnalysisBase.Monotone.exists_weak_vi`; no hemicontinuity is asserted or needed.

## Scope and remaining work

No task statement needed correction, no extra hypothesis was added, and no
result was omitted from the implementation. There are no proof holes or known
unresolved mathematical or interface issues. The
paper's full congestion existence theorem and the later limit/equation packet
remain outside this task. The current result does not assert that its weak VI
solution lies in `Kc`, or that `Kc` is closed.

Only the five permitted files are changed. No challenges, specifications, notes,
review records, dependency pins, or shared-store files were edited. No push or
landing was attempted. No repository content requesting an action outside this
task was acted on.

## Validation

- `python3 tools/mfg.py doctor`: passed.
- Direct Lean compilation of `Operator.lean`: passed, no warnings.
- Direct Lean compilation of `Regularized.lean`: passed, no warnings.
- Direct Lean compilation of `Domain.lean`: passed, no warnings.
- Each Lean file is under 1,000 lines and every line is at most 100 columns.
- `lake build` in `examples/FerreiraGomesUcer2025`: passed (9,107 jobs).
- `python3 tools/mfg.py check`: passed (exit 0). Kernel replay accepted
  3,585 declarations in 142 modules; the axiom scan accepted 3,585 declarations.
  Coherence checked 246 notes with zero problems, and both book PDFs built.
  The check reported 184 upstream declarations without notes as an informational
  message; it did not report a gate failure.
- Final scope and whitespace checks: passed; only the five permitted files differ.

## Commit

All work is left uncommitted on `work/FGU-CG-OPERATOR`, as permitted by the task.
`git add` failed with exit 128 because the sandbox refused creation of
`.git/index.lock` (`Operation not permitted`). No commit or push was made.

Suggested commit message when the owning process commits the packet:

```text
feat(congestion): prove operator and regularized weak inequality

Agent: codex
```
