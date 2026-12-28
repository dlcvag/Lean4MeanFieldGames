# FGU-CG-HJ-EQUALITY report

Date: 2026-11-12
Branch: `work/FGU-CG-HJ-EQUALITY`

## Result

Implemented the complete Hamilton–Jacobi equality packet in
`examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Congestion/HJEquality.lean`.
The module contains one definition and 20 proved theorems, with no omitted proofs.
`PROPOSAL.md` records a readable statement and the exact signature for every declaration.

The main results are:

- `lowerCorrection_eq_of_weak_vi`: every decreasing correction at a strictly negative
  residual level equals the solution density almost everywhere.
- `integral_lowerCorrection_gap_eq_zero_of_weak_vi`: the correction gap is integrable
  and its integral is zero, hence in particular `k * ∫ (m - μ) ≤ 0`.
- `hjb_eq_pos_of_weak_vi`: the real Hamilton–Jacobi residual is zero almost everywhere
  where the density is positive.
- `strongSolution_hjb_of_weak_vi`: the representatives satisfy the challenge's exact
  `IsStrongSolution_HJB` predicate, including the extended-real inequality at zero density.
- `hjb_complementarity_of_weak_vi`: the density-weighted residual, explicitly set to zero
  off positive density, is integrable, zero almost everywhere, and has integral zero.

All final results use the packet's original weak variational inequality on `Kc` and
`w ∈ K`. No regularity or domain assumption was added. They hold for every real `ε`,
since unchanged-value density tests cancel the regularizer; this includes `ε ≥ 0`.

## Construction and zero-density treatment

`lowerCorrection` is the minimum of `m` and the infimum of the positive residual
sublevel at `-k`, with fallback `m` when that set is empty. The redundant condition
`0 ≤ a` for `0 < a` permits reuse of `minimalCorrection`; it does not change the set.
Its nonnegativity, upper bound by `m`, almost-everywhere measurability and density
integrability are proved. The sublevel lemmas give the nonpositive residual and the
signed-product inequality at positive correction density.

The weighted momentum energy has the dual density exponent even at correction zero.
The existing truncation construction gives admissible pairs with exactly the original
value function. A common integrable majorant controls every residual product for
`0 < δ ≤ 1`; the weighted-energy comparison in `truncation_mem_Kc` also controls the
truncated energy by that of the correction independently of `δ`.

At `μ = 0 < m`, the original Hamiltonian at zero is never used. Upper bounds at every
positive density above `μ` justify the finite extension `SimplePower.Hfin` and convergence
to it. The limiting product is at least `k * (m - μ)`; it need not be equal to it.
Dominated convergence and the nonpositive test integrals force the gap to vanish.
Countably many levels `k = 1 / (n + 1)` then give equality on positive density.
No task statement required mathematical correction; the proof preserves the packet's
warning about possible strict inequality at zero correction.

## Reuse

From `SimplePower/`, reused the general density antitonicity theorem, the finite
Hamiltonian definition, density Hölder conjugacy, `X` and `K` through `spaceData`,
and the density/value/gradient representatives and their measurability and integrability.
The existing cube-to-torus bridge supplies the corrected density class without changing
the Sobolev value component. The team read all SimplePower modules before completing
the proof; no simple-power growth conclusion was applied to the congestion Hamiltonian.

From `Congestion/`, reused `minimalCorrection` and its sublevel/threshold API,
sublevel nonemptiness, the existing Hamilton–Jacobi density bounds,
`memLp_weightedEnergy_of_density_bounds`, `memLp_Hfin_of_density_bounds`, finite-boundary
convergence, `truncation_mem_Kc`, and `same_value_density_test`.
Mathlib supplies the order, measurability, Hölder, dominated-convergence and integral-zero
lemmas. No dependency code was ported or modified.

## Validation

- Direct compilation of `HJEquality.lean`: passed.
- `lake build` in `examples/FerreiraGomesUcer2025`: passed (9110 jobs).
- `python3 tools/mfg.py check`: passed (exit 0).
  Kernel replay passed for 3,658 declarations in 145 modules; axiom checking passed
  for all 3,658 declarations; all 55 challenge checks passed; coherence checked
  246 notes with zero problems. Both book PDFs were generated successfully.
  The check also printed its informational backlog of 184 upstream declarations
  without notes; this was not a gate failure and no notes were changed.
- Read-only second review: all seven task items covered; no mathematical or fidelity
  blocker found; all 21 proposal signatures match the source exactly.
- The Lean file is below 1,000 lines, with no lines over 100 columns and no placeholders
  or forbidden proof mechanisms.

## Remaining work and delivery

No mathematical part of this packet remains unproved. The transport equation and the
full congestion existence theorem are outside this packet.
Final `git status --short` lists only the three permitted new files; no existing tracked
file was changed. No push or landing was attempted.
The changes are uncommitted. `git add` for the three permitted paths failed with
`Unable to create .../.git/index.lock: Operation not permitted`, confirming that the
sandbox blocks `.git`. No commit was created and nothing was pushed.
