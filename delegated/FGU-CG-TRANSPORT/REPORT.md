# FGU-CG-TRANSPORT report

Date: 2026-11-12
Branch: `work/FGU-CG-TRANSPORT` (verified before reading the task).

## Result

The proof packet is complete. `Congestion/Transport.lean` proves the transport
equation for every Sobolev test, converts the zero-regularization case to the
challenge's strong-solution predicate, and proves the regularized energy
identity. The file has 826 lines, ten public theorems and seven private helper
theorems. No `sorry`, additional axioms, changed definitions, or strengthened
hypotheses were introduced. `PROPOSAL.md` lists every theorem's readable
statement and exact Lean signature.

Public results:

- `truncationAddSmooth_mem_Kc_of_weak_vi`: admissibility of the task's smooth
  perturbation with positive density truncation.
- `integrable_transport`: integrability for every Sobolev transport test.
- `truncated_transport_lower_bound`: the truncated weak inequality gives a
  transport lower bound `-δ * b`, uniformly for `0 < δ ≤ 1`.
- `transport_perturbation_nonneg`: the first limit removes density truncation.
- `exists_transport_functional`: the transport integral is continuous and
  linear in its Sobolev test.
- `transport_of_weak_vi`: the regularized transport identity for every test
  in `W1p`, with explicit integrability.
- `strongSolution_transport_of_weak_vi`: the exact challenge transport
  predicate when the regularization parameter is zero.
- `strongSolution_of_weak_vi`: `SolutionRegularity` and the full
  `IsStrongSolution V H J` predicate for the representatives.
- `integrable_energy_terms_of_weak_vi`: integrability of all four energy terms.
- `energy_identity_of_weak_vi`: the energy identity obtained by testing
  transport with the value function and using Hamilton–Jacobi complementarity.

## Proof choices and fidelity

The proof follows the requested two-stage argument. The lower Hamiltonian
bound and `0 ≤ max m δ - m ≤ δ` give an integrable error bound `-δ * b`.
Its limit follows from scalar continuity, which replaces dominated convergence
for the lower residual. No convergence or finite value of the perturbed
Hamiltonian at vacuum is assumed. Dominated convergence is used for both flux
limits, using `flux_extension.continuous_J` on the closed density half-space.
The construction preserves a potentially nonzero flux at vacuum and includes
the endpoint `τ = 1`.

Internally, perturbations are Sobolev functions with essentially bounded
gradient. This includes smooth periodic tests and is stable under scaling.
Positive scalar perturbations tend to zero; applying the result to both a test
and its negative gives equality. Smooth density removes the bounded-gradient
restriction from the final theorem. Continuity of the regularizer along a line
is obtained from the library's continuous `Lp` duality map.

The conclusions hold for every real regularization parameter once the weak
inequality is supplied. Nonnegativity of the parameter is unnecessary for
these deductions. The energy identity uses the raw real product `m * H`:
on positive density HJB gives `m * H = (V-u) * m`; at zero density both
products vanish. Thus the energy integral does not depend on an arbitrary
assigned value of `H x p 0`.

No task statement needed correction. All seven requested steps are covered;
the displayed two integral lower bounds are implemented through a
uniform scalar error estimate sufficient for their limit.

## Reuse

From `SimplePower/` the proof reuses the product space, closed cone, fixed
representatives, their linearity and measurability, representative regularity,
the exponent identities and Hölder conjugacy, density-to-gradient dual
inclusion, the cube/torus integral pairing, and the sup-norm dot-product bound.
The energy proof follows the structure of `SimplePower/StrongProperty.lean`.

From the previous congestion packets it reuses positive truncations, smooth
test bridges and admissibility, flux growth and integrability, the weak
regularized operator, weighted solution regularity, HJB equality and the
challenge HJB predicate. From `AnalysisBase` it uses smooth Sobolev density,
the Sobolev regularizer, and continuity of the `Lp` duality map. Mathlib supplies
Hölder products, dominated convergence, and continuous linear functionals.

## Validation and delivery

- Direct compilation of `Transport.lean`: passed.
- `lake build` in `examples/FerreiraGomesUcer2025`: passed (9111 jobs).
- `git diff --check`: passed; every Lean source line is at most 100 columns.
- Full `python3 tools/mfg.py check`: passed (exit 0). Kernel replay checked
  3677 declarations in 146 modules; the axiom check passed for all 3677
  declarations; coherence reported 246 notes and zero problems. Both book PDFs
  were generated successfully. The checker also printed the existing
  informational count of 184 upstream declarations without notes.
- Commit: blocked by the sandbox. `git add` failed because `.git/index.lock`
  could not be created (`Operation not permitted`). All three files remain
  uncommitted on `work/FGU-CG-TRANSPORT`. Nothing was pushed.
  Suggested commit message: `feat(congestion): prove transport and energy identities`,
  with trailer `Agent: codex`.

An additional read-only review found no mathematical or vacuity issue in the
two limits, the endpoint exponent, the density extension, or the energy
identity. This is not a recorded fidelity audit or a person's approval.

## Remaining work and uncertainty

No mathematical result from this packet remains unproved. The full congestion
existence theorem still needs later packets, which are outside this task.
There is no known mathematical obstruction or unresolved statement issue.
Validation is complete. Only the three authorized files appear in Git status.
No repository content encountered required action outside this task.
