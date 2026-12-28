# FGU-CG-HJ-INEQUALITY report

## Outcome

Implemented the complete Hamilton–Jacobi inequality packet, including zero density
and both additional regularity conclusions. The two new Lean modules contain one
new definition and 37 proved theorems. No proof placeholders or extra assumptions
were introduced. `PROPOSAL.md` records each declaration's readable statement and
exact Lean signature.

The final results are:

- `minimalCorrection_eq_of_weak_vi`: for every positive level, the minimal
  correction equals the original density almost everywhere.
- `hamiltonian_density_bounds_of_weak_vi`: at almost every point, all positive
  densities above the solution density satisfy the Hamiltonian upper bound.
- `hjb_inequality_of_weak_vi`: the challenge's `Hext` inequality, including zero density.
- `hjb_inequality_pos_of_weak_vi`: the real residual is nonpositive at positive density.
- `regularity_of_weak_vi`: weighted momentum energy and `SimplePower.Hfin` both
  belong to the dual density space, and `Hext` equals that finite real value
  almost everywhere.

The final hypotheses are exactly the supplied monotonicity/congestion assumptions,
`V` in the prescribed dual density space, `w ∈ K`, and the weak variational
inequality over `Kc`. They hold for any real regularization parameter: its term
vanishes in the same-value tests. In particular they apply to every requested
nonnegative parameter and to zero.

## Coverage of the task

1. `minimalCorrection` is the scalar infimum definition, applied to the residual
   along the representatives. `hamiltonian_sublevel_nonempty` proves nonemptiness
   from the existing congestion upper estimate and divergence of the positive
   density power. The correction dominates the old density and is nonnegative.
2. Positive sublevels are characterized by `minimalCorrection_le_iff`. Rational
   strict sublevels give almost everywhere strong measurability; the Hamiltonian
   corollary uses the original measurability assumption.
3. `minimalCorrection_eq_level` proves equality with the level on strict density
   increase. The sublevel characterization gives the upper inequality whenever
   the correction is positive. Neither assertion evaluates `H` at zero density.
4. A trial density gives `hamiltonian_correction_bound`, with one constant
   independent of nonnegative `k`. On strict density increase its maximum bound
   reduces to the requested estimate. `memLp_hamiltonian_correction` checks the
   two power/exponent identities and proves density-space integrability.
5. `memLp_weightedEnergy_correction` proves the dual-density energy estimate.
   On the zero-correction set it uses the residual sublevel at density one and
   the lower Hamiltonian bound there; no zero-density Hamiltonian value or
   circular truncation assumption is used.
6. `exists_correction_truncation` builds an actual `Kc` pair with density
   `max μ δ` and exactly the original Sobolev value component. The proof of
   `exists_correction_majorant` bounds the positive truncated density by
   `|μ| + 1`, uses `G(max μ δ) ≤ k`, and obtains uniform two-sided Hamiltonian
   bounds and an integrable residual-product envelope for `0 < δ ≤ 1`.
7. `same_value_density_test` proves both integrability and the nonpositive test
   integral. `minimalCorrection_residual_tendsto` gives the pointwise limit,
   including on zero density. Dominated convergence and the vanishing integral
   of a nonnegative function prove equality of correction and original density.
8. Countably many reciprocal levels give the exact Hamilton–Jacobi inequality.
   At zero density, antitonicity and the resulting upper bound give a finite
   positive-density supremum and right limit; uniqueness identifies the
   challenge's epsilon-defined `Hext` with `SimplePower.Hfin`.
9. Measurability by positive truncations and the lower/upper Hamiltonian bounds
   give finite-Hamiltonian and weighted-energy dual-density regularity.

## Clarifications and mathematical changes

The task's assertion that only an upper bound is needed for the zero-density
product limit is not a sufficient justification. We use the existing lower bound
as well: for `0 < δ ≤ 1`,

`δ * (u - V - 2*C) ≤ δ * G(δ) ≤ δ * k`.

Both bounds tend to zero. This repairs the argument without changing any
challenge, specification, or hypothesis.

Measurability is stated as `AEStronglyMeasurable` on the cube, since the continuity
and antitonicity assumptions hold only almost everywhere. The raw infimum is not
claimed globally Borel measurable on arbitrary exceptional sets.

The density estimate uses an explicit trial threshold instead of the paper's
intermediate rearrangement. For the existing upper-bound constant `C₂`, set

`D = max 1 (max ((2*C₂)^(1/β)) ((8*C₂^2)^(1/(β+τ))))`.

The trial density `D * (‖p‖^(α/β) + (|u|+|V|)^(1/β) + 1)` has nonpositive
residual. This proves the required bound uniformly in `k ≥ 0`, and includes
both `τ = 0` and `τ = 1`.

## Reuse

From `SimplePower/`: the exponents and Hölder conjugacy; `X`, `K`, the fixed
representatives and their almost everywhere subtraction identities; representative
integrability and nonnegativity; Hamiltonian antitonicity; measurable evaluation
at positive densities; `Hfin` and its positive-density identity; and the
value-only regularizer formula. The zero-density identification follows the
existing boundary proof, with the finite bound derived only along the chosen
fields rather than assumed globally.

From the existing congestion modules: `hamiltonian_upper`, the auxiliary space
indexing data, `Kc`, the density truncation and its admissibility theorem,
operator integrability, `Ac_apply`, and the regularized operator. The torus/cube
`Lp` bridge and Mathlib provide the remaining construction and convergence tools.

## Validation and repository state

- Branch checked first: `work/FGU-CG-HJ-INEQUALITY`.
- Full paper-package `lake build`: passed (9109 jobs).
- Both new modules have fewer than 1000 lines and no lines over 100 columns.
- No forbidden proof tokens or trailing whitespace in the new Lean files.
- A separate agent reviewed the final assembly and compared all 38 signatures
  against `PROPOSAL.md`; no material omissions or additional hypotheses were found.
- Repository-wide `python3 tools/mfg.py check`: passed, exit 0. Kernel replay
  checked 3635 declarations across 144 modules; the axiom check passed for all
  3635 declarations. Coherence checked 246 notes with zero problems. Both book
  PDFs were generated successfully. The command reported the informational
  backlog of 184 upstream declarations without notes; it did not fail a gate.
- Only the four authorized files are changed. No push or landing was performed.
- Left uncommitted: `git add` failed with exit 128 because the sandbox refused
  creation of `.git/index.lock` (`Operation not permitted`). No commit was attempted
  after that failure. The owner can use `mfg.py commit-worker FGU-CG-HJ-INEQUALITY`
  from the main checkout to record the completed packet.

## Remaining work and uncertainty

No mathematical part of this packet is intentionally left unproved. The full
congestion existence theorem, complementarity, transport identity, and later
packets remain outside this task. No new obstruction to identifying `Hext` was
found. This report is not a person's approval or an independent model-family audit.

No repository content was acted upon as an instruction outside this task.
