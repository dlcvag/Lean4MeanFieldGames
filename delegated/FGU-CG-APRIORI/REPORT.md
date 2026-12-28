# FGU-CG-APRIORI report

Date: 2026-11-12
Branch: work/FGU-CG-APRIORI

## Result

The complete requested a priori estimate is proved in Congestion/Apriori.lean.
For fixed congestion data and potential V, one positive constant C₀ bounds
‖m‖_(L^β̄)^β̄ + ‖u‖_(W¹,γ̄)^γ̄ and the product norm ‖w‖ for every
nonnegative ε and every w in K satisfying the weak inequality on Kc.
The constant is chosen before ε and w. The construction uses only d, α, β,
the hierarchy constant determined by C, β, τ, and the dual-density norm of V.

The reciprocal sequence εₙ = 1/(n+1) has a common energy and norm bound.
Every such solution sequence is bounded in X, and the existing regularized
existence theorem yields a bounded sequence of those solutions.

All twelve public declarations in PROPOSAL.md are implemented: one constant
abbreviation and eleven theorems. Its six private analytic helper signatures
and the local probability-measure instance are also implemented.
All signatures agree with the proposal.

## Proof and congestion-specific points

1. The explicit hierarchy constant is positive and at least the original C.
2. The hierarchy lower bound passes to Hfin along max(m, δ), δ decreasing to zero.
   The weak-VI density tests establish the finite Hamiltonian limit at the
   chosen solution momentum, including on the zero-density set. The proof
   does not assume global finiteness of the congestion Hamiltonian.
3. The integrable energy identity and the full-flux Lagrangian lower bound give
   the lower mean estimate. J at zero density is retained: it is not replaced
   by zero. The density-weighted Hamiltonian uses its original value, as in
   the existing energy theorem.
4. The finite HJB bound gives the upper mean estimate and a pointwise gradient
   estimate. Hölder and the exponent identities give coordinate-gradient norms.
5. The two scalar mean inequalities bound density and absolute mean.
   Poincaré bounds the value norm by gradient and mean, and scalar absorption
   closes the gradient and Sobolev estimates.

No statement was weakened and no extra challenge hypothesis was added.
The bound also holds at ε = 0 if a weak solution is supplied; existence is used
only for the positive reciprocal parameters. No division by zero or
nonintegrable-integral convention is used.

## Reuse

From SimplePower, through spaceData hcong where appropriate:

- X, K, fixed representatives, exponent identities, their MemLp properties,
  cube/torus norm identities, and the density power integral identity.
- The value regularizer and its nonnegative self-pairing estimate.
- exists_density_mean_bound and exists_bound_of_rpow_le.
- value_norm_le_gradient_mean and sobolev_norm_le_gradient_mean.

The model's six private norm/Hölder helpers are restated locally using Mathlib;
they cannot be referenced as public APIs. The mean and gradient arguments
follow SimplePower/Apriori.lean with the congestion weak-VI consequences and
hierarchy bound substituted. No SimplePower file was changed.

The auxiliary spaceData.C = 1 is used only to index the existing spaces.
It is never used as a growth bound for the congestion Hamiltonian.

## Validation

- The required paper-package lake build passed (9112 jobs).
- The new module compiled with no tactic or unused-simp warnings. It has the
  same Mathlib module-system advisory as the surrounding files.
- All nineteen proposed declaration signatures were compared with the source.
- The setup check python3 tools/mfg.py doctor passed.
- Every Lean line is at most 100 columns; the file is below 1000 lines.
- An independent read-only review found no mathematical fidelity issue.
- The required repository-wide python3 tools/mfg.py check passed (exit 0):
  kernel replay checked 3701 declarations in 147 modules; the axiom check
  passed for all 3701 declarations; all 55 challenge comparisons passed;
  coherence checked 246 notes with zero problems; both book PDFs were generated.
  Its nonblocking notice lists 184 upstream declarations still awaiting notes;
  no note work was undertaken in this packet.

## Remaining work and uncertainty

No requested estimate or sequence result remains unproved. There is no known
mathematical obstruction or unresolved proof issue in this packet. No challenge,
Spec, existing proof module, note, review record, or dependency was changed.
The later vanishing-regularization existence step is outside this packet.

The package README's status paragraph is stale relative to SimplePower/Main.lean.
It was treated as contextual data and left unchanged. No repository content
was found directing work outside this task.

## Commit status

Left uncommitted because the sandbox blocks writes to .git. Staging the three
authorized files failed with: Unable to create .git/index.lock: Operation not
permitted. No commit was made and nothing was pushed.

Suggested commit subject: feat(fgu): prove congestion uniform estimates
Required trailer: Agent: codex
