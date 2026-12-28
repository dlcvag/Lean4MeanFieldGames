# Fidelity audit by codex

## Source premises reconstructed before opening Lean

Audit scope: this definition only, with no challenge. No other system's comparison was read.
Citation discovery exposed excerpts of the notes before this source reconstruction; the full
notes and all Lean definitions were opened only after the reconstruction below was written.
Sources were checked in `literature/`
(the auditing worktree has no `literature/` directory). Bibliography keys were checked against
`bibliography/mfgv10_nn.bib`.

Gomes, Mohr and Souza (2013), `papers/GomesMohrSouza2013/AMO-2013-published.pdf`,
§§2–2.6, printed pp. 102–108, especially (4)–(7), (12)–(13): fix a finite state set
{1,...,d}, T > 0, initial distribution theta0 in S^d, running cost c(i,theta,alpha),
and terminal cost psi(i,theta). S^d consists of nonnegative coordinates summing to one.
The cost ignores alpha_i, is uniformly convex and superlinear in the other rates, and
has the stated differentiability and uniform Lipschitz dependence on theta; psi is
Lipschitz in theta. Minimize c + alpha dot Delta_i u over nonnegative off-diagonal
rates to define h and alpha*. Set the diagonal rate to minus the sum of the others.
Thus alpha* is a Markov generator row and a supergradient of the minimized, concave h;
it is not an independently prescribed field. For every state i and time in [0,T], the
classical paths satisfy theta'_i = sum_j theta_j alpha*_i(Delta_j u,theta,j) and
-u'_i = h(Delta_i u,theta,i), with theta(0)=theta0 and u_i(T)=psi(i,theta(T)).
The source's Lipschitz vector field gives classical differentiable paths and continuous
endpoint values. Differences are Delta_i u(j)=u_j-u_i. No monotonicity assumption is
needed merely to define a solution; the later assumptions are used for uniqueness.

## Verdict and scope

Verdict: PASS

This passes as the **equation system on unrestricted data** named in the title and
Statement, not as an unconditional characterization of the admissible games in the
2013 paper. The missing probability, generator, cost-minimization and positive-horizon
conditions are explicitly disclosed. There is no existence or uniqueness theorem here.
The signs and the direction of transport match the source under H=-h and Q=alpha*.

## Binder and hypothesis table

The classifications distinguish the source equation from the broader carrier of the
project's equation predicate. The generalizations use plan.md section 14 (concrete equations
with clearly stated assumptions); their mathematical check is given below. There is no
project-defined structure argument. In particular, no Markov or probability bundle is
silently assumed. `stateDiff` is the only project-defined helper in this body's closure.

| Binder or hypothesis | Classification |
| --- | --- |
| `ι : Type*`, finite state labels, including degenerate cardinalities | ruled (plan.md section 14, finite reindexing and explicit equation-system extension) |
| `[Fintype ι]`, finite enumeration for sums | typing |
| `H : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ℝ`, unrestricted time-dependent Hamiltonian | ruled (plan.md section 14, concrete equation generalization checked below) |
| `Q : ℝ → ι → (ι → ℝ) → (ι → ℝ) → ι → ℝ`, unrestricted supplied rates | ruled (plan.md section 14, concrete equation generalization checked below) |
| `m₀ : ι → ℝ`, unrestricted initial vector | ruled (plan.md section 14, explicitly unbundled population condition) |
| `uT : (ι → ℝ) → ι → ℝ`, terminal cost extended off the simplex | ruled (plan.md section 14, explicit extension of the source's terminal data) |
| `T : ℝ`, including zero and negative horizons | ruled (plan.md section 14, explicitly totalized equation-system domain) |
| `u : ℝ → ι → ℝ`, value path extended outside the interval | ruled (plan.md section 14, interval restriction check below) |
| `m : ℝ → ι → ℝ`, arbitrary vector path extended outside the interval | ruled (plan.md section 14, explicitly unbundled population condition) |
| `m 0 = m₀` | source |
| `u T = uT (m T)` | source |
| HJ time binder `t : ℝ` | source |
| HJ membership hypothesis `t ∈ Icc 0 T` | source |
| HJ state binder `i : ι` | source |
| HJ clause `HasDerivWithinAt (fun s => u s i) (H t i (stateDiff (u t) i) (m t)) (Icc 0 T) t` | source |
| HJ lambda binder `s : ℝ` | typing |
| Forward time binder `t : ℝ` | source |
| Forward membership hypothesis `t ∈ Icc 0 T` | source |
| Forward state binder `i : ι` | source |
| Forward summation binder `j : ι` | source |
| Forward clause `HasDerivWithinAt (fun s => m s i) (∑ j, m t j * Q t j (stateDiff (u t) j) (m t) i) (Icc 0 T) t` | source |
| Forward lambda binder `s : ℝ` | typing |
| `stateDiff` helper carrier `ι` | typing |
| `stateDiff` helper input vector `u : ι → ℝ` | source |
| `stateDiff` helper base index `i : ι` | source |
| `stateDiff` helper output index `j : ι`, returning `u j - u i` | source |

## Source against note; note against Lean

The source pages were read directly, including a rendered check of p. 108. The note
correctly distinguishes them from GPV's continuum PDEs. Its source equations, terminal
population dependence and sign conversion are correct. The Lean body in
`lean/MFG/Spec/FiniteState/Basic.lean:110` has precisely the two endpoint equalities
followed by the two universally quantified within-derivative clauses. In particular,
the forward rate is evaluated at the **departure state's** difference vector
`stateDiff (u t) j`, then takes destination coordinate `i`. Transposing these roles
would change the equation; that error is absent.

Independent generalization check: an arbitrary finite enumeration merely relabels
coordinates and finite sums. For T>0, restriction of the global functions to [0,T]
retains their endpoint values and within derivatives. Conversely any interval path
can be extended outside [0,T] without changing this predicate. Substituting H=-h
turns the HJ derivative into -u'=h; substituting Q=alpha* gives exactly the forward
ODE. Adding the source's admissibility and regularity assumptions therefore recovers
its solution equations, in both directions. Leaving coefficients and vectors arbitrary
still defines exactly the displayed ODE system: it makes no assertion that these data
come from optimal control. This algebraic use is concrete and identified: the chapter's
uniqueness arguments can carry the structural hypotheses separately. Time-dependent
coefficients require no change to this equivalence of equation syntax; they are not
claimed as a theorem printed in the autonomous source. Nonpositive T is an explicitly
disclosed degenerate extension, not a source existence claim.

## Definition checks, separately

- **Body: PASS.** The displayed ODE and endpoint clauses match Lean exactly.
- **Carrier/type: PASS for the stated equation system.** Real vector paths, signed
  initial data, arbitrary coefficients and arbitrary real T are explicitly allowed.
  They would be wrong for an unqualified admissible-game definition, which this title
  and Statement carefully avoid.
- **Representatives: PASS.** There are ordinary pointwise functions, no quotient or
  almost-everywhere representative. Outside-interval extensions do not affect the
  derivative clauses. For negative T the endpoint evaluations still matter.
- **Characterization: PASS within the declared scope.** Every solution of the displayed
  equations satisfies the predicate and conversely. Source-model admissibility must
  be added; the note states this rather than inferring it from the equations.
- **Arbitrary choice: PASS.** No optimizer is selected, no `Classical.choose` occurs
  in the project body, and the derivative is asserted with a specified value. No
  default numerical derivative is used.

## Vacuity, boundary cases, junk values and traps

For any nonempty state set, choose a probability vector m0, constant m=m0 and u=0,
and zero H, Q and terminal data. Every displayed clause is satisfied. These are
valid equation data; a literal source-compatible example with at least two states
instead uses the quadratic off-diagonal cost c_i(alpha)=sum_{j≠i} alpha_j²/2,
its actual minimized h and minimizer alpha*, and the same zero value path. At
Delta u=0 the minimizing rates and h vanish, so the same trajectories solve the
source equations. This last distinction matters: the note's globally zero H,Q
example need not be the cost-induced Hamiltonian/rates of the paper on all momenta.

At T<0 the time quantifiers are empty. At T=0 any derivative value works within the
singleton, since the derivative remainder is tested only at its base point. Both
facts are explicitly written in the Statement. For T>0 neither ODE can hold merely
because an undefined derivative defaults to zero. A singleton signed example
m=-1, Q=H=0 is accepted, and Q=1 with m(t)=exp(t) is also accepted and changes total
mass; these confirm the disclosed absence of probability/generator conditions.
The empty state type also makes all coordinate clauses vacuous; the finite carrier
is not claimed to enforce a nonempty probability distribution. No integral or division
occurs. The compact-support, L-infinity-duality, vector-Banach and L1-compactness traps
are inapplicable to these scalar finite ODE clauses. The target is a definition of
an equation system, not a substitute for an existence or uniqueness theorem. There
are no theorem witnesses or uniform constants whose dependencies could be hidden.

## Mechanical warnings and verification limits

Ran `python3 tools/mfg.py coherence` in this worktree, without `--write`.
It reported **no statement-specific warning for this target**, including no
argument-free Prop definition in its closure. Manual unfolding found no such
fixed claim either. The run exited 1 because `docs/ledger.csv` is out of date;
that is a repository-record failure, not a detected defect of this definition.
The five warnings were unrelated proved-but-open tasks for
FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth,
GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters.
It also reported 423 upstream declarations without notes. None of those messages
adds a hidden hypothesis to this target. The ledger and all other files were left
unchanged. No compilation, audit recording, approval or git write was performed;
the mathematical checks and examples above are source/code inspection and written
proof sketches, not claimed Lean-compiled witnesses.

## Comparison form check

Checked all six completed comparisons with the required absolute-path command:
`python3 'tools/mfg.py' audit-form`
followed by their six paths, from the auditing worktree. The checker requires the
words “section 7” or “section 14” rather than the section symbol in ruled rows;
the references were spelled out accordingly and the check was rerun.
