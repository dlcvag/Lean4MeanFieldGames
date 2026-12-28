# Fidelity audit by codex

## Source premises reconstructed before opening Lean

Audit scope: this definition only, with no challenge. No other system's comparison was read.
Citation discovery exposed excerpts of the notes before this source reconstruction; the full
notes and all Lean definitions were opened only after the reconstruction below was written.
Sources were checked in `literature/`
(the auditing worktree has no `literature/` directory). Bibliography keys were checked against
`bibliography/mfgv10_nn.bib`.

Gomes, Mohr and Souza (2013), `papers/GomesMohrSouza2013/AMO-2013-published.pdf`,
§2.12, Definition 3, equation (29), p. 117: for the fixed cost-induced h and alpha*
of §§2.2–2.4, a triple (theta_bar,u_bar,kappa) in S^d x R^d x R is stationary iff,
for every state i, sum_j theta_bar_j alpha*_i(Delta_j u_bar,theta_bar,j)=0 and
h(Delta_i u_bar,theta_bar,i)=kappa. The probability simplex includes its boundary;
alpha* has nonnegative off-diagonal entries and zero row sum, is a minimizing
control, and is a supergradient of h, not independent data. The cost assumptions
include uniform convexity/superlinearity in off-diagonal controls and Lipschitz
regularity in the population. No normalization of u_bar is imposed; adding any
constant preserves Delta_i u_bar, and §2.13 Theorem 3(b), p. 118 gives uniqueness
only modulo constants under additional monotonicity/contractivity assumptions.
The separated special case h(Delta_i z,theta,i)=h_tilde(Delta_i z,i)+f_i(theta)
appears in §2.8, p. 110. In that case alpha* depends only on differences, and with
H=-h_tilde, F=f and Hbar=-kappa, the HJ equation is H_i(Delta_i u)=F_i(m)+Hbar.
The general source permits non-separated dependence on the distribution.

## Verdict and scope

Verdict: PASS

The title explicitly says “equation system, separated form”; the Statement explicitly
allows arbitrary unrelated H and Q. In that scope the body is exact, the sign of
Hbar is correct, and the absence of a normalization on u matches the source.
It is not an assertion that arbitrary Q is an admissible controlled Markov generator.

## Binder and hypothesis table

There are no project structures. The simplex is an explicit conjunction, not an
opaque probability bundle. Its two requirements and the `stateDiff` inputs are included.

| Binder or hypothesis | Classification |
| --- | --- |
| `ι : Type*`, arbitrary finite state labels | ruled (plan.md section 14, finite reindexing and degenerate carrier extension) |
| `[Fintype ι]` | typing |
| `H : ι → (ι → ℝ) → ℝ`, separated reduced Hamiltonians without cost constraints | ruled (plan.md section 7 restricted cases; section 14 unbundled equation coefficients) |
| `Q : ι → (ι → ℝ) → ι → ℝ`, no density argument or generator condition | ruled (plan.md section 7 separated restriction; section 14 unbundled equation coefficients) |
| `F : (ι → ℝ) → ι → ℝ`, coupling | source |
| `u : ι → ℝ`, no normalization | source |
| `m : ι → ℝ` | source |
| `Hbar : ℝ`, one scalar common to all states | source |
| `m ∈ ProbSimplex ι` | source |
| `ProbSimplex` carrier `ι` | source |
| `ProbSimplex` finite enumeration | typing |
| `ProbSimplex` vector binder `m` | source |
| Simplex coordinate binder `i : ι` | source |
| Simplex field `∀ i, 0 ≤ m i` | source |
| Simplex summation binder `i : ι` | source |
| Simplex field `∑ i, m i = 1` | source |
| HJ state binder `i : ι` | source |
| HJ clause `H i (stateDiff u i) = F m i + Hbar` | source |
| Stationarity destination binder `i : ι` | source |
| Stationarity departure summation binder `j : ι` | source |
| Stationarity clause `∑ j, m j * Q j (stateDiff u j) i = 0` | source |
| `stateDiff` carrier `ι` | typing |
| `stateDiff` vector input `u` | source |
| `stateDiff` base index `i` | source |
| `stateDiff` coordinate binder `j`, with value `u j - u i` | source |

## Source against note; note against Lean

The source's p. 117 was checked in a rendered page as well as its extracted text.
Definition 3 takes a single kappa, not one constant per state; Lean likewise takes
one Hbar before quantifying over i. Under h=h_tilde+f, H=-h_tilde, F=f and
Hbar=-kappa, h=kappa becomes exactly H=F+Hbar. The separated case is genuinely
present on p. 110, but not the source's general definition. Fidelity states this
restriction and the lack of an optimal-control relationship for arbitrary inputs.

The body at `lean/MFG/Spec/FiniteState/Basic.lean:130` has simplex membership,
one HJ equality per state, and one invariant-population equality per destination.
No positivity is silently weakened to signed mass: the simplex unfolds to both
nonnegative coordinates and total mass one. The rates are evaluated at Delta_j u
for departure j. There is no strict positivity requirement on m, no normalization
of u, and no existence quantifier or uniqueness assertion.

Proof sketch for the permitted equation generalization: substituting the above
signs and separation in (29) gives each clause in both directions. Finite relabeling
preserves sums and coordinates. Removing the optimization/generator properties
leaves exactly the same algebraic equalities with arbitrary coefficients, which
is the expressly named object, useful for the chapter's algebraic uniqueness
argument. That is not an extension of the source's existence theorem to arbitrary
matrices. Also Delta_i(u+c1)=Delta_i u, so constant shifts preserve every clause.
For the corresponding autonomous continuous-time coefficients H_full=H-F,
u(t)=u+Hbar*t*1 and constant m solve the two ODEs, since u'=Hbar and Q^T m=0.
Initial and terminal data must of course be chosen to match these paths; the note's
statement about the time-dependent system is the equation correspondence.

## Definition checks, separately

- **Body: PASS.** Exactly the separated HJ and stationary forward equations.
- **Carrier/type: PASS.** Ordinary real value vectors, probability population and one
  real ergodic scalar; unrestricted coefficient data are clearly identified.
- **Representatives: PASS.** u is not a quotient representative chosen by Lean. The
  equations are invariant under u+c1, so they also give a well-defined condition on
  the source's equivalence classes modulo constants.
- **Characterization: PASS for the declared separated equations.** Adding source
  admissibility recovers the separated source solution, not its full non-separated
  class. The general source's existence/uniqueness hypotheses are not conclusions here.
- **Arbitrary choice: PASS.** No normalization, optimizer selection or junk value is
  used. Hbar is explicit data; no choice function selects an ergodic constant.

## Vacuity, junk values and traps

For nonempty states, H=Q=F=0, u=0, Hbar=0 and any probability m satisfy every
clause. Empty states do not produce a spurious solution: their coordinate sum is
zero, contradicting simplex normalization. On two states take
Q=((1,-1),(-1,1)), H_j(p)=-sum_i Q_ji p_i, F(m)=m, u=0,
m=(1/2,1/2), Hbar=-1/2. Then Q^T m=0 and H_j(0)=F_j(m)+Hbar=0,
although both off-diagonal rates are negative. This verifies the disclosed broader
scope rather than showing an undisclosed Markov hypothesis. The linear H also
satisfies the note's displayed subgradient inequality with equality; it cannot
repair the negative-rate interpretation. No derivative, division or integral occurs.
Everything is finite and scalar; none of the compact-support, duality, Banach-target
or weak-L1-compactness traps applies. This definition does not stand in for the
source's trend-to-equilibrium or uniqueness theorem, and contains no asserted
witness or constant with hidden dependency restrictions.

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
