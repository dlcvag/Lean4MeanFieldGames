# Independent fidelity audit (codex)

## Source premises recorded before reading the statement

Checked the local arXiv:1203.3173v1 PDF, `literature/papers/GomesMohrSouza2013/arXiv-1203.3173.pdf`, against bibliography key `gomesContinuousTimeFinite2013` (the bibliography describes the 2013 published article; numbering here is the preprint). Also checked `literature/books/GomesPimentelVoskanyan2016.pdf` against `GPV` (2016).

The finite-state source fixes a finite state space {1,...,d}, a positive horizon T, and a probability vector theta with nonnegative coordinates summing to one. Section 2.1, printed p.4, equation (1), uses row-origin rates beta_ij(t), nonnegative off the diagonal, with beta_ii = -sum_{j != i} beta_ij. For every state i, theta'_i = sum_j theta_j beta_ji, with theta(0)=theta_0 in the simplex. These are classical trajectories; the subsequent verification proof explicitly uses controls continuous in time. The source describes evolution in the simplex; it does not print separate mass, positivity, or weak-generator theorems. Section 2.4, printed p.5, defines Delta_i z with coordinates z_j-z_i and the generator sum_j beta_ij (phi_j-phi_i).

Section 5--5.1, printed p.27, equations (54)--(56): h(z,theta,i)=h_tilde(z,i)+f_i(theta), where f is the gradient of a convex potential F. For every classical solution of the coupled system (12), the total Hamiltonian sum_i theta_i h_tilde(Delta_i u,i)+F(theta) is preserved. Canonical equations are theta'=partial_u H and u'=-partial_theta H. The gradient relation and differentiability needed for these equations are essential; convexity is part of the source setup but not needed for chain-rule cancellation. No free constant or existential witness occurs in conservation: the value is exactly its initial value. GPV section 5.2, printed p.52, gives the general C1 canonical Hamiltonian cancellation; Proposition 5.5 following it concerns a continuous-state adjoint system and is not a finite-state theorem.


## Binder and hypothesis audit

Each nested quantifier is specified in its row; the conjuncts of every project-defined predicate used as a hypothesis are expanded below. `ruled` project-lemma rows invoke the explicit section 7 permission, not a claim that the source prints the generalized hypothesis.

| Binder or hypothesis | Classification |
|---|---|
| universe u_1 | typing |
| ι : Type u_1, the state index type | typing |
| [Fintype ι], finitely many states | standing |
| H₀ : state-indexed real function of a finite difference vector | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Q : state/difference-vector dependent real rate vector | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Φ : real potential on finite real vectors | ruled (plan.md section 7, Restricted statements and project lemmas) |
| F : finite-vector-valued coupling on finite real vectors | ruled (plan.md section 7, Restricted statements and project lemmas) |
| m₀ : initial real vector | ruled (plan.md section 14, The setting) |
| uT : terminal cost depending on the terminal vector | source |
| T : real horizon | source |
| u : real-time value-vector trajectory | source |
| m : real-time mass-vector trajectory | source |
| hSol : IsFiniteStateMFGSolution for H₀-F and Q | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.1 : m(0)=m₀ | source |
| hSol.2.1 : u(T)=uT(m(T)) | source |
| hSol.2.2.1 : every s ∈ [0,T], every i, u_i has derivative H₀(i,Delta_i u)-F_i(m) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hSol.2.2.2 : every s ∈ [0,T], every i, m_i has derivative sum_j m_j Q_j(Delta_j u)_i | source |
| hRow : every state j and every real vector p, sum_i Q_j(p)_i=0 | standing |
| t : real observation time | source |
| ht : t ∈ [0,T] | source |
| hGradH : every i, derivative of H₀ i at Delta_i u(t) within q_i=0 is minus Q_i dot the argument | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hGradΦ : derivative of Φ at m(t) within sum μ=sum m₀ is F(m(t)) dot the argument | ruled (plan.md section 7, Restricted statements and project lemmas) |

## Source against note; note against Lean

Verdict: PASS

The note's Statement and the live theorem in `lean/MFG/Potential/FiniteState.lean` match. The note expressly labels the tangent-space, rate-driven extension a project lemma and does not claim to reproduce the complete potential game setup of the source. It correctly locates the finite-state conservation assertion at preprint section 5.1, printed p.27, (55)--(56), rather than the stale section 7 references in the Lean docstrings. GPV section 6.7, Proposition 6.14, printed p.67, is also correctly contextual: its smooth torus PDE system (6.15) conserves integral(Hm-Φ(m)+epsilon Du dot Dm), not this finite-state sum. Its scalar increasing Φ and diffusion term are not premises of this project lemma.

Sign check: set Lean H₀=-h_tilde and Lean Φ=the source potential F, with Lean coupling F=the source gradient f. Then Lean u'=H₀-F is the source u'=-(h_tilde+f); Lean Q=-D H₀ is the source positive-gradient feedback convention. Lean energy sum m H₀-Φ is the negative of source (55), so its conservation is equivalent. This is a consistent simultaneous sign change, not an accidental reversal of only one equation.

Independent proof sketch in the generalized setting: define a_i=H₀(i,Delta_i u)-F_i(m)=u'_i and b_i=sum_j m_j Q_j(Delta_j u)_i=m'_i. Row sums yield sum_i b_i=0, hence m stays in the initial constant-mass affine hyperplane. Also (Delta_i u)_i=0 identically and its derivative is a_j-a_i. The within-space chain rules therefore give (H₀(i,Delta_i u))'=-sum_j Q_ij(a_j-a_i) and (Φ(m))'=sum_i F_i(m)b_i. The product rule gives E'=sum_i b_i a_i-sum_i m_i sum_j Q_ij(a_j-a_i)=0, by row sums and exchanging sums. No convexity, sign of Q, normalization, positive mass, or pre-assumed conservation is used. This proves the stated extension independently and explains its use for Hamiltonians defined in off-diagonal coordinates and potentials defined on a fixed-mass space.

## Bundles, junk values, and boundaries

`IsFiniteStateMFGSolution` contains precisely the four conjuncts listed in the table. It does not assert that m is a probability vector or that Q is a Markov rate matrix. These omitted properties are unnecessary for this algebraic energy invariant. `stateDiff` is the ordinary difference vector. The bodies and carriers characterize the explicitly stated ODE and differences, not existence, optimality or a stochastic equilibrium. They involve no quotient representatives, choice operators or fallback values. The terminal condition is a source boundary condition, even though it is not used in energy cancellation.

The linear derivative maps in hGradH and hGradΦ act by their displayed finite sums. A derivative within a hyperplane need not be unique in ambient normal directions, but the trajectories and their velocities lie in those hyperplanes. Thus the chain rule is independent of those undetermined directions. This is not `fderivWithin` evaluating to zero at a nondifferentiable function; actual `HasFDerivWithinAt` witnesses are required. In the singleton state case the mass hyperplane and difference space are points, and m is constant, so the resulting energy assertion remains correct. At T=0 within-time derivatives are degenerate, as the derivative note explicitly acknowledges; conservation still follows from the initial equality. At T>0 both endpoint derivatives are one-sided. No integral or division occurs.

For every finite type, take H₀=Q=Φ=F=0, u=0, uT=0, m(s)=m₀ arbitrary and T=1. These satisfy all assumptions without forcing the index type empty or the interval degenerate. Signed m₀ and rates with no positivity restriction do not spoil the cancellation. No unknown conservation constant is selected: the global result equals the initial energy with the very same u(0) and m₀. The pointwise result specifies the derivative exactly as zero.

The Gibbs entropy illustration in the derivative note and proposal F2 needs the usual interior qualification: at strictly positive coordinates, gradient log(m)+1 differs from log(m) by a normal vector and gives the same tangent derivative. At a simplex boundary point entropy is not generally differentiable along the whole mass hyperplane. The formal theorem does not claim otherwise: hGradΦ must still be supplied at the point. Thus the illustration does not let a boundary junk value discharge a hypothesis.

Only the spatial derivative hypotheses at the selected t are needed for this pointwise conclusion; unlike the global theorem they are not quantified over all times. The forward ODE and row-sum condition do hold throughout the interval, which ensures the trajectory maps into the hyperplane required for composition at t. The hypothesis ht implies 0≤T; no separate hT binder is missing. The target is a genuine `HasDerivWithinAt E 0 (Icc 0 T) t`, stronger than an equality involving the totalized derivative operator, and both ODEs are actually used in the chain-rule computation.

## Mechanical and scope checks

Ran `python3 tools/mfg.py coherence` without `--write`. It reported two global problems (out-of-date book and status editions), five unrelated paper/task status warnings, and 422 upstream declarations without notes. It emitted no warning specific to this statement and no zero-argument Prop warning for its closure. Inspection of the relevant definitions confirms that no fixed unproved proposition is hidden in a bundle. This is a source/statement audit, not a new compilation or kernel replay. No challenge was supplied or compared. No other system's comparison was read.

The note's claim that its definitions still live outside `Spec/` is stale: `lean/MFG/FiniteState/Basic.lean` re-exports `lean/MFG/Spec/FiniteState/Basic.lean` (the relocation is logged in `docs/SPEC_CHANGES.md`). This does not change the mathematical statement or create challenge-check evidence.

All quantities are finite-dimensional real vectors; none of the compact-support, L-infinity duality, vector-target completeness, or L1 weak-compactness traps is involved. There are no existential constants with hidden data dependence. The asserted quantity uses exactly the displayed data; arbitrary extensions of trajectories outside the time interval are irrelevant.
