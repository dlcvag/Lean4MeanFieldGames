# Independent fidelity audit (codex)

## Source premises recorded before reading the statement

Checked the local arXiv:1203.3173v1 PDF, `literature/papers/GomesMohrSouza2013/arXiv-1203.3173.pdf`, against bibliography key `gomesContinuousTimeFinite2013` (the bibliography describes the 2013 published article; numbering here is the preprint). Also checked `literature/books/GomesPimentelVoskanyan2016.pdf` against `GPV` (2016).

The finite-state source fixes a finite state space {1,...,d}, a positive horizon T, and a probability vector theta with nonnegative coordinates summing to one. Section 2.1, printed p.4, equation (1), uses row-origin rates beta_ij(t), nonnegative off the diagonal, with beta_ii = -sum_{j != i} beta_ij. For every state i, theta'_i = sum_j theta_j beta_ji, with theta(0)=theta_0 in the simplex. These are classical trajectories; the subsequent verification proof explicitly uses controls continuous in time. The source describes evolution in the simplex; it does not print separate mass, positivity, or weak-generator theorems. Section 2.4, printed p.5, defines Delta_i z with coordinates z_j-z_i and the generator sum_j beta_ij (phi_j-phi_i).

Sections 2.2--2.5, printed pp.4--8: for a fixed distribution path theta, running cost c(i,theta,alpha) is Lipschitz in theta, differentiable in alpha with uniformly theta-Lipschitz gradient, independent of alpha_i, uniformly convex and superlinear in the other coordinates. Terminal cost psi is Lipschitz in theta. The source h is the minimum of c+alpha dot Delta_i u over nonnegative off-diagonal controls. A classical solution of -u'_i=h(Delta_i u,theta,i), with u_i(T)=psi_i(theta(T)), is the value function for every state and starting time. Every continuous Markovian control has cost at least that value; the minimizing feedback attains equality. The diagonal feedback is fixed by row sum zero, not by nonnegative diagonal minimization. GPV section 1.1.1, Theorem 1.1 (printed p.11), instead treats continuous-state deterministic controls, a uniformly convex Lagrangian, bounded continuous terminal data and a C1 HJ solution, with supremum Hamiltonian sup(-p dot v-L); it is an analogue, not the finite-state theorem.


## Binder and hypothesis audit

Each nested quantifier is specified in its row; the conjuncts of every project-defined predicate used as a hypothesis are expanded below. `ruled` project-lemma rows invoke the explicit section 7 permission, not a claim that the source prints the generalized hypothesis.

| Binder or hypothesis | Classification |
|---|---|
| universe u_1 | typing |
| ι : Type u_1, the state index type | typing |
| [Fintype ι], finitely many states | standing |
| H : time/state/difference-vector real function | ruled (plan.md section 7, Restricted statements and project lemmas) |
| L : time/state/control-vector real function | ruled (plan.md section 7, Restricted statements and project lemmas) |
| α : real-time rate-matrix family | source |
| m₀ : initial real vector | ruled (plan.md section 14, The setting) |
| T : real horizon | source |
| u : real-time value-vector trajectory | source |
| m : real-time mass-vector trajectory | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hT : 0 ≤ T | ruled (plan.md section 14, The setting) |
| hu : for every t ∈ [0,T] and i, u_i has within derivative H(t,i,Delta_i u(t)) | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hm : IsKolmogorovSolution α m₀ T m | source |
| hm.1 : m(0)=m₀ | source |
| hm.2 : for every s in [0,T] and state i, derivative of m_i is sum_j m_j α_ji | source |
| hα : for every s in [0,T], IsMarkovRateMatrix (α s) | standing |
| hα.1 : for every pair i,j with i ≠ j, α_ij ≥ 0 (at each allowed time) | standing |
| hα.2 : for every row i, sum_j α_ij = 0 (at each allowed time) | standing |
| hFenchel_eq : every t ∈ [0,T], every i, H+L+sum_j α_ij Delta_i u_j = 0 along α | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hCostInt : the weighted running cost is IntervalIntegrable on 0..T | ruled (plan.md section 7, Restricted statements and project lemmas) |

## Source against note; note against Lean

Verdict: PASS

This passes as the deterministic project lemma specified in Statement and Fidelity, not as the full stochastic verification theorem. The source's h is a minimum; the Lean H uses the opposite sign: H=-h, so u'=H and H+L+α dot Delta u≥0 have the correct orientation. Fixed background-distribution dependence can be absorbed in the time argument. The note explicitly discloses the absence of a stochastic process and optimization over controls. The source's global convexity, superlinearity and regularity assumptions ensure an optimizer and well-defined Hamiltonian; this lemma instead assumes exactly the along-trajectory relation it needs. It neither constructs nor claims existence of an optimizer.

The live signature in `lean/MFG/FiniteState/Verification.lean` agrees with the note, including the closed interval and the explicit running-cost integrability hypothesis. `IsKolmogorovSolution` contains only initial equality and the forward coordinate ODE. `IsMarkovRateMatrix` has only the two displayed clauses. `stateDiff` is u_j-u_i. Their real-vector carriers and bodies are correct and do not hide optimality or the conclusion. There are no representative choices or arbitrary witnesses. The terminal payoff is exactly u(T); there is no independent terminal-cost binder requiring a missing terminal equality. The conserved pairing uses the given m₀, and the cost depends on precisely L, α, m, T and u(T).

For T>0 the derivative assumptions are genuine and yield the continuity used by the integral inequality. Running cost is explicitly interval integrable, so Lean's zero value for a nonintegrable integral cannot discharge the claim. For T=0 the within derivatives are nonunique but the cost integral is zero and initial equality proves the result directly. Empty-state sums are zero. A one-state witness is α=0, m=m₀=1, L=1, H=-1, u(s)=-s, T=1; both sides are zero, so the assumptions are not inconsistent. Constant zero data also work. No division or raw `deriv`/`fderiv` operator occurs.

Independent proof sketch: product differentiation gives P'=sum_i m_i(H_i+sum_j α_ij Delta_i u_j)=-C. Apply the fundamental-theorem inequality to P and -P, with the integrable bounds -C and C. The two inequalities give P(0)=integral C+P(T). No nonnegativity of m is needed, since one multiplies an equality. Thus signed initial data are intentional and mathematically valid.

Weak-target qualification: the sentence in Why it matters saying this “completes” verification must be read with the explicit limitation in Fidelity. Optimality among all controls additionally requires the lower-bound hypotheses for every competitor, a common terminal payoff, and nonnegative initial weights. Equality along one α alone does not imply optimality. For example, with two states, u=H=0, α=0, m₀=(1,0), and L_i(a)=a_other^2-2 a_other, all equality hypotheses hold and α has cost zero, but the symmetric unit-switching matrix has running cost -1 in both states and total cost -T. This is a counterexample to the unqualified explanatory optimality claim, not to the actual Statement (which Fidelity explicitly distinguishes from optimality). The PASS is for that displayed project-lemma statement only; the explanatory sentence should be qualified. It is not evidence that source Theorem 1 is fully formalized.

## Mechanical and scope checks

Ran `python3 tools/mfg.py coherence` without `--write`. It reported two global problems (out-of-date book and status editions), five unrelated paper/task status warnings, and 422 upstream declarations without notes. It emitted no warning specific to this statement and no zero-argument Prop warning for its closure. Inspection of the relevant definitions confirms that no fixed unproved proposition is hidden in a bundle. This is a source/statement audit, not a new compilation or kernel replay. No challenge was supplied or compared. No other system's comparison was read.

The note's claim that its definitions still live outside `Spec/` is stale: `lean/MFG/FiniteState/Basic.lean` re-exports `lean/MFG/Spec/FiniteState/Basic.lean` (the relocation is logged in `docs/SPEC_CHANGES.md`). This does not change the mathematical statement or create challenge-check evidence.

All quantities are finite-dimensional real vectors; none of the compact-support, L-infinity duality, vector-target completeness, or L1 weak-compactness traps is involved. There are no existential constants with hidden data dependence. The asserted quantity uses exactly the displayed data; arbitrary extensions of trajectories outside the time interval are irrelevant.
