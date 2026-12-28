# Effective-Hamiltonian-Lagrangian-Average — fidelity comparison (codex)

Source premises reconstructed before opening the note, its Lean, or its challenge:
`literature/books/Tran2021/chapter-periodic.tex:32,71-78,1023-1047` assumes continuous H on ℝⁿ×ℝⁿ, integer-periodicity in y, uniform coercivity as a chapter assumption, and convexity and pointwise superlinearity in momentum for every y. For every fixed p, Theorem 4.16 identifies H̄(p) with the large-time supremum of averages of p·γ′−L(γ,γ′). Its statement does not specify the path class or endpoint; the proof at line 1044 specifies γ(t)=y, and uses the zero-data shifted equation and convergence uniform in y from Theorem 4.12, lines 804-819. `chapter2-HJ.tex:750-759` supplies absolutely continuous finite-horizon paths with integrable velocity. Infinite positive actions may be discarded in an infimum, equivalently infinite negative rewards in the supremum, provided a finite competitor exists. Uniformity is over all spatial endpoints for each fixed p, not over p. No attainment or convergence rate is asserted.

Verdict: PASS

The note gives Theorem 4.16 in both value-function and supremum forms. Both match `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLagrangian.lean:402` and `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLagrangian.lean:478`, respectively, and their challenge counterparts. It explicitly resolves the source statement's missing path class and endpoint using its proof. Uniform convergence over Euclidean endpoints agrees with convergence on the torus, because translating a path by a lattice vector preserves velocity and action. Pointwise superlinearity is retained as a hypothesis; uniform superlinearity is derived rather than assumed.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `H : ℝⁿ → ℝⁿ → ℝ` | source |
| `hH : IsPeriodicCoerciveHamiltonian H` | standing |
| `hH.continuous`, joint continuity | standing |
| `hH.periodic`, lattice invariance in position | source |
| Integer vector `k` in periodicity | standing |
| Spatial point `y` in periodicity | source |
| Momentum `p` in periodicity | source |
| `hH.coercive`, uniform coercivity | standing |
| Universal level `M` in coercivity | standing |
| Existential radius `R` in coercivity | standing |
| Universal `y` in coercivity | standing |
| Universal `p` in coercivity | standing |
| Tail premise `R ≤ ‖p‖` in coercivity | standing |
| `hconv : ∀y, ConvexOn ℝ univ (H y)` | source |
| `y` in `hconv` | source |
| `hsup : ∀y, Superlinear (H y)` | source |
| `y` in `hsup` | source |
| Momentum variable in the growth limit | source |
| Fixed but arbitrary `p : ℝⁿ` | source |
| Limit parameter `t : ℝ`, tending to +∞ | source |
| Uniformly quantified endpoint `y : ℝⁿ` | source |
| `z` in the shifted Lagrangian | typing |
| `v` in the shifted Lagrangian | typing |
| Zero initial datum and its dummy input | source |
| `r : ℝ`, candidate average or action | typing |
| Existential `ω : ℝ → ℝⁿ` | source |
| `CauchyAdmissible` first conjunct: velocity interval-integrability | source |
| `CauchyAdmissible` second conjunct: Lagrangian interval-integrability | standing |
| Equality specifying each candidate `r` | typing |
| `s` in the reward integral | source |
| Dummy endpoint in constant limiting function | typing |
| Conjugate supremum momentum | source |
| `IsCellConstant`: real constant `c` tested by epsilon | source |
| `IsCellConstant`: existential corrector `v` | source |
| Corrector continuity | source |
| Corrector `IsPeriodic`, all integer shifts and all points | standing |
| Corrector `IsCellSolution H p c v` | source |
| `IsStaticViscositySolution`: subsolution conjunct, all points and all supergradients | source |
| `IsStaticViscositySolution`: supersolution conjunct, all points and all subgradients | source |

Repeated binders have the same classification in both statements. The action-integrability row is the ordinary finite-action convention justified below, not an extra restriction on H. All three fields of `hH` and both admissibility conjuncts are explicit here. The definition of the effective constant has no extra bundled hypothesis.

Source-to-note check: the chapter's continuity and uniform coercivity are documented standing assumptions. The printed Theorem 4.16 omits the endpoint, but line 1044 minimizes over γ(t)=y, and line 1038 explicitly has convergence uniform in y. Taking the supremum also over y yields the possible free-endpoint reading of the printed display. The note makes this distinction clear. The lifted path formulation implements the absolutely continuous reading chosen by `chapter2-HJ.tex:758`; the defective equivalence with a.e. differentiability is recorded in `paper_registry/Tran2021.toml`, finding `TRAN-DEF-2-22-AC`, and misprints row 33. No path is required to be periodic or to close up.

Proof and dependence check: for fixed p, reindexing the Legendre transform gives L_p=L−p·v. Compact-cell convexity yields uniform superlinearity, making the shifted value function a viscosity solution with zero data. Its strip continuity and boundedness follow from the zero-data lemma. The large-time comparison theorem then gives −u_p(y,t)/t→H̄(p) uniformly in y. The inspected proof at line 402 follows this route. For t>0 the two path classes for L and L_p agree, because p·ω is integrable whenever ω is. Negating and scaling the real infimum yields the supremum formula. For every ε>0 the time threshold may depend on H,p,n,ε but is independent of y. The Lean `TendstoUniformly` has exactly that order; it does not assert a rate or uniformity in p. The unique cell constant depends only on H and p, not on a corrector, endpoint or competitor.

Definition checks in the theorem's scope:

- Body: PASS. `lagrangianOfHamiltonian` is the conjugate in the second variable; its `innerSL` order is harmless for a real symmetric inner product. `path y t ω s=y+∫_t^s ω` gives the specified terminal point, `cauchyAction` adds zero initial cost, and `cauchyValue` takes the infimum over precisely the admissible velocities. The signs are L−p·v in the action and p·v−L in the reward.
- Carrier/type: PASS. Finite convex momentum sections are continuous, and superlinearity bounds the conjugate supremum above, so its `EReal.toReal` is finite. For each t>0 a zero-velocity competitor exists. Fenchel's inequality gives L(z,v)−p·v≥−H(z,p); continuity and periodicity bound H(·,p) above. Hence actions are bounded below and rewards above, uniformly in endpoints. All real infima and suprema are genuine.
- Representatives: PASS. Null-set modifications of ω preserve integrated paths and actions. Integer translations preserve L and the reward. Finite-horizon paths are AC lifts, so no arbitrary torus section is differentiated.
- Characterization: PASS. Every AC path with integrable velocity and finite action is recovered from its endpoint and velocity. Since L is continuous and bounded below uniformly by −max_z H(z,0), an AC competitor with nonintegrable action has extended action +∞ and reward −∞, and cannot improve either optimization; finite competitors exist. The formal finite-action class therefore gives the intended extremum. `IsCellConstant` asks for a continuous periodic solution of H(y,p+Dv)=c, using both viscosity inequalities. For coercive H these correctors are Lipschitz, matching Definition 4.4.
- Arbitrary choice/junk: PASS. `effectiveHamiltonian` in `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:74` uses `Classical.epsilon`, not a supplied limit or arbitrary number. `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485` proves existence and uniqueness of its predicate; lines 493 and 500 identify the epsilon value with that unique constant. This exact change of definition is logged in `docs/SPEC_CHANGES.md`, entry “11 December 2026: two new Spec modules for Chapter 4”. The choice is therefore immaterial. The cell predicates use Fréchet test inequalities, not `fderiv` at possibly nondifferentiable correctors. Divisions by t occur only eventually at positive times. No unguarded nonintegrable reward enters the supremum.

Vacuity and boundary checks: H(y,q)=½‖q‖² gives H̄(p)=½‖p‖² and, for every t>0, the optimal velocity is p. Then u_p(y,t)=−t‖p‖²/2 and both formulas give the correct limit with the correct sign. In dimension zero H is a single real number h, L=−h, and −u/t=h for t>0, so the added degenerate dimension is harmless. The two targets include the full supremum conclusion, and do not substitute only the PDE existence lemma. None of the compact-support, L∞-duality or L¹ weak-compactness traps is used.

Minor ancillary prose correction, not a failure of either Statement: Fidelity item 3 says the quadratic example has the stated supremum “for every t”. It must say “for every t>0”. At t=0 the formal average is 0, so with n=1 and p=1 it is 0 rather than 1/2. The note's actual Statements are limits as t→+∞ and its preceding equivalence already explicitly requires t>0. No theorem or hypothesis changes are needed. The bibliography key was checked in `bibliography/mfgv10_nn.bib:16365`, and source line labels agree with the local book.

Mechanical check and scope: `mfg.py coherence` was run without `--write`. It exited 1 solely with `docs/ledger.csv is out of date`, and also noted 371 upstream declarations without notes. It printed no statement-specific warning, including no zero-argument Prop warning, for these targets. This is not a claim that the whole-project coherence gate passed. The relevant specification bodies were inspected directly; no hidden fixed proposition was found. No ledger regeneration, build, audit recording, approval, or Git write was performed. This is a source/statement audit, not a fresh kernel replay. The final comparison form was checked with `mfg.py audit-form`.

A whitespace-normalized text comparison of the complete target signatures against their challenges found exact matches for every target of this note (seven target signatures across the five notes). This confirms textual agreement; it is not a new compiled challenge check.
