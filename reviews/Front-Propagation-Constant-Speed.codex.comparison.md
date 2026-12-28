# Fidelity audit of constant-speed front propagation

**Premises reconstructed from the source.** In Tran, *Hamilton–Jacobi Equations*, Corollary 2.29 (`coro:Front`), fix Euclidean space of dimension n, an arbitrary real constant α > 0 and an arbitrary bounded, uniformly continuous real datum g on that entire space. The speed is a(x) = α everywhere. Equation C-Front prescribes u(x,0) = g(x) for every x and u_t + α|D_x u| = 0 for every positive time in the viscosity sense. For each x and t > 0 the unique solution equals the **minimum** of g over all y with |y − x| ≤ αt. The minimizing point can depend on g, α, x and t. Neither a Lipschitz bound on g nor smoothness of u is imposed. The preceding Theorem 2.28 treats variable continuous speed bounded above and away from zero and minimizes over admissible curves. The corollary itself specifies the constant-speed case (`literature/books/Tran2021/chapter2-HJ.tex:979–989,1017–1023,1036–1042`).

The book tests at interior points of any positive finite time interval with C¹ touching functions, with the subsolution inequality at an upper contact and the supersolution inequality at a lower contact. A solution satisfies both, including the initial equality. Its usual comparison class consists of bounded uniformly continuous functions on each finite time slab. For constant speed the Hamiltonian is spatially independent and α-Lipschitz in momentum. Comparison in each direction gives uniqueness on each slab, hence for all positive times (`literature/books/Tran2021/chapter1-HJ.tex:307–333,1031–1045,1088–1093,1216–1222`). The gradient in a viscosity test is the test gradient, as in the derivation at lines 287–303.

Verdict: PASS

The two targets together give the attained minimum, initial value, regularity, interior PDE and uniqueness for the entire class of competitors in Corollary 2.29. The bibliography key `tranHamiltonJacobiEquationsTheory2021` and `paper_registry/inventory/Tran2021.csv` identify the cited book and corollary. The note distinguishes the corollary from variable-speed Theorem 2.28.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`, Euclidean space dimension (both targets, including the harmless zero-dimensional instance below) | standing |
| `α : ℝ`, the constant speed (both) | source |
| `hα : 0 < α` (both) | source |
| `u₀ : ℝᵈ → ℝ`, the datum (both) | source |
| `hu₀_bdd`, absolute boundedness of the datum (both) | source |
| `M : ℝ` in `hu₀_bdd`, one finite bound for this datum | source |
| Each spatial `x` in `hu₀_bdd`, where the absolute bound holds | source |
| `hu₀_uc`, uniform continuity of the datum (both) | source |
| `u` in the first conclusion, the specified ball minimum | source |
| `q` in its defining lambda, the ordered time-space pair | typing |
| `t : ℝ` in attainment and uniqueness, the evaluation time | source |
| `0 ≤ t` in both conclusions, encompassing the positive-time formula and the initial condition | source |
| `x : ℝᵈ` in attainment and uniqueness | source |
| `y : ℝᵈ`, existential minimizer for this ball | source |
| `y ∈ Metric.closedBall x (α * t)`, admissibility of the minimizer | source |
| Every spatial `x` in the initial equality for the formula | source |
| `v` in uniqueness, an arbitrary other solution of this problem | source |
| `hv_bdd`, boundedness of the candidate on each slab | standing |
| `T : ℝ` in `hv_bdd`, arbitrary finite horizon | standing |
| `0 < T` in `hv_bdd` | standing |
| `hv_uc`, uniform continuity of the candidate on each slab | standing |
| `T : ℝ` in `hv_uc`, arbitrary finite horizon | standing |
| `0 < T` in `hv_uc` | standing |
| `hv_sol`, the candidate solves the interior PDE in the viscosity sense | source |
| `hv_init`, equality with the given datum at time zero | source |
| Every spatial `x` in `hv_init` | source |
| Time argument ignored by the Hamiltonian lambda in each target | typing |
| Spatial argument ignored by that lambda for constant speed | typing |
| Momentum argument `p` in that lambda, the spatial covector | source |
| Time set `I` of the viscosity predicates, here fixed to positive times | source |
| Hamiltonian argument `H` of those predicates, fixed to α times momentum norm | source |
| Function argument of those predicates, the formula or the competitor | source |
| Each real test function `φ` in both tests | standing |
| `ContDiff ℝ 1 φ`, a C¹ test near contact, equivalently global by cutoff | standing |
| Contact time `t₀` | standing |
| `t₀ ∈ I`, positive contact time | standing |
| Spatial contact point `x₀` | standing |
| Upper contact `IsLocalMaxOn` for subsolution | standing |
| Lower contact `IsLocalMinOn` for supersolution | standing |
| Dummy pair in each difference `fun p => u p - φ p` (or with v) | typing |

**Note against Lean.** The challenge statements at `Challenges/PDEBase/HamiltonJacobi/FrontPropagation.lean:33,52` have the same signature text as the two declarations at `lean/PDEBase/HamiltonJacobi/FrontPropagation.lean:204,443`. The JSON names both. The first target's five conjuncts are (1) attainment, (2) initial data, (3a) bounded image, (3b) uniform continuity and (4) viscosity solution of the note. The second target is item (5) pointwise on the whole closed half-cylinder. Quantifying over all finite closed slabs is equivalent to the book's half-open slabs for all horizons, since every [0,T] is contained in [0,T+1). The competitor's values at negative times do not enter even the touching tests. In dimension zero there is one spatial point, all relevant balls are that singleton, the spatial derivative has norm zero, and the solution is the constant-in-time datum, uniquely by scalar comparison for v_t = 0.

**Definitions and junk values.** The ball formula has the indicated real-valued carrier. Its body takes the real infimum of the image of the **closed** Euclidean ball, whose centre belongs to it for every nonnegative time. The ball is compact in finite dimension, and the continuous image is nonempty compact, so its infimum is a minimum. At time zero the image is a singleton. This characterizes the value even when many points minimize it. The functions take pointwise values with no representative to select. No `Classical.choose` selects a minimizing point in the definition. At negative times the real infimum of the empty image is Lean's arbitrary totalization at zero, exactly as the note discloses. Every assertion about the value is restricted to nonnegative times.

The only project predicates in the statement are the three definitions at `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean:56,75,92`. They have no project structure fields. Their carriers are predicates on an actual function, a time set and a Hamiltonian. Their bodies require upper and lower test inequalities with the indicated signs, and the solution predicate takes their conjunction. They depend on the function only on the stated time set. On that open set their relative extrema agree with ordinary local extrema (`docs/SPEC_CHANGES.md:484`). A constant shifts the contact height, and adding or subtracting the squared Euclidean distance in space and time makes a weak contact strict without changing the first derivative. This also has a formal strict-test equivalence at `lean/PDEBase/HamiltonJacobi/ViscosityStrictTest.lean:175`. A C¹ test defined only on the open cylinder agrees near an interior contact with a global C¹ test by multiplying by a smooth cutoff supported inside the cylinder. Thus the bodies characterize Tran's tests. They make no arbitrary choice of representatives or derivatives. `fderiv` is applied only to a C¹ test, evaluated on (1,0) for the time derivative and composed with spatial inclusion for the spatial differential. Its operator norm equals the usual Euclidean gradient norm by the Riesz identification. This is the reading of the test-gradient misprint in `paper_registry/misprints/Tran2021.md`, item 1. No integration or division occurs in either statement.

**Strength, witnesses and satisfiability.** Boundedness of the formula follows with the same bound as the datum. The stronger uniform continuity on all nonnegative times holds: the Hausdorff distance between the two balls for (t,x) and (s,z) is at most ‖x−z‖ + α abs(t−s), by translating the centres and radially projecting to the smaller ball. A modulus for the datum therefore controls the minima uniformly over all horizons. The competitor's bound and modulus may depend on T and v. The minimizer may depend on α, the datum, the evaluation point and time, with no unique or simultaneous selection asserted. For g ≡ c and α = 1, every ball attains c and the constant competitor satisfies the tests and every other hypothesis. For a nonconstant one-dimensional check with g(x) = min(1,abs(x)), the value is min(1,max(0,abs(x)−t)) for α = 1, including the leading edge at abs(x) = t. The second theorem gives the ball value for *every* competitor in the stated class. Its proof compares on a slab ending at t+1. All hypotheses have direct Euclidean PDE meanings. The restricted-support, scalar duality and weak L¹ compactness traps have no role, and the codomain of every test and solution is real.

The current Statement resolves the earlier negative-time objection in its opening sentence: it defines the mathematical infimum for t ≥ 0 and explicitly describes the totalized Lean extension. For example, at α = 1 and t = −1 the empty image has no real greatest lower bound, exactly outside that mathematical definition. The note now also gives the correct orientation of the front. Attainment gives u(t,x) ≤ c precisely when the closed ball meets the initial sublevel set. In the one-dimensional example above, the level 1/2 is at ±(t+1/2), so the sublevel interval expands.

**Mechanical findings.** With the current export, `mfg.py coherence` printed no fixed-proposition warning for either declaration. It did report that `book/PDEBase/HamiltonJacobi/Front-Propagation-Constant-Speed.tex` differs from its note. The generated fragment retains the earlier description of the infimum and omits the current domain clarification. This is a stale book fragment. The audited note and both challenge targets have the forward-time interpretation established above. The aggregate upstream-note count is project-wide.
