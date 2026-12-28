# Independent fidelity comparison (Codex)

## Source premises reconstructed before reading note or Lean

The source is Tran2021, `literature/books/Tran2021/`. Chapter 6 assumes a continuous periodic Hamiltonian, uniformly coercive in momentum and convex in momentum (chapter-convextorus.tex:19–25). The stronger displayed Tonelli condition at lines 630–635 is joint C² regularity and a positive uniform lower and upper momentum Hessian bound. Periodic functions are lifted from the unit torus to Euclidean space. The effective Hamiltonian is the cell eigenvalue, not an independently selectable function.

Corollary 6.21, `chapter-convextorus.tex:1166–1179`, uses the section's standing Tonelli assumptions (lines 921–946), bounded uniformly continuous Lipschitz initial data u₀, and the viscosity solutions u^ε and u of the oscillatory and effective Cauchy problems with that same initial data. Assume Hbar is C¹. For every |p|≤‖Du₀‖∞ there exist a periodic Lipschitz viscosity cell corrector v_p and a backward calibrated characteristic ξ, with |(ξ(s)−ξ(0))/s−D Hbar(p)|≤C/|s| for every s<0, using a SINGLE positive constant independent of p. Correctors and curves can depend on p. The conclusion supplies a positive error constant uniform in ε>0, x∈Rⁿ and t≥0, with u^ε(x,t)≤u(x,t)+Cε. It may depend on the Hamiltonian, initial Lipschitz bound and supplied uniform characteristic bound. The proof invokes Lemma 6.20 at differentiability points and extends by continuity; no differentiability of u everywhere is assumed.

## Binder and hypothesis inventory

The table includes witnesses and guards inside hchar and the expanded project predicates, not just the outer arguments.

| Binder or hypothesis | Classification |
|---|---|
| `n : Nat`, finite Euclidean spatial dimension | standing |
| `θ : R`, the Tonelli ellipticity constant | standing |
| `H : Rⁿ → Rⁿ → R` | standing |
| `hH : IsPeriodicCoerciveHamiltonian H` | standing |
| `hH.continuous`: joint continuity | standing |
| `hH.periodic`: every integer vector a and every y,q, H(y+a,q)=H(y,q) | standing |
| `hH.coercive`: every M, some R, every y,q with R≤‖q‖, M≤H(y,q) | standing |
| `hT : IsTonelliHamiltonian H θ` | standing |
| `hT.theta_pos`: θ>0 | standing |
| `hT.contDiff`: joint C² regularity | standing |
| `hT.hessian_lower`: every y,p,w, θ‖w‖²≤D²_pp H(y,p)[w,w] | standing |
| `hT.hessian_upper`: every y,p,w, D²_pp H(y,p)[w,w]≤θ⁻¹‖w‖² | standing |
| `hHbar`: Hbar is C¹ | source |
| `u₀ : Rⁿ → R` | standing |
| `hu₀b`: bounded range of u₀ | standing |
| `K : NNReal` | typing |
| `hu₀L`: u₀ is K-Lipschitz | standing |
| `hchar`: a uniform characteristic-rate bound exists | source |
| `hchar.C`: one real bound selected before p | source |
| `hchar.p`: every momentum | source |
| `hchar` guard ‖p‖≤K | source |
| `hchar.v`: existential corrector for each p | source |
| `hchar.x`: existential starting point for each p | source |
| `hchar.ξ`: existential curve for each p | source |
| `hchar` continuity of v | source |
| `hchar` periodicity of v, every integer translation and position | standing |
| `hchar` cell equation at p with eigenvalue Hbar(p) | source |
| `hchar` backward-characteristic predicate | source |
| backward curve C¹ on (−∞,0] | source |
| backward curve ξ(0)=x | source |
| backward curve: for every s<0 the momentum supremum defining L(ξ(s),ξ′(s)) is bounded above | standing |
| backward curve: every t₂<t₁≤0, interval integrability of the Lagrangian | standing |
| backward curve: every t₂<t₁≤0, calibrated action equality with level Hbar(p) | source |
| `hchar.s`: every s<0 and its centered rate inequality | source |
| `uE`: family of oscillatory solutions indexed by real ε | source |
| `u`: effective solution | source |
| `hsol`: every ε>0, oscillatory interior viscosity equation | standing |
| `hinit`: every ε>0 and every x, prescribed common initial value | standing |
| `hstrip`: every ε>0, bounded Lipschitz behavior on each finite strip | standing |
| `hu`: effective interior viscosity equation | standing |
| `hu_init`: every x, same initial value for u | standing |
| `hu_strip`: bounded Lipschitz behavior of u on each finite strip | standing |
| strip predicate: every T, existential finite M and L, every z in [0,T]×Rⁿ, absolute bound M | standing |
| strip predicate: every z′ in the same strip, Lipschitz inequality with L | standing |
| viscosity subsolution: every C¹ test φ, every t₀>0 and x₀, local maximum contact implies PDE≤0 | source |
| viscosity supersolution: every C¹ test φ, every t₀>0 and x₀, local minimum contact implies PDE≥0 | source |
| conclusion: existential real C′ | source |
| conclusion: every ε and guard ε>0 | source |
| conclusion: every t and guard t≥0 | source |
| conclusion: every spatial x | source |
| `IsCellSolution` subsolution: every y and every q in the Fréchet superdifferential satisfy H(y,p+q)≤c | source |
| `IsCellSolution` supersolution: every y and every q in the Fréchet subdifferential satisfy c≤H(y,p+q) | source |
| Fréchet differential tests: every δ>0 and all sufficiently close points, with the upper/lower first-order remainder inequality | source |
| `IsCellConstant`: witness c and a continuous periodic cell solution, inside the definition of Hbar | standing |

## Shared definitions and source checks

The citation key `tranHamiltonJacobiEquationsTheory2021` resolves in `bibliography/mfgv10_nn.bib:16365` to Hung Vinh Tran's 2021 AMS book. The cited TeX passages exist and say what the notes attribute to them. This audit uses Tran's sketch itself; it does not claim an independent verification of the external Mitake–Tran–Yu proof.

`IsPeriodicCoerciveHamiltonian` in `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43` has precisely three fields: joint continuity, integer periodicity in position, and uniform coercivity. No hidden solvability or rate hypothesis occurs. `IsPeriodic` in `lean/AnalysisBase/Spec/Domains/Torus.lean:27` is invariance under every integer lattice translation, not smoothness despite the linked note's filename.

`IsCellSolution` means the static viscosity equation on all Euclidean space, with Hamiltonian H(y,p+q)−c. Both inequalities are present. `StaticViscosity.lean` uses Fréchet upper/lower differentials relative to the domain; here the domain is `univ`, so these are exactly the differentials of Tran Definitions 1.7 and 1.9 (`chapter1-HJ.tex:392–405,475–486`). Continuity is explicitly supplied. Continuous periodic solutions are Lipschitz by coercivity: the superdifferential gradient bound gives a Lipschitz bound, as the source also observes in `chapter-periodic.tex:335`. Thus replacing an explicit Lipschitz assumption by these hypotheses loses no corrector regularity.

`effectiveHamiltonian` uses `Classical.epsilon (IsCellConstant H p)`. This is not an arbitrary effective equation: under hH, the constant exists uniquely (Tran Theorem 4.3 and Definition 4.4, `chapter-periodic.tex:249–259`). The corresponding project statements and their proofs are in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:474–504`, including `existsUnique_isCellConstant`, `isCellConstant_effectiveHamiltonian` and `effectiveHamiltonian_eq_of_isCellConstant`. The definition's body and real carrier are appropriate in this setting, its value is independent of the chosen witness, and it characterizes the cell eigenvalue rather than merely agreeing on selected examples. Torus functions are periodic lifts; integer translations do not change the cell equation or eigenvalue. No quotient representative is chosen by these definitions.

## Source against note, and note against Lean

The actual declaration is `Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean:43`; the solution module does not yet exist. The note accurately presents an open target. The statement is Corollary 6.21's full one-sided conclusion, not Lemma 6.20 with its differentiability-point restriction substituted for that corollary.

The standing Tonelli conditions match the source's displayed Hessian bounds, including the upper bound and θ>0. C² ensures that both derivatives in the Hessian are genuine. Bounded Lipschitz initial data are precisely BUC∩Lip here. The finite-strip condition supplies continuity up to t=0 and the usual uniqueness class, rather than an additional differentiability assumption on the solutions. A priori estimates in `chapter-convextorus.tex:989–995` bound space/time Lipschitz constants; bounded initial data and the time bound give boundedness on each finite strip.

Choosing any Lipschitz upper bound K is a harmless presentation of the source's least Lipschitz constant: a larger K strengthens the curve premise to a larger ball, and the source's own least constant is an allowed choice. This does not require characteristics for momenta outside the relevant ball in order to obtain the source case. All witnesses v,x,ξ come after p, whereas their rate bound C comes before p. No universal fixed corrector or curve is accidentally required.

The drift is centered at ξ(0), and on s<0 the denominator −s is exactly |s|. The oscillatory equation evaluates H at x/ε, with the spatial differential converted to a vector by inverse Riesz duality. The effective equation uses the actual cell eigenvalue. Both signs of the viscosity equation and the common initial datum are present. Time is the first coordinate consistently. The conclusion includes t=0, where the two initial values coincide; ε=0 is correctly excluded.

The conclusion's C′ may depend on H, n, θ, K, the supplied uniform characteristic bound, and the already fixed initial data. It is selected after the solutions, but those solutions are unique in the stated class; this does not enable dependence on ε, t or x. The corollary fixes u₀ and does not separately quantify a constant over all initial data, unlike the explicitly data-uniform Theorems 6.22 and 6.26. Thus this quantifier order retains the corollary's assertion. Its proof gives the stronger dependence on H, K and the uniform characteristic bound. The existential C and C′ need not be declared positive: enlarging either to max(C,1) preserves all inequalities and recovers the source convention.

## Definitions, vacuity and junk values

For `IsBackwardCharacteristic` (`lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean:60`), body: PASS, the action identity of Theorem 6.11 is imposed on every subinterval. Carrier: PASS, a Euclidean lift defined on real time with restrictions only to (−∞,0]. Representative independence: PASS, periodicity and centered differences remove integer-lift dependence. Characterization: PASS for calibrated backward curves, not just arbitrary solutions of a velocity ODE. Arbitrary-choice test: PASS under Tonelli and the explicit finiteness/integrability clauses.

In particular, `lagrangianOfHamiltonian` uses the extended-real conjugate followed by `toReal`. That operation could otherwise collapse infinity to zero. Here the momentum supremum is nonempty and bounded above at all negative times; the Tonelli lower quadratic bound also guarantees finiteness for every velocity. Its body and real carrier therefore represent the actual Legendre transform of `chapter2-HJ.tex:488–500`. The action is explicitly interval integrable. Adding the constant eigenvalue preserves interval integrability. `ContDiffOn` implies differentiability at all strictly negative times; the ambient derivative at 0 can depend on the arbitrary future extension, but its value at a single endpoint changes no Lebesgue integral. This is not a representative or junk-action defect.

For the viscosity predicates, body/carrier/characterization: PASS on the open time domain used here. A test's C¹ regularity guards its derivatives; global C¹ tests are equivalent to local ones by a smooth cutoff around the contact point. Relative and ambient extrema coincide on the open domain. Initial data and strip continuity are separate and are indeed supplied. For the strip predicate, body/carrier/characterization: PASS; all finite positive strips are checked, and empty negative strips impose nothing. The product maximum distance is equivalent to the Euclidean product norm, with no prescribed Lipschitz constant lost. None of these predicates chooses a representative or uses arbitrary choice.

For nonvacuity, take H(y,q)=‖q‖²/2, θ=1, u₀=0, K=0 and uE=u=0. Then Hbar=H, v=0 and ξ(s)=x+sp are genuine calibrated curves; their centered rate error is zero. At p=0 they are constant. All strips and both PDEs are satisfied and the estimate holds. More generally the same characteristics work for every momentum and every K. Allowing n=0 causes no false assertion: momentum space is a singleton, the common Cauchy equation is a scalar constant-slope ODE and the solutions coincide. This harmless degenerate Euclidean case needs no infinite-dimensional generalization.

There is no assumption of the desired PDE error estimate, no nullary fixed claim in a bundle and no circular definition of the effective Hamiltonian. `mfg.py coherence` returned `coherence: 1561 notes, 0 problems`; no target-specific mechanical warnings or nullary-Prop warnings occurred. The aggregate upstream-note notice (367 declarations) does not flag a missing premise of this theorem. The known compact-support, L∞-duality, vector-space completeness and L¹ weak-compactness traps are not used.

## Independent proof check

At a differentiability point of u take p=D_x u, with ‖p‖≤K. Hopf–Lax gives a minimizing footpoint with velocity DHbar(p). Choose hchar's calibrated curve and translate its initial lift into the unit cube. At time −t/ε its rescaled endpoint differs from that footpoint by O(Cε), with an additional O(ε) shift from the initial lift. Test the oscillatory optimal-control formula with this curve. Calibration replaces its action by the p-displacement and corrector difference. Coercivity bounds the oscillation of every corrector uniformly for p in the K-ball; Lipschitz bounds absorb the endpoint shift. This gives C′ε independent of positive t, ε and x. Continuity extends the bound from differentiability points to all t>0; the initial condition handles t=0. This is precisely the α=1 argument in Lemma 6.20 followed by the corollary's approximation step.

Verdict: PASS

The source's standing assumptions, momentum-uniform characteristic rate, calibrated action, and everywhere one-sided O(ε) conclusion are preserved. No excess hypothesis or counterexample was found.

Validation: `mfg.py audit-form` is run on this comparison before delivery.
