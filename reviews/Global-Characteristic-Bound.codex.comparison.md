# Independent fidelity comparison (Codex)

## Source premises reconstructed before reading note or Lean

The source is Tran2021, `literature/books/Tran2021/`. Chapter 6 assumes a continuous periodic Hamiltonian, uniformly coercive in momentum and convex in momentum (chapter-convextorus.tex:19–25). The stronger displayed Tonelli condition at lines 630–635 is joint C² regularity and a positive uniform lower and upper momentum Hessian bound. Periodic functions are lifted from the unit torus to Euclidean space. The effective Hamiltonian is the cell eigenvalue, not an independently selectable function.

Appendix G, `appendix-2d-rate.tex:18–53,124–168`, imports Theorem 6.26's two-dimensional assumptions and positive homogeneity of degree k. Its smooth approximation has momentum smoothness off zero and strictly convex unit level curves. Lemma G.2 assumes k>1. For every p₀ in R² and every periodic Lipschitz viscosity corrector v₀ at p₀, there exists a global characteristic ξ₀ with bounded displacement from t D Hbar(p₀), for every real time. The positive bound is the SAME constant of G.1, selected independently of p₀, v₀ and time; the curve may depend on p₀ and v₀. The printed p in (Hedlund-p0) means p₀, as the proof makes explicit. At p₀=0 the source uses a constant curve; otherwise it rescales a unit-level curve and time.

## Binder and hypothesis inventory

Every row classifies a binder, hypothesis, or expanded bundle component. Conjunctive predicates are expanded as well as structures.

| Binder or hypothesis | Classification |
|---|---|
| `H : R² → R² → R` | source |
| `k : R` | source |
| `hH : IsPeriodicCoerciveHamiltonian H` | standing |
| `hH.continuous`: joint continuity | standing |
| `hH.periodic`: every integer vector a and every y,q, H(y+a,q)=H(y,q) | standing |
| `hH.coercive`: every real M, some real R, every y,q with R≤‖q‖, M≤H(y,q) | standing |
| `hconv`: every y, convexity of H(y,·) on the whole momentum space | standing |
| `hhom`: every λ≥0 and every y,q, H(y,λq)=λ^k H(y,q) | source |
| `hsmooth`: joint C² regularity off zero momentum | ruled (plan.md section 7, Restricted statements and project lemmas; the Statement explicitly names this smooth case and Fidelity explains the approximation) |
| `hstrict`: every y, strict convexity of the closed unit sublevel | source |
| `hk`: 1<k | source |
| existential real C before p₀ and v₀ | source |
| every p₀∈R², including zero | source |
| differentiability of Hbar at every p₀ | source |
| every corrector v₀:R²→R | source |
| `Continuous v` (respectively v₀) | source |
| `IsPeriodic v` (respectively v₀): every integer a and every y, v(y+a)=v(y) | standing |
| cell equation hypothesis at the indicated momentum and eigenvalue | source |
| existential global curve ξ (respectively ξ₀), depending on momentum and corrector | source |
| `IsGlobalCharacteristic.ContDiff`: the curve is C¹ on all R | source |
| `IsGlobalCharacteristic.Continuous`: t↦Dv(ξ(t)) is continuous | source |
| `IsGlobalCharacteristic`: for every real t, v is differentiable at ξ(t) | source |
| `IsGlobalCharacteristic`: for every real t, H(ξ(t),·) is differentiable at p+Dv(ξ(t)) | source |
| `IsGlobalCharacteristic`: for every real t, ξ′(t)=D_p H(ξ(t),p+Dv(ξ(t))) | source |
| every real t in the displacement conclusion, including zero and both signs | source |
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

The checked declaration is in the challenge, not an implemented solution module. Its note's generated signature and its Statement agree with the challenge. This is a statement audit, not a proof certification.

The appendix's approximation assumptions are exposed, rather than an unavailable Aubry–Mather theorem being hidden in a hypothesis. Joint C² regularity is a declared smooth-case restriction: the title/Statement names it and Fidelity explains it, so the restricted-statement ruling in plan.md section 7 applies. The source asks for smoothness in momentum off zero; the joint assumption is stronger in the position variable but is also satisfied in the source's printed Tonelli setting. Strict convexity of the closed sublevel is the precise convex-body interpretation of a strictly convex level curve; coercivity and homogeneity make this a compact body with nonempty interior.

The correction of the printed Tonelli hypothesis is disclosed in the note and `paper_registry/misprints/Tran2021.md`, row 51. It is supported internally by Appendix G's explicit off-origin approximation and discussion of degree one. It is not harmless to retain the printed hypothesis: a k-homogeneous Hessian scales as λ^(k−2), so a positive uniform lower and upper Hessian bound forces k=2. The audited statement follows the appendix's intended convex/coercive homogeneous setting, not a claim that the printed Tonelli condition holds for all k. Convexity, continuity, periodicity and coercivity are the chapter's standing assumptions.

The existential constant is chosen before momentum and before the corrector, and is therefore uniform over both and over all times. It can depend on H and its homogeneous degree. The curve can depend on the momentum and on the corrector. Although the formal constant need not be positive, replacing it by max(C,1) gives the source's positive constant. Differentiability of Hbar is a conclusion, not an extra assumption; it prevents the drift from using a zero fallback gradient.

## Definition, vacuity, junk-value and weakness checks

`IsGlobalCharacteristic` in `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean:84` is a C¹ real-time curve with a genuine gradient of v along it, continuous gradient along the curve, a genuine momentum gradient of H there, and the specified ODE. Body: PASS. Carrier: PASS (Euclidean lift of the torus orbit). Representative independence: PASS (periodicity and integer translations preserve the predicate and centered displacement). Characterization: PASS for the global-characteristic property used here; it does not pretend to characterize membership in the Mather set. Arbitrary choice: PASS (no chosen/default derivative is accepted). The added differentiability guard agrees with `docs/SPEC_CHANGES.md:1238` and the source's displayed classical ODE.

The absent Mather-set condition is a disclosed weakening of the orbit's provenance, not an assumption of the desired displacement estimate. The source constructs such an orbit and hence proves this existence consequence; the target retains the actual uniform deviation bound required downstream. It does not assert the bound for every global characteristic. No full homogenization theorem is being claimed by these lemma notes.

A concrete nonvacuity model is H(y,q)=‖q‖², k=2, Hbar(p)=‖p‖², v constant and ξ(t)=a+2tp. The global-characteristic fields all hold and the deviation is zero. H's unit sublevel is a strictly convex Euclidean ball. The cell solution class is nonempty under the general assumptions by cell existence. No integral or division is used in this conclusion. The only gradients in it and in the curve predicate have differentiability guards. The real power at λ=0 is unambiguous since k≥1, and states H(y,0)=0.

All hypotheses have their usual PDE meanings on R². There is no compact-support/domain-boundary ambiguity, no L∞ duality claim, no infinite-dimensional vector issue and no inference of weak compactness from L¹ boundedness. `mfg.py coherence` returned `coherence: 1561 notes, 0 problems`; it reported no nullary-Prop warning for these targets. Its separate aggregate notice about 367 upstream declarations without notes is not a warning about a hidden hypothesis of these statements.

The printed p instead of p₀ is corrected exactly as recorded in `paper_registry/misprints/Tran2021.md`, row 21, and confirmed by the source's rescaling calculation. The conclusion does not identify C with a separately named witness of G.1; the note discloses this. There is no lost mathematical uniformity: one can enlarge the two existential bounds to a common constant, while the proof itself uses G.1's constant.

At p₀≠0 take τ=Hbar(p₀)^(−1/k), normalize momentum and corrector by τ, and reparametrize the unit-level orbit by τ^(1−k). The drift rescales by the same factor, and the deviation constant does not change. At p₀=0, coercivity and homogeneity give H(y,q)>0 for nonzero q and Hbar(0)=0. The Lipschitz corrector then has Dv₀=0 almost everywhere and is constant, so a constant curve satisfies every field. Both H(y,·) and Hbar are differentiable at zero with derivative zero because their homogeneous growth is O(‖q‖^k), k>1. This is a genuine derivative, not Mathlib's junk zero. Excluding k=1 here is essential: H(y,q)=‖q‖ has no derivative at zero.

The audited target is `Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.lean:101`.

Verdict: PASS

The declared smooth-case scope, corrected source reading, quantifier order, derivative guards and uniform global deviation conclusion agree. No excess hypothesis or counterexample was found.

Validation: `mfg.py audit-form` is run on this comparison before delivery.
