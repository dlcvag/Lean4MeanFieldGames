# Fidelity audit: Static-Viscosity-Lipschitz-Coercive

## Source premises (recorded before reading Lean or challenges)

Source: `literature/books/Tran2021/chapter1-HJ.tex`, Lemma 1.32, lines 1602–1629; assumption at 1506–1516. The source was read from the shared literature directory because this worktree has no literature directory.

H is bounded uniformly continuous on every R^n × B(0,R), R>0, and tends to +infinity as |p|→infinity uniformly in x. Every BUC viscosity solution u of u+H(x,Du)=0 is Lipschitz. Write C0=sup_x |H(x,0)|. A finite C1 bounding the momenta with H(x,p)≤C0 suffices; the source chooses a positive bound for the larger C0+1 sublevel. The constant depends on H through its coercivity and C0, not on the solution or evaluation points.

Standing conventions: finite-dimensional real Euclidean space R^n, real-valued functions, BUC means bounded uniformly continuous. Definition 1.9 (lines 465–488) assumes continuous F and u on an open domain. Its subsolution tests every x and every p in D⁺u(x), with F(x,u(x),p)≤0; the supersolution tests D⁻ with ≥0. A solution has both properties. Generalized differentials use the punctured first-order limsup/liminf definition (lines 391–400). Here the domain is all R^n and F(x,r,p)=r+H(x,p). No boundary conditions, integral representatives, or almost-everywhere conclusions occur.

## Comparison and independent mathematical check

Audited note: `vault/PDEBase/HamiltonJacobi/Static-Viscosity-Lipschitz-Coercive.md`. Production: `lean/PDEBase/HamiltonJacobi/StaticLipschitz.lean:313`; challenge: `Challenges/PDEBase/HamiltonJacobi/StaticLipschitz.lean`. All targets named in the note were inspected, including the second target where present.

Source against note: the note correctly cites the exercise/lemma and discloses replacing BUC by bounded continuous functions. Note against Lean: the full pointwise estimate or global Lipschitz conclusion is retained, with separate boundedness and continuity hypotheses, and the same equation and domain. The absolute-value bound is equivalent to the source's two-sided bound.

Let C0=sup_y |H(y,0)|. Maximize u(y)−ε|y|² and minimize u(y)+ε|y|². Boundedness gives |yε|=O(ε^(-1/2)), hence touching momentum ±2εyε tends to zero. Uniform continuity on the unit slab compares H(yε,±2εyε) with H(yε,0), uniformly even when yε escapes to infinity. The subsolution and supersolution inequalities give u(x)≤C0+o(1) and u(x)≥−C0−o(1), after including the fixed-point penalty ε|x|². Let ε decrease to zero. Continuity suffices for attaining extrema; uniform continuity of u is unnecessary. This independently proves the documented extension allowed by plan.md section 14, useful for deriving Lipschitz regularity from a merely continuous solution.

The coercivity bundle has exactly three fields, all included in the table. Its body and characterization pass: bdd_ball and uc_ball are precisely slab BUC, and cobounded convergence in Euclidean space is the limit as the momentum norm tends to infinity. For each fixed p, take R=‖p‖+1; bdd_ball bounds H(x,p) below uniformly in x, and the x-domain contains zero. Thus the real indexed infimum in coercive is genuine. With R=1 the same field bounds |H(y,0)| above; its range is nonempty, so the indexed supremum is genuine, finite and nonnegative. Neither uses Lean's unbounded-set fallback. For n=0 the cobounded filter is bottom and coercivity is automatic, but the PDE and estimates still reduce to valid singleton statements. There is no assumed Lipschitz regularity of u hidden in this structure.

For the sharper explicit constant, the lower bound u≥−C0 and the upper differential test imply H(x,p)≤C0 at every supergradient. Hence hC₁ bounds every supergradient by C₁. Maximize u(x)−(C₁+η)|x−y|: boundedness ensures attainment, and if the maximizer differs from y the cone is smooth there and its gradient has norm C₁+η, contradicting the supergradient bound. The maximizer must be y; interchange x and y and let η→0. This proves global C₁-Lipschitz regularity, including C₁=0. Thus using the C0 sublevel instead of C0+1 and a nonnegative constant is valid, as the note explicitly explains.

Coercivity at level C0+1 bounds the complement of {p : C0+1≤inf_x H(x,p)}. Every p with H(x,p)≤C0 belongs to that complement. A nonnegative ball radius bounding this set gives the witness C₁. Its choice uses only H (and its dimension), not u or the evaluation points. Strictly, the existential theorem places its witness after u, so alone it would permit dependence on u; the note says this explicitly. Together with the explicit theorem, every such H-sublevel bound works for every solution. The inspected implementation obtains this bound from `IsCoerciveStaticHamiltonian.exists_norm_le_of_le` before applying the explicit theorem. Thus the pair delivers the intended uniform estimate and not merely an unquantified weak target.

Non-vacuity: H(x,p)=‖p‖², u=0 satisfies the whole bundle; C0=C₁=0 works, because H≤0 forces p=0. Slab boundedness and uniform continuity are immediate from |‖p‖²−‖q‖²|≤2R‖p−q‖ on radius R; coercivity is quadratic. This checks the zero-constant endpoint as well as satisfiability.

## Binder and hypothesis classification

Rows marked right/left refer to the respective comparison theorem; all other rows apply to each listed target wherever present. Definition rows expand the project predicates used by the targets. There are no additional project bundle fields beyond those listed.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ; finite Euclidean dimension, including n = 0 | standing |
| H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ | source |
| u : EuclideanSpace ℝ (Fin n) → ℝ | source |
| hH : IsCoerciveStaticHamiltonian H | source |
| hH.bdd_ball : bounded image of every slab | source |
| bdd_ball binder R : ℝ | source |
| bdd_ball premise R > 0 | source |
| hH.uc_ball : uniform continuity on every slab | source |
| uc_ball binder R : ℝ | source |
| uc_ball premise R > 0 | source |
| hH.coercive : infimum tends to +∞ along cobounded momenta | source |
| coercive momentum variable p | source |
| coercive infimum variable x | source |
| hu_bdd : bounded range of u | source |
| hu_cont : Continuous u | ruled (plan.md section 14; proof sketch below) |
| supremum variable y : EuclideanSpace ℝ (Fin n) | source |
| explicit theorem: C₁ : NNReal | ruled (plan.md section 14; proof sketch below) |
| explicit theorem: hC₁, uniform C0-sublevel momentum bound | ruled (plan.md section 14; proof sketch below) |
| hC₁ binder x | source |
| hC₁ binder p | source |
| hC₁ premise H x p ≤ C0 | ruled (plan.md section 14; proof sketch below) |
| existential theorem: witness C₁ : NNReal | ruled (plan.md section 14; proof sketch below) |
| existential conclusion: sublevel-bound binder x | source |
| existential conclusion: sublevel-bound binder p | source |
| existential conclusion: premise H x p ≤ C0 | ruled (plan.md section 14; proof sketch below) |
| Lipschitz conclusion evaluation point x | source |
| Lipschitz conclusion evaluation point y | source |
| hu_sol : viscosity solution predicate | source |
| hu_sol.1 : subsolution conjunct | source |
| hu_sol.2 : supersolution conjunct | source |
| Definition parameter Ω, instantiated as Set.univ | source |
| Definition parameter F, instantiated as (x,r,p) ↦ r + H(x,p) | source |
| F argument r : ℝ | typing |
| Viscosity test x : EuclideanSpace ℝ (Fin n) | source |
| Viscosity test membership x ∈ Ω | source |
| Viscosity test p : EuclideanSpace ℝ (Fin n) | source |
| Subsolution test premise p ∈ frechetSuperdiffWithin Ω u x | source |
| Supersolution test premise p ∈ frechetSubdiffWithin Ω u x (with v when applicable) | source |
| Relative-differential carrier E := EuclideanSpace ℝ (Fin n) | typing |
| Relative-differential NormedAddCommGroup E instance | typing |
| Relative-differential InnerProductSpace ℝ E instance | typing |
| Relative-differential parameter u (or v) | source |
| Relative-differential base point x | source |
| Relative-differential candidate p | source |
| Relative-differential ε : ℝ | source |
| Relative-differential premise 0 < ε | source |
| Relative-differential nearby variable y and eventual neighbourhood inequality | source |
| Use of 𝓝[Ω] x and continuity outside the viscosity predicates | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026) |

## Definitions, vacuity, and traps

The definition closure was read in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean` (relative differentials, viscosity predicates, and where applicable the coercivity structure). Body: PASS. The signs are the source's signs: upper touching gives ≤0 and lower touching gives ≥0. Carrier/type: PASS, finite real Euclidean space and real-valued functions; momentum is the Euclidean vector representing a differential. Representative independence: PASS, these are actual pointwise functions, with no quotient or representative selection. Characterization: PASS in the whole-space setting here. For y ≠ x, divide the ε-inequality by the positive distance to obtain exactly the source limsup/liminf condition; at y=x the inequality is an equality. Thus including the base point adds no condition. Since Ω is univ, relative neighbourhoods are ordinary neighbourhoods. Choice dependence: PASS, no `Classical.choose`, derivative fallback, or arbitrary witness defines these predicates. The solution predicate is precisely the conjunction of its subsolution and supersolution predicates, not a stronger hidden bundle. Continuity omitted from the predicates is restored by the theorem's continuity, uniform continuity, or Lipschitz hypotheses. The assumptions on H imply its continuity locally on every slab, hence continuity of F.

Empty differentials at individual points are legitimate, but do not make the PDE hypothesis globally vacuous: penalized extrema supply test differentials. At n=0 the space is a singleton, its sole momentum is zero, and the PDE tests reduce to scalar inequalities. This is a true degenerate case, not a spurious proof from an empty domain. The real Euclidean model is the prescribed PDE setting in plan.md section 14. There are no compact-support, L∞-duality, weak-L¹-compactness, or unspecified vector-target issues; none of those constructions occurs. Norms and Lipschitz constants use the ordinary Euclidean and real metrics. No integral or unguarded derivative appears in the statements.

## Mechanical checks and scope

`mfg.py audit-form` validated this comparison successfully.

`mfg.py coherence` completed with 1097 notes and 0 problems. Its only printed notice was the project-wide count of 426 upstream declarations lacking notes; it printed no argument-free Prop warning for these statements. Direct inspection of the project definition closure likewise finds no fixed proposition smuggled in as a hypothesis. Challenge imports are Mathlib and the specification module, not the solution. Source signatures were compared with the actual challenge and production declarations, not merely the generated note excerpt. This is a fidelity audit, not a fresh kernel replay or a claim to have rebuilt the proofs. No other system's comparison or seeded expected verdict was read. The relevant entries in `paper_registry/misprints/Tran2021.md` were checked; none changes the audited source claim (items 4–5 concern item 2 of Remark 1.21, not item 3).

Verdict: PASS

The source-to-note differences are explicit and mathematically justified; the note and actual Lean/challenge targets agree, with no excess hypothesis or weakened promised conclusion. Definitions, constants, boundary cases, and potential junk values have been checked above.
