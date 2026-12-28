# Fidelity audit: Static-Viscosity-Comparison-Lipschitz

## Source premises (recorded before reading Lean or challenges)

Source: `literature/books/Tran2021/chapter1-HJ.tex`, Remark 1.21 item 3, lines 999–1017. The source was read from the shared literature directory because this worktree has no literature directory.

For each R>0, H is bounded uniformly continuous on R^n × B(0,R). A Lipschitz viscosity solution u is available; compare every other BUC viscosity solution v to it. Step 2 bounds the doubled momentum independently of the penalization, enabling uniqueness. The remark prints uniqueness for solutions, not a separately stated one-sided sub/supersolution theorem. Its argument uses only the corresponding inequalities for comparison.

Standing conventions: finite-dimensional real Euclidean space R^n, real-valued functions, BUC means bounded uniformly continuous. Definition 1.9 (lines 465–488) assumes continuous F and u on an open domain. Its subsolution tests every x and every p in D⁺u(x), with F(x,u(x),p)≤0; the supersolution tests D⁻ with ≥0. A solution has both properties. Generalized differentials use the punctured first-order limsup/liminf definition (lines 391–400). Here the domain is all R^n and F(x,r,p)=r+H(x,p). No boundary conditions, integral representatives, or almost-everywhere conclusions occur.

## Comparison and independent mathematical check

Audited note: `vault/PDEBase/HamiltonJacobi/Static-Viscosity-Comparison-Lipschitz.md`. Production: `lean/PDEBase/HamiltonJacobi/StaticComparisonLipschitz.lean:64`; challenge: `Challenges/PDEBase/HamiltonJacobi/StaticComparisonLipschitz.lean`. All targets named in the note were inspected, including the second target where present.

The note accurately identifies Remark 1.21 item 3 and explicitly discloses its strengthening: H needs only uniform continuity on slabs, and the non-Lipschitz function only continuity in addition to boundedness. The comparison note additionally discloses replacing two solutions by the relevant one-sided inequalities. These changes preserve the source result and are justified below; they are not extra hypotheses. Boundedness of the Lipschitz solution matches the BUC setting of the section. The left and right comparison signatures place the Lipschitz hypothesis on the correct function. Uniqueness fixes u as the Lipschitz function and concludes equality of functions, not almost-everywhere equality.

For the stated extension, maximize Φε(x,y)=u(x)−v(y)−|x−y|²/ε²−ε(|x|²+|y|²). Boundedness and continuity give an attained maximum and ε(|xε|²+|yε|²)=O(1). With v L-Lipschitz, comparison with (xε,xε) gives |xε−yε|/ε² ≤ L+O(√ε) whenever the distance is nonzero; when it is zero the same bound is automatic. The two touching momenta therefore lie in a fixed ball, for example radius 2L+4, and their difference tends to zero, as does |xε−yε|. Uniform continuity of H on this slab makes the difference of Hamiltonian values tend to zero, contradicting a fixed positive gap. Only continuity of the other function and no bound on H itself is used. If u is Lipschitz instead, apply this argument to (−v,−u,−H(x,−p)); sub- and supersolutions exchange correctly. This proves the one-sided extension as well as the two comparisons needed for uniqueness. These are useful generalizations for the coercive Perron solution, within the same concrete PDE setting of plan.md section 14.

There is no output constant or witness: L is arbitrary input and the conclusion holds at every x. Internal radii may depend on L and penalization choices, but do not restrict x or the functions. Open balls cause no endpoint loss since every positive R is quantified and a larger radius can always be selected. The product sup metric is uniformly equivalent to the Euclidean product metric. Non-vacuity: H(x,p)=‖p‖, u=−1 and v=1, L=0 satisfy either comparison; H=0, u=v=0, L=0 satisfy uniqueness. Dropping the subsolution requirement allows u=1>v=0 for H=0, so comparison has substantive content. The conclusions deliver the full comparison and uniqueness promised.

## Binder and hypothesis classification

Rows marked right/left refer to the respective comparison theorem; all other rows apply to each listed target wherever present. Definition rows expand the project predicates used by the targets. There are no additional project bundle fields beyond those listed.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ; finite Euclidean dimension, including n = 0 | standing |
| H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ | source |
| u : EuclideanSpace ℝ (Fin n) → ℝ | source |
| v : EuclideanSpace ℝ (Fin n) → ℝ | source |
| L : NNReal (nonnegative Lipschitz constant) | source |
| hH_uc : uniform continuity on every positive-radius slab | ruled (plan.md section 14; proof sketch below) |
| hH_uc binder R : ℝ | source |
| hH_uc premise R > 0 | source |
| hu_bdd : bounded range of u | source |
| hv_bdd : bounded range of v | source |
| right: hu_cont : Continuous u | ruled (plan.md section 14; proof sketch below) |
| right: hv_lip : LipschitzWith L v | source |
| left: hu_lip : LipschitzWith L u | source |
| left: hv_cont : Continuous v | ruled (plan.md section 14; proof sketch below) |
| hu_sub : subsolution inequality (both comparison variants where applicable) | ruled (plan.md section 14; proof sketch below) |
| hv_sup : supersolution inequality (both comparison variants where applicable) | ruled (plan.md section 14; proof sketch below) |
| Conclusion x : EuclideanSpace ℝ (Fin n), universally quantified | source |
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
