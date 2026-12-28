# Fidelity audit: Static-Viscosity-Comparison

## Source premises (recorded before reading Lean or challenges)

Source: `literature/books/Tran2021/chapter1-HJ.tex`, Theorem 1.18, lines 810–831. The source was read from the shared literature directory because this worktree has no literature directory.

H: R^n × R^n → R; there exists C>0 such that for every x,y,p,q, |H(x,p)-H(y,p)| ≤ C(1+|p|)|x-y| and |H(x,p)-H(x,q)| ≤ C|p-q|. For every bounded uniformly continuous u,v, if u is a viscosity subsolution and v a supersolution of u+H(x,Du)=0 on all R^n, then for every x, u(x)≤v(x).

Standing conventions: finite-dimensional real Euclidean space R^n, real-valued functions, BUC means bounded uniformly continuous. Definition 1.9 (lines 465–488) assumes continuous F and u on an open domain. Its subsolution tests every x and every p in D⁺u(x), with F(x,u(x),p)≤0; the supersolution tests D⁻ with ≥0. A solution has both properties. Generalized differentials use the punctured first-order limsup/liminf definition (lines 391–400). Here the domain is all R^n and F(x,r,p)=r+H(x,p). No boundary conditions, integral representatives, or almost-everywhere conclusions occur.

## Comparison and independent mathematical check

Audited note: `vault/PDEBase/HamiltonJacobi/Static-Viscosity-Comparison.md`. Production: `lean/PDEBase/HamiltonJacobi/StaticComparison.lean:51`; challenge: `Challenges/PDEBase/HamiltonJacobi/StaticComparison.lean`. All targets named in the note were inspected, including the second target where present.

The note matches the source BUC assumptions, the same constant in both H estimates, and the whole-space conclusion. Allowing C=0 is an equivalent presentation: replace C≥0 by C+1>0 in the source inequalities. Conversely every positive source constant is allowed. This also proves the endpoint extension independently. The two H estimates imply joint continuity by the triangle inequality. The theorem has no existential output constant; its conclusion is uniform over every evaluation point and every pair satisfying the assumptions. The comparison is the full Theorem 1.18; uniqueness is the full Corollary 1.20, obtained by comparison in both orders and function extensionality. Neither is a weak substitute. The note and challenge preserve every binder and the ≤ direction or function equality, respectively.

For an independent proof check, the penalized doubled maximum gives bounded ε(|xε|²+|yε|²), |xε−yε|→0 and, using uniform continuity on the diagonal comparison, |xε−yε|²/ε²→0. Subtracting the two viscosity inequalities bounds a positive gap by C times a sum of these vanishing terms and ε(|xε|+|yε|), a contradiction. This also covers C=0. For uniqueness, reverse the roles and use antisymmetry.

Non-vacuity: H=0 and C=0 allow constant subsolution u=−1 and supersolution v=1 for comparison, and u=v=0 for uniqueness. Each constant has differential {0}. These are mathematical witnesses, not newly compiled Lean tests.

## Binder and hypothesis classification

Rows marked right/left refer to the respective comparison theorem; all other rows apply to each listed target wherever present. Definition rows expand the project predicates used by the targets. There are no additional project bundle fields beyond those listed.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ; finite Euclidean dimension, including n = 0 | standing |
| H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ | source |
| u : EuclideanSpace ℝ (Fin n) → ℝ | source |
| v : EuclideanSpace ℝ (Fin n) → ℝ | source |
| C : ℝ | source |
| hC : 0 ≤ C | ruled (plan.md section 14; proof sketch below) |
| hHx : spatial Lipschitz estimate with C(1+‖p‖) | source |
| hHx binder x | source |
| hHx binder y | source |
| hHx binder p | source |
| hHp : momentum Lipschitz estimate with C | source |
| hHp binder x | source |
| hHp binder p | source |
| hHp binder q | source |
| hu_bdd : bounded range of u | source |
| hu_uc : UniformContinuous u | source |
| hv_bdd : bounded range of v | source |
| hv_uc : UniformContinuous v | source |
| hu_sub : subsolution inequality (both comparison variants where applicable) | source |
| hv_sup : supersolution inequality (both comparison variants where applicable) | source |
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
