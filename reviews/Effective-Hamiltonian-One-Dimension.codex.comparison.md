# Fidelity audit: Effective-Hamiltonian-One-Dimension

Auditor: codex. Only the requested comparison is edited.

## Source premises (recorded before opening Lean or challenges)

Source: Tran (2021), `literature/books/Tran2021/chapter-periodic.tex`, 1058–1137, 2875–2891, except where another chapter is explicitly named. The source files were read from the main checkout’s literature directory, which is absent in this worktree.

Standing conventions: Euclidean finite dimension, real scalar Hamiltonians, continuous viscosity solutions tested with C¹ functions, and torus functions represented by ℤⁿ-periodic lifts. Chapter 4 basic assumptions at lines 71–79 are periodicity and coercivity uniform in the spatial variable; continuity is stated at line 32.

In dimension one, let V be continuous and 1-periodic with min V=0. For H₂(y,p)=|p|²−V(y), H̄₂(p)=0 for |p|≤∫₀¹√V; for |p|≥ that mean there is a unique λ≥0 with |p|=∫₀¹√(λ+V), and H̄₂(p)=λ. Equality at the threshold has λ=0. For H₁(y,p)=|p|−V(y), H̄₁(p)=max(0,|p|−∫₀¹V). Both signs of p and threshold endpoints are included. Integrals are of continuous functions on a compact interval.

## Source against note; note against Lean

The note spells out the hypotheses of each of its six items, corresponding to seven declarations. The two full formulas exactly match the source including both signs and the shared endpoint. The parameter lemma legitimately omits periodicity and a zero because it uses only continuity and nonnegativity on [0,1]. The sloping formula needs no zero; the note explicitly explains this strengthening.

Checked note: `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-One-Dimension.md`. Challenge: `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean`. Production declarations:

- `PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_quadratic` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean:298`.
- `PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_norm` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean:316`.
- `PDEBase.HamiltonJacobi.existsUnique_lambda_sqrt` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean:437`.
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic_of_le_mean` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean:470`.
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic_of_integral_eq` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean:489`.
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean:528`.
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_norm` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneDim.lean:547`.

The challenge imports specification modules rather than its solution. Signatures were compared as text (ignoring whitespace) and the direct-term/structure proof forms were inspected separately; there is no target weakening between the production declaration and challenge. This is a fidelity audit, not a fresh build or kernel replay.

## Binder and hypothesis table

Rows with a repeated role apply to each declaration of this note in which that role occurs. Existential/output binders and expanded project predicates are included as well as input hypotheses.

| Binder or hypothesis | Classification | Meaning and quantification |
|---|---|---|
| V | source | Any real function on ℝ. |
| hV_cont | source | V continuous; used in all seven declarations. |
| hV_per | source | V is 1-periodic, in all Hamiltonian conclusions. |
| hV_nn | source | V≥0 everywhere in the parameter/formula claims. |
| y in hV_nn | source | Every real point. |
| hV_zero | source | An attained zero, only in flat/full/norm formulas. |
| y in hV_zero | source | Existential real point. |
| P | source | Real target mean in existsUnique_lambda_sqrt. |
| hP | source | Mean √V ≤ P. |
| p | source | Arbitrary vector in ℝ¹ in the formula declarations. |
| hp | source | abs(p₀)≤mean √V, in the flat-part theorem. |
| lam | source | Real candidate level in the sloping-part theorem. |
| hlam | source | lam≥0. |
| hint | source | Mean √(lam+V)=abs(p₀). |
| lam in ∃! | source | Existential nonnegative level with the integral identity. |
| lam′ in uniqueness | source | Any competing nonnegative level with the same mean. |
| t in integrals | source | Lebesgue integration on the bounded real interval [0,1]. |
| flat implication antecedent | source | abs(p₀)≤mean √V, in the combined formula. |
| sloping implication antecedent | source | mean √V≤abs(p₀), in the combined formula. |
| hH.continuous | standing | Joint continuity of (y,q) ↦ H(y,q). |
| hH.periodic | standing | For every integer vector k and all y,q, H(y+k,q)=H(y,q). |
| hH.coercive | standing | For every real M there exists real R, independent of y,q, such that ‖q‖≥R implies H(y,q)≥M. |
| k in hH.periodic | standing | Every vector in ℤⁿ. |
| y in hH.periodic/coercive | standing | Every spatial point. |
| q in hH.periodic/coercive | standing | Every momentum. |
| M in hH.coercive | standing | Every real level. |
| R in hH.coercive | standing | An existential radius depending on H,M,n. |
| R ≤ ‖q‖ | standing | The large-momentum antecedent. |
| IsCellConstant: v | standing | An existential corrector, depending on H,p,c. |
| IsCellConstant: Continuous v | standing | Continuous representative, as in the source. |
| IsCellConstant: IsPeriodic v | standing | Integer-periodic lift of a torus function. |
| IsCellConstant: IsCellSolution H p c v | standing | Both viscosity inequalities for H(y,p+Dv)−c=0. |
| Ω in the static predicates | standing | All ℝⁿ here unless the theorem explicitly supplies an open Ω. |
| F in the static predicates | standing | The displayed real equation, with the level moved to the left. |
| r in the equation operator | typing | Real value argument for the static PDE signature; used as λr or by F where stated, otherwise ignored because the cell equation is independent of the solution value. |
| u in the static predicates | standing | The function being tested; continuity is supplied separately. |
| x in the static predicates | standing | Every point of Ω. |
| x ∈ Ω | standing | Only points of the equation domain are tested. |
| q in the static predicates | standing | Every Fréchet supergradient for a subsolution, subgradient for a supersolution. |
| q ∈ D⁺Ωu(x) or q ∈ D⁻Ωu(x) | standing | Touching inequality, not a differentiability assumption on u. |
| δ in the relative differential | standing | Every positive error tolerance. |
| 0 < δ | standing | The small-error condition. |
| z in the relative differential | standing | All sufficiently close points of Ω, via the neighbourhood filter. |
| IsPeriodic: k | standing | Every integer lattice vector. |
| IsPeriodic: x | standing | Every spatial point; the body is f(x+k)=f(x). |

## Constants and witnesses

λ depends on V and P (or abs(p₀)), uniquely among nonnegative values. Its existence is not an input to the combined formula. The zero of V used for a flat corrector may be chosen arbitrarily; the resulting H̄ is independent of that choice.

## Definitions

The targets are theorems. Their project-defined predicates were nevertheless unfolded for this audit. Static solution **body: PASS**: conjunction of the ≤0 superdifferential and ≥0 subdifferential tests (`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73`, `:86`, `:98`). **Carrier/type: PASS**: real functions on finite Euclidean space. **Representative independence: PASS**: all domains used here are open (often all space), where relative and ambient differentials agree; periodicity is the literal integer-translation equation (`lean/AnalysisBase/Spec/Domains/Torus.lean:27`). **Characterization: PASS**: continuous functions and the source’s C¹ touching tests agree with these differentials by Tran’s Theorem 1.8; continuity is supplied or proved in these statements rather than hidden in the PDE predicate. **Arbitrary choice: PASS** for these predicates: none uses choice or a numerical fallback. Empty individual differential sets are legitimate, and do not make the full continuous solution notion vacuous. The Hamiltonian structure at `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43` has exactly the three fields listed in the table, with no solvability field. IsCellSolution at line 53 has the required shift p+q and sign −c. IsCellConstant at line 63 supplies continuity and periodicity. The epsilon definition at line 74 is used only under hH; existence and uniqueness in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485` and characterization at lines 493 and 500 prevent an arbitrary or default cell level.

## Vacuity, junk values, endpoints and proof check

Every integral is of a continuous integrand on a compact interval. V≥0 and λ≥0 prevent negative-radicand sqrt fallback. The map λ↦∫√(λ+V) is continuous, strictly increasing on [0,∞), and unbounded (at least √λ), proving existence and uniqueness. A primitive of sign(p₀)√(λ+V)−p₀ has zero period integral and is a classical corrector. For the flat branch use a signed primitive with a concave corner and a zero of V at the period join. V=0 yields H̄₂(p)=p₀² and H̄₁(p)=abs(p₀), including p₀=0. The coordinate lift uses ‖p‖=abs(p₀) in ℝ¹, not a dimension-independent identity.

The hypotheses and conclusions are readable as the elementary PDE statements above. The known compact-support/density trap, L∞ duality trap, and L¹ weak-compactness trap are not used by these targets. All vector calculus here is real and finite-dimensional, so no missing infinite-dimensional target assumption is concealed. Any empty-set or zero-dimensional case mentioned above is separate from the substantive nonempty witnesses.

## Mechanical findings

`mfg.py coherence` was run read-only after verifying that the existing export is current. It reported no argument-free Prop warnings for any requested statement. It exited 1 for a stale `docs/ledger.csv` and eight missing Smooth-Periodic-Function note links; no records were regenerated. It reported no note-specific coherence problem for this note.

## Verdict

Verdict: PASS

The source, mathematical Statement, and formal targets agree in the stated scope.

Validation: `mfg.py audit-form` accepted this comparison’s verdict line and binder table. Only the requested comparison files were created; no audit or approval was recorded.
