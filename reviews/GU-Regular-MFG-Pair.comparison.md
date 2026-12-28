# Fidelity comparison — GU-Regular-MFG-Pair

Auditor: codex (OpenAI). Scope: the requested definitions and their constructors, not a proof audit. Source reconstruction below was written before opening any of the ten notes or their Lean declarations. No other comparison was consulted.

## Source premises reconstructed first

Source checked directly: `literature/papers/GomesUcer2026/main.tex`, Problem `prob.mfg` (lines 204–218), Definition `def.strong.sol` (243–282), Theorem `weak.exists` (352–368), Definition `def:u-classes-at-given-m` (380–399), and Notation `sec:note` (500–528). The authoritative registry pin is `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex` (SHA256 22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f). Before opening the notes or Lean I checked the complete diff against that pin: these mathematical passages agree, with only wording and a two-line offset. Line numbers here refer to the local snapshot; labels identify the same passages in the pin. The adjacent older PDF is not interchangeable with either TeX version.

Standing setting: a finite positive time horizon T, the d-dimensional flat torus, Q=(0,T)×T^d, Lebesgue measure and periodic spatial coordinates. H is measurable, and for almost every (t,x), H and its p-gradient are continuous in (p,m), m≥0. Initial data m₀ are continuous and nonnegative; terminal data u_T are C¹. BV functions are considered up to a.e. equality. Their temporal derivatives are finite signed Radon measures, uniquely decomposed into an L¹ density and a singular measure. The spatial derivative is required to be absolutely continuous, with L¹ vector density. Boundary values are interior traces, not pointwise values of a chosen representative. Growth exponents α,β>1 are fixed in the assumptions (lines 603–624); β′=β/(β−1).

Corollary `strong.exists` (429–444) combines the MFG-solution definition with all five further bounds: m∈L^β, Du∈L^α, negative time derivative in L^{β′}, a finite bound uniform over every shift (s,y)∈[0,T]×T^d of ∫_{s}^{T}m(t−s,x−y)|Du(t,x)|^α, and the positive HJ measure at density zero in L^{β′}. Derivative and trace witnesses must describe the same u in every clause; the five regularity conditions cannot refer to a different BV representation.

## Binder and hypothesis table

Each structure field below is also the corresponding argument of its `.mk` constructor where that constructor is in scope. Existential witnesses are identified explicitly; no constructor adds a premise. The external source setting is distinguished from actual formal arguments. Repeated coordinate/evaluation binders of the same role are listed by site or role.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| d : ℕ (implicit) | standing | Dimension of the source torus; finite coordinate index. No positive-dimension hypothesis is added. |
| T : ℝ | source | Time horizon; the source interpretation requires T>0. Any wider raw domain is explicitly described by the note. |
| H : SpaceTime d → Point d → ℝ → ℝ | source | Hamiltonian; source density arguments are nonnegative. Off-domain extension is not source data. |
| DpH : SpaceTime d → Point d → ℝ → Point d | source | Momentum derivative, supplied as a function and identified with the derivative by the source setting. |
| m₀ : Field d | source | Prescribed nonnegative continuous periodic initial density. |
| uT : Field d | source | Prescribed C¹ periodic terminal value. |
| α : ℝ | source | Fixed momentum exponent, α>1 in the source; raw real arguments are documented as totalized. |
| β : ℝ | source | Fixed density exponent, β>1 in the source; raw real arguments are documented as totalized. |
| m : STField d | source | Density representative; nonnegativity is a separate condition, not inferred from its type. |
| u : STField d | source | Value-function representative, or candidate member of the defined set. |
| Du : STGradient d | source | Spatial weak derivative witness; existential in the classes and IsInitialTrace. |
| ν : SignedMeasure (SpaceTime d) | source | Finite time-derivative measure witness; existential in the classes and IsInitialTrace. |
| u0 : Field d | source | Initial interior trace witness, explicit or existential as indicated by the definition. |
| uEnd : Field d | source | Terminal interior trace witness, explicit or existential as indicated by the definition. |
| conjunct IsMFGSolution | source | MFG solution with this one set of witnesses. |
| conjunct SolutionRegularity | source | Four further bounds for the same witnesses. |
| conjunct HJUpperIntegrability | source | Fifth bound for the same witnesses. |
| IsMFGSolution.density_integrable | source | Definition def.strong.sol: m∈L¹. |
| IsMFGSolution.density_nonneg | source | Definition def.strong.sol: m≥0 a.e. |
| IsMFGSolution.value_bv | source | BV value and its derivative and trace witnesses, expanded below. |
| IsMFGSolution.flux_integrable | source | basic-integrability: m DpH∈L¹. |
| flux_integrable: i : Fin d | typing | One integrability statement per vector component. |
| IsMFGSolution.energy_integrable | source | basic-integrability: the combined expression m(a−DpH·Du)∈L¹. |
| IsMFGSolution.hj_singular_nonneg | source | The paper explicitly gives this decomposition condition. |
| IsMFGSolution.hj_le | ruled | Owner decision, docs/audits/2026-11-26-gu-definition-objections.md, Rulings: keep the a.e. pair, document missing H integrability. |
| IsMFGSolution.hj_eq | source | HJ equality a.e. on {m>0}. |
| hj_eq: 0 < m z | source | Equality is conditioned on positive density, not imposed on vacuum. |
| IsMFGSolution.transport | source | def:transport-strong, correct sign and initial boundary term. |
| transport: φ : TestFunction d | source | Every C¹ periodic test. |
| transport: ∀ x : Point d, φ(T,x)=0 | source | Zero terminal value; no zero-initial-value restriction. |
| IsMFGSolution.terminal_le | source | Interior terminal trace ≤ prescribed terminal cost. |
| IsMFGSolution.energy_ineq | source | def:singular-and-terminal, RHS of source ≤ its LHS. |
| classicalGradient: f = uT | source | Gradient of the prescribed C¹ terminal cost. |
| classicalGradient: x : Point d | typing | Point of evaluation. |
| classicalGradient: i : Fin d | typing | Finite-dimensional gradient coordinate. |
| IsBVCylinder.function_integrable | source | u belongs to L¹(Q). |
| IsBVCylinder.gradient_integrable | standing | Every component of Du belongs to L¹(Q), as stipulated in sec:note. |
| gradient_integrable: i : Fin d | typing | Coordinate index of the finite-dimensional vector gradient. |
| IsBVCylinder.weak_gradient | standing | Distributional spatial derivative on the torus, expressed by integration by parts. |
| weak_gradient: φ : TestFunction d | standing | Universal C¹ periodic test, no endpoint vanishing required for spatial differentiation. |
| weak_gradient: i : Fin d | typing | One identity per spatial component. |
| IsBVCylinder.timeDeriv_carried | standing | Derivative measure belongs to the open time cylinder, extended by zero. |
| timeDeriv_carried: A : Set (SpaceTime d) | typing | Set on which the extended measure is evaluated. |
| timeDeriv_carried: MeasurableSet A | typing | Measurable-set domain of the signed measure. |
| timeDeriv_carried: Disjoint A (cylinder T d) | standing | Tests exactly the complement of the source derivative domain. |
| IsBVCylinder.initialTrace_integrable | standing | Interior BV trace at time zero is in L¹. |
| IsBVCylinder.terminalTrace_integrable | standing | Interior BV trace at time T is in L¹. |
| IsBVCylinder.green | standing | BV Green identity with terminal plus and initial minus signs. |
| green: φ : TestFunction d | standing | All C¹ periodic tests, including nonzero boundary traces. |
| TestFunction.toFun | source | Real C¹ test function on the closed cylinder, represented by an extension. |
| TestFunction.contDiff | standing | C¹ regularity; a C¹ function on the finite closed cylinder extends in time. |
| TestFunction.periodic | standing | Spatial torus convention. |
| IsPeriodicInSpace: k : Fin d → ℤ | standing | Every integer spatial translation. |
| IsPeriodicInSpace: t : ℝ | typing | Time coordinate of the global test extension. |
| IsPeriodicInSpace: x : Point d | typing | Spatial coordinate of the periodic test extension. |
| TestFunction.timeDeriv: φ argument; z : SpaceTime d | typing | Evaluate the derivative of the supplied C¹ test at z. |
| TestFunction.spaceGradient: φ argument; z : SpaceTime d | typing | Evaluate the spatial derivative of the supplied C¹ test at z. |
| TestFunction.spaceGradient: i : Fin d | typing | Basis component; the Euclidean coordinate derivative, independently of equivalent norms. |
| integralSigned: ν argument | source | Finite signed time derivative already listed above. |
| integralSigned: f argument | source | Here the smooth test function, bounded on the measure support. |
| SingularPartNonneg: ν argument | source | Singular part of the finite time-derivative measure. |
| SingularPartNonneg: A : Set (SpaceTime d) | typing | Setwise expression of nonnegativity of a measure. |
| SingularPartNonneg: MeasurableSet A | typing | Measurable-set domain of the signed measure. |
| timeDerivAC: ν argument | source | Radon–Nikodym density relative to space-time Lebesgue measure. |
| SolutionRegularity.density_memLp | source | integrability.further.m, L^β membership; no positivity field here. |
| SolutionRegularity.gradient_memLp | source | integrability.further.du, expressed componentwise. |
| gradient_memLp: i : Fin d | typing | Finite coordinate components are equivalent to vector L^α membership. |
| SolutionRegularity.timeDeriv_singular_nonneg | source | Negative part of du_t is absolutely continuous, from integrability.further.ut. |
| SolutionRegularity.timeDeriv_negPart_memLp | source | Negative part of the absolutely continuous density in L^{β′}. |
| SolutionRegularity.shifted_energy_bounded | source | integrability.further.mdu, finite supremum over all shifts. |
| shifted_energy_bounded: ∃ K : ℝ | source | One finite bound for this fixed tuple, independent of s and y. |
| shifted_energy_bounded: ∀ s : ℝ | source | Universal temporal shift. |
| shifted_energy_bounded: s ∈ Icc 0 T | source | Closed shift interval [0,T]. |
| shifted_energy_bounded: ∀ y : Point d | standing | All spatial shifts; integer-periodic dependence gives exactly all torus shifts. |
| shifted_energy_bounded: Integrable shiftedEnergy on (s,T)×cube | source | Each source nonnegative integral is finite under the finite supremum. |
| shifted_energy_bounded: integral ≤ K | source | The same bound K applies to every shift. |
| shiftedEnergy: α argument | source | Source energy exponent. |
| shiftedEnergy: m argument | source | Shifted density. |
| shiftedEnergy: Du argument | source | Unshifted spatial gradient. |
| shiftedEnergy: s : ℝ | source | Time translation t−s. |
| shiftedEnergy: y : Point d | source | Spatial torus translation x−y. |
| shiftedEnergy: z : SpaceTime d | typing | Evaluation point of the returned function. |
| shiftedEnergy: i : Fin d in fractional-part map | typing | Coordinatewise representative of the torus translation. |
| betaConj: β argument | source | β/(β−1); denominator is positive on the source domain. |
| HJUpperIntegrability.timeDeriv_singular_nonneg | source | The positive part of −du_t+H dz has no singular mass. |
| HJUpperIntegrability.posPart_memLp | source | Positive part of −u_t^ac+H(z,Du,0) belongs to L^{β′}. |
| posPart_memLp: z : SpaceTime d | typing | Evaluation point of the positive-density function. |
| ProblemSetting (context in the note, not a hidden argument of the audited predicate) | standing | The following fields spell out the external source domain; they are not secretly assumed by Lean. |
| ProblemSetting.horizon_pos | standing | T>0 in the finite-horizon problem. |
| ProblemSetting.periodic_H | standing | Hamiltonian is defined on the spatial torus. |
| periodic_H: p : Point d | source | Every momentum. |
| periodic_H: m : ℝ | source | Density argument. |
| periodic_H: 0 ≤ m | source | Closed nonnegative density domain. |
| ProblemSetting.measurable_H | ruled | Owner decision of 24 November 2026, docs/audits/2026-11-24-codex-objections.md; Borel representative restriction, also recorded in GU-BOREL-H. |
| measurable_H: zpm : SpaceTime d × Point d × {m // 0≤m} | typing | Product/subtype encoding of the joint Hamiltonian domain. |
| ProblemSetting.continuous_H_pm | source | Continuous in (p,m) on m≥0 for a.e. space-time point. |
| ProblemSetting.hasFDerivAt_H_p | source | DpH is the actual p-derivative, not an unrelated flux. |
| hasFDerivAt_H_p: p : Point d | source | Every momentum at each good space-time point. |
| hasFDerivAt_H_p: m : ℝ | source | Every density at each good space-time point. |
| hasFDerivAt_H_p: 0 ≤ m | source | Only the nonnegative density domain. |
| ProblemSetting.continuous_DpH_pm | source | Continuity of the momentum gradient in (p,m), a.e. in space-time. |
| ProblemSetting.initial_continuous | source | m₀ continuous. |
| ProblemSetting.initial_periodic | standing | m₀ is a torus function. |
| ProblemSetting.initial_nonneg | source | m₀≥0 pointwise. |
| initial_nonneg: x : Point d | source | Every spatial point. |
| ProblemSetting.terminal_contDiff | source | uT of class C¹. |
| ProblemSetting.terminal_periodic | standing | uT is a torus function. |
| Periodic.IsPeriodic: k : Fin d → ℤ | standing | Integer spatial translations of the initial and terminal data. |
| Periodic.IsPeriodic: x : Point d | typing | Point in the coordinate representative. |
| Hamiltonian.dotFunctional: q : Point d | typing | Coordinate vector representing the derivative linear functional. |
| dotFunctional: i : Fin d in finite sum | typing | Basis expansion of the same derivative. |
| cylinder: T argument; d argument | standing | (0,T)×[0,1)^d is the representative of the open torus cylinder. |
| UnitCube: d argument; coordinate index in Set.pi | typing | Finite product of half-open unit intervals. |
| cylMeasure and cubeMeasure: dimension and horizon arguments | standing | Lebesgue measure restricted to the coordinate fundamental domain. |
| z in volume-a.e. clauses and space-time integrands | typing | Bound evaluation variable; a.e. quantifiers are with respect to the indicated restricted measure. |
| x in cube-a.e. clauses and boundary integrands | typing | Bound spatial evaluation variable; no pointwise claim is substituted for a.e. equality. |


## Source against note; note against Lean

Corollary `strong.exists` asks for an MFG-solution with all five further integrability conditions. `Definitions.lean:393–400` existentially quantifies Du,ν,u0,uEnd once and conjoins IsMFGSolution, SolutionRegularity and HJUpperIntegrability for those same witnesses. The note says exactly this. There is no hidden choice of distinct derivatives for the PDE and the estimates, and no circular reference to the theorem asserting existence. Every field of all three bundles, including the nested BV and test structures, is expanded in the table.

On T>0 the BV identities identify Du,ν and both traces with the intrinsic derivatives/traces of u. Conversely the source derivatives and traces provide the witnesses. The regularity clauses give m∈L^β, Du∈L^α, the negative time-measure part in L^{β′}, and a uniform shifted-energy bound, with the HJ bundle giving the fifth condition. The source hypotheses imply the local (indeed global) integrability needed for the measure language: integrating the DpH growth bound from p=0 and using the H lower/upper estimates gives abs(H(z,p,r))≤C′(‖p‖^α+r^{β−1}+V) for r≥0. Hölder/Young and finite cylinder volume then apply to m∈L^β and Du∈L^α. Thus on the full source domain the recorded IsMFGSolution integrability limitation does not produce extra regular solutions.

## Separate definition assessments

- Body: PASS. Exactly the three conjuncts with a single common family of existential witnesses.
- Carrier/type: PASS as stated. The note explicitly says raw data and exponents are unrestricted and do not automatically describe the source PDE. In the source use, ProblemSetting identifies DpH and the terminal gradient, α,β>1, and the source Hamiltonian assumptions apply. Contextual fields are distinguished from actual arguments in the table.
- Representative independence: PASS. The BV relations and all PDE/Lp statements are a.e. invariant; for each fixed shift, torus translation preserves null sets. Changing witnesses to the unique a.e. versions cannot affect any conjunct.
- Characterization: PASS on the full source domain by the two directions above. Outside it the note describes the conjunction itself rather than claiming equivalence with a source MFG-solution. The inherited a.e.-HJ interpretation has the owner's stated integrability limitation, recorded in the table.
- Arbitrary choice: PASS. Existence binds the four witnesses without selecting arbitrary fallback data. No witness hides a theorem-sized hypothesis; each is identified by the full BV equations.

## Vacuity, junk values, and traps

A genuine source-domain example is d=1, T=1, α=β=2, H=p²−r, DpH=2p, zero initial/terminal data, and m=u=0. Zero derivative/trace witnesses satisfy all clauses and the shifted bound K=0. This also supplies basic-growth examples with V=1 and sufficiently large C. Every source-range integral in IsMFGSolution is finite by L¹ density/flux/combined energy and bounded C¹ data/tests; the shifted integrals additionally have explicit integrability clauses. The negative singular measure sign is required, not lost by a density-only formulation. The raw predicate's invalid-exponent and unrelated-DpH possibilities are expressly disclosed by the note, so I do not infer source meaning there. No compact-support, duality, weak-L¹ compactness or infinite-dimensional target claim is involved. The definition does not claim existence, uniqueness or maximality, so it is not a weak surrogate for Corollary 1.9.

Verdict: PASS — the shared-witness conjunction is precisely the regular-pair notion stated in the note and matches the corollary on its source domain.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write` on the audited checkout. It reported 995 notes and two repository-wide problems: the built book edition and built status edition are out of date. Its five open-task warnings concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters. It also reported 392 upstream declarations lacking notes. There was no mechanical warning for this note or its listed declarations, and in particular no zero-argument Prop warning in their closures. These unrelated findings were not changed or treated as mathematical evidence for a pass.

The citation key `gomesExistenceStructureFirstOrder2026` was checked against `bibliography/mfgv10_nn.bib` and the local pinned source (hash verified). Audited the actual definitions in `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`, including the project-defined dependency fields shown in the table. No separate challenge was specified for this note. This comparison audits definitions, not a theorem proof or a fresh build; there are no theorem conclusion constants to check except any bound/witness dependencies discussed above. No other panel comparison or seeded-fixture material was read. No audit/approval record or source file was modified.
