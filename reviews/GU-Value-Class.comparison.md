# Fidelity comparison — GU-Value-Class

Auditor: codex (OpenAI). Scope: the requested definitions and their constructors, not a proof audit. Source reconstruction below was written before opening any of the ten notes or their Lean declarations. No other comparison was consulted.

## Source premises reconstructed first

Source checked directly: `literature/papers/GomesUcer2026/main.tex`, Problem `prob.mfg` (lines 204–218), Definition `def.strong.sol` (243–282), Theorem `weak.exists` (352–368), Definition `def:u-classes-at-given-m` (380–399), and Notation `sec:note` (500–528). The authoritative registry pin is `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex` (SHA256 22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f). Before opening the notes or Lean I checked the complete diff against that pin: these mathematical passages agree, with only wording and a two-line offset. Line numbers here refer to the local snapshot; labels identify the same passages in the pin. The adjacent older PDF is not interchangeable with either TeX version.

Standing setting: a finite positive time horizon T, the d-dimensional flat torus, Q=(0,T)×T^d, Lebesgue measure and periodic spatial coordinates. H is measurable, and for almost every (t,x), H and its p-gradient are continuous in (p,m), m≥0. Initial data m₀ are continuous and nonnegative; terminal data u_T are C¹. BV functions are considered up to a.e. equality. Their temporal derivatives are finite signed Radon measures, uniquely decomposed into an L¹ density and a singular measure. The spatial derivative is required to be absolutely continuous, with L¹ vector density. Boundary values are interior traces, not pointwise values of a chosen representative. Growth exponents α,β>1 are fixed in the assumptions (lines 603–624); β′=β/(β−1).

Definition `def:u-classes-at-given-m`, item U, fixes m≥0 in L^β. Membership requires u∈BV, all four u-related further bounds, and the MFG-solution condition (equivalently the VI-solution condition under the explicitly standing assumptions of `weak.is.strong`). No maximality is built into U: maximality is a subsequent theorem. Witnesses for derivatives and traces must belong to the same u and satisfy all clauses simultaneously.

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
| ValueClassU membership: IsRegularMFGPair | source | Exactly the MFG-solution branch of def:Um. |
| IsRegularMFGPair: IsMFGSolution conjunct | source | MFG solution using the same existential witnesses. |
| IsRegularMFGPair: SolutionRegularity conjunct | source | Four further bounds. |
| IsRegularMFGPair: HJUpperIntegrability conjunct | source | Fifth bound. |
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

`Definitions.lean:405–409` is the set comprehension `{u | IsRegularMFGPair ... m u}`. Expanding that predicate gives the one shared existential derivative/trace tuple, MFG solution, four regularity bounds and HJ upper bound. These are exactly the MFG-solution branch of Definition `def:Um`. The source's sentence immediately before Definition 1.7 explicitly places it under the hypotheses of Theorem `weak.is.strong`; consequently using the MFG branch does not require asserting an unconditional equivalence with VI solutions. The note correctly says that equivalence is contextual. It also correctly says the class is empty unless m≥0 a.e. and m∈L^β: these are actual conjuncts after expansion, not hidden assumptions on every bare field.

On the source domain, intrinsic BV derivatives and traces supply the existential witnesses, and conversely the BV identities identify any witnesses with those source objects. The further bounds have the correct exponents and a single constant uniform in both shift variables. The growth estimate abs(H(z,Du,m))≤C′(‖Du‖^α+m^{β−1}+V) gives the Hamiltonian integrability needed for the distributional reading, since m∈L^β, Du∈L^α and V∈L^{β′} on finite Q. Hence the inherited formally weaker HJ pair agrees with the distributional source requirement under these standing source assumptions. No maximality condition or preferred element is imposed by this set.

## Separate definition assessments

- Body: PASS. Exactly the set described by the note, with the complete regular-pair predicate expanded in the table.
- Carrier/type: PASS as qualified by the Statement. The raw set takes arbitrary data/exponents, but the note explicitly limits its identification with the source class to the prescribed data, true derivative, positive horizon and source exponents/density. The full source standing assumptions supply the equivalence and integrability arguments above.
- Representative independence: PASS. Membership is invariant under cylinder-a.e. changes to u,m; traces and weak derivatives are unique a.e. for T>0. Each fixed torus shift preserves null sets. The set still contains distinct functions that agree a.e.; this is explicitly stated, so literal uniqueness in this set is not claimed.
- Characterization: PASS on the source domain: membership is exactly “MFG-solution with the additional bounds,” not merely a sufficient property. The note makes no claim of unconditional equality with a separately defined VI class.
- Arbitrary choice: PASS. No maximal value, derivative, trace, or representative is arbitrarily selected. The existential witnesses belong to the same u throughout.

## Vacuity, junk values, and traps

With d=T=1, α=β=2, H=p²−r, DpH=2p, m₀=uT=0 and fixed m=0, u=0 belongs to U(m) using zero witnesses. For a negative constant m, U(m) is empty because IsMFGSolution requires nonnegativity; the definition does not quietly use H's arbitrary negative-density extension to admit a negative-density MFG solution. A class can legitimately be empty at other densities. The source maximality theorem separately assumes nonemptiness; this definition neither assumes nor proves it.

Transport/energy integrals are finite on the source domain by the expanded L¹ and C¹ conditions; shifted integrals carry explicit integrability. The signed derivative integrals use bounded tests against finite carried measures. RN choices and derivative/zero-division fallback issues are dealt with by a.e. use and the disclosed source range. No compact-support, L∞-duality or weak-L¹ compactness assertion occurs, and no theorem result is replaced by this set definition.

Verdict: PASS — the set is exactly the regular MFG value class specified in the note, with the source's conditional VI equivalence and representative conventions preserved.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write` on the audited checkout. It reported 995 notes and two repository-wide problems: the built book edition and built status edition are out of date. Its five open-task warnings concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters. It also reported 392 upstream declarations lacking notes. There was no mechanical warning for this note or its listed declarations, and in particular no zero-argument Prop warning in their closures. These unrelated findings were not changed or treated as mathematical evidence for a pass.

The citation key `gomesExistenceStructureFirstOrder2026` was checked against `bibliography/mfgv10_nn.bib` and the local pinned source (hash verified). Audited the actual definitions in `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`, including the project-defined dependency fields shown in the table. No separate challenge was specified for this note. This comparison audits definitions, not a theorem proof or a fresh build; there are no theorem conclusion constants to check except any bound/witness dependencies discussed above. No other panel comparison or seeded-fixture material was read. No audit/approval record or source file was modified.
