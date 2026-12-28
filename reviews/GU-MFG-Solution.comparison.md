# Fidelity comparison — GU-MFG-Solution

Auditor: codex (OpenAI). Scope: the requested definitions and their constructors, not a proof audit. Source reconstruction below was written before opening any of the ten notes or their Lean declarations. No other comparison was consulted.

## Source premises reconstructed first

Source checked directly: `literature/papers/GomesUcer2026/main.tex`, Problem `prob.mfg` (lines 204–218), Definition `def.strong.sol` (243–282), Theorem `weak.exists` (352–368), Definition `def:u-classes-at-given-m` (380–399), and Notation `sec:note` (500–528). The authoritative registry pin is `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex` (SHA256 22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f). Before opening the notes or Lean I checked the complete diff against that pin: these mathematical passages agree, with only wording and a two-line offset. Line numbers here refer to the local snapshot; labels identify the same passages in the pin. The adjacent older PDF is not interchangeable with either TeX version.

Standing setting: a finite positive time horizon T, the d-dimensional flat torus, Q=(0,T)×T^d, Lebesgue measure and periodic spatial coordinates. H is measurable, and for almost every (t,x), H and its p-gradient are continuous in (p,m), m≥0. Initial data m₀ are continuous and nonnegative; terminal data u_T are C¹. BV functions are considered up to a.e. equality. Their temporal derivatives are finite signed Radon measures, uniquely decomposed into an L¹ density and a singular measure. The spatial derivative is required to be absolutely continuous, with L¹ vector density. Boundary values are interior traces, not pointwise values of a chosen representative. Growth exponents α,β>1 are fixed in the assumptions (lines 603–624); β′=β/(β−1).

Definition `def.strong.sol` quantifies a pair m≥0 in L¹ and u∈BV, with Du and mD_pH in L¹ and m(a−D_pH·Du) in L¹. It requires −du_t+H(·,Du,m)≤0 distributionally, equivalently σ≥0 and −a+H≤0 a.e., with equality where m>0. This distributional interpretation presupposes local integrability of the composed Hamiltonian. For every C¹ test φ with φ(T)=0 the transport identity is ∫m(−φ_t+D_pH·Dφ)=∫m₀φ(0). The terminal trace is ≤u_T, and ∫m[a+D_pH·(Du_T−Du)]≥∫m₀(u_T−u(0)). All displayed ordinary integrals have finite meaningful values.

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
| m : STField d | source | Density representative; nonnegativity is a separate condition, not inferred from its type. |
| u : STField d | source | Value-function representative, or candidate member of the defined set. |
| Du : STGradient d | source | Spatial weak derivative witness; existential in the classes and IsInitialTrace. |
| ν : SignedMeasure (SpaceTime d) | source | Finite time-derivative measure witness; existential in the classes and IsInitialTrace. |
| u0 : Field d | source | Initial interior trace witness, explicit or existential as indicated by the definition. |
| uEnd : Field d | source | Terminal interior trace witness, explicit or existential as indicated by the definition. |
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

The seven items in the note reproduce all five numbered parts of `def.strong.sol`: L¹ nonnegative density, BV value with L¹ spatial gradient, L¹ flux and combined energy, the two HJ conditions, transport with initial datum, terminal trace inequality, and the last energy inequality. In `Definitions.lean:324–348` every sign and support condition agrees. HJ equality holds only on {m>0}; transport tests vanish only at T. The energy inequality has the initial integral on the left and the space-time integral on the right, which is the same orientation as the source. The `energy_integrable` field concerns the combined expression, not its separately possibly nonintegrable terms.

There is one substantive difference from the literal distributional source definition. The a.e. HJ pair does not by itself imply local integrability of H(z,Du,m). I read the owner's recorded decision in `docs/audits/2026-11-26-gu-definition-objections.md`, Rulings: keep this definition and disclose the integrability limitation in the note. The note now does so and identifies the corresponding registry finding. This pass respects that decision; it is not a proof that the unrestricted formal predicate is equivalent to the source distributional definition.

For an explicit witness to the limitation, take d=1, T=1, H((t,x),p,r)=−1/abs(t−1/2), assigning any finite value at t=1/2, DpH=0, and m₀=uT=m=u=Du=u0=uEnd=0, ν=0. These data satisfy ProblemSetting, all eleven fields of IsMFGSolution, and the a.e. HJ pair. H is not locally integrable across t=1/2, so the source distributional HJ expression is undefined. This is the precise mismatch covered by the decision, not a new mathematical equivalence or an omitted counterexample. Without that decision and the current disclosure it would fail source fidelity.

## Separate definition assessments

- Body: PASS with the recorded decision above. The tuple definition and constructor contain precisely the listed fields; the distributional reinterpretation requires the separately discussed integrability.
- Carrier/type: PASS on the Statement's setting, which is explicitly `GU-Problem-Setting`. The raw predicate has no ProblemSetting argument; I do not infer H measurability, true DpH, T>0, or C¹ uT merely from its type. The contextual bundle is expanded in the table to make this visible.
- Representative independence: PASS on that setting. BV derivatives/traces are intrinsic a.e.; H and DpH compositions at a.e.-equal m,Du are a.e.-equal. Null-set values of m<0 do not affect any cylinder-a.e. condition or integral. Singular positivity is a property of the measure itself, independent of a chosen RN representative.
- Characterization: PASS for the formally stated a.e. pair plus transport/energy and trace conditions; equivalence to the distributional source notion is restricted as explicitly ruled. With H locally integrable the Lebesgue decomposition yields the stated source equivalence.
- Arbitrary choice: PASS. All derivative/trace data are explicit witnesses. No proof, derivative or trace is supplied by an arbitrary default choice.

## Vacuity, integrability, and traps

A nonvacuous model in the genuine source setting is T=1, d=1, H=p²−r, DpH=2p, and all density, value and boundary data zero. All conditions hold with zero derivative measure. The HJ equality is vacuous on the empty positive-density set exactly as the paper permits; other fields still have mathematical content.

The transport integrand is −m φ_t+(mDpH)·Dφ, integrable since m and each flux component are L¹ and test derivatives are bounded. The terminal energy integrand splits as the integrable combined energy plus (mDpH)·∇uT, also integrable because ∇uT is bounded on the periodic cell. Boundary products are integrable because m₀,uT are bounded and u0 is L¹. C¹ regularity in the external setting prevents `fderiv` from returning its nondifferentiability default. ν is finite and carried, so every signed test integral in BV is integrable. No compact-support or duality assertion, unjustified L¹ weak compactness, or infinite-dimensional vector assumption is present. This is a complete solution definition, not an easier theorem substituted for the paper's result.

Verdict: PASS — the note matches the formal solution predicate and explicitly records the owner's accepted limitation on its distributional HJ interpretation.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write` on the audited checkout. It reported 995 notes and two repository-wide problems: the built book edition and built status edition are out of date. Its five open-task warnings concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters. It also reported 392 upstream declarations lacking notes. There was no mechanical warning for this note or its listed declarations, and in particular no zero-argument Prop warning in their closures. These unrelated findings were not changed or treated as mathematical evidence for a pass.

The citation key `gomesExistenceStructureFirstOrder2026` was checked against `bibliography/mfgv10_nn.bib` and the local pinned source (hash verified). Audited the actual definitions in `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`, including the project-defined dependency fields shown in the table. No separate challenge was specified for this note. This comparison audits definitions, not a theorem proof or a fresh build; there are no theorem conclusion constants to check except any bound/witness dependencies discussed above. No other panel comparison or seeded-fixture material was read. No audit/approval record or source file was modified.
