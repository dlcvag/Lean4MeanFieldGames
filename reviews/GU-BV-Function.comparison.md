# Fidelity comparison — GU-BV-Function

Auditor: codex (OpenAI). Scope: the requested definitions and their constructors, not a proof audit. Source reconstruction below was written before opening any of the ten notes or their Lean declarations. No other comparison was consulted.

## Source premises reconstructed first

Source checked directly: `literature/papers/GomesUcer2026/main.tex`, Problem `prob.mfg` (lines 204–218), Definition `def.strong.sol` (243–282), Theorem `weak.exists` (352–368), Definition `def:u-classes-at-given-m` (380–399), and Notation `sec:note` (500–528). The authoritative registry pin is `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex` (SHA256 22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f). Before opening the notes or Lean I checked the complete diff against that pin: these mathematical passages agree, with only wording and a two-line offset. Line numbers here refer to the local snapshot; labels identify the same passages in the pin. The adjacent older PDF is not interchangeable with either TeX version.

Standing setting: a finite positive time horizon T, the d-dimensional flat torus, Q=(0,T)×T^d, Lebesgue measure and periodic spatial coordinates. H is measurable, and for almost every (t,x), H and its p-gradient are continuous in (p,m), m≥0. Initial data m₀ are continuous and nonnegative; terminal data u_T are C¹. BV functions are considered up to a.e. equality. Their temporal derivatives are finite signed Radon measures, uniquely decomposed into an L¹ density and a singular measure. The spatial derivative is required to be absolutely continuous, with L¹ vector density. Boundary values are interior traces, not pointwise values of a chosen representative. Growth exponents α,β>1 are fixed in the assumptions (lines 603–624); β′=β/(β−1).

For any u∈L¹(Q), the BV convention requires a distributional time derivative of finite total variation and spatial distributional derivative Du∈L¹(Q;R^d). Write du_t=a dxdt+σ with a∈L¹ and σ singular. The two endpoint traces are L¹ functions uniquely determined a.e. by u. Integration by parts holds for every C¹ periodic test up to both temporal boundaries. Initial trace is a relation between a BV function and its uniquely determined time-zero interior trace; it is not a freely supplied boundary value.

## Binder and hypothesis table

Each structure field below is also the corresponding argument of its `.mk` constructor where that constructor is in scope. Existential witnesses are identified explicitly; no constructor adds a premise. The external source setting is distinguished from actual formal arguments. Repeated coordinate/evaluation binders of the same role are listed by site or role.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| d : ℕ (implicit) | standing | Dimension of the source torus; finite coordinate index. No positive-dimension hypothesis is added. |
| T : ℝ | source | Time horizon; the source interpretation requires T>0. Any wider raw domain is explicitly described by the note. |
| u : STField d | source | Value-function representative, or candidate member of the defined set. |
| Du : STGradient d | source | Spatial weak derivative witness; existential in the classes and IsInitialTrace. |
| ν : SignedMeasure (SpaceTime d) | source | Finite time-derivative measure witness; existential in the classes and IsInitialTrace. |
| u0 : Field d | source | Initial interior trace witness, explicit or existential as indicated by the definition. |
| uEnd : Field d | source | Terminal interior trace witness, explicit or existential as indicated by the definition. |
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
| cylinder: T argument; d argument | standing | (0,T)×[0,1)^d is the representative of the open torus cylinder. |
| UnitCube: d argument; coordinate index in Set.pi | typing | Finite product of half-open unit intervals. |
| cylMeasure and cubeMeasure: dimension and horizon arguments | standing | Lebesgue measure restricted to the coordinate fundamental domain. |
| z in volume-a.e. clauses and space-time integrands | typing | Bound evaluation variable; a.e. quantifiers are with respect to the indicated restricted measure. |
| x in cube-a.e. clauses and boundary integrands | typing | Bound spatial evaluation variable; no pointwise claim is substituted for a.e. equality. |
| IsInitialTrace: T, u, u0 arguments | source | The same explicit horizon, function and proposed initial trace listed above. |
| IsInitialTrace: ∃ Du | source | Existential spatial derivative witness. |
| IsInitialTrace: ∃ ν | source | Existential time derivative witness. |
| IsInitialTrace: ∃ uEnd | source | Existential terminal trace witness. |
| IsInitialTrace: IsBVCylinder | standing | The full Green characterization, whose fields are expanded above. |


## Source against note; note against Lean

The source's BV convention includes absolute continuity of the spatial derivative; this is not a definition of arbitrary BV with arbitrary singular spatial derivative. The note states precisely that restriction. Every listed condition matches `Definitions.lean:102–122`, including the open-cylinder support, componentwise gradient, both integrable traces, and the signs in Green's identity. `IsInitialTrace` existentially closes exactly Du, ν and uEnd. The `.mk` constructor is the conjunction constructor for the seven fields, not a theorem assuming its conclusion.

Characterization proof sketch for T>0: first restrict the global periodic tests to ones compactly supported in time inside (0,T). The identities identify the distributional spatial derivative with Du dz and the temporal derivative with ν. The former is integrable and the latter finite, so u is BV on the torus cylinder. Periodic spatial testing includes the gluing across the coordinate faces; it does not silently impose a boundary condition on an unrelated Euclidean box. The BV Green formula then identifies the supplied boundary traces with the canonical interior traces. To see uniqueness directly, determine ν and Du with interior tests, subtract two Green identities, and use separate smooth time cutoffs with endpoint values (1,0) and (0,1) multiplied by arbitrary smooth periodic spatial tests. This determines each L¹ trace a.e. Conversely, a BV function with L¹ spatial derivative and its usual traces satisfies all these identities. A C¹ function on a closed finite time interval has a C¹ extension across the endpoints (for example the usual linear combination of reflected values matches both value and first derivative), so global C¹ tests lose no source tests.

## Separate definition assessments

- Body: PASS. The integral characterization is equivalent on the stated positive-horizon source domain, not just a compatible necessary condition.
- Carrier/type: PASS as explicitly described. Bare functions represent torus a.e. classes by restriction to the half-open cell; ν is finite and extended by zero. T is allowed to be arbitrary in the raw predicate, and the note expressly distinguishes that predicate from genuine traces when T≤0. At T=0, u=Du=0, ν=0, u0=uEnd=c satisfies the fields for any c. This is the disclosed limit of the carrier, not an unmentioned uniqueness theorem. The short Lean docstrings about traces/uniqueness must be read in the source setting, not as claims at T=0.
- Representative independence: PASS. Replacing u or Du on a cylinder-null set, and boundary traces on cube-null sets, preserves the predicates. The measure witness is uniquely determined as a measure on the cylinder, not merely as a function modulo volume-null sets. Periodic continuous tests separate finite measures on the torus; moving to the half-open representative does not introduce invisible seam mass.
- Characterization: PASS for BV with L¹ spatial derivative and T>0, by the two directions above. The note states exactly where that interpretation applies.
- Arbitrary choice: PASS. No `Classical.choose` selects traces or derivatives. The existential relation retains all witnesses; uniqueness on the source domain removes dependence on them.

## Vacuity, junk values, and traps

At any T>0, u=c, Du=0, ν=0 and u0=uEnd=c give a nonempty model by the fundamental theorem in time. All spatial/time test products are integrable: the functions and gradients are L¹ and C¹ test derivatives are bounded on the compact closed cell. To justify the signed integral, `timeDeriv_carried` implies both Jordan parts vanish off the cylinder (apply the zero restriction to all measurable subsets), hence a globally unbounded test is nevertheless bounded on the measure's support. Its two integrals are genuine. `ContDiff` prevents derivative fallback values. This definition makes no compact-support/density claim, no duality or weak compactness claim, and uses a finite-dimensional real vector gradient. No theorem is replaced by this definition.

Verdict: PASS — the note accurately states the Green-identity predicate and explicitly limits the genuine-trace interpretation to positive horizons.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write` on the audited checkout. It reported 995 notes and two repository-wide problems: the built book edition and built status edition are out of date. Its five open-task warnings concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters. It also reported 392 upstream declarations lacking notes. There was no mechanical warning for this note or its listed declarations, and in particular no zero-argument Prop warning in their closures. These unrelated findings were not changed or treated as mathematical evidence for a pass.

The citation key `gomesExistenceStructureFirstOrder2026` was checked against `bibliography/mfgv10_nn.bib` and the local pinned source (hash verified). Audited the actual definitions in `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`, including the project-defined dependency fields shown in the table. No separate challenge was specified for this note. This comparison audits definitions, not a theorem proof or a fresh build; there are no theorem conclusion constants to check except any bound/witness dependencies discussed above. No other panel comparison or seeded-fixture material was read. No audit/approval record or source file was modified.
