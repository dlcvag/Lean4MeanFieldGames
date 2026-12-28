# Fidelity comparison — GU-Initial-Traces-Agree

Auditor: codex (OpenAI). Scope: the requested definitions and their constructors, not a proof audit. Source reconstruction below was written before opening any of the ten notes or their Lean declarations. No other comparison was consulted.

## Source premises reconstructed first

Source checked directly: `literature/papers/GomesUcer2026/main.tex`, Problem `prob.mfg` (lines 204–218), Definition `def.strong.sol` (243–282), Theorem `weak.exists` (352–368), Definition `def:u-classes-at-given-m` (380–399), and Notation `sec:note` (500–528). The authoritative registry pin is `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex` (SHA256 22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f). Before opening the notes or Lean I checked the complete diff against that pin: these mathematical passages agree, with only wording and a two-line offset. Line numbers here refer to the local snapshot; labels identify the same passages in the pin. The adjacent older PDF is not interchangeable with either TeX version.

Standing setting: a finite positive time horizon T, the d-dimensional flat torus, Q=(0,T)×T^d, Lebesgue measure and periodic spatial coordinates. H is measurable, and for almost every (t,x), H and its p-gradient are continuous in (p,m), m≥0. Initial data m₀ are continuous and nonnegative; terminal data u_T are C¹. BV functions are considered up to a.e. equality. Their temporal derivatives are finite signed Radon measures, uniquely decomposed into an L¹ density and a singular measure. The spatial derivative is required to be absolutely continuous, with L¹ vector density. Boundary values are interior traces, not pointwise values of a chosen representative. Growth exponents α,β>1 are fixed in the assumptions (lines 603–624); β′=β/(β−1).

Theorem `maximal-u-exists` (lines 404–418) and Corollary `strong.exists` (429–444) require equality u(0,·)=v(0,·) a.e. on {m₀>0}. Each trace belongs to L¹(T^d) and is determined by its BV function. This is a relation, not a claim that arbitrary functions agree, and not equality on all of T^d. No choice of trace representative should change it.

## Binder and hypothesis table

Each structure field below is also the corresponding argument of its `.mk` constructor where that constructor is in scope. Existential witnesses are identified explicitly; no constructor adds a premise. The external source setting is distinguished from actual formal arguments. Repeated coordinate/evaluation binders of the same role are listed by site or role.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| d : ℕ (implicit) | standing | Dimension of the source torus; finite coordinate index. No positive-dimension hypothesis is added. |
| T : ℝ | source | Time horizon; the source interpretation requires T>0. Any wider raw domain is explicitly described by the note. |
| m₀ : Field d | source | Prescribed nonnegative continuous periodic initial density. |
| u : STField d | source | Value-function representative, or candidate member of the defined set. |
| w : STField d | source | Second BV function on the intended source domain. |
| ∀ u0 : Field d | source | Every representative of the first initial trace. |
| ∀ w0 : Field d | source | Every representative of the second initial trace. |
| IsInitialTrace T u u0 | standing | Premise restricting u0 to traces of u. |
| IsInitialTrace T w w0 | standing | Premise restricting w0 to traces of w. |
| 0 < m₀ x | source | Only the positive-density set, not its topological closure. |
| IsInitialTrace: ∃ Du | source | For each trace premise: spatial derivative witness. |
| IsInitialTrace: ∃ ν | source | For each trace premise: time derivative witness. |
| IsInitialTrace: ∃ uEnd | source | For each trace premise: terminal trace witness. |
| IsInitialTrace: IsBVCylinder | standing | Full BV witness relation, expanded below. |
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


## Source against note; note against Lean

The cited equations are the initial-trace equality in `maximal-u-exists` and `strong.exists`, not equality everywhere or equality on the topological support. The title's “support” is clarified by the Statement as exactly {m₀>0}. `Definitions.lean:426–429` universally quantifies u0 and w0, conditions each on `IsInitialTrace`, and asks u0=w0 for cube-a.e. x satisfying 0<m₀(x). This exactly matches the Statement. There is no change from Lebesgue-a.e. to pointwise equality or to a different weighted measure.

On T>0 with BV functions, each initial trace exists and is unique a.e. Therefore the universal assertion is equivalent to equality of the canonical traces: instantiate the universal assertion with those traces in one direction, and use a.e. uniqueness for every pair of witnesses in the other. Initial trace witnesses use all fields of `IsBVCylinder` in the table, not an uninterpreted predicate. That relation identifies derivatives using interior tests and traces using test functions with independent endpoint values.

## Separate definition assessments

- Body: PASS. The universal implication is precisely the note's formula.
- Carrier/type: PASS as explicitly delimited. The raw predicate takes arbitrary fields and real T. Its Statement and Fidelity explicitly require T>0 and trace existence for the source interpretation.
- Representative independence: PASS. Changing u,w on cylinder-null sets preserves their BV/trace relations, and modifying m₀ or either trace on cube-null sets preserves the final a.e. assertion. No particular trace representative is selected.
- Characterization: PASS on the source domain, by trace existence and uniqueness as above. It is not an unconditional existence assertion for traces.
- Arbitrary choice: PASS. All witnesses are quantified; there is no chosen fallback trace.

## Vacuity, junk values, and traps

The note discloses two genuine edge cases, which I checked rather than assuming away. If u has no BV initial trace (for example u(t,x)=1/t on 0<t<1, extended arbitrarily elsewhere), the predicate holds vacuously, irrespective of w. At T=0, let u=w=0 and m₀=1: the trace witnesses u0=0 and w0=1 both exist with corresponding equal terminal constants, so the predicate is false even for u=w. These are outside the source domain and are explicitly recorded in the note. They therefore do not contradict its qualified characterization. On the source domain constant u=w=c supplies a nonvacuous example, and constants c≠c′ with m₀=1 give a false instance. No proof of equality is being assumed as a zero-argument proposition.

Integrals and derivatives occur only through the BV relation; L¹ fields, finite carried measures, and C¹ periodic tests make them honest. The predicate does not assert compact support, identify an L∞ dual, or deduce weak subsequences from L¹ boundedness. No theorem or maximality claim has been replaced by this relation.

Verdict: PASS — universal quantification over genuine traces gives the cited equality, and the note explicitly states its vacuous and zero-horizon behavior outside the source domain.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write` on the audited checkout. It reported 995 notes and two repository-wide problems: the built book edition and built status edition are out of date. Its five open-task warnings concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters. It also reported 392 upstream declarations lacking notes. There was no mechanical warning for this note or its listed declarations, and in particular no zero-argument Prop warning in their closures. These unrelated findings were not changed or treated as mathematical evidence for a pass.

The citation key `gomesExistenceStructureFirstOrder2026` was checked against `bibliography/mfgv10_nn.bib` and the local pinned source (hash verified). Audited the actual definitions in `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`, including the project-defined dependency fields shown in the table. No separate challenge was specified for this note. This comparison audits definitions, not a theorem proof or a fresh build; there are no theorem conclusion constants to check except any bound/witness dependencies discussed above. No other panel comparison or seeded-fixture material was read. No audit/approval record or source file was modified.
