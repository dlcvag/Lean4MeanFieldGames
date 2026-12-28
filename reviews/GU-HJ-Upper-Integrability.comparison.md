# Fidelity comparison — GU-HJ-Upper-Integrability

Auditor: codex (OpenAI). Scope: the requested definitions and their constructors, not a proof audit. Source reconstruction below was written before opening any of the ten notes or their Lean declarations. No other comparison was consulted.

## Source premises reconstructed first

Source checked directly: `literature/papers/GomesUcer2026/main.tex`, Problem `prob.mfg` (lines 204–218), Definition `def.strong.sol` (243–282), Theorem `weak.exists` (352–368), Definition `def:u-classes-at-given-m` (380–399), and Notation `sec:note` (500–528). The authoritative registry pin is `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex` (SHA256 22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f). Before opening the notes or Lean I checked the complete diff against that pin: these mathematical passages agree, with only wording and a two-line offset. Line numbers here refer to the local snapshot; labels identify the same passages in the pin. The adjacent older PDF is not interchangeable with either TeX version.

Standing setting: a finite positive time horizon T, the d-dimensional flat torus, Q=(0,T)×T^d, Lebesgue measure and periodic spatial coordinates. H is measurable, and for almost every (t,x), H and its p-gradient are continuous in (p,m), m≥0. Initial data m₀ are continuous and nonnegative; terminal data u_T are C¹. BV functions are considered up to a.e. equality. Their temporal derivatives are finite signed Radon measures, uniquely decomposed into an L¹ density and a singular measure. The spatial derivative is required to be absolutely continuous, with L¹ vector density. Boundary values are interior traces, not pointwise values of a chosen representative. Growth exponents α,β>1 are fixed in the assumptions (lines 603–624); β′=β/(β−1).

Equation `integrability.further.H` (365–368) requires (−u_t+H(t,x,Du,0))⁺∈L^{β′}(Q). The argument is a signed measure: its positive singular part must vanish, and its positive absolutely continuous density must belong to L^{β′}. With du_t=a dxdt+σ this is σ≥0 and (−a+H(·,Du,0))⁺∈L^{β′}. For literal signed-measure subtraction the Hamiltonian density must be locally integrable. No strict positivity of m is involved; the Hamiltonian is evaluated at density zero.

## Binder and hypothesis table

Each structure field below is also the corresponding argument of its `.mk` constructor where that constructor is in scope. Existential witnesses are identified explicitly; no constructor adds a premise. The external source setting is distinguished from actual formal arguments. Repeated coordinate/evaluation binders of the same role are listed by site or role.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| d : ℕ (implicit) | standing | Dimension of the source torus; finite coordinate index. No positive-dimension hypothesis is added. |
| T : ℝ | source | Time horizon; the source interpretation requires T>0. Any wider raw domain is explicitly described by the note. |
| β : ℝ | source | Fixed density exponent, β>1 in the source; raw real arguments are documented as totalized. |
| H : SpaceTime d → Point d → ℝ → ℝ | source | Hamiltonian; source density arguments are nonnegative. Off-domain extension is not source data. |
| Du : STGradient d | source | Spatial weak derivative witness; existential in the classes and IsInitialTrace. |
| ν : SignedMeasure (SpaceTime d) | source | Finite time-derivative measure witness; existential in the classes and IsInitialTrace. |
| HJUpperIntegrability.timeDeriv_singular_nonneg | source | The positive part of −du_t+H dz has no singular mass. |
| HJUpperIntegrability.posPart_memLp | source | Positive part of −u_t^ac+H(z,Du,0) belongs to L^{β′}. |
| posPart_memLp: z : SpaceTime d | typing | Evaluation point of the positive-density function. |
| SingularPartNonneg: ν argument | source | Singular part of the finite time-derivative measure. |
| SingularPartNonneg: A : Set (SpaceTime d) | typing | Setwise expression of nonnegativity of a measure. |
| SingularPartNonneg: MeasurableSet A | typing | Measurable-set domain of the signed measure. |
| timeDerivAC: ν argument | source | Radon–Nikodym density relative to space-time Lebesgue measure. |
| betaConj: β argument | source | β/(β−1); source range β>1, totalized edge cases stated in the note. |
| cylinder: T argument; d argument | standing | (0,T)×[0,1)^d is the representative of the open torus cylinder. |
| UnitCube: d argument; coordinate index in Set.pi | typing | Finite product of half-open unit intervals. |
| cylMeasure and cubeMeasure: dimension and horizon arguments | standing | Lebesgue measure restricted to the coordinate fundamental domain. |
| z in volume-a.e. clauses and space-time integrands | typing | Bound evaluation variable; a.e. quantifiers are with respect to the indicated restricted measure. |
| x in cube-a.e. clauses and boundary integrands | typing | Bound spatial evaluation variable; no pointwise claim is substituted for a.e. equality. |


## Source against note; note against Lean

Equation `integrability.further.H` concerns the positive part of a measure. Writing du_t=a dz+σ, and assuming H(z,Du,0) is locally integrable, the positive part of −du_t+H dz is (−a+H)⁺ dz plus (−σ)⁺. It has an L^{β′} density exactly when σ≥0 and (−a+H)⁺ belongs to L^{β′}. These are precisely the two fields at `Definitions.lean:308–314`; H is evaluated at density 0, not m. The note explicitly states those fields and explicitly says that H integrability or even measurability of its negative part is not supplied by this raw predicate.

On the actual source domain that limitation is harmless for this bound. Basic power growth gives lower and upper estimates for H(z,0,0) by multiples of V. Integrate the bound on DpH along the line from 0 to p, then apply Young's inequality to V^{(α−1)/α}‖p‖. This yields abs(H(z,p,0)) ≤ C′(V(z)+‖p‖^α). With Du∈L^α, V∈L^{β′}, β′>1, and finite cylinder volume, the composed Hamiltonian is in L¹. This is my verification of the contextual integrability implication, not an assumption extracted from the Lean predicate itself.

## Separate definition assessments

- Body: PASS. The singular sign and positive-density bound are the correct decomposition clauses; the sign is not reversed.
- Carrier/type: PASS as stated. Arbitrary real β and arbitrary H,Du,ν are accepted by the raw predicate, with the note's explicit denominator/exponent and measure-versus-function caveats. The source meaning requires β>1, genuine derivative data, and an integrable Hamiltonian density.
- Representative independence: PASS. The RN density is unique Lebesgue-a.e.; changing its representative or Du on a cylinder-null set preserves the `MemLp` assertion. Singular positivity is intrinsic to ν. The meaningful source instances have ν carried by Q through the BV relation; for arbitrary noncarried ν the raw predicate, as stated, asks for positivity of its whole singular part.
- Characterization: PASS for the factored positive-density predicate in the note; it is equivalent to the source positive-measure bound under the source regularity and growth conditions, by the decomposition and integrability arguments above. It does not purport to construct a signed measure for arbitrary H.
- Arbitrary choice: PASS. `rnDeriv` uses a representative, but only its a.e. class enters this bound. No `Classical.choose` hypothesis or zero-argument proposition is present.

## Vacuity, junk values, and traps

For ν=0, Du=0 and H=p²−r, the positive function is zero, so the bound is nonempty. Conversely take ν a negative Dirac mass at an interior point: the singular sign fails, as it must for the positive part of −ν. To test the missing integrability caveat, take ν=0, Du=0 and H=−1/abs(t−1/2), assigning a finite value at the singular time. The formal positive part is zero, although H is not locally integrable. This does not contradict the note, which explicitly says it states only the two clauses; it shows why the source assumptions in the preceding paragraph are essential. At β=1, β/(β−1)=0 by totalized division, also explicitly stated by the note. This is not used at source exponents. No arbitrary `fderiv`, compact-support mistake, duality or weak-L¹ compactness claim occurs.

Verdict: PASS — the factored condition matches the note, and its source measure interpretation is justified on the paper's actual growth/regularity domain rather than asserted for arbitrary data.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write` on the audited checkout. It reported 995 notes and two repository-wide problems: the built book edition and built status edition are out of date. Its five open-task warnings concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters. It also reported 392 upstream declarations lacking notes. There was no mechanical warning for this note or its listed declarations, and in particular no zero-argument Prop warning in their closures. These unrelated findings were not changed or treated as mathematical evidence for a pass.

The citation key `gomesExistenceStructureFirstOrder2026` was checked against `bibliography/mfgv10_nn.bib` and the local pinned source (hash verified). Audited the actual definitions in `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`, including the project-defined dependency fields shown in the table. No separate challenge was specified for this note. This comparison audits definitions, not a theorem proof or a fresh build; there are no theorem conclusion constants to check except any bound/witness dependencies discussed above. No other panel comparison or seeded-fixture material was read. No audit/approval record or source file was modified.
