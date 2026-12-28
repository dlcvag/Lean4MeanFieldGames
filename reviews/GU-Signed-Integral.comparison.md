# Fidelity comparison — GU-Signed-Integral

Auditor: codex (OpenAI). Scope: the requested definitions and their constructors, not a proof audit. Source reconstruction below was written before opening any of the ten notes or their Lean declarations. No other comparison was consulted.

## Source premises reconstructed first

Source checked directly: `literature/papers/GomesUcer2026/main.tex`, Problem `prob.mfg` (lines 204–218), Definition `def.strong.sol` (243–282), Theorem `weak.exists` (352–368), Definition `def:u-classes-at-given-m` (380–399), and Notation `sec:note` (500–528). The authoritative registry pin is `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex` (SHA256 22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f). Before opening the notes or Lean I checked the complete diff against that pin: these mathematical passages agree, with only wording and a two-line offset. Line numbers here refer to the local snapshot; labels identify the same passages in the pin. The adjacent older PDF is not interchangeable with either TeX version.

Standing setting: a finite positive time horizon T, the d-dimensional flat torus, Q=(0,T)×T^d, Lebesgue measure and periodic spatial coordinates. H is measurable, and for almost every (t,x), H and its p-gradient are continuous in (p,m), m≥0. Initial data m₀ are continuous and nonnegative; terminal data u_T are C¹. BV functions are considered up to a.e. equality. Their temporal derivatives are finite signed Radon measures, uniquely decomposed into an L¹ density and a singular measure. The spatial derivative is required to be absolutely continuous, with L¹ vector density. Boundary values are interior traces, not pointwise values of a chosen representative. Growth exponents α,β>1 are fixed in the assumptions (lines 603–624); β′=β/(β−1).

The VI definition (lines 329–346) includes ∫μ du_t. For a finite signed measure σ and a test f integrable with respect to its total variation, its ordinary integral is ∫f dσ⁺−∫f dσ⁻. The VI tests μ are continuous on compact Q closure, hence bounded and integrable against finite derivative measures. Only the first space-time VI integral is allowed to be extended; the signed-measure term is finite. A general signed integral has an integrability domain; divergent terms must not silently become zero.

## Binder and hypothesis table

Each structure field below is also the corresponding argument of its `.mk` constructor where that constructor is in scope. Existential witnesses are identified explicitly; no constructor adds a premise. The external source setting is distinguished from actual formal arguments. Repeated coordinate/evaluation binders of the same role are listed by site or role.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| d : ℕ (implicit) | standing | Dimension of the source torus; finite coordinate index. No positive-dimension hypothesis is added. |
| ν : SignedMeasure (SpaceTime d) | source | Finite signed measure, expressed via its unique Jordan decomposition. |
| f : STField d | source | Real-valued integrand, with totalized behavior explicitly specified by the note. |
| z in both Bochner integrals | typing | Variable of integration; the measures are the two Jordan parts. |


## Source against note; note against Lean

The source uses ∫μ du_t in `weak-sol` and specifies that all terms except the first space-time integral are finite. Its notation section supplies the Jordan decomposition. `Definitions.lean:93–95` subtracts the Bochner integral against the negative Jordan part from the integral against the positive Jordan part. The note states that formula and, in its Statement itself, explicitly gives the Bochner fallback convention. It does not pretend the resulting real-valued operation is an extended integral for arbitrary f.

For f integrable against the total variation ν⁺+ν⁻, both parts are integrable and the formula is exactly the usual finite signed integral. Conversely, integrability for both parts gives total-variation integrability by additivity of the nonnegative integral of abs(f). In the paper's actual use f is continuous on the compact cylinder closure, ν is finite and carried by that cylinder, and the norm of f is therefore integrable for each Jordan part. This justifies the source operation without imposing global boundedness of f.

## Separate definition assessments

- Body: PASS. Exactly the displayed difference of Jordan-part integrals.
- Carrier/type: PASS. A finite signed measure and arbitrary real function give a total real-valued operation; the note explicitly distinguishes its natural integrability domain from that totalization.
- Representative independence: PASS relative to the correct measure, namely the total variation of ν. It is not invariant under mere space-time Lebesgue-a.e. equality for singular ν, and the note does not claim that it is. For example, with ν a Dirac mass at z₀, changing f(z₀) changes its integral despite preserving Lebesgue-a.e. equality. In the BV and VI uses continuous test functions provide their actual well-defined values at such points.
- Characterization: PASS on total-variation-integrable functions. Outside that domain it characterizes the explicitly declared totalized formula, not an extended signed integral.
- Arbitrary choice: PASS. The Jordan decomposition is unique; there is no chosen decomposition or `Classical.choose` witness affecting the value. The Bochner zero fallback is genuine and explicitly disclosed.

## Vacuity, junk values, and traps

I checked the fallback with ν equal to restricted volume on (0,1)×[0,1), regarded as a finite positive signed measure, and f(t,x)=1/t on that cylinder. The classical nonnegative integral is +∞, but the formal value is 0−0=0 because the positive-part Bochner integral is nonintegrable. This is precisely the example behavior stated by the note; it is not used to justify an identity in the source's admissible test domain. The zero measure and bounded constant functions give nonempty ordinary cases. The source term ∫μ du_t is not the exceptional extended VI integral. There is no derivative, division, compact-support condition, duality claim, or compactness inference in this definition, and no theorem conclusion is weakened.

Verdict: PASS — the note accurately specifies the totalization and proves its relevance only on the source's integrable signed-measure test domain.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write` on the audited checkout. It reported 995 notes and two repository-wide problems: the built book edition and built status edition are out of date. Its five open-task warnings concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters. It also reported 392 upstream declarations lacking notes. There was no mechanical warning for this note or its listed declarations, and in particular no zero-argument Prop warning in their closures. These unrelated findings were not changed or treated as mathematical evidence for a pass.

The citation key `gomesExistenceStructureFirstOrder2026` was checked against `bibliography/mfgv10_nn.bib` and the local pinned source (hash verified). Audited the actual definitions in `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`, including the project-defined dependency fields shown in the table. No separate challenge was specified for this note. This comparison audits definitions, not a theorem proof or a fresh build; there are no theorem conclusion constants to check except any bound/witness dependencies discussed above. No other panel comparison or seeded-fixture material was read. No audit/approval record or source file was modified.
