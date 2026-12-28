# Fidelity comparison — GU-Density

Auditor: codex (OpenAI). Scope: the requested definitions and their constructors, not a proof audit. Source reconstruction below was written before opening any of the ten notes or their Lean declarations. No other comparison was consulted.

## Source premises reconstructed first

Source checked directly: `literature/papers/GomesUcer2026/main.tex`, Problem `prob.mfg` (lines 204–218), Definition `def.strong.sol` (243–282), Theorem `weak.exists` (352–368), Definition `def:u-classes-at-given-m` (380–399), and Notation `sec:note` (500–528). The authoritative registry pin is `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex` (SHA256 22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f). Before opening the notes or Lean I checked the complete diff against that pin: these mathematical passages agree, with only wording and a two-line offset. Line numbers here refer to the local snapshot; labels identify the same passages in the pin. The adjacent older PDF is not interchangeable with either TeX version.

Standing setting: a finite positive time horizon T, the d-dimensional flat torus, Q=(0,T)×T^d, Lebesgue measure and periodic spatial coordinates. H is measurable, and for almost every (t,x), H and its p-gradient are continuous in (p,m), m≥0. Initial data m₀ are continuous and nonnegative; terminal data u_T are C¹. BV functions are considered up to a.e. equality. Their temporal derivatives are finite signed Radon measures, uniquely decomposed into an L¹ density and a singular measure. The spatial derivative is required to be absolutely continuous, with L¹ vector density. Boundary values are interior traces, not pointwise values of a chosen representative. Growth exponents α,β>1 are fixed in the assumptions (lines 603–624); β′=β/(β−1).

Definition `def.strong.sol` and Definition `def.weak.sol` both place m in L¹(Q;R₀⁺). This means a measurable representative nonnegative almost everywhere and integrable on Q; it does not impose unit mass or strict positivity. In the later classes, m additionally lies in L^β. Distinguish those later requirements from this L¹ carrier.

## Binder and hypothesis table

Each structure field below is also the corresponding argument of its `.mk` constructor where that constructor is in scope. Existential witnesses are identified explicitly; no constructor adds a premise. The external source setting is distinguished from actual formal arguments. Repeated coordinate/evaluation binders of the same role are listed by site or role.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| d : ℕ (implicit) | standing | Dimension of the source torus; finite coordinate index. No positive-dimension hypothesis is added. |
| T : ℝ | source | Time horizon; the source interpretation requires T>0. Any wider raw domain is explicitly described by the note. |
| β : ℝ | source | Fixed density exponent, β>1 in the source; raw real arguments are documented as totalized. |
| m : STField d | source | Density representative; nonnegativity is a separate condition, not inferred from its type. |
| IsDensity.memLp | source | m∈L^β on the source range β>1; documented ofReal convention otherwise. |
| IsDensity.nonneg | source | m≥0 almost everywhere. |
| cylinder: T argument; d argument | standing | (0,T)×[0,1)^d is the representative of the open torus cylinder. |
| UnitCube: d argument; coordinate index in Set.pi | typing | Finite product of half-open unit intervals. |
| cylMeasure and cubeMeasure: dimension and horizon arguments | standing | Lebesgue measure restricted to the coordinate fundamental domain. |
| z in volume-a.e. clauses and space-time integrands | typing | Bound evaluation variable; a.e. quantifiers are with respect to the indicated restricted measure. |
| x in cube-a.e. clauses and boundary integrands | typing | Bound spatial evaluation variable; no pointwise claim is substituted for a.e. equality. |


## Source against note; note against Lean

The note is about the later L^β density, not just the L¹ density in the base solution definition. Its citations to `def:u-classes-at-given-m` and `maximal-u-exists` contain exactly m∈L^β(Q;R₀⁺). `Definitions.lean:277–279` bundles `MemLp m (ENNReal.ofReal β)` and cylinder-a.e. nonnegativity. Both fields, and hence the `.mk` constructor arguments, match the note. Neither mass normalization nor strict positivity has been added. On the source range β>1 and finite Q, this also implies the L¹ condition of the basic solution setting.

## Separate definition assessments

- Body: PASS. The conjunction is exactly L^β membership and nonnegativity.
- Carrier/type: PASS with the note's explicit exponent convention. On β>1, `ENNReal.ofReal β` is the actual exponent. At β≤0 it becomes 0; `MemLp` then requires a.e. strong measurability and has zero L⁰ seminorm. The note states this and declines to identify it with the paper's density condition. T≤0 similarly gives an empty restricted cylinder; that is outside the positive-horizon source setting.
- Representative independence: PASS. `MemLp` and a.e. nonnegativity are unchanged by cylinder-a.e. equality. Outside-cell values are irrelevant.
- Characterization: PASS for source β>1. For a real scalar function, the measurable/finite-L^β-norm condition together with a.e. nonnegativity is exactly the nonnegative L^β class, represented by functions instead of a quotient.
- Arbitrary choice: PASS. No representative or default density is selected; the note names the exponent conversion explicitly.

## Vacuity, junk values, and traps

m=0 and m=1 on T=1 are witnesses for every β>1; the predicate is not universally true since m=−1 fails nonnegativity. For invalid β=0, the nonnegative function m(t,x)=1/t on 0<t<1 passes the measurable L⁰ clause even though it is not L¹. This is the documented larger raw domain, not a hidden source claim. There are no Bochner identities, derivatives or divisions in this definition. β=∞ is not an omitted source endpoint: the cited power-growth exponent is a finite real >1, and this definition is not presented as a theorem for every Lebesgue exponent. There are no vector-target, compact-support, duality or weak-compactness issues.

Verdict: PASS — it faithfully represents the paper's nonnegative L^β densities on the stated exponent range and openly specifies the wider formal domain.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write` on the audited checkout. It reported 995 notes and two repository-wide problems: the built book edition and built status edition are out of date. Its five open-task warnings concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters. It also reported 392 upstream declarations lacking notes. There was no mechanical warning for this note or its listed declarations, and in particular no zero-argument Prop warning in their closures. These unrelated findings were not changed or treated as mathematical evidence for a pass.

The citation key `gomesExistenceStructureFirstOrder2026` was checked against `bibliography/mfgv10_nn.bib` and the local pinned source (hash verified). Audited the actual definitions in `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`, including the project-defined dependency fields shown in the table. No separate challenge was specified for this note. This comparison audits definitions, not a theorem proof or a fresh build; there are no theorem conclusion constants to check except any bound/witness dependencies discussed above. No other panel comparison or seeded-fixture material was read. No audit/approval record or source file was modified.
