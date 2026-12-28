# Fidelity comparison — GU-Solution-Regularity

Auditor: codex (OpenAI). Scope: the requested definitions and their constructors, not a proof audit. Source reconstruction below was written before opening any of the ten notes or their Lean declarations. No other comparison was consulted.

## Source premises reconstructed first

Source checked directly: `literature/papers/GomesUcer2026/main.tex`, Problem `prob.mfg` (lines 204–218), Definition `def.strong.sol` (243–282), Theorem `weak.exists` (352–368), Definition `def:u-classes-at-given-m` (380–399), and Notation `sec:note` (500–528). The authoritative registry pin is `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex` (SHA256 22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f). Before opening the notes or Lean I checked the complete diff against that pin: these mathematical passages agree, with only wording and a two-line offset. Line numbers here refer to the local snapshot; labels identify the same passages in the pin. The adjacent older PDF is not interchangeable with either TeX version.

Standing setting: a finite positive time horizon T, the d-dimensional flat torus, Q=(0,T)×T^d, Lebesgue measure and periodic spatial coordinates. H is measurable, and for almost every (t,x), H and its p-gradient are continuous in (p,m), m≥0. Initial data m₀ are continuous and nonnegative; terminal data u_T are C¹. BV functions are considered up to a.e. equality. Their temporal derivatives are finite signed Radon measures, uniquely decomposed into an L¹ density and a singular measure. The spatial derivative is required to be absolutely continuous, with L¹ vector density. Boundary values are interior traces, not pointwise values of a chosen representative. Growth exponents α,β>1 are fixed in the assumptions (lines 603–624); β′=β/(β−1).

Theorem `weak.exists`, equations `integrability.further.m` through `integrability.further.mdu` (356–362), supplies m∈L^β, Du∈L^α, (u_t)⁻∈L^{β′}, and sup over all (s,y)∈[0,T]×T^d of ∫_{s}^{T}∫m(t−s,x−y)|Du(t,x)|^α finite. Negative-part integrability of a measure eliminates its negative singular part. There is one finite bound for the fixed pair, uniform in both shift variables, not a separate arbitrary bound for each shift. The HJ bound is the additional fifth condition, rather than part of these four.

## Binder and hypothesis table

Each structure field below is also the corresponding argument of its `.mk` constructor where that constructor is in scope. Existential witnesses are identified explicitly; no constructor adds a premise. The external source setting is distinguished from actual formal arguments. Repeated coordinate/evaluation binders of the same role are listed by site or role.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| d : ℕ (implicit) | standing | Dimension of the source torus; finite coordinate index. No positive-dimension hypothesis is added. |
| T : ℝ | source | Time horizon; the source interpretation requires T>0. Any wider raw domain is explicitly described by the note. |
| α : ℝ | source | Fixed momentum exponent, α>1 in the source; raw real arguments are documented as totalized. |
| β : ℝ | source | Fixed density exponent, β>1 in the source; raw real arguments are documented as totalized. |
| m : STField d | source | Density representative; nonnegativity is a separate condition, not inferred from its type. |
| Du : STGradient d | source | Spatial weak derivative witness; existential in the classes and IsInitialTrace. |
| ν : SignedMeasure (SpaceTime d) | source | Finite time-derivative measure witness; existential in the classes and IsInitialTrace. |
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
| SingularPartNonneg: ν argument | source | Singular part of the finite time-derivative measure. |
| SingularPartNonneg: A : Set (SpaceTime d) | typing | Setwise expression of nonnegativity of a measure. |
| SingularPartNonneg: MeasurableSet A | typing | Measurable-set domain of the signed measure. |
| timeDerivAC: ν argument | source | Radon–Nikodym density relative to space-time Lebesgue measure. |
| cylinder: T argument; d argument | standing | (0,T)×[0,1)^d is the representative of the open torus cylinder. |
| UnitCube: d argument; coordinate index in Set.pi | typing | Finite product of half-open unit intervals. |
| cylMeasure and cubeMeasure: dimension and horizon arguments | standing | Lebesgue measure restricted to the coordinate fundamental domain. |
| z in volume-a.e. clauses and space-time integrands | typing | Bound evaluation variable; a.e. quantifiers are with respect to the indicated restricted measure. |
| x in cube-a.e. clauses and boundary integrands | typing | Bound spatial evaluation variable; no pointwise claim is substituted for a.e. equality. |


## Source against note; note against Lean

`Definitions.lean:283–304` gives the integrand and all four further bounds. `shiftedEnergy` translates only m, uses t−s, reduces each spatial coordinate modulo 1, and leaves Du at (t,x). The note records the supremum norm and the componentwise L^α condition rather than silently calling it the Euclidean norm. The existential K precedes every shift, and each shift explicitly requires integrability. Both endpoints s=0 and s=T are included. At s=T the integration domain is empty; for any other admissible shift t−s lies in (0,T), so the extension of m to other times is irrelevant.

The source's nonnegative density condition is factored elsewhere, as the note expressly says; this predicate by itself does not impose m≥0. On that density domain the shifted integrand is a.e. nonnegative, so a finite supremum of the ordinary source integrals is equivalent to the stated common finite upper bound with integrability at every shift. The upper-bound condition is not replaced by a bound on junk integrals. For the time derivative, the Jordan negative part of ν=a dz+σ is a⁻ dz+σ⁻, by mutual singularity. Thus “ν⁻ has an L^{β′} density” means exactly σ≥0 and a⁻∈L^{β′}. In particular, positivity of the entire derivative is not being required.

Norm/coordinate verification: for d≥1, ‖p‖∞≤abs(p)₂≤√d ‖p‖∞. Raising to α>1 and multiplying by nonnegative m shows both energy finiteness conditions and their shift-uniformity are equivalent, with K multiplied by at most d^{α/2}. Componentwise L^α is equivalent to vector L^α by finite sums and these inequalities. At d=0 the vector is zero and the gradient/energy clauses reduce consistently. All y∈R^d give precisely torus shifts because fractional parts identify y and y+k. This is a change of coordinates/equivalent norm, not a new analytic assumption.

## Separate definition assessments

- Body: PASS for both shiftedEnergy and SolutionRegularity. The signs, exponents, translated arguments and quantifier order agree with the note and source on the source domain.
- Carrier/type: PASS. The note explicitly discloses arbitrary real exponents, `ofReal` truncation, division at β=1 and absence of standalone nonnegativity. These are not source-range assertions. The pointwise integrand is a real function; the bundle is a proposition about its integrability and bounds.
- Representative independence: PASS in the sense appropriate to each object. The raw integrand can change pointwise when a representative changes; for each fixed s,y, the map (t,x)↦(t−s,fract(x−y)) preserves null sets on the relevant cylinder. Thus its a.e. class and each integral are invariant. This holds for each shift separately and therefore also for the universal bound; a single exceptional set common to uncountably many shifts is unnecessary. The RN density is likewise used only a.e.
- Characterization: PASS for the four bounds, once m≥0 and the source exponents are supplied as disclosed. It is not a solution definition and does not assert that arbitrary ν,Du are derivatives of some u.
- Arbitrary choice: PASS. Fractional parts canonically represent the torus; they do not change torus integrals. RN representatives do not affect the predicates. K is an existential finite bound, not a chosen value affecting another definition.

## Dependence, vacuity, junk values, and traps

Although this is not a theorem, the only bound witness deserves a dependency check: K may depend on T,α,β,m,Du,ν, and d, but not s or y. The source bound likewise concerns a fixed solution and is uniform in shifts; no solution-independent estimate is being asserted. Zero m,Du,ν give a model with K=0; at s=T any valid K must be nonnegative when T≥0. Explicit `Integrable` blocks the Bochner-zero trap even if a shifted product of integrable factors is itself nonintegrable. β>1 makes β−1 nonzero; α>1 avoids interpreting the power at zero with an unintended exponent. There are no derivatives taken by `fderiv`, compact-support or L∞-duality claims, or extraction of weak subsequences from L¹ bounds. This bundle records conditions of the full theorem, not a weakened theorem target.

Verdict: PASS — the four bounds, the shifted integrand and the uniform-in-shift quantifiers are faithful on the explicitly identified source domain.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write` on the audited checkout. It reported 995 notes and two repository-wide problems: the built book edition and built status edition are out of date. Its five open-task warnings concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters. It also reported 392 upstream declarations lacking notes. There was no mechanical warning for this note or its listed declarations, and in particular no zero-argument Prop warning in their closures. These unrelated findings were not changed or treated as mathematical evidence for a pass.

The citation key `gomesExistenceStructureFirstOrder2026` was checked against `bibliography/mfgv10_nn.bib` and the local pinned source (hash verified). Audited the actual definitions in `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`, including the project-defined dependency fields shown in the table. No separate challenge was specified for this note. This comparison audits definitions, not a theorem proof or a fresh build; there are no theorem conclusion constants to check except any bound/witness dependencies discussed above. No other panel comparison or seeded-fixture material was read. No audit/approval record or source file was modified.
