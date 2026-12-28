# Fidelity comparison: Ito-Class-Closed

## Source premises (recorded first)

Source premises reconstructed before opening the note body, Lean or challenge: Øksendal, literature/books/foundations/Oksendal2003.pdf, Definition 3.1.4, p. 25, and construction pp. 26–29. Fix a probability space carrying scalar Brownian motion, its completed past filtration F_t, and an interval [S,T] with 0 ≤ S < T. V(S,T) consists of all jointly Borel×F measurable real processes, adapted at every t, with E ∫_S^T f² dt finite. Elementary integrands have finitely many left-endpoint measurable coefficients on consecutive deterministic time intervals. The construction approximates every V integrand in the product L² norm. Closedness of an appropriately represented adapted L² subspace is an auxiliary assertion rather than a separately numbered theorem here; product-a.e. representatives need care because adaptedness is stated at every time.

## Verdict and comparison

Verdict: PASS

This is correctly tagged and explained as a project lemma: the source defines V and constructs approximations but does not print this closedness theorem. The two conclusions match `Challenges/AnalysisBase/Stochastic/ItoClass.lean:24` and its following target. The note states S≤T, while Lean also admits S>T; then the restricted time measure vanishes and both conclusions remain true. This adds a harmless empty-interval case and removes no source case.

The arbitrary measure and uncompleted filtration are legitimate generalizations under plan.md section 14, established by the proof below. In particular, the argument must produce a jointly measurable representative adapted at *every* time; simply choosing an arbitrary product-a.e. representative would not suffice.

## Binder and hypothesis inventory

Both theorems have the same outer binders. Fields of the subspace definition and of the elementary generators are expanded here; there is no Brownian hypothesis.

| Binder or hypothesis | Classification |
|---|---|
| `Ω : Type*`, universe level | typing |
| `mΩ : MeasurableSpace Ω` | standing |
| `ℱ : Filtration ℝ≥0 mΩ`, arbitrary filtration, without completion | ruled (plan.md section 14, general measure theory; proof below) |
| Filtration's time-indexed sigma algebras, monotonicity and containment in `mΩ` | standing |
| `P : Measure Ω`, not assumed finite or s-finite | ruled (plan.md section 14, general measure theory; proof and conventions below) |
| `S : ℝ≥0` | source |
| `T : ℝ≥0`, with no Lean ordering hypothesis | ruled (plan.md section 14, empty-interval extension; proof below) |
| `itoClass.carrier`: `F : Lp ℝ 2 ((timeVolume S T).prod P)` | ruled (owner’s recorded decision in docs/STOCHASTIC_PLAN.md, ST2, L² classes) |
| Witness `f : ℝ≥0 → Ω → ℝ` in the carrier | source |
| `Measurable (Function.uncurry f)` | source |
| `Adapted ℱ f`, for every time | source |
| `F =ᵐ[(timeVolume S T).prod P] Function.uncurry f` | typing |
| `itoClass.zero_mem'` | typing |
| `itoClass.add_mem'`, with arbitrary members F,G and their witnesses | typing |
| `itoClass.smul_mem'`, with arbitrary scalar c and member F | typing |
| `ElementaryGen.a : ℝ≥0` | source |
| `ElementaryGen.b : ℝ≥0` | source |
| `ElementaryGen.e : Ω → ℝ` | source |
| `ElementaryGen.le_a : S ≤ a` | source |
| `ElementaryGen.a_le_b : a ≤ b` | source |
| `ElementaryGen.b_le : b ≤ T` | source |
| `ElementaryGen.measurable_e : Measurable[ℱ a] e` | source |
| `ElementaryGen.bounded_e : ∃ C : ℝ, ∀ ω, abs (e ω) ≤ C` | source |
| Finite coefficient family `ElementaryGen ℱ S T →₀ ℝ` in `elementaryEmbedding` | typing |
| Generator `MemLp` test in `ElementaryGen.toLp`, with zero otherwise | ruled (plan.md section 7, explicitly disclosed project convention in Elementary-Processes; proof below) |
| Range members and topological-closure quantifiers in `elementaryClosure` | typing |

## Definition checks

Inspected `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64` onward and the linked notes `Ito-Class` and `Elementary-Processes`.

Body: PASS for the stated definitions. `timeVolume` is restricted Lebesgue measure on the nonnegative axis; singleton endpoints have measure zero. `itoClass` requires existence of a globally jointly measurable, everywhere adapted representative of an L² class. Its zero/addition/scalar fields prove linear-subspace closure and assume no analytic theorem. `elementaryClosure` is the topological closure of the range of the linear combination of individual generator classes, exactly as the linked note now specifies.

Carrier/type: PASS. This is a subspace of scalar real L², a metric space for every measure. Probability and finiteness are unnecessary for the closedness proof. When P is not s-finite, Mathlib's product is zero, not the general classical product construction; this is explicitly stated in the linked `Ito-Class` Statement. The target must be read with that definition.

Representative independence: PASS for membership in `itoClass` and membership in the closure. An a.e.-equal L² representative preserves the existential condition. The elementary embedding is a map on *formal combinations of generators*. For infinite measures it need not depend only on their summed pointwise process; the linked `Elementary-Processes` Statement expressly records this. The target makes no false descent assertion about that map.

Characterization: PASS in the source probability setting. Bounded generators span the bounded elementary processes after refining the finite endpoint set, and bounded truncations recover the closure of the source's square-integrable elementary processes. The note does not claim that inclusion alone is density, or that its arbitrary-measure conventions are the source's V without qualification.

Arbitrary choice/junk: PASS for these targets. A non-L² generator contributes the zero class, which really belongs to `itoClass`; there is no integral identity being proved by that fallback. For example, with counting measure on N, constant coefficient one on [0,1) is not L² and maps to zero. This demonstrates the disclosed convention without invalidating the inclusion. With counting measure on R, P is not s-finite and the entire ambient product-L² space collapses to zero. This too is explicitly disclosed by the linked definition, rather than silently used as classical integration. The theorem remains valid in the nondegenerate probability setting.

## Independent proof sketch and quantifier check

Take any sequence F_k in V converging in L² to F and choose representatives f_k with the required joint measurability and adaptation. L² convergence implies convergence in measure on the product measure. A subsequence converges product-a.e. to F; this extraction works for arbitrary measures, as confirmed in `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean:266`.

Define f(t,ω) as the limit of that subsequence wherever it converges, and zero otherwise. The convergence set is described by the real Cauchy criterion with countably many inequalities. Thus f is jointly measurable, and for *every fixed t* its section is measurable for ℱ_t, using the same measurable limit-or-zero operation on the adapted sections. On the full product-measure convergence set it equals F. This proves sequential closedness, hence closedness in L². No completion of ℱ_t and no assertion that all sections of an arbitrary product-null set are null are used. Mathlib's measurable `limUnder` construction supplies an equivalent fixed default outside convergence.

For a generator, its actual process is jointly measurable. At times in [a,b), measurability follows from ℱ_a≤ℱ_t; at other times it is zero. If its `MemLp` branch succeeds, this process witnesses membership; otherwise the zero process does. Finite linear combinations therefore belong to V, and closedness gives the closure inclusion. If S>T, there are no ordered generators and the time measure is zero. If S=T, all generator processes vanish and the same conclusions hold.

The representative witness may depend on the limiting L² class, the sequence and the filtration; the theorem asserts closedness, not a canonical representative. No uniform constant or source-restricted witness dependency is added. Zero is always an inhabitant; on a one-point probability space, constant one over a positive time interval is also a nonzero member, so this is not merely a theorem about an empty or zero class.

## Readability, target strength and traps

The target says exactly closedness and inclusion. It does not purport to prove the reverse density inclusion or construct an Itô integral. Strong L² convergence, not boundedness in L¹ or weak sequential compactness, drives the proof. There are no derivative, compact-support, duality or division-by-zero issues; the scalar target is complete and separable as required.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It reported two global problems: the built book edition and built status edition are out of date. It also reported 430 upstream declarations without notes. It printed no statement-specific warning, in particular no argument-free `Prop` warning for this target. Those book problems were not repaired, because this audit may change only its comparisons. Direct inspection of the definitions found no fixed proposition smuggled in as a hypothesis.

The named target declarations are currently in the indicated challenge, with `sorry`; no corresponding solution module exists under `lean/AnalysisBase/Stochastic` in this checkout. This is a fidelity verdict on the statements, not certification of implemented proofs. No build, audit recording, approval, or Git write was performed. No other comparison or seeded-test expectation was read.

The source was checked in the local registered PDF; `MR2001996` resolves to the sixth edition, 2003, in `bibliography/mfgv10_nn.bib`. Source premises above were written before opening the note body, challenge or specification. `mfg.py audit-form` was run on all four requested comparisons and accepted each form (PASS).
