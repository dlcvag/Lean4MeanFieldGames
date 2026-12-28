# Fidelity comparison: Optimal-Coupling-Realization-On-Rich-Space

## Premises recorded before opening Lean or challenges

All seven assigned notes have `sources: []` and explicitly identify the material as project definitions or lemmas. There is therefore no printed source theorem whose premises can honestly be reconstructed. Under plan.md section 7 (project lemmas), the following is an independent mathematical specification recorded before reading the statement or implementation, not a quotation attributed to an unavailable source.

For every rich probability space and every pair μ,ν in P₂(E), E a complete separable real normed space, there exist jointly defined square-integrable X,Y with the respective laws μ,ν and ∫‖X−Y‖² dP = W₂(μ,ν)². First obtain an optimal coupling on E×E, then realize it on the fixed rich space. The pair may depend on both laws; this does not assert an optimal Monge map or that one previously fixed X can always be retained.

Citation check: the shared `literature/` collection contains neither the Villani book nor the Carmona–Delarue books informally mentioned in this group of notes. `bibliography/mfgv10_nn.bib` contains `Villani2008`, `Villanithebook`, and `carmona2018probabilistic`; bibliography entries do not verify passages. No source-specific standing assumptions are inferred from those informal references.

## Verdict and correspondence

Verdict: PASS

This is the full realization of an optimal coupling for arbitrary μ,ν in P₂ on the fixed rich probability space. No optimal coupling or optimizer is assumed as an input. The declaration is `lean/AnalysisBase/Transport/RichSpace.lean:108`; its signature is identical after whitespace normalization to `Challenges/AnalysisBase/Transport/RichSpace.lean:46`. The challenge has no solution import. The note properly labels the result a project lemma with no printed theorem attribution.

## Binder inventory

All input variables are universal. X,Y,hX,hY are existential outputs, followed by all three required equalities. The bundle expansions below ensure no cost equality is hidden in the hypotheses.

| Binder or hypothesis | Classification | Scope and mathematical meaning |
|---|---|---|
| `Ω : Type*` | typing | Underlying sample set; universally quantified. |
| `MeasurableSpace Ω` | ruled (plan.md section 7, project lemmas) | Arbitrary sigma algebra; no standard Borel condition on Ω. |
| `P : Measure Ω` | ruled (plan.md section 7, project lemmas) | Universally quantified underlying measure. |
| `IsProbabilityMeasure P` | ruled (plan.md section 7, project lemmas) | Mass one, where present; its `measure_univ` field is P(univ)=1. |
| `E : Type*` | typing | Universally quantified target carrier. |
| `NormedAddCommGroup E` | ruled (plan.md section 14, measure theory and target spaces) | Normed additive group; scalar multiplication is unnecessary. See the independent proof below. |
| `MeasurableSpace E` | typing | Measurable structure on the target. |
| `BorelSpace E` | ruled (plan.md section 7, project lemmas) | That measurable structure equals the Borel sigma algebra. |
| `SecondCountableTopology E` | ruled (plan.md section 7, project lemmas) | Separable metric target; used for the Polish/Borel Wasserstein setting. |
| `CompleteSpace E` | ruled (plan.md section 7, project lemmas) | Complete target; together with separability, Polish. |
| `hP : IsRichSpace P` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Uniform-variable richness, expanded below. |
| `μ : WassersteinSpace 2 E` | ruled (plan.md section 7, project lemmas) | First universally quantified prescribed law. |
| `ν : WassersteinSpace 2 E` | ruled (plan.md section 7, project lemmas) | Second universally quantified prescribed law. |
| `X : Ω → E` | ruled (plan.md section 7, project lemmas) | First existential random variable, after both laws. |
| `Y : Ω → E` | ruled (plan.md section 7, project lemmas) | Second existential random variable, chosen jointly with X. |
| `hX : MemLp X 2 P` | ruled (plan.md section 7, project lemmas) | Existential square-integrability evidence for X. |
| `hY : MemLp Y 2 P` | ruled (plan.md section 7, project lemmas) | Existential square-integrability evidence for Y. |
| `lawOfFun P X hX = μ` | ruled (plan.md section 7, project lemmas) | First conclusion conjunct fixes the first marginal. |
| `lawOfFun P Y hY = ν` | ruled (plan.md section 7, project lemmas) | Second conclusion conjunct fixes the second marginal. |
| `dist μ ν ^ 2 = ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P` | ruled (plan.md section 7, project lemmas) | Exact optimal-cost equality, third conclusion conjunct. |
| `IsRichSpace P`: witness `Γ : Ω → ℝ` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Existential witness inside the project predicate, after P. |
| `IsRichSpace P`: `Measurable Γ` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Actual measurability, not an unconditional pushforward convention. |
| `IsRichSpace P`: `P.map Γ = volume.restrict (Icc 0 1)` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Uniform law on the unit interval; no realization theorem hidden in the definition. |
| `MemLp f 2 P`: a.e. strong measurability | ruled (plan.md section 7, project lemmas) | Included through the definition of eLpNorm, which is infinity when this fails. |
| `MemLp f 2 P`: finite eLpNorm | ruled (plan.md section 7, project lemmas) | At exponent 2 this gives a genuinely integrable squared norm. |
| `WassersteinSpace 2 T`: underlying `ProbabilityMeasure T` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | For every target T used here; the measure and mass-one proof are bundled. |
| `ProbabilityMeasure T`: mass-one proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Its underlying measure has total mass one; this is the only probability subtype property. |
| `WassersteinSpace 2 T`: `HasFiniteMoment 2` proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Exactly finite second moment; no extra regularity, support, or attainment assumption. |
| `HasFiniteMoment`: basepoint `x : T` | ruled (plan.md section 14, measure theory and target spaces) | Existential, not a prescribed center. Equivalent to using zero in a normed group under a finite measure. |
| `HasFiniteMoment`: `MemLp (edist x ·) 2 μ` | ruled (plan.md section 7, project lemmas) | Finite square-distance moment, including measurability; all distances are finite here. |

## Independent proof and generality

The laws μ,ν live on a Polish metric space. Their product is a coupling and has finite squared-distance cost, by ‖x−y‖² ≤ 2‖x‖²+2‖y‖². A minimizing sequence of couplings is tight because its marginals are fixed probability measures on a Polish space. Weak compactness supplies a limit coupling; lower semicontinuity of the nonnegative continuous cost gives a minimizer π. Thus π has the prescribed marginals and cost W₂(μ,ν)². This compactness argument uses tightness of probability measures, not the false claim that arbitrary L¹-bounded functions have a weakly convergent subsequence.

The product E×E is standard Borel. Compose a measurable uniform variable on Ω with a measurable representation of π to obtain Z:Ω→E×E with P.map Z=π. Let X and Y be its two coordinates. Marginal pushforward identities give laws μ and ν. Their finite moments give X,Y in L², and transporting the cost integral through Z gives the exact equality in the conclusion.

The proof uses only the normed-group metric and the Polish property. Scalar multiplication and finite dimension are unnecessary, so the NormedAddCommGroup generalization is justified under plan.md section 14. The intended application is the same lifting of W₂ statements to L² random variables. The ordinary product used internally for realizing π has the correct product Borel structure; the cost is explicitly ‖x−y‖², so its temporary product norm does not replace the Wasserstein cost by a max norm or an unrelated product distance.

The upstream attainment theorem was inspected at `.lake/packages/TauCeti/TauCeti/MeasureTheory/OptimalTransport/Wasserstein/Basic.lean:1015`: it assumes a complete second-countable Borel metric space, a finite first measure and existence of a coupling, and concludes an optimal coupling. Here probability and the product coupling discharge these premises. No source-specific hidden assumption is being imported.

## Witness dependence, defaults and strength

X and Y may depend jointly on both μ and ν, P, its uniform witness, and the choices of π and its measurable representation. The theorem does not retain a preassigned X, assert a Monge map, or claim a canonical selection as the measures vary. There is no constant whose allowable dependence has been enlarged. The coefficient is exactly 1.

`MemLp.sub` makes the cost integrable; no divergent real integral is being interpreted as zero. In the actual proof, finite Wasserstein distance is established before applying toReal to the optimal eLpNorm. The finiteness theorem for WassersteinSpace elements was checked at `.lake/packages/TauCeti/TauCeti/MeasureTheory/OptimalTransport/Wasserstein/Space.lean:407`. Consequently infinity-to-zero does not trivialize the cost identity. The IsRichSpace predicate contains only its three listed components, not attainment or the realization theorem. lawOfFun is fixed by its underlying measure, despite Classical.choose. No safe-law fallback appears in the statement.

Nonvacuity and boundary tests: take the restricted-unit-interval probability space, E=ℝ, μ=δ₀ and ν=δ₁. Constant X=0,Y=1 gives W₂²=1 and integral 1. If μ=ν, a single realization can be used for X=Y, giving exactly zero. Non-Dirac laws are also covered by realizing their optimal joint measure; the quantifier over μ,ν is unrestricted within P₂. Completeness and separability are explicit, not disguised finite-dimensional assumptions. There is no deletion of an endpoint from an all-p statement, and no support, derivative, scalar-duality, or other listed trap applies.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. No note-specific mechanical warning was emitted. It emitted no argument-free Prop/disguised-theorem warning for any of the audited declarations. The global failure was only `docs/ledger.csv is out of date`; the informational count was 401 upstream declarations lacking notes. These record issues are not mathematical hypotheses and were not repaired. This audit inspected statements, definitions, proofs and the pinned dependency sources; it did not run a fresh build, kernel replay, or challenge checker. No other comparison or seeded-test expectation was read.

Form validation: the required `mfg.py audit-form` invocation accepted all seven comparisons, including this one. No audit record was created.
