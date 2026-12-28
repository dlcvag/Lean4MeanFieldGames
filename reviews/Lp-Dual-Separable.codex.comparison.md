# Fidelity comparison: Lp-Dual-Separable

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises recorded before opening the note body, Lean, or challenge

Brezis2011 Theorems 4.10 and 4.13, §4.3, and Corollary 3.27, pp. 73–74: for 1<p<∞, Lᵖ is reflexive; if the measure σ-algebra is countably generated, Lᵖ is separable for p<∞; a separable reflexive Banach space has separable dual. Thus its scalar continuous dual is separable. The book measure setting is σ-finite; finite measures are a special case, not a requirement of this conclusion. General arbitrary measure algebras need a separability assumption. At p=1 the dual can be nonseparable L∞ even on (0,1); nothing identifies (L∞)* with L¹.

The cited local editions were checked against bibliography/mfgv10_nn.bib. No other panel comparison or seeded fixture was read.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| α : Type* | typing | Carrier for Ω. |
| [MeasurableSpace α] | standing | Measurable-space structure. |
| μ : Measure α | source | Underlying measure. |
| [IsFiniteMeasure μ] | ruled | Explicit finite-measure restriction under plan.md section 7, recorded decision of 22 November 2026. |
| [IsSeparable μ] | ruled | Measure-algebra separability generalization permitted by plan.md section 14; independent proof below. |
| IsSeparable.exists_countable_measureDense: ∃ 𝒜 | ruled | Countable approximating measurable family; plan.md section 14, proof below. |
| 𝒜.Countable | ruled | Countability in the weaker separability definition; plan.md section 14. |
| MeasureDense.measurable: ∀ S∈𝒜, MeasurableSet S | ruled | Actual measurable approximating sets; plan.md section 14. |
| MeasureDense.approx: every measurable finite-measure S and ε>0 admits T∈𝒜 with μ(S△T)<ofReal ε | ruled | Approximation in measure; plan.md section 14; all S have finite measure here. |
| S in MeasureDense.approx | ruled | Every measurable set; plan.md section 14. |
| ε>0 in MeasureDense.approx | ruled | Every approximation accuracy; plan.md section 14. |
| T in MeasureDense.approx | ruled | Existential approximant, depending on S and ε; plan.md section 14. |
| p : ℝ≥0∞ | typing | Encoding of the source exponent range with explicit guards. |
| [Fact (1 ≤ p)] | typing | Lp normed-space instance; mathematically entailed by hp. |
| hp : 1 < p | source | Strict lower endpoint of the dual-separability theorem. |
| hp_top : p ≠ ⊤ | source | Finite exponent, excluding the infinity endpoint. |
| SeparableSpace of StrongDual ℝ (Lp ℝ p μ) | source | Existence of a countable norm-dense subset of the continuous dual, not merely weak-star density. |

## Source, generalization, and exact Lean comparison

Brezis Theorems 4.11 and 4.13, printed pp. 97–98, identify the scalar dual with Lq for 1<p<∞ and give separability under a countably generated σ-algebra. Corollary 3.27 also gives dual separability from reflexive separability. The note correctly distinguishes its two changes: finite μ is a disclosed restriction, and Mathlib measure separability is weaker than countable generation of the entire σ-algebra. These changes are not mislabeled as typing.

I inspected Mathlib's `IsSeparable` and its `MeasureDense` fields in `MeasureTheory/Measure/SeparableMeasure.lean`. It is exactly existence of a countable family of measurable sets approximating every measurable finite-measure set in symmetric-difference measure. Since μ is finite, the finite-measure guard imposes no further restriction. This is precisely the note's definition, including the dependency of the approximating set on both S and ε. The table expands those upstream bundle fields as an extra check; there is no project-defined bundle in the signature.

Production and challenge coincide. StrongDual is endowed with its norm topology; the result is norm separability of the continuous dual, not the much weaker weak-star separability of a dual unit ball. The redundant Fact (1≤p) supplies Lean's normed Lp instance and does not exclude any p satisfying hp.

## Independent proof of the section 14 generalization

Let q=p/(p−1), so 1<q<∞. Rational-valued simple functions built from the countable measure-dense family form a countable collection. For measurable S and its approximant T, the Lq error of the indicators is μ(S△T)^(1/q). Approximate a general Lq function first by a finite simple function, then approximate each of its measurable level sets by members of the family and each coefficient by a rational number. The finite measure controls coefficient errors. Hence this countable collection is dense in Lq.

On a finite measure space, the scalar Riesz/Radon–Nikodym duality map Lq→(Lp)* is a continuous surjective linear isometry. Its image of a countable dense set is dense, proving dual separability. This proof only uses measure-density, not countable generation of all null subsets, so it covers completed restricted Lebesgue measures needed by the project. It independently justifies the declared generalization under plan.md section 14. Completeness of the σ-algebra is not assumed; the duality theorem works with the usual a.e. quotient.

## Endpoints, definitions, and witnesses

At p=1 the claim fails on Lebesgue [0,1], since (L¹)*=L∞ and the indicators 1_(0,t), 0<t<1, are uncountably 1-separated. At p=∞, L∞ is itself nonseparable by the same family; a Banach space with separable dual is separable (Brezis Theorem 3.26), so its dual is not separable either. The note explicitly gives the latter reason. Neither argument asserts (L∞)*=L¹. The two excluded endpoints are mathematically necessary in this general class.

Definition-body verdict: PASS for the inspected measure separability, Lp quotient, and continuous-dual separability; carrier verdict PASS for the real Banach Lp space at 1<p<∞; representative-independence verdict PASS, its elements are a.e. classes and symmetric-difference measure ignores null changes; characterization verdict PASS, countable norm-density is exactly the stated conclusion; arbitrary-choice verdict PASS, a chosen dense family is only an existential witness and does not assign junk values to functionals. All functions paired in duality have conjugate finite exponents, so Hölder guarantees genuine integrals.

The countable dense subset in the conclusion may depend on μ,p and a witnessing family 𝒜; no canonical choice, common family for every p, or bound on its elements is asserted. Lebesgue measure on [0,1], finite discrete probability spaces, and the zero measure give consistent examples. The theorem does not claim weak sequential compactness of bounded L¹ sets. It supplies the actual full norm-separable dual, rather than separability of a small collection of integral functionals without surjectivity. No derivative or support issue arises.

## Mechanical check and verification scope

`python3 tools/mfg.py coherence` printed no warning for this note or target and no nullary-Prop warning. It exited 1 for stale generated book and ledger data, and its three task warnings concern GPSM15/GPSM16. I did not rewrite these files. The production signature is identical to the independent challenge after whitespace normalization. This is a fidelity audit, not a claim of a fresh build or kernel replay. No other panel comparison or seeded fixture was read, and no audit command or git write was run.

Verdict: PASS
The finite-measure restriction is disclosed, the weaker separability notion matches the note and has an independent proof, and both endpoint exclusions and the continuous-dual topology are correct.
