# Fidelity comparison: L2-Law-Wasserstein-Stability

## Premises recorded before opening Lean or challenges

All seven assigned notes have `sources: []` and explicitly identify the material as project definitions or lemmas. There is therefore no printed source theorem whose premises can honestly be reconstructed. Under plan.md section 7 (project lemmas), the following is an independent mathematical specification recorded before reading the statement or implementation, not a quotation attributed to an unavailable source.

For every probability space (Ω,P), complete separable real normed target E, and strongly measurable square-integrable X,Y:Ω→E, their pushforward laws have finite second moments, agree when X=Y almost everywhere, and satisfy W₂(law X,law Y)² ≤ ∫‖X−Y‖² dP. Passing to L² classes gives Lipschitz constant 1. For targets E,F, use the Euclidean product norm and the sum of the two squared differences. Totalized law maps should satisfy these claims only on their square-integrable domain.

Citation check: the shared `literature/` collection contains neither the Villani book nor the Carmona–Delarue books informally mentioned in this group of notes. `bibliography/mfgv10_nn.bib` contains `Villani2008`, `Villanithebook`, and `carmona2018probabilistic`; bibliography entries do not verify passages. No source-specific standing assumptions are inferred from those informal references.

## Verdict and correspondence

Verdict: PASS

The six claims are faithful project lemmas. The note expressly restricts both total-law bounds to L² inputs. It does not assert global continuity of the totalized functions. The informal Carmona–Delarue attribution cannot be checked in the holdings and is not used as evidence for this verdict.

The declarations are in `lean/AnalysisBase/Transport/LawOfL2.lean:132`, `:142`, `:153`, `:161`, `:238`, and `:247`. Each has the identical whitespace-normalized signature in `Challenges/AnalysisBase/Transport/LawOfL2.lean` (respectively lines 34, 42, 50, 57, 107, 115). Challenge imports are Mathlib and the law Spec, not the implementation. All conclusions, including both total-law inequalities, are the advertised results.

## Binder inventory

Rows apply at each occurrence in the named declarations, not as additional hypotheses. F and its instances occur only in pair estimates. The a.e.-congruence declaration omits second countability and completeness; the other five have them. Because no printed source is claimed, mathematical hypotheses are classified under the project-lemma ruling rather than falsely labeled source premises.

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
| `F : Type*` | typing | Universally quantified target carrier. |
| `NormedAddCommGroup F` | ruled (plan.md section 14, measure theory and target spaces) | Normed additive group; scalar multiplication is unnecessary. See the independent proof below. |
| `MeasurableSpace F` | typing | Measurable structure on the target. |
| `BorelSpace F` | ruled (plan.md section 7, project lemmas) | That measurable structure equals the Borel sigma algebra. |
| `SecondCountableTopology F` | ruled (plan.md section 7, project lemmas) | Separable metric target; used for the Polish/Borel Wasserstein setting. |
| `CompleteSpace F` | ruled (plan.md section 7, project lemmas) | Complete target; together with separability, Polish. |
| `X : Ω → E` | ruled (plan.md section 7, project lemmas) | Universal in a.e. congruence and the single-variable estimates. |
| `Y : Ω → E` | ruled (plan.md section 7, project lemmas) | Universal in the same three statements. |
| `hX : MemLp X 2 P` | ruled (plan.md section 7, project lemmas) | Required even for the total-law estimate. |
| `hY : MemLp Y 2 P` | ruled (plan.md section 7, project lemmas) | Required even for the total-law estimate. |
| `h : X =ᵐ[P] Y` | ruled (plan.md section 7, project lemmas) | Only lawOfFun_congr_ae; actual a.e. equality. |
| `θ₁ : Lp E 2 P` | ruled (plan.md section 7, project lemmas) | First universally quantified equivalence class in dist_lawOfLp_le. |
| `θ₂ : Lp E 2 P` | ruled (plan.md section 7, project lemmas) | Second equivalence class. |
| `Lp`: underlying `AEEqFun` | ruled (plan.md section 7, project lemmas) | A.e. equivalence class of a.e. strongly measurable functions. |
| `Lp`: finite eLpNorm membership | ruled (plan.md section 7, project lemmas) | The subtype property supplies the second moment; no chosen representative assumption. |
| `X₁ : Ω → E` | ruled (plan.md section 7, project lemmas) | Universal in both pair estimates. |
| `hX₁ : MemLp X₁ 2 P` | ruled (plan.md section 7, project lemmas) | Separate square-integrability proof for this component. |
| `X₂ : Ω → E` | ruled (plan.md section 7, project lemmas) | Universal in both pair estimates. |
| `hX₂ : MemLp X₂ 2 P` | ruled (plan.md section 7, project lemmas) | Separate square-integrability proof for this component. |
| `Y₁ : Ω → F` | ruled (plan.md section 7, project lemmas) | Universal in both pair estimates. |
| `hY₁ : MemLp Y₁ 2 P` | ruled (plan.md section 7, project lemmas) | Separate square-integrability proof for this component. |
| `Y₂ : Ω → F` | ruled (plan.md section 7, project lemmas) | Universal in both pair estimates. |
| `hY₂ : MemLp Y₂ 2 P` | ruled (plan.md section 7, project lemmas) | Separate square-integrability proof for this component. |
| `MemLp f 2 P`: a.e. strong measurability | ruled (plan.md section 7, project lemmas) | Included through the definition of eLpNorm, which is infinity when this fails. |
| `MemLp f 2 P`: finite eLpNorm | ruled (plan.md section 7, project lemmas) | At exponent 2 this gives a genuinely integrable squared norm. |
| `WassersteinSpace 2 T`: underlying `ProbabilityMeasure T` | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | For every target T used here; the measure and mass-one proof are bundled. |
| `ProbabilityMeasure T`: mass-one proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Its underlying measure has total mass one; this is the only probability subtype property. |
| `WassersteinSpace 2 T`: `HasFiniteMoment 2` proof | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Exactly finite second moment; no extra regularity, support, or attainment assumption. |
| `HasFiniteMoment`: basepoint `x : T` | ruled (plan.md section 14, measure theory and target spaces) | Existential, not a prescribed center. Equivalent to using zero in a normed group under a finite measure. |
| `HasFiniteMoment`: `MemLp (edist x ·) 2 μ` | ruled (plan.md section 7, project lemmas) | Finite square-distance moment, including measurability; all distances are finite here. |
| `WithLp 2 (E × F)`: first coordinate in E | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Underlying product coordinate. |
| `WithLp 2 (E × F)`: second coordinate in F | ruled (docs/SPEC_CHANGES.md, 19 December 2026 transport definitions) | Underlying product coordinate; product norm is the square-root of the sum of squares. |
| `fact_one_le_two.out : 1 ≤ (2 : ℝ≥0∞)` | typing | Proved instance for Wasserstein metric machinery, not an assumed theorem. |

## Independent proof and allowed generality

For a.e.-equal X,Y, inverse images of each Borel set agree modulo P-null sets, hence their pushforward measures agree. Injectivity of the probability-measure and Wasserstein subtype coercions gives equality of the bundled laws.

For arbitrary X,Y in L², the pushforward of P by ω ↦ (X(ω),Y(ω)) is a coupling of their laws. Its squared transport cost is ∫‖X−Y‖². Taking the infimum over couplings proves the single-law inequality. The norm in L² is the square root of that integral; passing to equivalence classes therefore proves the estimate for θ₁,θ₂. For pairs, apply the same coupling argument to the Euclidean product and use
‖(X₁−X₂,Y₁−Y₂)‖² = ‖X₁−X₂‖² + ‖Y₁−Y₂‖².
Each term is integrable, so splitting the integral is justified. On the hypotheses of the two safe-law statements, every defining branch reduces to the genuine law; the same bounds follow.

This argument uses a normed additive group, not scalar multiplication. That mild Lean generalization is justified by plan.md section 14 and serves the same joint state/control law use as the note. Dropping completeness/separability from the a.e. identity is also justified: equality of pushforwards uses neither. The note's normed-space instances are all covered. The normed-group generality is not used to extend the note's additional remark about equality for constant translations: in real Banach spaces that remark follows from Jensen applied to any coupling's mean difference.

## Definitions, choices, constants and traps

`lawOfFun` chooses a finite-moment bundle whose underlying measure is exactly P.map X. `lawOfFun_toMeasure` proves this, and subtype injectivity makes the choice unique as a law. `lawOfLp` is independent of its representative by a.e. congruence. `pairLaw` uses `WithLp 2`, not the max-norm product. `safeLaw` and `safePairLaw` are explicitly δ₀ off their specified domains. None of their off-domain values enters these theorems.

The numerical constant is exactly 1 and depends on no variable, dimension, or law. There are no existential constants or witnesses. L² membership supplies a.e. strong measurability as well as finiteness: in this Mathlib pin, `MemLp` is a finite-eLpNorm predicate, and eLpNorm is infinity for a map that is not a.e. strongly measurable. Thus the absence of a separate measurability conjunct in the printed definition is harmless. `MemLp.sub` makes every squared difference integrable. The conversion of the extended Wasserstein distance to a real number is safe: both laws have finite second moments, so the distance is finite. No divergent integral, infinity-to-zero conversion, derivative default, or division by zero is being exploited.

Nonvacuity: use a one-point probability space, E=F=ℝ and constant maps. X=0,Y=1 gives equality 1=1; two pairs differing by (1,1) give squared cost 2, detecting an accidental max norm. Zero variables give the endpoint equality 0=0. As an adversarial boundary test, on (0,1) with Lebesgue measure the non-L² variable t ↦ t^(−1/2) is sent to δ₀ by safeLaw; no estimate for arbitrary non-L² inputs is claimed. This is a fixed p=2 result for the explicitly identified L²/W₂ use, not an unannounced deletion of p=∞ from an all-p theorem.

All hypotheses have ordinary probability/metric meanings. There is no compact-support, duality, or weak-L¹ compactness claim. The vector-valued requirements are sufficient and the targets include the full pair and quotient statements.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. Two note/task warnings were emitted: this note is proved while TRANSPORT-L2-LAW-WASSERSTEIN remains claimed, and Law-Realization-On-Rich-Space is proved while TRANSPORT-RICH-SPACE-REALIZATION remains claimed. These are task-status warnings, not mathematical objections. It emitted no argument-free Prop/disguised-theorem warning for any of the audited declarations. The global failure was only `docs/ledger.csv is out of date`; the informational count was 401 upstream declarations lacking notes. These record issues are not mathematical hypotheses and were not repaired. This audit inspected statements, definitions, proofs and the pinned dependency sources; it did not run a fresh build, kernel replay, or challenge checker. No other comparison or seeded-test expectation was read.

Form validation: the required `mfg.py audit-form` invocation accepted all seven comparisons, including this one. No audit record was created.
