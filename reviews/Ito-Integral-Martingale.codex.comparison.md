# Fidelity comparison: Ito-Integral-Martingale

Auditor: codex (OpenAI); statement authors: claude. No other comparison was read.

## Source premises reconstructed before opening Lean

Procedure disclosure: an initial source-location read exposed the notes, including their generated signatures, before this reconstruction. No Lean source or challenge file had been opened. Thus the requested source-before-note ordering was not fully met; this is disclosed rather than represented as a blind reading. The premises below were checked directly against the source before opening the Lean files.

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition (2003), bibliography key `MR2001996`, checked against `bibliography/mfgv10_nn.bib`. Page numbers below are printed page numbers (PDF pages are 31 higher in this part).

Standing conventions: pp. 8–9 assume a complete probability space and measurable random variables. Brownian motion has Gaussian finite-dimensional distributions, independent increments (pp. 12–14), and the continuous version is fixed on p. 15. Chapter 3 uses real Brownian motion started at zero (pp. 22–23). Definition 3.1.2, p. 25, includes all null sets in the Brownian history filtration. Definition 3.1.4 requires joint measurability on the whole nonnegative time axis, adaptation, and finite expected time-integral of the square on the stated interval. A version means equality almost surely separately at every deterministic time (Definition 2.2.2, p. 14), not a simultaneous equality for all times.

Corollary 3.2.6, p. 33: for each globally defined real f belonging to V(0,T) for every finite T, the chosen continuous version M_t of integral from 0 to t of f dB is a martingale for the Brownian filtration. For every λ,T > 0 it satisfies P(sup over [0,T] |M_t| ≥ λ) ≤ λ^(-2) E[integral from 0 to T of f² ds]. The preceding sentence fixes the continuous version; Definition 3.1.2 includes the null sets in every F_t. A measurable modification preserves adaptation under that convention. The coefficient is exactly λ^(-2), independent of f,T,B and the probability space. No martingale or maximal inequality is assumed as a premise.

## Source against note; note against Lean

Both declarations were inspected: `Challenges/AnalysisBase/Stochastic/ItoContinuousVersion.lean:51` (`martingale_itoIntegral`) and line 65 (`measure_sup_itoIntegral_le`). The note's two numbered conclusions are exactly these statements. The first is for every ambient-measurable modification, without a continuity assumption; the second adds almost surely continuous M paths. This includes the source's chosen continuous version and is an explicitly disclosed generalization. B itself need not have continuous paths for these two implications, because the version M is supplied. The bound also includes T=0, where it is valid.

The actual `hnull` conclusion is `MeasurableSet[ℱ 0] s`, not ambient measurability. The generated signature displayed in the note elides that implicit measurable-space argument and looks tautological. That display should be improved, but the prose Statement and the actual Lean binder both require the correct smaller-σ-algebra measurability; this is not a fault in the theorem. The generated excerpt shows only the first target; the second target was independently read in the challenge rather than inferred from that excerpt.

## Binder table

The shared rows apply separately to both theorems; rows marked “maximal only” occur only in the second.

| Binder or hypothesis | Classification |
|---|---|
| Universe of Ω | typing |
| Ω : Type* | standing |
| mΩ : MeasurableSpace Ω | standing |
| P : Measure Ω | standing |
| ℱ : Filtration ℝ≥0 mΩ | source |
| ℱ.seq : time-indexed σ-algebras | source |
| ℱ.mono' : increasing in time | source |
| ℱ.le' : sub-σ-algebras of mΩ | source |
| B : ℝ≥0 → Ω → ℝ | standing |
| hB : IsFilteredPreBrownianReal B ℱ P | standing |
| hB.toIsPreBrownianReal (parent field) | standing |
| parent hasLaw : ∀ finite time sets I, centered Gaussian finite-dimensional law with covariance min(s,t) | standing |
| HasLaw.aemeasurable, for each I | standing |
| HasLaw.map_eq, for each I | standing |
| hB.adapted : ∀ t, B_t is ℱ_t-measurable | standing |
| hB.indep_sub : ∀ s t, s ≤ t implies increment independent of ℱ_s | standing |
| hnull : ∀ s : Set Ω, MeasurableSet s → P s=0 → MeasurableSet[ℱ 0] s | standing |
| s : Set Ω within hnull | standing |
| Ambient MeasurableSet s premise of hnull | typing |
| P s = 0 premise of hnull | standing |
| f : ℝ≥0 → Ω → ℝ | source |
| hfm : joint measurability of f | source |
| hfa : ∀ t, f_t is ℱ_t-measurable | source |
| hf : ∀ T : ℝ≥0, MemLp (uncurry f) 2 ((timeVolume 0 T).prod P) | source |
| T universally quantified within hf | source |
| Each MemLp almost-everywhere strong-measurability component | typing |
| Each MemLp finite squared norm component | source |
| M : ℝ≥0 → Ω → ℝ | source |
| hMm : ∀ t, Measurable (M t) | standing |
| hM : ∀ t, M t equals itoIntegral B ℱ P 0 t f almost surely | source |
| hMc : almost surely continuous M paths (maximal only) | standing |
| T : ℝ≥0 in maximal conclusion (including T=0) | ruled (plan.md section 14; endpoint proof below) |
| ε : ℝ (maximal only) | source |
| hε : 0 < ε (maximal only) | source |
| Every measurable version, and B allowed to be pre-Brownian | ruled (plan.md section 14; proof below) |
| Arbitrary Brownian filtration and possibly incomplete ambient space | ruled (plan.md section 14; proof below) |
| Martingale conclusion: strongly adapted, and conditional equality for all s ≤ t | source |
| t ∈ Icc 0 T in the maximal supremum; ω in the event and expectations | source |
| ElementaryGen.a : ℝ≥0 | source |
| ElementaryGen.b : ℝ≥0 | source |
| ElementaryGen.e : Ω → ℝ | source |
| ElementaryGen.le_a : S ≤ a | source |
| ElementaryGen.a_le_b : a ≤ b | source |
| ElementaryGen.b_le : b ≤ T | source |
| ElementaryGen.measurable_e : e is ℱ_a-measurable | source |
| ElementaryGen.bounded_e : ∃ C : ℝ, ∀ ω, abs(e ω) ≤ C | source |
| Finitely supported real coefficients c_g in elementary sums | typing |

The elementary fields are the defining integral machinery, not additional restrictions on f; the interval endpoints in these rows are instantiated for each integral. There is no assumed martingale property of M hidden in hB, hM or hf.

## Definitions and zero-fallback checks

The definitions were read in `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34` and `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64` through line 164, including their bodies. The inherited Brownian field was checked in Mathlib's `Probability/BrownianMotion/Basic.lean:75`: it specifies every finite-dimensional Gaussian law. `HasLaw` includes both almost-everywhere measurability and equality of pushforward measures. Its law at one time forces P(Ω)=1, so a separate probability instance is not a missing premise. `adapted` and `indep_sub` are genuine filtration conditions, not conclusions of this theorem disguised as hypotheses.

Body: PASS on the stated domain. `timeVolume S T` is real Lebesgue measure pulled back through the nonnegative-real inclusion and restricted to [S,T]; it is finite and has no endpoint atoms. `ElementaryGen.process` is the coefficient times the indicator of [a,b), not a process evaluated at a future endpoint. Refining all endpoints converts finite overlapping generators to a deterministic adapted partition. Its integral is e(B_b-B_a). Bounded coefficients and Gaussian increments make the L² conversions valid. Independence and the Gaussian variance give the elementary isometry, including vanishing cross terms after conditioning on the later left endpoint.

Carrier/type: PASS. Input and output of the integral are respectively subspaces of real L²(dt⊗P) and real L²(P); the theorem takes an actual process and compares its output only almost surely. Representative independence: PASS. The isometry makes the elementary integral vanish on the kernel of the elementary embedding, and its continuous extension is unique. This is precisely why different presentations of the same step function have the same integral.

Characterization: PASS on measurable adapted square-integrable inputs. Their classes are in `elementaryClosure`: bounded truncations, backward time averages in L²(P), and deterministic step approximations give density. For each fixed time an average over earlier times lies in the closed subspace L²(ℱ_t), so one can select an ℱ_t-measurable coefficient even without a complete filtration. This argument uses no null-set assumption for the filtration. On each [0,t] the integral therefore is the L² limit of the source's elementary integrals.

Arbitrary choice/fallback: PASS for this theorem, not an endorsement of arbitrary off-domain inputs. `itoIntegral` has zero branches for failure of L² membership or closure membership; the hypotheses and density exclude both on the intervals used. `itoIntegralCLM` uses `LinearMap.extendOfNorm`; Mathlib's `Analysis/Normed/Operator/Extend.lean:100` and line 138 show its norm-bound guard and extension property. The isometry provides that bound with C=1, and its embedding has dense range in the closure by definition. Thus it cannot silently become the zero map on the admissible domain. L² coercion chooses a representative, but the conclusion is invariant under that choice at each fixed time.

## Proof sketch, null sets, and junk integrals

For each s ≤ t, elementary sums give conditional expectation of the future increment zero and a square-integrable ℱ_s-measurable representative of the past integral. Approximation in L² and continuity of conditional expectation pass these properties to the source integral. A measurable M_s equal almost surely to that representative is ℱ_s-measurable: every exceptional inverse-image difference is ambient measurable and P-null, hence is in ℱ_0 by hnull and in ℱ_s by monotonicity. This argument needs only ambient-measurable null sets, not all subsets of null sets. L² integrability and the conditional identity are invariant under almost-sure equality. Consequently every such M is a Mathlib martingale, even if its paths are not continuous.

For the second theorem apply Doob with p=2 to the continuous M. The isometry gives E[M_T²]=E∫_0^T f² ds. The Bochner integrals on this right-hand side are safe: hf gives product-integrability of f², Fubini gives integrability in time for almost every ω, and the inner integral as a function of ω is integrable. Any zero value assigned on exceptional nonintegrable sections is confined to a P-null set and does not alter the outer expectation. `ENNReal.ofReal` therefore converts the genuine finite nonnegative energy. ε>0 excludes division by zero.

At T=0, `itoIntegral B ℱ P 0 0 f=0` as an L² class, so M_0=0 almost surely, and both sides of the maximal bound are zero. The outer-measure supremum agrees off a null set with the countable-dense-time supremum, as in Doob's inequality. No completeness or continuity of B is needed in these arguments: only its finite-time Gaussian increments and their filtration independence. This proves the section 14 generalizations, used for the common integral interface across filtrations.

Nonvacuity: standard Brownian motion on completed Wiener space, its augmented natural filtration, f=1 and M=B satisfy every hypothesis; f=0, M=0 give another witness. To test that hnull is substantive, on raw canonical Wiener space the time-zero natural σ-algebra is trivial, while a nonempty ambient-measurable null event A exists. With f=0 and M_t=1_A at every t, M is a measurable continuous modification of the zero integral but is not adapted at time zero. Thus dropping the actual hnull would give a false first theorem; the present binder correctly excludes this example. This is a necessity test, not a counterexample to the audited statement.

No new witnesses or constants are chosen in the conclusions. The coefficient is exactly ε^(-2), with no dependence on f, B, T or ℱ. All times in hf are universally quantified; a single-horizon assumption has not been substituted. The two targets together state the complete content of Corollary 3.2.6. Strong adaptation is appropriate for the real target. The compact-support, L∞ duality, L¹ weak-subsequence and unconstrained vector-target traps are absent.

Verdict: PASS
Both actual Lean targets match the source and the note's prose, with justified generalizations. The apparent tautology in the generated hnull display is an implicit-argument printing issue, not the actual hypothesis.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. It printed no statement-specific or zero-argument-`Prop` warning for this note. Its two failures were that the built book edition and built status edition are out of date; it also reported the project-wide backlog of 430 upstream declarations without notes. Those records were not changed. The inspected local definitions are parameterized predicates or explicit mathematical constructions, not hidden fixed claims.

This is a fidelity audit of a challenge statement, not proof certification: the target has a `sorry` in its challenge, and no implementation of this target was found under `lean/`. No build, audit recording, approval, or Git mutation was performed. The final six-file `mfg.py audit-form` check is the form validation for this comparison.
