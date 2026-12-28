# Fidelity comparison: Ito-Integral-Continuous-Version

Auditor: codex (OpenAI); statement authors: claude. No other comparison was read.

## Source premises reconstructed before opening Lean

Procedure disclosure: an initial source-location read exposed the notes, including their generated signatures, before this reconstruction. No Lean source or challenge file had been opened. Thus the requested source-before-note ordering was not fully met; this is disclosed rather than represented as a blind reading. The premises below were checked directly against the source before opening the Lean files.

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition (2003), bibliography key `MR2001996`, checked against `bibliography/mfgv10_nn.bib`. Page numbers below are printed page numbers (PDF pages are 31 higher in this part).

Standing conventions: pp. 8–9 assume a complete probability space and measurable random variables. Brownian motion has Gaussian finite-dimensional distributions, independent increments (pp. 12–14), and the continuous version is fixed on p. 15. Chapter 3 uses real Brownian motion started at zero (pp. 22–23). Definition 3.1.2, p. 25, includes all null sets in the Brownian history filtration. Definition 3.1.4 requires joint measurability on the whole nonnegative time axis, adaptation, and finite expected time-integral of the square on the stated interval. A version means equality almost surely separately at every deterministic time (Definition 2.2.2, p. 14), not a simultaneous equality for all times.

Theorem 3.2.5, p. 32: for each finite T ≥ 0 and each f in V(0,T), there exists a stochastic process J on the same probability space, continuous in time on [0,T], such that for every t in [0,T], P(J_t = integral from 0 to t of f dB) = 1. J may depend on f, B, T, and the underlying filtered probability space. The conclusion has ∃J before ∀t; it does not permit a different J for each t. Its measurable time slices and continuity are essential. The proof on pp. 32–33 obtains almost surely uniform convergence of elementary integrals and identifies each time marginal by L² convergence. Extending by zero on a common measurable null exceptional set gives every-path continuity.

## Source against note; note against Lean

`Challenges/AnalysisBase/Stochastic/ItoContinuousVersion.lean:37` matches Theorem 3.2.5. The quantifiers are ∀ data satisfying the hypotheses, ∃ one process J, ∀ t in [0,T], J_t equals the L² integral almost surely. All J_t are measurable, and every path is continuous on the interval. J is indexed on all nonnegative times, but values after T may be set to zero. This does not impose global continuity at T. `MemLp` of the uncurried process is exactly finite expected square energy, using joint measurability and Tonelli.

Compared with the source's augmented Brownian filtration and complete probability space, the note allows any filtration for which B is Brownian and does not ask for ambient completeness. This is a genuine, useful generalization to the filtrations of Section 3.3; its proof below does not require either completeness assumption. The source convention about continuous Brownian paths is on printed p. 15 (not the note's p. 14).

## Binder table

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
| hBc : almost surely continuous B paths | standing |
| T : ℝ≥0 | source |
| f : ℝ≥0 → Ω → ℝ | source |
| hfm : joint measurability of f | source |
| hfa : ∀ t, f_t is ℱ_t-measurable | source |
| hf : MemLp (uncurry f) 2 ((timeVolume 0 T).prod P) | source |
| hf.aestronglyMeasurable component | typing |
| hf.eLpNorm_lt_top component (finite expected energy) | source |
| Arbitrary Brownian filtration; ambient completeness not imposed | ruled (plan.md section 14; proof below) |
| ∃ J : ℝ≥0 → Ω → ℝ, one witness for all times | source |
| ∀ t, Measurable (J t) | standing |
| ∀ ω, ContinuousOn (J · ω) (Icc 0 T) | source |
| ∀ t ∈ Icc 0 T, almost-sure equality to the integral | source |
| ElementaryGen.a : ℝ≥0 | source |
| ElementaryGen.b : ℝ≥0 | source |
| ElementaryGen.e : Ω → ℝ | source |
| ElementaryGen.le_a : S ≤ a | source |
| ElementaryGen.a_le_b : a ≤ b | source |
| ElementaryGen.b_le : b ≤ T | source |
| ElementaryGen.measurable_e : e is ℱ_a-measurable | source |
| ElementaryGen.bounded_e : ∃ C : ℝ, ∀ ω, abs(e ω) ≤ C | source |
| Finitely supported real coefficients c_g in elementary sums | typing |

The `ElementaryGen` rows describe the project bundle occurring inside the definition of the integral, with S=0 and upper endpoint t as appropriate. They are fields of the defining approximation class, not extra assumptions on f. Its bounded subclass suffices by the source's approximation steps on pp. 27–28. Quantifiers over finite indices, coefficients, norm bounds and dense-closure membership inside the linear extension are construction data, not hypotheses of the theorem.

## Definitions and zero-fallback checks

The definitions were read in `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34` and `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64` through line 164, including their bodies. The inherited Brownian field was checked in Mathlib's `Probability/BrownianMotion/Basic.lean:75`: it specifies every finite-dimensional Gaussian law. `HasLaw` includes both almost-everywhere measurability and equality of pushforward measures. Its law at one time forces P(Ω)=1, so a separate probability instance is not a missing premise. `adapted` and `indep_sub` are genuine filtration conditions, not conclusions of this theorem disguised as hypotheses.

Body: PASS on the stated domain. `timeVolume S T` is real Lebesgue measure pulled back through the nonnegative-real inclusion and restricted to [S,T]; it is finite and has no endpoint atoms. `ElementaryGen.process` is the coefficient times the indicator of [a,b), not a process evaluated at a future endpoint. Refining all endpoints converts finite overlapping generators to a deterministic adapted partition. Its integral is e(B_b-B_a). Bounded coefficients and Gaussian increments make the L² conversions valid. Independence and the Gaussian variance give the elementary isometry, including vanishing cross terms after conditioning on the later left endpoint.

Carrier/type: PASS. Input and output of the integral are respectively subspaces of real L²(dt⊗P) and real L²(P); the theorem takes an actual process and compares its output only almost surely. Representative independence: PASS. The isometry makes the elementary integral vanish on the kernel of the elementary embedding, and its continuous extension is unique. This is precisely why different presentations of the same step function have the same integral.

Characterization: PASS on measurable adapted square-integrable inputs. Their classes are in `elementaryClosure`: bounded truncations, backward time averages in L²(P), and deterministic step approximations give density. For each fixed time an average over earlier times lies in the closed subspace L²(ℱ_t), so one can select an ℱ_t-measurable coefficient even without a complete filtration. This argument uses no null-set assumption for the filtration. On each [0,t] the integral therefore is the L² limit of the source's elementary integrals.

Arbitrary choice/fallback: PASS for this theorem, not an endorsement of arbitrary off-domain inputs. `itoIntegral` has zero branches for failure of L² membership or closure membership; the hypotheses and density exclude both on the intervals used. `itoIntegralCLM` uses `LinearMap.extendOfNorm`; Mathlib's `Analysis/Normed/Operator/Extend.lean:100` and line 138 show its norm-bound guard and extension property. The isometry provides that bound with C=1, and its embedding has dense range in the closure by definition. Thus it cannot silently become the zero map on the admissible domain. L² coercion chooses a representative, but the conclusion is invariant under that choice at each fixed time.

## Proof sketch, witnesses, and adversarial checks

For a fixed T choose elementary approximants whose squared product-measure errors tend to zero. Their stopped-at-t integral sums have measurable values, are continuous on a common full-measure set where B is continuous, and are martingales by increment independence. Doob's L² estimate and the isometry make them Cauchy in probability in the uniform norm. Select a subsequence with summable probabilities of uniform increments exceeding 2^(-k). Borel–Cantelli gives an almost surely uniformly convergent subsequence. Use a measurable full-measure subset of the convergence and continuity sets and define J=0 on its complement. At each fixed time the limit is measurable, and it agrees with the L² limit. This provides every-path continuity without assuming a complete probability space or a complete filtration. No claim that an arbitrary null-set alteration is adapted is needed here.

J may depend on Ω, P, ℱ, B, f and T, and on the subsequence used. It cannot depend on the time at which its almost-sure equality is later tested. Equality is per deterministic time; this is exactly a version, not a simultaneous equality to an arbitrary chosen L² representative. Two continuous versions are indistinguishable by equality on countably many dense times. This separates the actual conclusion from the false statement that arbitrary representatives already form a continuous process.

Nonvacuity: Wiener space with its Brownian filtration and f=1 gives J_t=B_t on [0,T], with finite energy T. The zero integrand gives J=0. At T=0 the integral is zero because the time measure and the admissible elementary increments vanish; continuity on a singleton is automatic. Finite measure and finite time rule out any L² failure of bounded elementary coefficients. General f has finite energy by hf. The theorem makes no claim about a non-square-integrable f or a non-Brownian integrator.

This is the actual existence of a continuous version, not an isometry or continuity assumption substituted for it. Joint measurability of J on [0,T] also follows from measurable slices and continuous paths, though the source requires only a stochastic process with these paths. There is no unrestricted vector target, L∞ duality, compact-support condition or L¹ weak-compactness inference.

Verdict: PASS
The target faithfully states the continuous-version theorem and excludes the integral's zero fallbacks on its domain. The general filtration and noncomplete-space form is justified by the construction above.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. It printed no statement-specific or zero-argument-`Prop` warning for this note. Its two failures were that the built book edition and built status edition are out of date; it also reported the project-wide backlog of 430 upstream declarations without notes. Those records were not changed. The inspected local definitions are parameterized predicates or explicit mathematical constructions, not hidden fixed claims.

This is a fidelity audit of a challenge statement, not proof certification: the target has a `sorry` in its challenge, and no implementation of this target was found under `lean/`. No build, audit recording, approval, or Git mutation was performed. The final six-file `mfg.py audit-form` check is the form validation for this comparison.
