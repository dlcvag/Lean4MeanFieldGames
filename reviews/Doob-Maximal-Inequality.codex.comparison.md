# Fidelity comparison: Doob-Maximal-Inequality

Auditor: codex (OpenAI); statement authors: claude. No other comparison was read.

## Source premises reconstructed before opening Lean

Procedure disclosure: an initial source-location read exposed the notes, including their generated signatures, before this reconstruction. No Lean source or challenge file had been opened. Thus the requested source-before-note ordering was not fully met; this is disclosed rather than represented as a blind reading. The premises below were checked directly against the source before opening the Lean files.

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition (2003), bibliography key `MR2001996`, checked against `bibliography/mfgv10_nn.bib`. Page numbers below are printed page numbers (PDF pages are 31 higher in this part).

Standing conventions: pp. 8–9 assume a complete probability space and measurable random variables. Brownian motion has Gaussian finite-dimensional distributions, independent increments (pp. 12–14), and the continuous version is fixed on p. 15. Chapter 3 uses real Brownian motion started at zero (pp. 22–23). Definition 3.1.2, p. 25, includes all null sets in the Brownian history filtration. Definition 3.1.4 requires joint measurability on the whole nonnegative time axis, adaptation, and finite expected time-integral of the square on the stated interval. A version means equality almost surely separately at every deterministic time (Definition 2.2.2, p. 14), not a simultaneous equality for all times.

Theorem 3.2.4, p. 31: for every finite-dimensional real martingale M relative to any filtration and P, with almost surely continuous paths, every real p ≥ 1, every finite T ≥ 0, and every λ > 0, the probability of sup over 0 ≤ t ≤ T of |M_t| ≥ λ is at most λ^(-p) E|M_T|^p. Definition 3.2.2 on the same page requires adaptation, E|M_t| < ∞ at every time, and E[M_s | F_t] = M_t for every s ≥ t. It does not impose a finite p-th moment. There is no existential constant, and the factor depends only on λ and p. The p = ∞ substitution is not the printed formula (it would require a separately formulated essential-supremum statement).

## Source against note; note against Lean

The statement is at `Challenges/AnalysisBase/Stochastic/DoobMaximal.lean:26`. It matches Theorem 3.2.4 and the note: finite-dimensional Euclidean norm, real exponent p ≥ 1, all finite nonnegative T, positive threshold ε, and the closed interval [0,T], including both endpoints. The note's extended nonnegative supremum and expectation avoid imposing an unprinted p-th-moment assumption. Completeness of the ambient measure space is not needed: the formula bounds outer measure and remains meaningful before completion.

The source citation to Theorem 3.2.4 on printed p. 31 is correct, and its displayed inequality was also checked in a rendered PDF page. This target assumes continuity of M explicitly; no Brownian-path convention is needed to interpret it.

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
| n : ℕ; EuclideanSpace ℝ (Fin n) | source |
| [IsProbabilityMeasure P] | standing |
| M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) | source |
| hM : Martingale M ℱ P | source |
| hM.1 : StronglyAdapted ℱ M | source |
| hM.2 : ∀ i j, i ≤ j → P[M_j given ℱ_i] = M_i almost surely | source |
| hcont : ∀ᵐ ω, Continuous (M · ω) | source |
| p : ℝ | source |
| hp : 1 ≤ p | source |
| T : ℝ≥0 | source |
| ε : ℝ | source |
| hε : 0 < ε | source |
| t and its membership in Icc 0 T in the supremum | source |
| ω in the event and terminal expectation | source |
| Allow an incomplete ambient probability space and interpret P as outer measure | ruled (plan.md section 14; proof below) |

## Definitions, nonvacuity, and proof check

`Martingale` was checked in Mathlib's `Probability/Martingale/Basic.lean:53`. Its conditional-expectation equality includes i=j. Hence each M_i is integrable by equality with its integrable conditional expectation (`Martingale.integrable`, line 99), and a conditional-expectation zero fallback cannot fake a nonintegrable martingale. Strong measurability is ordinary measurability in finite-dimensional Euclidean space. There is no project-defined bundle in this statement. The filtration's three fields are listed explicitly above.

Body/carrier: PASS. Euclidean norm and its ENNReal lift are the intended norm and a nonnegative extended value, not componentwise order or a real supremum that becomes junk on an unbounded set. Representative independence: PASS under the path-continuity hypothesis, using a countable dense set. Characterization: PASS for the complete martingale inequality. Arbitrary choice: PASS; there is no chosen witness or fallback definition in the target.

If the terminal p-th moment is infinite, the right side is infinite because ε^p is strictly positive and finite. Otherwise conditional Jensen gives the submartingale norm(M_t)^p on [0,T]. Apply the discrete maximal inequality on nested finite sets drawn from a countable dense subset containing the endpoints. Use thresholds ε' < ε, then let ε' increase to ε: a supremum ≥ ε need not be attained at a sampled time. On the common full-measure continuous-path set, the countable and full suprema agree. The exceptional set is contained in a measurable null set, so outer measure gives the same bound without ambient completeness. This is also the proof sketch for the section 14 generalization; it serves the reusable maximal estimate for Itô approximation.

Nonvacuity: on a one-point probability space, any constant Euclidean process is a continuous martingale for the trivial filtration; a nonzero constant gives a nontrivial test of the threshold. T=0 reduces to Markov's inequality at M_0, not to an unjustified assertion M_0=0. Dimension zero gives a legitimate zero norm. The exponent is a finite real parameter as in the source; p=∞ cannot be substituted into this power formula. The separate L∞ assertion would say the supremum is bounded almost surely by the essential bound of M_T.

The coefficient is exactly ε^(-p) and depends on no other data. There is no integrability junk (`lintegral`, not Bochner integration), no zero denominator, and no assumption of the conclusion. The statement is readable in standard probability language and is the full printed maximal inequality. The compact-support, L∞ duality, and L¹ weak-compactness traps do not occur. The vector-space trap is addressed by the explicit finite-dimensional real Euclidean target.

Verdict: PASS
The source, prose statement and challenge have the same substantive content. The incomplete-space extension and extended-integral convention are valid for the reasons above.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. It printed no statement-specific or zero-argument-`Prop` warning for this note. Its two failures were that the built book edition and built status edition are out of date; it also reported the project-wide backlog of 430 upstream declarations without notes. Those records were not changed. The inspected local definitions are parameterized predicates or explicit mathematical constructions, not hidden fixed claims.

This is a fidelity audit of a challenge statement, not proof certification: the target has a `sorry` in its challenge, and no implementation of this target was found under `lean/`. No build, audit recording, approval, or Git mutation was performed. The final six-file `mfg.py audit-form` check is the form validation for this comparison.
