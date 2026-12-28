# Fidelity comparison: Ito-Integral-W-Continuous-Version

Auditor: codex (OpenAI); statement authors: claude. No other comparison was read.

## Source premises reconstructed before opening Lean

Procedure disclosure: an initial source-location read exposed the notes, including their generated signatures, before this reconstruction. No Lean source or challenge file had been opened. Thus the requested source-before-note ordering was not fully met; this is disclosed rather than represented as a blind reading. The premises below were checked directly against the source before opening the Lean files.

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition (2003), bibliography key `MR2001996`, checked against `bibliography/mfgv10_nn.bib`. Page numbers below are printed page numbers (PDF pages are 31 higher in this part).

Standing conventions: pp. 8–9 assume a complete probability space and measurable random variables. Brownian motion has Gaussian finite-dimensional distributions, independent increments (pp. 12–14), and the continuous version is fixed on p. 15. Chapter 3 uses real Brownian motion started at zero (pp. 22–23). Definition 3.1.2, p. 25, includes all null sets in the Brownian history filtration. Definition 3.1.4 requires joint measurability on the whole nonnegative time axis, adaptation, and finite expected time-integral of the square on the stated interval. A version means equality almost surely separately at every deterministic time (Definition 2.2.2, p. 14), not a simultaneous equality for all times.

Section 3.3, p. 35: for f in W_H, define integral from 0 to t of f dB as the limit in probability of elementary approximants whose squared time error tends to zero in probability, independently of the approximating sequence. The next sentence asserts existence of a time-continuous version, referring back to Theorem 3.2.5. Thus a single process J has measurable slices and continuous paths, and for each deterministic t it agrees almost surely with that probability-limit integral. Locally on [0,T], only W_H(0,T) is needed; global W_H supplies all finite horizons. J may depend on B,f,T and the filtered probability space, with one J for all t ≤ T. Almost surely finite energy is required, not finite expected energy. The source also asserts local martingality separately, which is not the target here.

## Source against note; note against Lean

`Challenges/AnalysisBase/Stochastic/ItoIntegralWContinuousVersion.lean:33` asserts exactly one J with measurable slices, all paths continuous on [0,T], and per-time almost-sure equality to the W integral. The source is the continuous-version sentence following (3.3.1), p. 35. The note expressly restricts the conclusion to a finite horizon and explains that a global version and local martingality are separate work. Every globally W integrand satisfies these local hypotheses; conversely extending a local integrand by zero after T permits the local construction. Compatible versions on integer horizons can be glued using agreement on a countable dense set. Thus the finite-horizon form does not replace the continuity theorem by a weak target.

The class is genuinely W: finite time energy almost surely, without finite expected energy. The filtration is a parameter for which B is Brownian. In the source's more generally worded Section 3.3, a continuous Brownian process that is an H-martingale is H-Brownian by the continuous-martingale characterization: its quadratic variation is t, and the exponential martingale gives the conditional Gaussian characteristic function. This explains the independence condition in the local bundle; proving that bridge in Lean is separate from the present target. The note states its filtered-Brownian assumption explicitly, rather than silently equating it with a merely marginal Brownian law.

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
| hB.toIsPreBrownianReal, parent field | standing |
| parent hasLaw : ∀ finite time sets I, centered Gaussian law with covariance min(s,t) | standing |
| HasLaw.aemeasurable for each I | standing |
| HasLaw.map_eq for each I | standing |
| hB.adapted : ∀ t, B_t is ℱ_t-measurable | standing |
| hB.indep_sub : ∀ s t, s ≤ t implies increment independent of ℱ_s | standing |
| hBc : almost surely continuous B paths | standing |
| T : ℝ≥0, finite horizon | source |
| f : ℝ≥0 → Ω → ℝ | source |
| hf : f ∈ itoClassW ℱ P 0 T | source |
| itoClassW membership component: joint measurability of f | source |
| itoClassW membership component: adaptation of f | source |
| itoClassW membership component: almost surely finite lower time integral of f² | source |
| Arbitrary Brownian filtration and incomplete ambient space allowed | ruled (plan.md section 14; construction below) |
| Local W(0,T), with zero extension beyond T available | ruled (plan.md section 14; local construction below) |
| ∃ J : ℝ≥0 → Ω → ℝ | source |
| ∀ t, Measurable (J t) | standing |
| ∀ ω, ContinuousOn (J · ω) (Icc 0 T) | source |
| ∀ t ∈ Icc 0 T, J t equals itoIntegralW B ℱ P 0 t f almost surely | source |
| ElementaryGen.a : ℝ≥0 | source |
| ElementaryGen.b : ℝ≥0 | source |
| ElementaryGen.e : Ω → ℝ | source |
| ElementaryGen.le_a : S ≤ a | source |
| ElementaryGen.a_le_b : a ≤ b | source |
| ElementaryGen.b_le : b ≤ T | source |
| ElementaryGen.measurable_e : e is ℱ_a-measurable | source |
| ElementaryGen.bounded_e : ∃ C : ℝ, ∀ ω, abs(e ω) ≤ C | source |
| Finitely supported real coefficients c_g in elementary sums | typing |
| itoIntegralW internal ∃ X : Ω → ℝ, probability-limit candidate | source |
| itoIntegralW internal ∃ φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ) | source |
| Internal ∀ ε : ℝ, ε>0, squared-energy tail measures tend to zero | source |
| Internal TendstoInMeasure P (elementary integrals) atTop X | source |

The internal existential rows describe the definition of the integral, not extra assumptions passed to the target. For each queried integral their endpoints are S=0 and the queried time t. Each generator field is listed; none hides the desired continuous-version theorem.

## Definition audit and proof excluding the fallback

The complete definition bodies were checked in `lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:52` and line 62, and the elementary machinery in `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64` through line 139. Body: PASS. `itoClassW` has exactly joint measurability, adaptation, and finite lower time energy almost surely. `itoIntegralW` chooses a probability limit of elementary integrals along an energy-approximating sequence when one exists, and is zero otherwise. It does not choose a continuous process or assume the present conclusion. `TendstoInMeasure`, checked in Mathlib's `MeasureTheory/Function/ConvergenceInMeasure.lean:57`, bounds outer measures of distance-tail events for every positive threshold; it cannot turn an infinite tail measure into real zero.

Carrier/type: PASS. The integral is an actual Ω→ℝ function, defined only up to almost-sure equality in its intended mathematics. The chosen X need not be literally measurable on an incomplete ambient space, because the existential predicate does not demand that. This is harmless for this target: convergence in measure to X from measurable functions gives an almost-everywhere measurable limit, and the conclusion supplies a measurable continuous-path version J rather than claiming the raw choice is measurable.

Representative independence: PASS almost surely, not pointwise. If two elementary sequences approximate f in time-energy probability, their differences have energy tending to zero in probability. For any elementary ψ and δ,ε>0, the elementary probability estimate bounds the probability that its stochastic integral exceeds ε by P(energy(ψ)>δ)+δ/ε². Thus the difference of the two sequences' integrals tends to zero in probability. Limits in probability are unique almost surely, even when tail sets are interpreted by outer measure. L² representatives of the elementary integrals can change at countably many sequence indices only on a common null set. The chosen output is consequently independent of the approximating sequence and representatives to exactly the degree used by the theorem.

Characterization and arbitrary choice: PASS on W with filtered Brownian B. The fallback is excluded, not simply trusted: choose elementary approximants with energy error tending to zero in probability. The preceding estimate makes their integrals Cauchy in probability, so a subsequence converges almost surely to a measurable real random variable and the whole sequence converges in probability. That supplies the existential guard in `itoIntegralW`. Restricting energy to [0,t] for each t≤T preserves the convergence and W finiteness. All bounded elementary coefficients are in L² for the probability P forced by the Brownian laws, and Gaussian increments make their elementary-integral L² conversions valid. Thus none of the nested elementary zero fallbacks intervenes. `Classical.choose` can select an arbitrary version, but the almost-sure comparison makes that arbitrariness immaterial.

## Continuous-version construction and dependence

The finite-horizon construction also proves the generalization without ambient completeness. Write an elementary ψ on a common deterministic partition with coefficients Y_j measurable at the left endpoints. Let S_j be its cumulative time energy through cell j, already measurable at that cell's left endpoint. Retain Y_j only when S_j≤δ. The retained process has total energy at most δ, and its integral is a continuous martingale on the full-measure continuous-path set of B. Doob and the elementary isometry give a supremum tail bound δ/ε². On the event that the original total energy is at most δ, every coefficient was retained. Hence

P(sup over [0,T] of abs(integral ψ dB) ≥ ε) ≤ P(energy(ψ)>δ)+δ/ε².

For differences of elementary approximants choose a subsequence with consecutive energy-tail bounds at δ_k=8^(-k) summable of order 2^(-k). With ε_k=2^(-k), δ_k/ε_k²=2^(-k), also summable. Borel–Cantelli gives an almost surely uniformly convergent sequence of integral paths. Take a measurable full-measure subset of the convergence and Brownian-continuity events, set J to the uniform limit there and to zero elsewhere. Every path is continuous and each time slice is measurable. At each fixed t, the same integrals converge in probability to the chosen W integral, so uniqueness gives the required almost-sure equality. Set J=0 after T if necessary; no continuity after T is claimed. This construction uses only the explicitly assumed Brownian filtration properties and finite horizon, not ambient or filtration completeness.

J may depend on B,f,ℱ,P,T and on a subsequence. It is chosen before the universal t quantifier, and cannot vary with that later test time. The theorem does not require simultaneous equality to all the arbitrary representatives `itoIntegralW ... 0 t f`; it requires a version, which is exactly the source's quantifier order. Continuous versions are indistinguishable by a countable-dense-time argument. No constants occur in the target; the auxiliary δ and ε in the proof are free thresholds, not hidden hypotheses.

## Vacuity, boundary cases, and traps

Wiener space, its Brownian filtration, and f=1 give J=B on [0,T]. To test the full W domain, take the product of Wiener space with an independent U uniform on (0,1], disclose U at time zero, and set f(t)=U^(-1/2). Its energy T/U is finite almost surely but has infinite expectation for T>0. The independent enlargement preserves Brownian increments, and J_t=U^(-1/2)B_t is a measurable continuous version. Thus this target does not accidentally require V or a true martingale on all of W. f=0 and T=0 are also valid: the integral at time zero is zero almost surely and singleton continuity imposes no extra premise.

Squares enter nonnegative lower integrals; nonintegrability cannot produce a spurious zero energy. No differentiation, division by a possibly zero number, compact-support restriction, L∞ duality assertion, uncontrolled vector-space generalization or L¹ weak-subsequence argument occurs. The conclusion is the full local continuous-version result, with measurability and the correct relation to the defined integral.

Verdict: PASS
The W continuous-version theorem matches the source and note, including the distinction between almost-sure finite energy and finite expected energy. The probability-limit definition is characterized uniquely almost surely, and its zero fallback is excluded under the hypotheses.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. It printed no statement-specific or zero-argument-`Prop` warning for this note. Its two failures were that the built book edition and built status edition are out of date; it also reported the project-wide backlog of 430 upstream declarations without notes. Those records were not changed. The inspected local definitions are parameterized predicates or explicit mathematical constructions, not hidden fixed claims.

This is a fidelity audit of a challenge statement, not proof certification: the target has a `sorry` in its challenge, and no implementation of this target was found under `lean/`. No build, audit recording, approval, or Git mutation was performed. The final six-file `mfg.py audit-form` check is the form validation for this comparison.
