# Fidelity comparison: Ito-Class-W-Approximation

Auditor: codex (OpenAI); statement authors: claude. No other comparison was read.

## Source premises reconstructed before opening Lean

Procedure disclosure: an initial source-location read exposed the notes, including their generated signatures, before this reconstruction. No Lean source or challenge file had been opened. Thus the requested source-before-note ordering was not fully met; this is disclosed rather than represented as a blind reading. The premises below were checked directly against the source before opening the Lean files.

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition (2003), bibliography key `MR2001996`, checked against `bibliography/mfgv10_nn.bib`. Page numbers below are printed page numbers (PDF pages are 31 higher in this part).

Standing conventions: pp. 8–9 assume a complete probability space and measurable random variables. Brownian motion has Gaussian finite-dimensional distributions, independent increments (pp. 12–14), and the continuous version is fixed on p. 15. Chapter 3 uses real Brownian motion started at zero (pp. 22–23). Definition 3.1.2, p. 25, includes all null sets in the Brownian history filtration. Definition 3.1.4 requires joint measurability on the whole nonnegative time axis, adaptation, and finite expected time-integral of the square on the stated interval. A version means equality almost surely separately at every deterministic time (Definition 2.2.2, p. 14), not a simultaneous equality for all times.

Definition 3.3.2 and the following paragraph, p. 35: for f in W_H = intersection over T > 0 of W_H(0,T), and every finite t, there exists a sequence of adapted step processes f_n with integral from 0 to t of |f_n-f|² ds tending to zero in P-probability. W_H requires joint measurability, H-adaptation, almost surely finite time-integral of f², and an H-martingale Brownian integrator via (ii)' on p. 34. This approximation claim itself has no B in its conclusion. The sequence may depend on f, t and the filtration, but must work for every positive error threshold; it cannot depend on the threshold. Section 3.1's elementary approximation uses bounded past-measurable step coefficients. A local finite-interval formulation must justify replacing global W membership and probability P by local membership and a finite measure.

## Source against note; note against Lean

The target at `Challenges/AnalysisBase/Stochastic/ElementaryApprox.lean:31` has one sequence φ of finite real combinations of bounded adapted elementary generators, followed by every real ε>0. Its squared error is a nonnegative extended Lebesgue integral and its tail measure tends to zero. This is convergence in probability of the energy error as in the paragraph following Definition 3.3.2, not convergence of f_n(t) at one time and not convergence of expected errors for an arbitrary W integrand.

The note explicitly broadens probability P to finite P, allows a local [S,T] assumption, and removes the Brownian integrator because approximation does not depend on it. These choices are justified below under plan.md section 14. The prose assumes S≤T; Lean also accepts S>T, where `Icc S T` is empty and the zero sequence works. This is a harmless empty-interval extension, not an oriented integral over a reversed interval. At S=T, singleton Lebesgue measure is zero. No positive-time endpoint is silently omitted.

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
| [IsFiniteMeasure P] instead of probability P | ruled (plan.md section 14; finite-measure proof below) |
| S : ℝ≥0, arbitrary left endpoint | ruled (plan.md section 14; local-interval proof below) |
| T : ℝ≥0, finite right endpoint; no ordering binder in Lean | ruled (plan.md section 14; empty-interval case below) |
| f : ℝ≥0 → Ω → ℝ | source |
| hfm : Measurable (Function.uncurry f) | source |
| hfa : ∀ t, f_t is ℱ_t-measurable | source |
| hf : for almost every ω, the time integral of f² on [S,T] is finite | source |
| ω under the almost-everywhere energy condition | source |
| No integrator B or martingale condition on B | ruled (plan.md section 14; analytic approximation proof below) |
| ∃ φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ) | source |
| n : ℕ, approximation sequence index | source |
| ε : ℝ in the conclusion | source |
| 0 < ε in the conclusion | source |
| ω in each tail event and t in the time integral | source |
| ElementaryGen.a : ℝ≥0 | source |
| ElementaryGen.b : ℝ≥0 | source |
| ElementaryGen.e : Ω → ℝ | source |
| ElementaryGen.le_a : S ≤ a | source |
| ElementaryGen.a_le_b : a ≤ b | source |
| ElementaryGen.b_le : b ≤ T | source |
| ElementaryGen.measurable_e : e is ℱ_a-measurable | source |
| ElementaryGen.bounded_e : ∃ C : ℝ, ∀ ω, abs(e ω) ≤ C | source |
| Finitely supported real coefficients c_g in elementary sums | typing |

The generator-bound witness C may depend on the generator and hence on n. It is not a uniform-in-n bound on f or on the whole sequence. The elementary bundle is used in the conclusion; its fields therefore restrict the approximants, not the input f. Boundedness is available in the source's truncation and density construction even though the source's general definition of an elementary process allows more coefficients.

## Definitions and finite-measure proof sketch

The definitions were checked directly in `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64`, line 85 and line 108. Body: PASS. `timeVolume S T` is Lebesgue measure on [S,T] on the nonnegative axis; `g.process t ω` is e(ω) times the indicator of [a,b). The stored inequalities place its interval inside [S,T], and its coefficient is measured at the left endpoint. Carrier/type: PASS. `Finsupp` means genuinely finite combinations. Refining their endpoints into one partition gives step coefficients that remain bounded and measurable at the new left endpoints. Conversely a bounded adapted partition sum is represented by these generators. Representative independence: PASS; the theorem uses actual pointwise elementary sums, so it does not rely on arbitrary L² representatives. Changing a process on a product-null set gives zero time error almost everywhere by Tonelli. Characterization: PASS for bounded elementary approximants. Arbitrary choice: PASS; only the sequence is existential, with no definition returning a junk zero on a failed integrability test.

Here is an independent proof for the general setting. Put f_N=max(-N,min(N,f)). It is measurable and adapted, and its square is product-integrable since the time interval and P are finite. For each N, approximate f_N in L²(dt⊗P) by bounded elementary processes with squared error at most (N+1)^(-2). To justify that density without filtration completeness, view f_N(t) in L²(P), average over earlier times, and approximate these continuous L²-valued time averages by left-endpoint steps. For a fixed left endpoint a, each average lies in the closed subspace L²(ℱ_a) because every earlier value does; choose an ℱ_a-measurable bounded representative. Bounded representatives can be obtained by clipping, which preserves the bound and measurability. Translation continuity in L² gives convergence of the averages; step approximation and a diagonal choice finish density. Extend by zero to the left of S to handle the initial boundary strip.

Markov's inequality sends the elementary-approximation energy error to zero in P-measure. For almost every ω, the squared truncation error (f_N-f)² is bounded by f² and tends to zero, so its time integral tends to zero by dominated convergence. Finite P turns this almost-sure convergence into convergence in measure: the indicators of its positive-threshold tail sets tend almost surely to zero and are dominated by 1. The inequality (φ_N-f)² ≤ 2(φ_N-f_N)²+2(f_N-f)² combines the two errors. The same chosen sequence works for every ε>0. No Brownian motion or probability normalization was used. This is the useful finite-measure extension allowed by section 14.

Local membership is sufficient because all estimates concern [S,T]; one can set the approximants to zero outside this interval. In the source probability setting they then belong to global W. If S>T the interval measure is zero, there may be no elementary generators, and `Finsupp` on the empty type still has its zero element. Choosing it at every n gives zero error and zero tail probabilities. The same zero-error conclusion holds for S=T because Lebesgue measure has no atoms.

## Vacuity, dependencies, and adversarial checks

The assumptions are satisfiable on any finite measure space with a constant filtration: f=1 gives a nonzero example when P(Ω)>0 and S<T. The theorem covers genuinely non-L² cases too: on (0,1] with Lebesgue probability and full constant filtration, f(t,ω)=ω^(-1/2) has finite pathwise time energy on finite intervals but infinite expected energy on every interval of positive length. Its bounded truncations supply elementary approximants on a single cell, verifying that the result has not inadvertently shrunk W to V.

The witness sequence may depend on f,P,ℱ,S,T but not on ε. Each of its deterministic time partitions and coefficient bounds may depend on n. The limit is zero in ENNReal, so an infinite-measure tail cannot be converted to real zero. Every square is nonnegative, hence `ofReal` loses no sign information. The finiteness hypothesis uses `lintegral`, not a Bochner integral that is zero for a nonintegrable function. No denominator occurs, and no martingale or continuity of an integral is assumed.

This is the actual energy-in-probability approximation claim needed for the W extension, not the easier L² approximation with an extra expected-energy premise. It uses no L¹ boundedness-to-weak-compactness inference, no compact support criterion, no L∞ duality and no uncontrolled vector-space setting.

Verdict: PASS
The source approximation is correctly represented, with valid finite-measure and local-interval generalizations and no excess assumptions or junk integrals.

## Mechanical checks and limits

`mfg.py coherence` was run without `--write`. It printed no statement-specific or zero-argument-`Prop` warning for this note. Its two failures were that the built book edition and built status edition are out of date; it also reported the project-wide backlog of 430 upstream declarations without notes. Those records were not changed. The inspected local definitions are parameterized predicates or explicit mathematical constructions, not hidden fixed claims.

This is a fidelity audit of a challenge statement, not proof certification: the target has a `sorry` in its challenge, and no implementation of this target was found under `lean/`. No build, audit recording, approval, or Git mutation was performed. The final six-file `mfg.py audit-form` check is the form validation for this comparison.
