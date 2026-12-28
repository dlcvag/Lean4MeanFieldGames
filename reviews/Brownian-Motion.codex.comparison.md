# Fidelity comparison: Brownian-Motion

Auditor: codex (OpenAI), 19 December 2026. Scope: the declarations listed in the request; no challenge. No other system’s comparison was consulted. The notes were initially opened to locate their citations, before the source reconstruction; this departs from the requested source-before-note order. The source premises below were written before opening any target Lean or challenge. This chronology is disclosed rather than represented as a blind source-first reading.

Source checked: `literature/books/foundations/Oksendal2003.pdf`, the registered sixth edition, sixth corrected printing, against bibliography key `MR2001996`. Printed page numbers below refer to that PDF (its publication imprint is 2013, whereas the bibliography records the sixth edition as 2003).

## Source premises and quantifiers (recorded before Lean)

Standing assumptions: Section 2.1, printed pp. 8–10 (PDF pp. 39–41), fixes a complete probability space (Ω, F, P). Random variables are measurable maps to Euclidean space, and L² identifies functions equal almost surely. Time is nonnegative real time. These assumptions are not to be silently replaced by arbitrary measures or by arbitrary nonmeasurable representatives.

Definition 2.2.1, printed p. 12 (PDF p. 43), fixes n-dimensional Euclidean space and x in that space. For every finite list 0 ≤ t₁ ≤ … ≤ tₖ and every list of Borel sets F₁,…,Fₖ, the joint distribution is the iterated heat-kernel distribution (2.2.1)–(2.2.2), with p(0,x,dy) = δₓ. This includes repeated times and the initial value B₀=x almost surely. Each Bₜ is a random variable. The process is not required continuous in Definition 2.2.1 itself; printed pp. 14–15 (PDF pp. 45–46) establish a continuous modification and then adopt it as a convention. Equation (2.2.15) gives independence of the whole coordinate processes, each a one-dimensional Brownian motion. There is no filtration parameter in this definition. Independence is joint, not just pairwise. The relevant quantification is over all finite time lists, all Borel events, all coordinates, and, for continuity, almost every sample and then all times.

Verdict: PASS

The two predicates and their constructors/projections express the coordinate-law definition, with the explicitly disclosed almost-everywhere measurability extension. They recover the source on its complete probability spaces. This verdict does not certify the note’s claims about the proof status of downstream theorems.

## Binder and field inventory

The common parameters apply to both structures and all requested generated declarations; each constructor takes precisely the listed fields, and each projection takes an inhabitant of its parent structure.

| Binder or hypothesis | Classification |
|---|---|
| Universe level | typing |
| Ω : Type, the sample space | standing |
| MeasurableSpace Ω | standing |
| n : ℕ, coordinate dimension | source |
| B : NNReal → Ω → EuclideanSpace ℝ (Fin n) | source |
| x : EuclideanSpace ℝ (Fin n), deterministic starting point | source |
| P : Measure Ω; probability is entailed, completeness is not assumed | ruled (plan.md section 14; almost-everywhere formulation justified below) |
| IsPreBrownianMotion.isPreBrownianReal_coord : ∀ i, IsPreBrownianReal (Bᵢ − xᵢ) P | ruled (decision ST1, docs/STOCHASTIC_PLAN.md section 0) |
| i : Fin n in the coordinate law | source |
| Nested IsPreBrownianReal.hasLaw : ∀ I : Finset NNReal, HasLaw of the restriction | source |
| I : finite set of times and evaluation times in I | source |
| Nested HasLaw.aemeasurable for each finite vector | ruled (plan.md section 14; complete-space equivalence below) |
| Nested HasLaw.map_eq : prescribed centered Gaussian law | source |
| IsPreBrownianMotion.iIndepFun_coord : independence of entire coordinate processes | source |
| Finite coordinate sets and their measurable path-cylinder events in iIndepFun | source |
| IsBrownianMotion.toIsPreBrownianMotion : inherited two fields | typing |
| IsBrownianMotion.cont : ∀ᵐ ω, Continuous (B · ω) | standing |
| ω : Ω, almost universally quantified before path continuity | standing |
| t : NNReal inside each path and coordinate evaluation | source |
| The structure proof supplied to each requested projection | typing |
| IsPreBrownianMotion.mk and IsBrownianMotion.mk: their field arguments as above | typing |

## Source against note, and note against Lean

The definitions are at `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39` and `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:50`. The first structure has exactly two fields, not a hidden filtration or independent-increments assumption; the second adds exactly almost-sure path continuity. Subtracting x only in the coordinate laws is correct: translating each coordinate by a deterministic constant leaves its generated σ-algebra unchanged, so independence of B and B−x are equivalent.

Independent centered real Gaussian coordinate processes have joint finite-dimensional covariance blocks δᵢⱼ min(s,t). Ordered time increments therefore have independent Gaussian laws with variances the successive time differences, giving the product heat kernels in (2.2.2). Conversely those kernels give the same Gaussian vector laws and independent coordinate cylinders; a monotone-class argument extends cylinder independence to the product σ-algebras. Finite sets of times lose neither repetitions nor order: pull back the law along the map from a list to its distinct time values. The t=0 marginal is δₓ. Thus the coordinate presentation is a characterization, not just a sufficient collection of moments.

The general-measure justification under section 14 is limited and concrete: the empty-index independence identity is P(Ω)=1, even when n=0. Thus the predicate never admits a zero or infinite-total-mass measure by vacuous coordinate quantification. For n>0 the coordinate laws also force probability. On a complete space, finite-vector AEMeasurable implies Measurable. On an incomplete space the extension admits nonmeasurable null modifications, as the note explicitly says; it does not claim that they are source random variables. Finite-dimensional probabilities and independence are unchanged by these null modifications. This is a useful law-level formulation compatible with Mathlib, not an unexplained claim about all representatives.

## Separate definition verdicts

- **Bodies: PASS.** Both fields of the pre-Brownian predicate and the continuity extension match the note. The generated `mk`, coordinate projections, inherited projection and `cont` add no further mathematical assertions.
- **Carrier/type: PASS.** These are predicates on actual paths, with a distinguished starting point, not just Gaussian marginal distributions. Euclidean norm topology is the intended finite-dimensional topology. Dimension zero is harmless: the sole vector path is constant, and independence still forces probability.
- **Representatives: PASS with the stated distinction.** Pre-Brownian laws are invariant under fixed-time null modification. Brownian path continuity is not invariant under arbitrary such modifications, and the definition correctly tests the chosen version. For example on a product carrying Brownian W and uniform U∈(0,1), Bₜ=Wₜ+1_{t=U} has the same finite-dimensional laws but discontinuous paths; it is pre-Brownian and is not Brownian in the continuous convention. This is precisely why the structures differ.
- **Characterization: PASS on the source setting.** The Gaussian/cylinder argument above establishes equivalence. The incomplete-space enlargement is stated explicitly in the note, including the example W+1_A for a nonmeasurable subset A of a measurable null set.
- **Arbitrary choice/junk: PASS.** Neither body contains `Classical.choose`, a fallback integral or a derivative. Upstream HasLaw explicitly requires AEMeasurable and so does not obtain a Gaussian law from a junk pushforward.

Vacuity is also excluded mathematically by canonical Wiener measure and its finite independent products, translated by x. This is a source witness, not a claim that the current checkout contains a checked construction. There are no numerical constants or existential witnesses in a target theorem to audit here. Readability is good. A small citation correction remains: the Lean docstrings say the continuous convention starts on p. 13, whereas the explicit “from now on” convention is on printed p. 15; the note itself cites it correctly. This does not change either predicate.

## Mechanical checks and limits of evidence

`mfg.py coherence` was run without `--write`. It printed no mechanical warnings for these declarations (in particular, no argument-free Prop in their closures). Its three failures concerned stale generated book, status-book and ledger output, not these definitions. It also reported 430 upstream declarations without notes globally; that is not a target-specific mathematical warning. No generated output was changed. No audit-recording command, git write or Lean build was run. The comparison is a mathematical/source audit, not a new kernel replay.

The named auxiliary results in the notes are not evidence of checked proofs in this checkout merely because the prose says “proved”: for example, `BrownianExistence.lean` under `Challenges/AnalysisBase/Stochastic/` still has `sorry`, and `Elementary-Processes-Dense.md` records its theorem as stated/queued. The mathematical arguments in this comparison do not assume those challenge placeholders as proofs. Implementation and review status must remain separate from this fidelity verdict.

The four standard traps of plan.md section 7 were checked: there is no compact-support/density assertion involving an open spatial domain, no L∞ dual identification, no weak compactness claim based only on an L¹ bound, and no unspecified vector target requiring a missing Banach hypothesis. The relevant L² spaces are complete real Hilbert spaces, and the vector targets used here are explicitly finite-dimensional Euclidean spaces.

Form check: `mfg.py audit-form` accepted all six completed comparisons, including the two FAIL verdicts; form validity does not turn a FAIL into a PASS.
