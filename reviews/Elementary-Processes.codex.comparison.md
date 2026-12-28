# Fidelity comparison: Elementary-Processes

Auditor: codex (OpenAI), 19 December 2026. Scope: the declarations listed in the request; no challenge. No other system’s comparison was consulted. The notes were initially opened to locate their citations, before the source reconstruction; this departs from the requested source-before-note order. The source premises below were written before opening any target Lean or challenge. This chronology is disclosed rather than represented as a blind source-first reading.

Source checked: `literature/books/foundations/Oksendal2003.pdf`, the registered sixth edition, sixth corrected printing, against bibliography key `MR2001996`. Printed page numbers below refer to that PDF (its publication imprint is 2013, whereas the bibliography records the sixth edition as 2003).

## Source premises and quantifiers (recorded before Lean)

Standing assumptions: Section 2.1, printed pp. 8–10 (PDF pp. 39–41), fixes a complete probability space (Ω, F, P). Random variables are measurable maps to Euclidean space, and L² identifies functions equal almost surely. Time is nonnegative real time. These assumptions are not to be silently replaced by arbitrary measures or by arbitrary nonmeasurable representatives.

Printed p. 26 (PDF p. 57), (3.1.9)–(3.1.10), fixes a real Brownian motion and an interval [S,T]. An elementary φ is a member of V(S,T) represented on a deterministic partition by Σⱼ eⱼ(ω)1_[tⱼ,tⱼ₊₁)(t), with each coefficient measurable at the left endpoint. Its integral is Σⱼ eⱼ(B_tⱼ₊₁−B_tⱼ). The definition itself does not demand bounded coefficients; Lemma 3.1.5 explicitly restricts to bounded elementary φ. On pp. 27–28, time smoothing and truncation show that bounded elementary processes suffice for density in V. Constants bounding individual coefficients may depend on that coefficient, not on ω; all partition endpoints are deterministic. Different representations of the same process have the same integral in L²(P), by the isometry. The closure is taken in the time-probability L² norm, not in a formal coefficient space.

Verdict: PASS

The note accurately describes bounded generators, formal finite combinations and their explicitly totalized images. On the source’s probability/Brownian domain these are the bounded elementary construction used in Lemma 3.1.5. The note states both the restriction from all elementary processes and the failure of process-representation independence outside that domain.

## Binder and field inventory

The common rows apply wherever the parameter occurs; ElementaryGen itself does not contain B or P. The constructor and all eight requested field projections are accounted for field by field.

| Binder or hypothesis | Classification |
|---|---|
| Universe level | typing |
| Ω : Type, the sample space | standing |
| Ambient measurable space mΩ on Ω | standing |
| P : Measure Ω, with the note’s explicit conventions outside probability spaces | ruled (plan.md section 14, general measures; scope and proof sketch below) |
| ℱ : Filtration NNReal mΩ | source |
| ℱ.seq : time-indexed σ-algebras | source |
| ℱ.mono': s ≤ t implies ℱ s ≤ ℱ t | source |
| ℱ.le': ℱ t ≤ mΩ for every t | standing |
| S : NNReal | source |
| T : NNReal | source |
| ElementaryGen.a : NNReal | source |
| ElementaryGen.b : NNReal | source |
| ElementaryGen.e : Ω → ℝ | source |
| ElementaryGen.le_a : S ≤ a | source |
| ElementaryGen.a_le_b : a ≤ b | source |
| ElementaryGen.b_le : b ≤ T | source |
| ElementaryGen.measurable_e : Measurable[ℱ a] e | source |
| ElementaryGen.bounded_e : ∃ C : ℝ, ∀ ω, abs (e ω) ≤ C | ruled (plan.md section 7, explicitly bounded stepping stone; source Lemma 3.1.5) |
| Bound witness C, allowed to depend on g, but not ω | source |
| ω : Ω in the coefficient bound and evaluations | source |
| ElementaryGen.mk : arguments a,b,e and the five condition fields above | typing |
| g : ElementaryGen ℱ S T, input to process/toLp/integral and field projections | source |
| B : NNReal → Ω → ℝ, unrestricted driver of the totalized elementary integral | ruled (plan.md section 14; algebraic construction and domain check below) |
| t : NNReal in g.process t ω | source |
| MemLp (uncurry g.process) 2 (dt.prod P), branch proof h | typing |
| MemLp (fun ω ↦ e ω * (B b ω − B a ω)) 2 P, branch proof h | typing |
| φ : ElementaryGen ℱ S T →₀ ℝ, a finitely supported coefficient function | typing |
| Each scalar coefficient c : ℝ in a finite combination | source |
| The finite support of φ and its generator index g | typing |
| elementaryEmbedding.map_add' and map_smul', inherited from Finsupp.linearCombination | typing |
| elementaryIntegral.map_add' and map_smul', inherited from Finsupp.linearCombination | typing |
| elementaryClosure.carrier: closure of range(elementaryEmbedding) | ruled (decision ST2, docs/STOCHASTIC_PLAN.md section 0) |
| elementaryClosure.zero_mem', add_mem', smul_mem': closure remains a submodule | typing |
| Range witness φ, closure candidate F and scalar c in these submodule fields | typing |

## Source against note and Lean

All target definitions are in `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean`: structure at line 85, process at 108, toLp at 114, integral at 121, embedding at 129, integral of combinations at 135, and closure at 141. The inequalities include S≤a≤b≤T, permit a=b, and impose genuine boundedness by one real C for every ω. The coefficient is measurable at a, not at b. No future-looking integrand is introduced.

The source definition of elementary allows unbounded square-integrable coefficients; the project deliberately uses the bounded class of its isometry lemma as generators. This is explicit in the note’s Statement and Fidelity, so plan.md section 7 permits this stepping stone. A finite combination of possibly overlapping intervals refines to a partition by taking all endpoints. On each refined interval, only coefficients whose left endpoints have already occurred contribute; filtration monotonicity makes the sum measurable at the new left endpoint. Finite sums preserve boundedness. Telescoping B-increments gives exactly (3.1.10). Conversely each bounded partition summand is a generator; real scalar multipliers can be absorbed in e. Truncation makes these bounded processes dense in the source integrand class, so the restriction does not silently replace the eventual integral by a smaller one.

The general construction under plan.md section 14 is algebraically valid: for any P and B, each of the two guarded definitions produces a specific L² element; Finsupp.linearCombination extends these assignments linearly on the **free** space, and the range closure is a closed submodule. This proof does not claim that arbitrary P gives a representation-independent integral of functions. On finite P the time process of every bounded generator is in L². For Brownian B its increment has a finite second moment and multiplication by bounded e preserves L², even before using compatibility with ℱ. Compatibility with ℱ gives the isometry and hence factorization through the process class. These are precisely the distinctions made in the note.

## Separate definition verdicts

- **Body: PASS for each requested definition.** g.process is the indicator of Ico a b times e; toLp tests its own MemLp; integral separately tests MemLp of e(B_b−B_a). The two linear maps sum those individual images, and elementaryClosure is the topological closure of the embedding’s range. The constructor and projections carry exactly the stated data.
- **Carrier/type: PASS.** ElementaryGen is data, not a proposition asserting an unproved isometry. The Finsupp space records syntax; it is not misidentified in the note with a quotient of actual processes. All analytic values and the closure live in their advertised real L² spaces.
- **Representative independence: PASS in the advertised scope.** Proof fields are irrelevant. In the source setting, if two combinations represent the same time-probability L² class, applying the isometry to their difference gives output norm zero. Thus their integrals agree in L²(P). On arbitrary measures this is deliberately not claimed, and the note’s cancellation example is valid.
- **Characterization: PASS for bounded elementary processes.** The partition/refinement argument gives both directions. The explicitly identified bounded restriction and formal presentation do not purport to enumerate every unbounded elementary function of the book before closure.
- **Choice/junk: PASS as disclosed.** Each bad generator is replaced by zero separately. With Ω=ℕ, counting measure, full filtration, Bₜ=t and interval [0,1], take e₁=1, e₂=1−1_{0}, e₃=1_{0}. Then g₁−g₂ and g₃ have the same actual process; the former’s embedding and integral are zero and the latter’s are nonzero. This is a real limitation, accurately stated in the current note, not a contradiction to its contract. On non-s-finite P the product-space embedding is always zero.

For a=b both the process and increment vanish. For S=T every generator has a=b=S, and the closure is zero. For S>T there is no generator, so the free space and closure are zero; the note claims only S≤T. Constant bounded coefficients on a probability space and S<T give nontrivial examples; zero is always available as a combination. No coefficient bound is required uniform across all generators. There is no theorem with a hidden uniform constant or weak substitute target here. The definitions and the formal-combination qualification are readable in ordinary mathematical language.

## Mechanical checks and limits of evidence

`mfg.py coherence` was run without `--write`. It printed no mechanical warnings for these declarations (in particular, no argument-free Prop in their closures). Its three failures concerned stale generated book, status-book and ledger output, not these definitions. It also reported 430 upstream declarations without notes globally; that is not a target-specific mathematical warning. No generated output was changed. No audit-recording command, git write or Lean build was run. The comparison is a mathematical/source audit, not a new kernel replay.

The named auxiliary results in the notes are not evidence of checked proofs in this checkout merely because the prose says “proved”: for example, `BrownianExistence.lean` under `Challenges/AnalysisBase/Stochastic/` still has `sorry`, and `Elementary-Processes-Dense.md` records its theorem as stated/queued. The mathematical arguments in this comparison do not assume those challenge placeholders as proofs. Implementation and review status must remain separate from this fidelity verdict.

The four standard traps of plan.md section 7 were checked: there is no compact-support/density assertion involving an open spatial domain, no L∞ dual identification, no weak compactness claim based only on an L¹ bound, and no unspecified vector target requiring a missing Banach hypothesis. The relevant L² spaces are complete real Hilbert spaces, and the vector targets used here are explicitly finite-dimensional Euclidean spaces.

Form check: `mfg.py audit-form` accepted all six completed comparisons, including the two FAIL verdicts; form validity does not turn a FAIL into a PASS.
