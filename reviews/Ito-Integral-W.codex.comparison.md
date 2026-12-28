# Fidelity comparison: Ito-Integral-W

Auditor: codex (OpenAI), 19 December 2026. Scope: the declarations listed in the request; no challenge. No other system’s comparison was consulted. The notes were initially opened to locate their citations, before the source reconstruction; this departs from the requested source-before-note order. The source premises below were written before opening any target Lean or challenge. This chronology is disclosed rather than represented as a blind source-first reading.

Source checked: `literature/books/foundations/Oksendal2003.pdf`, the registered sixth edition, sixth corrected printing, against bibliography key `MR2001996`. Printed page numbers below refer to that PDF (its publication imprint is 2013, whereas the bibliography records the sixth edition as 2003).

## Source premises and quantifiers (recorded before Lean)

Standing assumptions: Section 2.1, printed pp. 8–10 (PDF pp. 39–41), fixes a complete probability space (Ω, F, P). Random variables are measurable maps to Euclidean space, and L² identifies functions equal almost surely. Time is nonnegative real time. These assumptions are not to be silently replaced by arbitrary measures or by arbitrary nonmeasurable representatives.

Section 3.3, printed pp. 34–35 (PDF pp. 65–66), fixes real Brownian B, an increasing filtration H for which B is a martingale, and f jointly measurable and H-adapted. Definition 3.3.2 replaces the expected square-integrability condition by ∫ₛᵀf²dt<∞ almost surely. For every terminal t and f∈W_H, step functions fₙ can be chosen with ∫₀ᵗ|fₙ−f|²ds→0 in probability. Equation (3.3.1) defines the integral as the probability limit of their integrals. The limit is a random variable and is independent, almost surely, of the approximation. There exists a continuous version as t varies; the value at a single time is determined only modulo null sets. The source gives neither a preferred pointwise representative nor a fallback outside this domain. Translating the construction to an interval [S,T] uses the same deterministic endpoints.

Verdict: PASS

The definition chooses exactly the limit described in the note, with zero when no witness exists. On the source domain, existence and uniqueness modulo null sets identify it with (3.3.1). The note explicitly permits a nonmeasurable representative on incomplete spaces and does not claim uniqueness or canonical values for arbitrary inadmissible inputs.

## Binder and dependency-field inventory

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
| B : NNReal → Ω → ℝ, arbitrary driver before theorems impose Brownianity | ruled (plan.md section 14; explicit totalization, scope below) |
| f : NNReal → Ω → ℝ | source |
| X : Ω → ℝ, existential limit | source |
| φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ), existential sequence | source |
| n : ℕ, approximation index tending to infinity | source |
| ε : ℝ, universally quantified with 0 < ε | source |
| Squared time-error tail probabilities tend to zero for every ε>0 | source |
| TendstoInMeasure P (integrals of φₙ) atTop X | source |
| h : proof that such X and φ exist, used by Classical.choose | typing |
| g and c : generator and scalar in (φ n).sum | typing |
| t : NNReal in the squared error | source |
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
| MemLp branch of each generator’s integral; otherwise zero | typing |
| elementaryIntegral.map_add' and map_smul' | typing |
| Unfolded itoClassW condition when the note claims source meaning: joint measurability | source |
| Unfolded itoClassW condition: adaptedness for every time | source |
| Unfolded itoClassW condition: almost-sure finiteness of the time integral of f² | source |

## Source against note and Lean

`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:62` quantifies first over X and then over a sequence of formal bounded elementary combinations. Its first convergence clause is the probability of {ω : ofReal ε ≤ ∫⁻t, ofReal((φₙ(t,ω)−f(t,ω))²)} tending to zero, for every positive real ε. Its second clause is Mathlib’s `TendstoInMeasure` for the L² representatives of `elementaryIntegral`. Both match the note. Using ≥ instead of > at the threshold is equivalent after replacing ε by ε/2. Squaring real quantities before `ofReal` loses no sign information. The time measure is timeVolume S T, not P, and the outer probabilities are under P.

Under the source assumptions, bounded elementary approximations exist by truncation, localization and the L² approximation. The probability estimate for elementary integrals bounds the probability of a large integral by the probability of a large time-square norm plus a constant multiple of δ/ε². Apply it to differences of approximations to obtain a Cauchy sequence in probability; completeness in probability gives a measurable limit. Apply the same estimate to two different approximations to get almost-sure equality of their limits. This proves characterization, not just existence of a possibly unrelated witness. Compatibility of the filtration with Brownian B is essential for this identification; it is deliberately not an input to the totalized definition.

The section 14 general-measure justification is narrower than a stochastic-integral theorem: the displayed existential predicate and the choose-or-zero function make sense for every measure, and are exactly what the note describes. The stochastic interpretation is claimed only on the source-compatible domain. L² representatives are a.e. measurable even for a general P. Mathlib’s `TendstoInMeasure.aemeasurable`, at `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean:384`, needs no finiteness assumption and shows that any chosen limit here is a.e. measurable. Thus the note’s unconditional a.e.-measurability claim is justified, including the zero branch.

## Separate definition verdicts

- **Body: PASS.** The two witness clauses, the existential order, choice of X and zero fallback are stated accurately.
- **Carrier/type: PASS in the explicitly described sense.** Ω→ℝ is appropriate for a potentially non-L² integral. It carries a chosen representative rather than an equivalence class or a bundled measurable function. On the complete spaces of the source the a.e.-measurable chosen limit is measurable.
- **Representative independence: PASS on the source domain, modulo null sets only.** Changing representatives of the countably many elementary L² integrals does not change convergence in probability; combine their null sets. Comparing two approximating sequences gives the same a.e. output by the argument above. Exact pointwise equality of representatives is not asserted.
- **Characterization: PASS on W with Brownian-compatible filtration.** On all other inputs the definition is the explicitly described extension, not a claim that every function has a stochastic integral.
- **Arbitrary choice/junk: PASS as disclosed.** `h.choose` really is used. On an incomplete Wiener space, for f=0 and φₙ=0, both 0 and 1_A for a nonmeasurable subset A of a measurable null set satisfy the witness predicate. The code need not pick a measurable representative. On the source domain choice affects only null sets, just as the note says; on arbitrary inputs choice can matter more.

One additional boundary test is important. For a nonmeasurable time set A⊂[0,1) with both A and its complement of inner Lebesgue measure zero, f(t,ω)=1_A(t) has zero **lower** squared-error integral both against 0 and against 1_[0,1). With genuine Brownian B, the two constant approximation sequences have integral limits 0 and B₁−B₀, which do not agree almost surely. Therefore the lower-integral formula does not characterize a unique stochastic integral for arbitrary f, even with Brownian B. This is outside W and is not a counterexample to the current note, whose uniqueness assertion explicitly requires W. It explains why one cannot drop that condition in a downstream theorem. The note’s “one such X” statement remains literally correct.

For S=T or S>T, the time measure and all admissible generator increments vanish, so the chosen limit is a.e. zero, though it need not be pointwise zero. For S<T, f=0 and the zero elementary sequence witness nonvacuity; the constant process 1 under compatible Brownian B gives the nontrivial increment B_T−B_S. The claimed continuous version is a separate theorem, not smuggled into this function type. There are no numerical constants in a target conclusion whose permitted dependencies need checking; approximation witnesses may depend on B,ℱ,P,S,T,f, while their limits agree a.e. on the source domain.

## Mechanical checks and limits of evidence

`mfg.py coherence` was run without `--write`. It printed no mechanical warnings for these declarations (in particular, no argument-free Prop in their closures). Its three failures concerned stale generated book, status-book and ledger output, not these definitions. It also reported 430 upstream declarations without notes globally; that is not a target-specific mathematical warning. No generated output was changed. No audit-recording command, git write or Lean build was run. The comparison is a mathematical/source audit, not a new kernel replay.

The named auxiliary results in the notes are not evidence of checked proofs in this checkout merely because the prose says “proved”: for example, `BrownianExistence.lean` under `Challenges/AnalysisBase/Stochastic/` still has `sorry`, and `Elementary-Processes-Dense.md` records its theorem as stated/queued. The mathematical arguments in this comparison do not assume those challenge placeholders as proofs. Implementation and review status must remain separate from this fidelity verdict.

The four standard traps of plan.md section 7 were checked: there is no compact-support/density assertion involving an open spatial domain, no L∞ dual identification, no weak compactness claim based only on an L¹ bound, and no unspecified vector target requiring a missing Banach hypothesis. The relevant L² spaces are complete real Hilbert spaces, and the vector targets used here are explicitly finite-dimensional Euclidean spaces.

Form check: `mfg.py audit-form` accepted all six completed comparisons, including the two FAIL verdicts; form validity does not turn a FAIL into a PASS.
