# Fidelity comparison: Kolmogorov-ProbSimplex-Invariance

Auditor: codex. Date: 2026-11-24.

## Premises first

Source-availability reconstruction, written before opening the note body or Lean: citation metadata names GPV and `gomesContinuousTimeFinite2013`. The bibliography identifies the latter as Gomes–Mohr–Souza, *Continuous Time Finite State Mean Field Games*, Applied Mathematics & Optimization 68 (2013), 99–143, DOI 10.1007/s00245-013-9202-8. A recursive listing of literature contains no copy of that paper. The available GPV book refers to it in its introductory literature survey and bibliography entry [117], but supplies no finite-state Kolmogorov statement, hypotheses, or proof to reconstruct. Thus no exact printed-source quantifiers can honestly be attributed to either local citation. This source limitation is recorded before comparison, rather than inferring source premises from the Lean. The standard mathematical subject is a finite real matrix of transition rates with nonnegative off-diagonal entries and zero row sums, and a differentiable probability trajectory obeying the forward equation; this sentence is an independent subject reconstruction, not a claim that the missing source was inspected.

## Supplementary source comparison

The note supplies a locator to GPV chapter 4. Inspection of the available PDF at printed pp.35–36 confirms the continuum analogues: equations (4.1) and (4.2) are transport/Fokker–Planck equations on T^d×[0,T], with a smooth vector field b, smooth initial datum m0>=0 of integral 1, and classical smooth solutions (apart from separately discussed weak solutions). Proposition 4.1 concludes that the spatial integral is 1 at every time in the solution horizon; Proposition 4.3 preserves nonnegativity. The standing text even calls the classical solutions positive before the positivity proof. These are not finite-state matrix-ODE statements. This supplementary examination was prompted by the note's locator; the initial source-availability record above was written before opening the note or its formal declaration. The specifically claimed finite-state source, Gomes–Mohr–Souza 2013, is unavailable under literature, so its standing regularity assumptions and exact quantifiers cannot be checked.

## Binder and hypothesis table

`excess` below means that the current local source evidence and recorded rulings do not justify that finite-state binder as a source transcription. It does **not** mean the hypothesis is mathematically unnecessary or that the theorem is false. An unavailable source cannot be silently classified as inspected.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe parameter of `ι` | typing | Lean universe polymorphism has no mathematical constraint. |
| `ι : Type` | excess | A finite-state carrier is attributed to the unavailable cited paper; the available continuum proposition does not supply this carrier. |
| `[Fintype ι]` | excess | Finite state space; not an assumption of the available GPV PDE result. |
| `Q : ℝ → ι → ι → ℝ` | excess | Matrix-valued rates with no time regularity; exact source assumptions cannot be checked. |
| `m₀ : ι → ℝ` | excess | Finite vector initial datum, in place of the GPV smooth density. |
| `T : ℝ` | source | Finite time horizon appears in the local GPV equations. |
| `m : ℝ → ι → ℝ` | excess | Finite-dimensional pointwise trajectory, not the printed PDE's spatial density. |
| `hT : 0 ≤ T` | standing | Nonnegative time horizon. |
| `hSol : IsKolmogorovSolution Q m₀ T m` | excess | Exact finite-state solution class requires checking the unavailable source. |
| `IsKolmogorovSolution` field `m 0 = m₀` | source | Initial-value condition corresponds directly to GPV equation (4.3). |
| `IsKolmogorovSolution` field `∀ s∈[0,T], ∀ i, HasDerivWithinAt (m · i) (Σj m(s,j)Q(s,j,i)) [0,T] s` | excess | Endpoint one-sided classical finite-state ODE and its regularity are not supplied by the available PDE source. |
| Inner ODE binder `s : ℝ` | source | Every time in the solution horizon. |
| Inner ODE premise `s ∈ [0,T]` | source | Source time interval. |
| Inner ODE binder `i : ι` | excess | Finite coordinate quantifier has no literal binder in the available PDE source. |
| `t : ℝ` | source | Arbitrary observation time. |
| `ht : t ∈ [0,T]` | source | The conclusion stays within the solution horizon. |
| `hQ : ∀ s∈[0,T], IsMarkovRateMatrix (Q s)` | excess | No exact local finite-state source to check this package against. |
| `hQ` inner binder `s : ℝ` | source | Every time in the source horizon. |
| `hQ` inner premise `s ∈ [0,T]` | source | The source horizon restriction. |
| `IsMarkovRateMatrix` first field `∀ i j, i≠j → 0≤Q i j` | excess | Nonnegative off-diagonal transition rates; finite-state citation unavailable. |
| First-field inner index `i` | excess | Finite state index absent from the available PDE statement. |
| First-field inner index `j` | excess | Finite state index absent from the available PDE statement. |
| First-field inner premise `i≠j` | excess | Off-diagonal restriction needs the finite-state source. |
| `IsMarkovRateMatrix` second field `∀ i, Σj Q i j=0` | excess | Zero row sums need the finite-state source. |
| Second-field inner row index `i` | excess | Finite state index absent from the available PDE statement. |
| `hm₀ : m₀ ∈ ProbSimplex ι` | excess | Finite-simplex package requires the missing finite-state citation. |
| `ProbSimplex` first membership field `∀ i, 0 ≤ m₀ i` | source | Nonnegative initial density is in GPV's chapter-4 standing assumptions. |
| First-field inner coordinate `i : ι` | excess | Discrete coordinate carrier requires the missing finite-state source. |
| `ProbSimplex` second membership field `Σi m₀ i = 1` | excess | Discrete mass-one normalization is an analogue of, not the same as, the printed Lebesgue integral normalization. |
| Conclusion `ProbSimplex` first membership field `∀ i, 0 ≤ m(t,i)` | excess | Finite-coordinate nonnegativity is only an analogue of the available PDE source. |
| Conclusion first-field inner coordinate `i : ι` | excess | The exact finite-state citation is unavailable. |
| Conclusion `ProbSimplex` second membership field `Σi m(t,i)=1` | excess | Finite mass-one conclusion is only an analogue of the available PDE source. |

All project predicate fields used by this theorem are expanded above. They are conjunctions/universal predicates, not opaque structures with further fields. Summation indices are finite dummy variables determined by `ι`, and carry no further hypotheses.

## Note against Lean and definitions

The note's Statement agrees with the actual theorem in `lean/MFG/FiniteState/Kolmogorov.lean`. All bound times lie in [0,T]. The definition in `lean/MFG/Spec/FiniteState/Basic.lean` requires m(0)=m0 and the forward equation componentwise with `HasDerivWithinAt`; its rate convention is m'_i=Σj m_j Q_ji, so rows of Q sum to zero. The polarity of the matrix indices is correct. There is no independent challenge for this declaration, as the request states. The note's explanation that these definitions are outside `Spec/` is outdated: they have been moved into `MFG.Spec.FiniteState.Basic`, and the old `Basic.lean` re-exports them. The relocation is recorded in `docs/SPEC_CHANGES.md` and does not certify the source correspondence.

For the used definitions: **body PASS** mathematically, with the forward ODE, nonnegative off-diagonal rates, zero row sums, and (where used) nonnegative unit-mass vectors; **carrier PASS**, finite real vectors and a real time parameter; **representative independence PASS**, no quotient representatives occur; **source-characterization FAIL as unverified**, because the exact finite-state citation is unavailable and the cited GPV propositions concern another model; **arbitrary-choice independence PASS**, no chosen rate, distribution, or junk fallback appears. The note uses conventional finite-state terminology and is readable.

## Independent proof and concrete source mismatch

Mass conservation follows by summing the forward equation and using zero row sums. Nonnegativity follows by the negative-part right-derivative argument: for the active negative/zero set J, Σj m_j Σ(i∈J)Q_ji is nonnegative because negative m_j multiply nonpositive partial row sums and the other terms are nonnegative. A strict barrier rules out growth of negative mass. Combining these with the two initial simplex fields proves both conclusion fields. No nonnegativity along the trajectory is assumed in advance.

Concrete counterexample to equality of the formal class with the available smooth continuum source class: take two states, T=1, a(s)=1 when s is rational and 0 otherwise, Q(s)=[[-a(s),a(s)],[a(s),-a(s)]], m0=(1/2,1/2), and constant m(s)=m0. Every Q(s) is a Markov rate matrix and mQ=0, so the derivative condition and every formal hypothesis hold despite Q being discontinuous everywhere. The GPV source assumes a smooth continuum drift. This example witnesses the change of setting and regularity, not a counterexample to the true simplex invariant. The unavailable finite-state paper is needed to substantiate the claimed exact source match.

## Dependence, vacuity, junk values, and known traps

There are no existential constants or selected witnesses in the conclusion; it holds for every specified observation time (and coordinate where appropriate), with the given initial data. A singleton state space with Q=0 and m=m0=1 is a nonempty model of every hypothesis here. For an empty state type the mass identity and coordinatewise positivity are valid empty-sum/empty-family statements; simplex membership is impossible because it would say 0=1, so the simplex theorem is conditionally vacuous only in that expected degenerate case. It does not affect the inhabited examples.

For T>0, `HasDerivWithinAt` means actual derivatives on the interior and actual one-sided derivatives at endpoints; it supplies continuity and is not totalized `deriv`. At T=0 derivatives within the singleton do not determine a unique derivative, but the only requested time is 0 and the initial condition alone gives each conclusion. Thus the singleton-interval degeneracy cannot prove any false dynamics. No totalized integral or Fréchet derivative occurs. The positivity proof's division by 2t occurs only after proving t>0. All sums are finite. There is no L1 compactness, L-infinity dual identification, compact-support surrogate, or unqualified vector-valued integration trap. The target is the announced invariant, not an existence theorem or a disguised assumption of the conclusion.

## Mechanical warnings

The read-only `mfg.py coherence` run reported no statement-specific warning and no nullary-Prop warning for this closure. Its nonzero exit concerned globally stale generated book/status output. No build, challenge check, or kernel replay was performed in this audit.

Verdict: FAIL

The mathematical theorem and note-to-Lean comparison pass, but the required source-fidelity audit cannot pass: the specifically cited finite-state paper is absent under literature, while the available GPV result is a different continuum model. The note asserts that it matches the unavailable source, and does not adopt section 7's explicit `project-lemma` route. The examples above expose the source-class mismatch; they are not fabricated counterexamples to a true theorem. Obtain and check the cited source locally, or explicitly present the result as a project lemma with its independent proof, before recording a passing audit.
