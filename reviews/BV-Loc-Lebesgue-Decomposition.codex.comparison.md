# Fidelity audit by codex

## Source reconstruction (written before opening the note or Lean)

Source checked in the shared checkout's `literature/books/foundations/EvansGariepy2015.pdf`,
revised edition, bibliography key `evansgariepy2015`. The worktree has no local
literature directory. The book's introductory Warnings distinguish summability
(finite absolute integral) from its broader word integrability, and keep actual
functions rather than identifying almost-everywhere equal representatives.
All almost-everywhere statements below concern Lebesgue measure unless specified.

Section 5.1, More Notation, pp. 196–197: for every f in BVloc(U), U open
in R^n, each signed component mu_i of the distributional derivative decomposes
into an absolutely continuous part and a singular part relative to Lebesgue
measure. The ac part has a locally summable density f_i; Df=(f_1,...,f_n).
Thus [Df]=Lebesgue*Df+[Df]^s. The decomposition is measure-theoretic; the
singular part need not be finite on all of an unbounded U. Densities are unique
only almost everywhere; the singular component and vector derivative are unique.
The measure and density witnesses may depend on f and U, with no universal bound.

## Verdict and comparisons

Verdict: PASS

The note accurately isolates the measure-theoretic decomposition behind the
source's More Notation, pp. 196–197, and discloses both differences: it applies
to any locally finite polar pair, without requiring it to arise as Df, and
states existence rather than a separate uniqueness theorem. Theorem 1.31,
p. 52, is the cited positive-measure decomposition; its use on signed coordinate
derivatives in the book is correctly replaced by decomposing the positive μ.

The generalization is permitted by `plan.md` section 14 (general measure theory
where needed). Its concrete use is the derivative pair from the structure theorem.
It does not assume global finiteness of μ. It identifies the actual density on
all compactly localized Borel subsets, not only on the whole compact set.
Read `lean/AnalysisBase/BoundedVariation/StructureTheorem.lean:199` and
`Challenges/AnalysisBase/BoundedVariation/StructureTheorem.lean:88`.
They agree with the Statement, including the quantifier order and local domain U.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ`: Euclidean dimension, including the harmless singleton case | standing |
| `E d`: real Euclidean norm, inner product and Lebesgue measure | standing |
| `U : Set (E d)`: ambient domain | standing |
| `hU`: U open | standing |
| `μ : Measure (E d)`: positive Borel measure | source |
| `σ : E d → E d`: polar field | source |
| `hσm`: a.e. strong measurability of σ | source |
| `hσ`: norm one μ-a.e. | source |
| `hσ.x`: μ-a.e. point | source |
| `hμ`: μ has no mass outside U | source |
| `hμK`: finiteness on compact subsets of U | source |
| `hμK.K`: every localization set | source |
| `hμK.IsCompact K` | source |
| `hμK.K ⊆ U` | source |
| The arbitrary polar pair μ,σ need not be the derivative of a particular f | ruled (plan.md, section 14, general measure theory) |
| Existential `g : E d → E d`: density of the ac part | source |
| Existential `N : Set (E d)`: singular carrier | source |
| Conclusion `MeasurableSet N` | source |
| Conclusion `volume N = 0` | source |
| Conclusion `LocallyIntegrableOn g U volume` | source |
| Conclusion `μ.restrict Nᶜ ≪ volume` | source |
| Conclusion `K`: every localization set | source |
| Conclusion `IsCompact K` | source |
| Conclusion `K ⊆ U` | source |
| Conclusion `A`: every set within K | source |
| Conclusion `MeasurableSet A` | source |
| Conclusion `A ⊆ K` | source |
| Conclusion equality of the two vector integrals | source |
| Local-integrability unfolding: each point x in U | source |
| Local-integrability unfolding: an integrable relative neighborhood at x | source |


## Independent proof sketch of the general statement

An open Euclidean U has a countable compact exhaustion. Compact finiteness and
μ(U-complement)=0 make μ sigma-finite, although it need not be locally finite
at boundary points outside U as an ambient measure. Lebesgue decomposition of
this sigma-finite positive measure gives μ=ρ dx+μ_s and a Borel Lebesgue-null
N carrying μ_s. Consequently μ restricted to N-complement equals ρ dx there
and is absolutely continuous. Choose a measurable representative σ' of σ and
put g=ρ σ' off N, zero on N, using a finite representative of ρ a.e.
For every compact K contained in U, integral_K norm(g) <= μ(K)<infinity.
Hence g is locally integrable on U. Change of density gives the asserted vector
integral identity for every Borel A contained in K. The residual vector measure
σ(μ restricted to N) is singular. This proof uses no derivative-specific fact,
which justifies the generalization independently of the implementation.

## Definitions and possible junk values

The only project-specific carrier here is `E d`, the abbreviation for Euclidean
space in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean:24`; there is no
project bundle hiding additional assumptions. For it and the decomposition's
standard measure predicates: body PASS; carrier/type PASS; representative
independence PASS; characterization PASS; arbitrary-choice dependence PASS.
Borel measures are the Mathlib encoding of the source's Borel-regular outer
measures. Finite-dimensional a.e. strong measurability has exactly the required
completed-measurability interpretation for σ. Compact local testing covers U by
exhaustion and determines the ac vector measure uniquely there. It does not assert
g is globally integrable or require a finite vector measure on all U.

The witnesses g and N may depend on μ,σ,U. N is not unique: enlarging it by a
null set can make no difference. g is unique only a.e. **on U**; its values off
U are unconstrained, as the note's phrase "on U" requires. Different measurable
representatives of σ produce the same local vector measure and the same g a.e.
There is no `Classical.choose` density or fallback built into the statement.
The proof's representative choices are harmless for these a.e. conclusions.
On A contained in compact K, σ is integrable with respect to μ, and g is
integrable with respect to volume; their restricted integrals cannot be junk
zero values. The null set condition, the absolute-continuity condition and
the vector identities together give precisely ac-plus-singular decomposition.

For nonvacuity, μ=0, σ=0, g=0, N=empty works in every dimension. In positive
dimension on U=R^d, μ=volume+Dirac(0), σ=e_1 has g=e_1 and N={0}; this witnesses
both components simultaneously. In dimension zero unit norm forces μ=0, so the
correct zero case remains. A density blowing up near the boundary of a proper
open U is also allowed, provided each compact subset of U has finite mass.

This is readable measure theory, not a weakened moment assertion. No compact
support shortcut, L1 weak compactness, Linfinity duality, or infinite-dimensional
vector-measure Radon–Nikodym assumption is used. Existence is the source's displayed
decomposition; the note does not silently claim a formal uniqueness theorem.

## Mechanical checks

`mfg.py coherence` completed with 1654 notes and 0 problems. The only notice was
383 upstream declarations without notes; no closed-Prop or statement-specific
warning was printed for this result. I checked the definition bodies too. The
production and challenge signatures are identical after whitespace normalization.
No new compilation, kernel replay or challenge check is asserted by this audit.
No other system's comparison and no seeded expected verdict was read.
Form validation: `mfg.py audit-form` (run after completing this comparison).
