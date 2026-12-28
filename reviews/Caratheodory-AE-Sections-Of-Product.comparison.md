# Fidelity comparison: Caratheodory-AE-Sections-Of-Product

Auditor: codex (OpenAI). Date: 2026-12-04.

## Premises first (recorded before opening Lean or the challenge)

Source discovery: the note has `sources: []`, the `project-lemma` tag, and explicitly
says that no source passage is cited. There is consequently no printed source from
which to reconstruct premises or check a citation in `literature/`. The worktree
has no `literature/`; the main checkout's literature directory exists. No paper
claim is being attributed to that directory. I read the note to establish this
source status; I have not yet opened its Lean or challenge. The applicable audit
basis is the project-lemma ruling in plan.md section 7, requiring an independent
proof sketch rather than invented source premises.

Independent mathematical reconstruction to check: universally quantify measure
spaces (X, μ), (S, ν) with both measures s-finite. Give S a Fréchet–Urysohn
topology and the target β a pseudometrizable topology with its Borel measurable
structure. For every subset K of S, every function f : X × S → β equal almost
everywhere for μ × ν to a measurable function, and every s in K, assume that
f(x, ·) is continuous on K for μ-almost every x and every neighbourhood U of s
has ν(U ∩ K) > 0. Conclude that f(·, s) equals a measurable function μ-almost
everywhere. No uniform exceptional set in s, measurability of K, compatibility of
the topology and measurable structure of S, or separability of β is presumed.

Independent proof plan: Fubini for null sets makes f(·, t) almost-everywhere
measurable for ν-almost every t. Every U ∩ K meets this conull set, so s lies
in the closure of its intersection with K. Fréchet–Urysohn supplies a sequence
of good points tending to s. Continuity on K implies almost-everywhere
convergence of the corresponding sections to f(·, s); stability of
almost-everywhere measurability under sequential limits in a pseudometrizable
Borel target gives the conclusion. This is the general measure-theoretic setting
allowed by plan.md section 14, with the identified use being the Hamiltonian
sections in GomesUcer2026. The remaining comparison must check this proof plan's
hypotheses against the actual declaration and underlying definitions.

## Verdict and scope

Verdict: PASS

The statement is a true, accurately described project lemma under the explicit
project-lemma ruling in plan.md section 7. It is not a claimed transcription of
an external theorem. Its challenge and production signatures agree, including
the ambient instance parameters supplied by the file-level variable block.
This is a fidelity verdict from source inspection and an independent argument,
not a new compilation or kernel-replay certification.

## Binder table

Here `ruled (plan.md section 7, project-lemma ruling)` refers to the explicitly
labelled, source-free auxiliary lemma and the independent proof below; section
14 additionally permits its general measure-theoretic setting. Mathematical
assumptions are not misclassified as merely needed for typechecking.

| Binder or hypothesis | Classification |
|---|---|
| Universe levels u_1, u_2, u_3 | typing |
| X : Type u_1 | typing |
| S : Type u_2 | typing |
| β : Type u_3 | typing |
| MeasurableSpace X | ruled (plan.md section 7, project-lemma ruling) |
| TopologicalSpace β | ruled (plan.md section 7, project-lemma ruling) |
| PseudoMetrizableSpace β | ruled (plan.md section 7, project-lemma ruling) |
| MeasurableSpace β | ruled (plan.md section 7, project-lemma ruling) |
| BorelSpace β | ruled (plan.md section 7, project-lemma ruling) |
| TopologicalSpace S | ruled (plan.md section 7, project-lemma ruling) |
| FrechetUrysohnSpace S | ruled (plan.md section 7, project-lemma ruling) |
| MeasurableSpace S | ruled (plan.md section 7, project-lemma ruling) |
| μ : Measure X | ruled (plan.md section 7, project-lemma ruling) |
| ν : Measure S | ruled (plan.md section 7, project-lemma ruling) |
| SFinite μ | ruled (plan.md section 7, project-lemma ruling) |
| SFinite ν | ruled (plan.md section 7, project-lemma ruling) |
| K : Set S | ruled (plan.md section 7, project-lemma ruling) |
| f : X → S → β | ruled (plan.md section 7, project-lemma ruling) |
| hf : AEMeasurable (Function.uncurry f) (μ.prod ν) | ruled (plan.md section 7, project-lemma ruling) |
| hcont : ∀ᵐ x ∂μ, ContinuousOn (f x) K | ruled (plan.md section 7, project-lemma ruling) |
| s : S | ruled (plan.md section 7, project-lemma ruling) |
| hs : s ∈ K | ruled (plan.md section 7, project-lemma ruling) |
| hK : ∀ U ∈ nhds s, ν (U ∩ K) ≠ 0 | ruled (plan.md section 7, project-lemma ruling) |

There is no project-defined structure or bundle in this statement, hence no
additional project fields hiding assumptions. In particular it does not inherit
`Zero β`, metrizability of S, or second countability from the preceding theorem.

## Independent proof, checked against definitions

Choose a measurable F equal to the uncurried f almost everywhere for μ.prod ν.
Enclose its exceptional set in a measurable product-null set E. Fubini/Tonelli
for the two s-finite measures gives a ν-conull set G of t for which the x-section
of E is μ-null. At each t in G, x ↦ F(x,t) is measurable, and agrees μ-almost
everywhere with x ↦ f(x,t).

For a neighbourhood U of s, if U ∩ K misses G, it is contained in the ν-null
complement of G. Monotonicity would give ν(U ∩ K) = 0, contradicting hK.
Thus s belongs to closure(G ∩ K). The Fréchet–Urysohn property gives t_n in
G ∩ K converging to s. For every x in the μ-conull continuity set,
f(x,t_n) converges to f(x,s), using s ∈ K and relative continuity on K.
Countably many measurable representatives of f(·,t_n) can be chosen with one
common μ-null exceptional set. Their almost-everywhere limit is almost-everywhere
measurable in a pseudometrizable Borel target. This last fact does not require
separability or completeness: choose a compatible pseudometric and test closed
sets by their continuous distance functions; after modification on a measurable
null set the sequence converges everywhere. This also handles non-Hausdorff
pseudometric targets, whose Borel sets cannot distinguish zero-distance points.

The local Mathlib file
`Mathlib/MeasureTheory/Constructions/BorelSpace/Metrizable.lean`, lines 26–84,
provides exactly this sequential-limit result with precisely these target
assumptions. `AEMeasurable` in `MeasureSpaceDef.lean`, lines 400–411, means
existence of an actual measurable representative, not merely null-measurability.
`FrechetUrysohnSpace` requires closure to lie in sequential closure; it is not the
weaker condition called `SequentialSpace`. These definitions validate every
step of the independent argument. The production proof follows the same steps.

## Source against note; note against Lean

The note explicitly disclaims a printed source, accurately labels this as a
supporting result, and gives its Hamiltonian application. There are no note
citations to verify in literature. The module's shared introductory reference
to Ekeland–Temam VIII §1 is contextual, not used here as evidence that this
precise general statement is printed there; the corresponding book exists at
`literature/books/foundations/EkelandTemam1999.pdf` in the main checkout.
No claim about that book's precise theorem is certified by this audit.

The note's X × S notation is equivalent to the curried Lean f via
`Function.uncurry`. Both measures are s-finite in both versions. The target
is pseudometrizable with exactly its Borel sigma algebra. There is no implicit
Borel requirement on S. Continuity holds for almost every x, on all of K;
the conclusion concerns each fixed eligible s. The hypothesis that every
neighbourhood charges U ∩ K is exactly hK: for a nonnegative extended measure,
nonzero is equivalent to strictly positive. As usual for a measure evaluated
on an arbitrary set, this uses its outer-measure extension; K and U need not
be measurable. The note's displayed values of ν on these sets are read with
that convention, and the proof needs only monotonicity on arbitrary sets.

All quantifiers and hypotheses match. The conclusion has an existential
measurable representative, which may depend on f, μ, ν, K, s and the ambient
structures. There is no quantitative constant. It does not assert one jointly
measurable choice of representatives for all s, nor equality off one null set
uniformly in s. Neither does the note.

## Vacuity, junk values, readability and traps

The hypotheses are satisfiable with nonzero measures: take X = S = β = ℝ,
μ = ν = δ₀, K = ℝ, s = 0, and f identically zero. Every neighbourhood of 0
has ν-measure one, all sections are continuous, and f is measurable. More
substantively, real Lebesgue measures and K = ℝ also satisfy the support
condition at every s for this f. No nonemptiness assumption is silently needed:
if K is empty there is no hs; if ν is zero there is no hK; μ = 0 gives the
legitimate almost-everywhere conclusion. These edge cases do not make the
theorem globally vacuous.

The support hypothesis has genuine content. Without it take Lebesgue measure
on both real axes, K = {0}, s = 0, and f(x,t) = 1_A(x) when t = 0 and zero
otherwise, for a non-Lebesgue-measurable A. The product function agrees with
zero outside a null line and its restriction to K is continuous for every x,
but its section at 0 has no measurable representative. This is a diagnostic
counterexample to deleting hK, not a counterexample to the audited statement.

There is no derivative, division, integral, norm default, or numerical fallback
in the statement. The auxiliary measurable representative and compatible metric
may be selected by choice inside the proof, but no arbitrary chosen value is
exposed in the conclusion. The semantics of AEMeasurable are existential, and
changing representatives on null sets preserves that predicate. No new
definition needs separate body/carrier/representative verdicts.

The statement is readable in standard measure-theoretic terms. Its generality
serves the documented application and the independent proof works in that
generality. It does not claim to replace the full Carathéodory version theorem.
The four listed known traps involving compact support, L∞ duals, vector-valued
regularity, and L¹ weak compactness do not arise. The relevant target-space
trap is addressed explicitly by pseudometrizability and the Borel assumption;
no Banach-space or separability hypothesis has been silently dropped.

## Mechanical warnings and verification limits

I attempted `python3 tools/mfg.py coherence` without `--write`. It failed before
performing its checks because the sandbox forbids opening the shared lock
`~/WorkLocal/lean4mfg/memory.lock` (PermissionError). Therefore this
report does not claim that coherence passed or that it produced zero warnings.
Manual inspection of the entire statement shows only Mathlib definitions and
instances, no project-defined constant in its semantic closure, and in
particular no project `Prop` with no arguments assumed as an unproved theorem.
The upstream typeclasses are parameterized mathematical properties, not hidden
fixed claims. No build, fingerprint recording, audit recording or git write was
performed; no other system's comparison was read.
