# Fidelity comparison — Static-Viscosity-Reflection

Auditor: codex. Date: 2026-12-05.

## Source reconstruction (written before opening notes, Lean, or challenges)

Source checked directly in `literature/books/Tran2021/`, against bibliography key `tranHamiltonJacobiEquationsTheory2021` (Tran, Hamilton–Jacobi Equations: Theory and Applications, AMS, 2021). No other comparison was read.

Definition 1.7 (`chapter1-HJ.tex`, lines 392–399) takes an open set Ω in real Euclidean n-space, a real function on Ω, and each x in Ω. D− and D+ quantify over all Euclidean covectors p and use, respectively, a nonnegative liminf and a nonpositive limsup of the first-order remainder divided by distance as y tends to x, y ≠ x. Definition 1.9 (lines 466–486) assumes Ω open, F continuous on Ω × ℝ × ℝⁿ, and u continuous on Ω. For every x in Ω and every p in D+u(x), the subsolution inequality is F(x,u(x),p) ≤ 0; for every p in D−u(x), the supersolution inequality is F(x,u(x),p) ≥ 0. A solution has both properties. There is no boundary condition in this definition. Remark 1.11 explicitly permits empty differentials to make the corresponding pointwise test vacuous.

The reflection exercise (`chapter1-HJ.tex`, lines 588–600) assumes a bounded domain Ω ⊆ ℝⁿ, continuous F:Ω × ℝⁿ → ℝ, and continuous viscosity solution u, and concludes −u solves F̃(x,p)=−F(x,−p). Proposition 1.10(a), lines 491–498, gives D+f=−D−(−f). It therefore also exchanges subsolutions and supersolutions, and applying reflection twice gives equivalences. Dependence on u in F would require reflecting the scalar argument as well: F̃(x,r,p)=−F(x,−r,−p). No global boundedness is needed for this local sign computation; these extensions must be identified as such, not attributed verbatim to Exercise 6.

## Verdict

Verdict: PASS — all three equivalences match the note and challenge. Their disclosed extensions of the source exercise are valid for the R13 predicates, including arbitrary sets, scalar-value dependence, discontinuous data and n=0.

This is a mathematical fidelity pass, not a declaration that the branch passes coherence: the missing differential notes listed below still need resolution.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| Part 1: implicit `n : ℕ` | ruled (plan.md section 14, The setting; proof sketch below) |
| Part 1: implicit `Ω : Set ℝⁿ`, unrestricted by openness or boundedness | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Part 1: implicit `F : ℝⁿ → ℝ → ℝⁿ → ℝ`, including scalar-value dependence | ruled (plan.md section 14, The setting; proof sketch below) |
| Part 1: implicit `u : ℝⁿ → ℝ`, no continuity assumption | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Part 1: reflected-equation lambda binder `x : ℝⁿ` | source |
| Part 1: reflected-equation lambda binder `r : ℝ` | ruled (plan.md section 14, The setting; proof sketch below) |
| Part 1: reflected-equation lambda binder `p : ℝⁿ` | source |
| Part 2: implicit `n : ℕ` | ruled (plan.md section 14, The setting; proof sketch below) |
| Part 2: implicit `Ω : Set ℝⁿ`, unrestricted by openness or boundedness | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Part 2: implicit `F : ℝⁿ → ℝ → ℝⁿ → ℝ`, including scalar-value dependence | ruled (plan.md section 14, The setting; proof sketch below) |
| Part 2: implicit `u : ℝⁿ → ℝ`, no continuity assumption | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Part 2: reflected-equation lambda binder `x : ℝⁿ` | source |
| Part 2: reflected-equation lambda binder `r : ℝ` | ruled (plan.md section 14, The setting; proof sketch below) |
| Part 2: reflected-equation lambda binder `p : ℝⁿ` | source |
| Part 3: implicit `n : ℕ` | ruled (plan.md section 14, The setting; proof sketch below) |
| Part 3: implicit `Ω : Set ℝⁿ`, unrestricted by openness or boundedness | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Part 3: implicit `F : ℝⁿ → ℝ → ℝⁿ → ℝ`, including scalar-value dependence | ruled (plan.md section 14, The setting; proof sketch below) |
| Part 3: implicit `u : ℝⁿ → ℝ`, no continuity assumption | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Part 3: reflected-equation lambda binder `x : ℝⁿ` | source |
| Part 3: reflected-equation lambda binder `r : ℝ` | ruled (plan.md section 14, The setting; proof sketch below) |
| Part 3: reflected-equation lambda binder `p : ℝⁿ` | source |


These are equivalences with no assumed subsolution or supersolution hypothesis. Each implication assumes its corresponding side. The shared expanded binders below apply separately to both sides of all three equivalences, with (F,u) replaced on the left by (F̃,−u).

| Binder or hypothesis | Classification |
|---|---|
| Relative-differential helper carrier `E : Type*`, instantiated here as `EuclideanSpace ℝ (Fin n)` | typing |
| Helper instance `[NormedAddCommGroup E]`, the ordinary Euclidean additive normed group | typing |
| Helper instance `[InnerProductSpace ℝ E]`, the ordinary Euclidean real inner product | typing |
| Helper parameter `Ω : Set E`, the same domain as the predicate | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Helper parameter `u : E → ℝ`, the same function as the predicate | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Helper parameter `x : E`, the point tested by the predicate | source |
| D+ test: universally quantified `x : ℝⁿ` | source |
| D+ test: hypothesis `x ∈ Ω` | source |
| D+ test: universally quantified `p : ℝⁿ` | source |
| D+ test: hypothesis `p ∈ frechetSuperdiffWithin Ω u x`, with relative rather than ambient differential | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| D+ helper set-comprehension binder `p : E` | source |
| D+ helper: universally quantified `ε : ℝ` | source |
| D+ helper: hypothesis `0 < ε` | source |
| D+ helper: eventual binder `y : E` along `𝓝[Ω] x`; equivalently some radius δ>0, then every y∈Ω with distance less than δ | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| D− test: universally quantified `x : ℝⁿ` | source |
| D− test: hypothesis `x ∈ Ω` | source |
| D− test: universally quantified `p : ℝⁿ` | source |
| D− test: hypothesis `p ∈ frechetSubdiffWithin Ω u x`, with relative rather than ambient differential | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| D− helper set-comprehension binder `p : E` | source |
| D− helper: universally quantified `ε : ℝ` | source |
| D− helper: hypothesis `0 < ε` | source |
| D− helper: eventual binder `y : E` along `𝓝[Ω] x`; equivalently some radius δ>0, then every y∈Ω with distance less than δ | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Part 1 forward implication: subsolution of reflected equation | source |
| Part 1 backward implication: supersolution of original equation | source |
| Part 2 forward implication: supersolution of reflected equation | source |
| Part 2 backward implication: subsolution of original equation | source |
| Part 3 forward implication: solution of reflected equation | source |
| Part 3 backward implication: solution of original equation | source |
| Each solution side: subsolution conjunction component | source |
| Each solution side: supersolution conjunction component | source |

## Source → note → Lean

The source reconstruction used the file's location 588–600; counting exercise environments confirms the note's Exercise 7 numbering. The source exercise assumes a bounded domain, continuous F(x,p), and continuous u, and asks for the implication taking a solution u to −u with Hamiltonian −F(x,−p). The note discloses every extension: general F(x,r,p), no regularity/domain hypotheses, separate sub/supersolution assertions, and biconditionals. Its main Statement explicitly says Ω is any set and no continuity is assumed. This is a genuine generalized reflection theorem, with the original exercise as a direct specialization, rather than a source-free auxiliary lemma or an undisclosed restriction.

R13 authorizes the arbitrary-set, continuity-free predicates. Section 14 permits concrete Euclidean generalizations with an identified use; here the operation supplies the comparison symmetry and the eikonal example identified in the note. The following proof checks that the enlarged domain and F dependence do not change the truth of the statement. No excess assumption is introduced, and no conclusion of the source is lost. All three signatures are identical between challenge and production. The reflected equation in both is exactly `fun x r p => -F x (-r) (-p)`; both r and p change sign.

## Independent proof sketch of the generalization

For every ε>0 and eventual y∈Ω near x, negate the defining upper differential inequality for −u. It becomes

u(x)+⟨−p,y−x⟩−ε‖y−x‖≤u(y).

Thus p∈D+_Ω(−u)(x) iff −p∈D−_Ωu(x). The analogous lower/upper identity follows in exactly the same way. This is pointwise algebra in the same filter and requires neither continuity nor openness, boundedness, nonemptiness, or positive dimension. Substituting a reflected supergradient p into the left side of part 1 gives

F̃(x,−u(x),p)=−F(x,u(x),−p).

Hence its ≤0 condition is exactly the ≥0 condition on the corresponding lower gradient of u. The map p↦−p is a bijection, proving both implications of part 1. Reversing the differential roles proves part 2. Conjoining the two and commuting their order proves part 3. This argument also establishes the scalar-value-dependent generalization, rather than assuming that reflection of p alone suffices. Specializing F to be independent of r gives the printed exercise; applying reflection twice recovers the converse.

## Witness dependence, vacuity, and readable scope

There are no existential constants or selected functions. The reflected F and −u are explicit and depend only on the input F and u; the transformed gradient is exactly −p. No uncontrolled dependence on a test radius or gradient appears in F̃. If Ω=∅, both sides are true on the empty domain and the equivalence remains meaningful for nonempty domains too. At isolated points both differentials are the whole space and the same sign bijection proves the claim. In dimension zero the singleton-gradient tests have the same algebraic correspondence. For a nonvacuous example take Ω=ℝⁿ, F(x,r,p)=r and u=0; both solution predicates hold. Taking F=1 and u=0 makes the original solution false and the reflected one false. The identities therefore do not assert that every function is a solution. There are no `fderiv`, integrals, division or chosen witnesses in these statements, and every binder has a direct mathematical meaning.

## Definition closure and mechanical checks

The statement closure uses the three viscosity predicates and the relative Fréchet differential definitions in `PDEBase.Spec.HamiltonJacobi.StaticViscosity`. They are explicit predicates, not structures with undisclosed fields. The solution predicate has two conjunction components, precisely subsolution and supersolution. The table below expands both components and the differential binders. The Euclidean norm, inner product, topology and real order are the standard Mathlib ones. The private abbreviation E in the proof is just EuclideanSpace; no project bundle changes the carrier. The coercivity structure in the same Spec file is not used by these statements.

The superdifferential body is ∀ε>0, eventually for y∈Ω near x, u(y)≤u(x)+⟨p,y−x⟩+ε‖y−x‖. The subdifferential reverses the inequality and subtracts the error. Thus the body, carrier, representative independence, source characterization on open sets with continuous data, and absence of arbitrary choice each PASS inspection. Agreement of functions on Ω gives identical values at the tested x∈Ω and eventual y∈Ω, hence identical differentials. For open Ω the within filter is the ambient filter; removing the harmless y=x equality and dividing by positive distance yields exactly the source's limsup/liminf conditions. This explains the R13 extension without relying on another audit.

`python3 -B tools/mfg.py coherence` exited 1, reporting 1045 notes and 86 project-wide problems. There are no argument-free-Prop warnings for this note. Its relevant failures are that `PDEBase.HamiltonJacobi.frechetSuperdiffWithin` and `PDEBase.HamiltonJacobi.frechetSubdiffWithin` have no notes (repeated per target that uses them). Both bodies are inspected here; the standalone-note requirement remains a coherence/landing issue. No clean coherence run or fresh compilation is claimed. The requested production signatures were compared textually with `Challenges/PDEBase/HamiltonJacobi/EikonalExamples.lean` and are identical, including every hypothesis, sign and domain. The challenge imports only Mathlib and Spec, not the solution module. This textual inspection does not claim a new kernel replay.

No compact-support density, scalar-dual representation, or L¹ weak compactness argument occurs. The vector carrier is finite-dimensional real Euclidean space, so no missing vector-space assumption is hidden. There are no integrals, choice-selected witnesses or extrema fallbacks in these conclusions. An empty differential causes the intentional pointwise vacuity, not a silent replacement of a derivative by zero. Definitions are nontrivial: on a nonempty open set with u=0, F=0 satisfies both predicates, F=1 fails subsolution, and F=−1 fails supersolution.
