# Norm-Eikonal-Viscosity — Codex fidelity audit

## Source premises and quantifiers, reconstructed before Lean inspection

Source: Tran (2021), literature/books/Tran2021/chapter1-HJ.tex in the main
checkout .. This worktree has
no literature directory. I checked the actual LaTeX and the canonical bibliography
entry tranHamiltonJacobiEquationsTheory2021, not merely the note's attribution.
Definitions 1.7–1.9 occur at lines 392–399 and 465–486; Exercise 1.5 is the
sixth exercise, around lines 578–587. The existing misprint list contains no
correction to these target statements.

The source fixes an open Ω ⊆ Rⁿ, in positive finite Euclidean dimension,
a continuous F : Ω × R × Rⁿ → R and a continuous u : Ω → R. For every
x ∈ Ω and p ∈ Rⁿ, D⁺u(x) is defined by the punctured limsup of
(u(y)-u(x)-p·(y-x))/|y-x| being ≤ 0; D⁻ uses liminf ≥ 0.
Equivalently, for every ε > 0 an appropriate neighborhood exists, depending
on ε, x, p and u, on which the upper or lower affine bound with error
ε|y-x| holds. A subsolution tests F(x,u(x),p) ≤ 0 for every x ∈ Ω and
every p ∈ D⁺u(x); a supersolution tests F(x,u(x),p) ≥ 0 for every
x ∈ Ω and every p ∈ D⁻u(x). Solution means both. No existence of a jet
at every point is assumed. Theorem 1.8 supplies the C¹ touching-function
characterization for continuous functions on open sets.

Exercise 1.5 fixes u(x)=|x| on the open ball B₁(0), asks for D⁺ and D⁻
at every point, and asks to show u is not a viscosity solution of |Du|=1.
It imposes no boundary data. Off zero both jets are {x/|x|}; at zero the
upper jet is empty and the lower jet is the closed unit ball. The source
does not explicitly assert here either a global subsolution result or a
solution result for -|x|; those require separate justification.

Process disclosure: citation discovery displayed excerpts of the notes before
this reconstruction. The reconstruction above was written in the tool-call
text before opening Lean or the challenge; its first attempted file write
failed on Python string formatting and is now restored. Thus the source-before-
Lean ordering was respected, but the stricter source-before-note ordering was
not fully achieved. No other system's comparison was read.

## Source against note; note against Lean

Verdict: PASS

All four statements are true, and their quantifiers and domains agree with the
note. The source's non-solution conclusion is present in full, with the stronger
failure of the supersolution condition. The note explicitly identifies the global
subsolution and negative-norm solution as additions to Exercise 1.5. These are
verified consequences, not silently attributed printed results. The preceding
source reconstruction distinguishes them from the exercise's request to compute
the jets, which is supplied by the separate Norm-Frechet-Differentials note.

I inspected all four production declarations in
lean/PDEBase/HamiltonJacobi/EikonalExamples.lean, their matching declarations in
Challenges/PDEBase/HamiltonJacobi/EikonalExamples.lean, and all three viscosity
predicates and both relative jet definitions in
lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean. The challenge imports
Mathlib and the Spec only; it does not reach its solution. The four production
signatures match the challenge signatures, including n implicit and hn explicit
only for the fourth statement. The conclusion's F is exactly ‖p‖-1, not 1-‖p‖.
The unit ball is open. No Dirichlet boundary condition is claimed.

## Binder inventory

Rows describing the conclusion closure apply to every occurrence; parameters
specialized to the displayed functions are not additional theorem assumptions.
There is no project-defined hypothesis bundle or structure in this closure.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ in norm_isStaticViscositySubsolution_eikonal | standing |
| n : ℕ in norm_not_isStaticViscositySupersolution_eikonal | standing |
| n : ℕ in norm_not_isStaticViscositySolution_eikonal | standing |
| n : ℕ in neg_norm_isStaticViscositySolution_eikonal | standing |
| hn : 0 < n in neg_norm_isStaticViscositySolution_eikonal | standing |
| n=0 admitted for the first three conclusions | ruled (plan.md section 14, concrete Euclidean setting; proof below) |
| Ω specialized to Set.univ in the first conclusion | ruled (plan.md section 7, disclosed additional consequence; proof below) |
| Ω specialized to Metric.ball 0 1 in the other conclusions | source |
| F specialized to fun x r p => ‖p‖-1 | source |
| x : Rⁿ in the Hamiltonian lambda | source |
| r : ℝ in the Hamiltonian lambda, ignored for this PDE | typing |
| p : Rⁿ in the Hamiltonian lambda | source |
| u specialized to fun x => ‖x‖ in conclusions 1–3 | source |
| u specialized to fun x => -‖x‖ in conclusion 4 | ruled (plan.md section 7, disclosed additional consequence; proof below) |
| x : Rⁿ in either function lambda | source |
| x : Rⁿ in the universal viscosity test | source |
| x ∈ Ω in the universal viscosity test | source |
| p : Rⁿ in the universal viscosity test | source |
| p ∈ frechetSuperdiffWithin Ω u x for the subsolution component | ruled (pending_decisions.md R13; docs/SPEC_CHANGES.md, 4 December 2026) |
| p ∈ frechetSubdiffWithin Ω u x for the supersolution component | ruled (pending_decisions.md R13; docs/SPEC_CHANGES.md, 4 December 2026) |
| n in the unfolded three viscosity predicates, instantiated by theorem n | typing |
| E : Type* in both jet definitions, instantiated as Rⁿ | typing |
| NormedAddCommGroup E instance | typing |
| InnerProductSpace ℝ E instance | typing |
| Ω : Set E in both jet definitions, instantiated by the conclusion domain | source |
| u : E → ℝ in both jet definitions, instantiated by the stated function | typing |
| x : E in both jet definitions | source |
| p : E in each jet set comprehension | source |
| ε : ℝ in each jet bound | source |
| 0 < ε in each jet bound | source |
| y : E eventually in 𝓝[Ω] x in each jet bound | ruled (pending_decisions.md R13 part 1) |

The positive-dimension hypothesis is the source's conventional nondegenerate
Euclidean setting and is mathematically necessary for conclusion 4. There are
no hidden regularity assumptions: both displayed functions and the Hamiltonian
are continuous. The source's openness assumption is satisfied by both domains.
R13 does not alter their interpretation because all tested points are interior.

## Independent proof sketch and dependency of witnesses

For n≥1, at x≠0 the norm is differentiable with gradient x/‖x‖ of norm one,
so both jet tests evaluate F to zero. At x=0, the superjet of the norm is
empty: applying a supposed bound with ε=1/2 in both directions along a unit
vector gives incompatible inequalities. Its subjet is the closed unit ball:
Cauchy–Schwarz gives one inclusion, and testing on the direction p gives
‖p‖≤1 for the other. These computations prove the global subsolution claim.
For every n, x=0 lies in the open unit ball and p=0 is a subjet of the norm.
The supersolution inequality would say 0≤-1, so it fails; the conjunction
therefore fails as well. No point is chosen by an opaque choice operator.

For n>0, the negative norm has, at zero, superjet the closed unit ball and
empty subjet. Thus F≤0 on its superjet and its supersolution test is vacuous
there. Away from zero both jets are {-x/‖x‖}, where F=0. This proves conclusion
4 directly. Equivalently use reflection with the sign-changed Hamiltonian:
-|x| solves ‖p‖-1=0 precisely when |x| solves 1-‖p‖=0. Simply negating u while
leaving F unchanged is not a general reflection theorem, and is not used here.

For n=0, R⁰ has just 0, its unit ball is the whole singleton, both functions
are zero, and both jets are {0}. Hence the subsolution inequality is -1≤0,
and the supersolution inequality fails. This proves conclusions 1–3 in the
added dimension and explains why conclusion 4 cannot omit hn. The note's
qualification of its almost-everywhere discussion is correct: dimension-zero
Lebesgue measure gives this singleton full measure, so the eikonal equation
is not satisfied almost everywhere there.

There are no existential solution witnesses or estimates with hidden constants.
The functions, Hamiltonian, radius 1 and counterexample x=p=0 are fixed
uniformly in n. The ε-neighborhood in a jet may depend on ε,x,p and the
specified function, as the source permits. The proof sketch justifies the
additional consequences independently of the existing Lean proof.

## Definition closure, vacuity, junk values and readability

Body: PASS for both jet predicates, both viscosity tests and their conjunction.
Carrier/type: PASS; these are pointwise real functions on finite Euclidean space,
with genuine Euclidean norms, not the coordinate supremum norm.
Representative independence: PASS; relative jets depend only on values in Ω
at tested x ∈ Ω, so arbitrary extensions outside Ω are irrelevant.
Characterization: PASS; on these open sets the relative filter is the ambient
neighborhood filter, and the ε-form equals the source limsup/liminf form.
At y=x the bound is equality, so including the base point introduces no extra
condition. Arbitrary choice: PASS; the definitions contain no Classical.choose
or arbitrary derivative or gradient selection.

No inconsistent hypothesis makes a theorem trivial: n=1 satisfies hn, and the
ball contains zero in every dimension. The empty jets at the relevant kinks are
intentional, while elsewhere there are real tests with F=0. The failure of the
norm to be a supersolution has the explicit real violated inequality -1≥0,
not a junk-value artifact. The theorem statements contain no integrals,
suprema, infima, derivatives or division. The normalized gradient in the
supporting computation is used only with x≠0 and hence ‖x‖>0. The inspected
production proof establishes differentiability before using its gradient.

The note is standard readable PDE mathematics, including the dimension endpoint,
sign and domain distinctions. The non-solution target is not replaced by a weak
helper lemma. Compact-support density, L∞ duality, vector compactness and L¹
weak subsequence traps are absent. The unused coercivity structure from the
Spec file contributes no hidden assumption. A minor metadata improvement would
be to mark the additional consequences with the project-lemma tag from plan.md
section 7; their non-source status is already explicitly disclosed in Fidelity,
and the source exercise itself is genuinely included in this multi-result note.

Mechanical check: PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence
completed with 1047 notes and 0 problems. No warning concerned this note or any
of its four declarations, and no argument-free Prop warning was printed.
The five open-task warnings concern other notes; the aggregate 422 missing
upstream-note notice is unrelated to these conclusions' fidelity. Inspection
of the local definition closure found no argument-free assumed proposition.
This audit checks fidelity and proof meaning, not a fresh kernel replay; no
build or audit-recording command was run.
