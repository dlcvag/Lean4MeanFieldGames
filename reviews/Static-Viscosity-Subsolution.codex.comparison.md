# Static-Viscosity-Subsolution — Codex fidelity audit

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

This is the explicitly ruled extension of Tran's test inequality, rather than
an assertion that discontinuous functions on arbitrary sets are Tran's original
solutions. pending_decisions.md R13 and docs/SPEC_CHANGES.md (4 December 2026,
relative differentials) explicitly authorize arbitrary Ω, relative jets and
keeping continuity outside the predicate. Both the Statement and Fidelity
sections disclose this. On open Ω with continuous u and F, it characterizes
the source notion exactly.

I inspected lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean and the
open-set bridges in lean/PDEBase/HamiltonJacobi/StaticViscosity.lean.
The definition universally quantifies x ∈ Ω and p in the relative superdifferential,
and concludes F x (u x) p ≤ 0. It agrees with the note, including the
inequality orientation and use of a relative rather than ambient differential.
There is no challenge for this definition.

## Binder inventory (including the unfolded relative differential)

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension | standing |
| Allowing n = 0 | ruled (plan.md section 14, concrete Euclidean setting; degenerate case checked below) |
| Ω : Set (EuclideanSpace ℝ (Fin n)), without openness | ruled (pending_decisions.md R13; docs/SPEC_CHANGES.md, 4 December 2026) |
| F : Rⁿ → R → Rⁿ → R, without continuity | ruled (pending_decisions.md R13 part 2) |
| u : Rⁿ → R, without continuity | ruled (pending_decisions.md R13 part 2) |
| x : Rⁿ in the universal test | source |
| x ∈ Ω | source |
| p : Rⁿ in the universal test | source |
| p ∈ frechetSuperdiffWithin Ω u x | ruled (pending_decisions.md R13 part 1, relative jet) |
| E : Type*, instantiated as EuclideanSpace ℝ (Fin n) in the jet definition | typing |
| NormedAddCommGroup E instance, the canonical Euclidean one | typing |
| InnerProductSpace ℝ E instance, the canonical real inner product | typing |
| Ω : Set E in frechetSuperdiffWithin | ruled (pending_decisions.md R13 part 1) |
| u : E → ℝ in frechetSuperdiffWithin | ruled (pending_decisions.md R13 part 2) |
| x : E in frechetSuperdiffWithin, tested only when x ∈ Ω | source |
| p : E in the jet set comprehension | source |
| ε : ℝ | source |
| 0 < ε | source |
| y : E, eventually in 𝓝[Ω] x | ruled (pending_decisions.md R13 part 1) |

There is no project-defined structure or hidden bundle in this statement.
The Euclidean typeclass instances supply standard norm/inner-product structure,
not extra mathematical restrictions. The unrelated coercivity structure in the
same file is not used and contributes no hypotheses.

## Separate definition checks

- Body: PASS. The ε-bound is exactly the correct first-order supergradient
  inequality. The neighborhood is inside the universal ε quantifier, so its
  radius may shrink with ε; this is not an erroneously fixed-radius bound.
- Carrier/type: PASS. The outer predicate has type Prop and the jet has type
  Set Rⁿ. Total extensions of u and F cause no extra dependency. At tested
  points x ∈ Ω, u(x) and eventual values u(y) involve only Ω; F is evaluated
  at x ∈ Ω and r=u(x). Outside values cannot affect the predicate.
- Independence of representatives: PASS. These are pointwise functions, not
  almost-everywhere equivalence classes. Two extensions agreeing on Ω have
  equal relative tests, since their values coincide at x and eventually at y.
- Characterization: PASS within the disclosed R13 scope. If Ω is open and
  x ∈ Ω, then 𝓝[Ω] x = 𝓝 x. Removing y=x changes nothing because the
  affine bound there is equality. For y≠x divide by the positive |y-x| to
  recover the source's limsup/liminf criterion. Conversely that criterion
  gives each ε-bound. This proves equivalence, not only compatibility.
- Arbitrary choice: PASS. No chosen gradient, Classical.choose, fallback
  derivative, integral, inverse or extremum occurs in the defining expression.

The finite Euclidean n=0 extension is harmless: the space is a singleton,
the only vector is 0, every jet test is equality, and at its only point the
predicate reduces to F(0,u(0),0) ≤ 0. This is the ordinary zero-dimensional
differential test, not a junk derivative. Empty Ω is intentionally vacuous.
For arbitrary nonopen Ω the definition is stronger at included boundary points:
at an isolated point every p is a relative jet. This agrees with R13 and the
note; it is not silently identified with the open-domain source.

## Vacuity, readability and traps

The predicate is satisfiable for every Ω with F=0 and any u. It is not
identically true: with Ω=Rⁿ and u=0, p=0 is a jet, and the constant
Hamiltonian F=1 violates the displayed inequality. Empty jets impose no
condition, as in the source; this is intended local vacuity, not an inconsistent
hypothesis. The note's half-line example is correct: for u(y)=y at zero,
the upper jet is [1,∞) and the lower jet is (-∞,1].

The definition is readable as an ordinary scalar PDE test and is the complete
definition being claimed, not a weak replacement theorem. No density of compact
support, L∞ duality, vector-valued compactness, or weak L¹ subsequence assertion
occurs. No junk integral, zero denominator or nondifferentiable fderiv is used.
The note's informal references to touching functions and comparison principles
must be understood with those theorems' hypotheses; the explicit Fidelity
section supplies the continuous/open scope for the source identification.

Mechanical check: PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence
completed with 1047 notes and 0 problems. It printed no warning for this note
or declaration, and no argument-free Prop warning. Its five unrelated open-task
warnings and aggregate 422 missing upstream-note notice do not introduce a
hypothesis here. Direct inspection confirms that every local predicate in this
statement's definition closure is parameterized. No build or recording command
was run for this textual fidelity audit.
