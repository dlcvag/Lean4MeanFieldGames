# Fidelity audit: Mathlib-Convex-On

## Source premises (recorded before reading the note body or Lean declarations)

The note metadata identifies upstream Mathlib and has `sources: []`. There is no paper citation to verify in `literature/`. The source is the pinned upstream documentation in `.lake/packages/mathlib/Mathlib/Analysis/Convex/Function.lean`, read separately from its declarations.

For an ordered scalar system 𝕜, a vector-like domain E, an ordered value space β, a subset s and a function f, require that s is convex and that for every x,y in s and every nonnegative a,b with a+b=1, f(a • x+b • y) ≤ a • f(x)+b • f(y). Convexity of the domain is part of the predicate, not an optional external assumption.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| 𝕜 : Type | typing |
| E : Type | typing |
| β : Type | typing |
| Semiring 𝕜 | standing |
| PartialOrder 𝕜 | standing |
| AddCommMonoid E | standing |
| AddCommMonoid β | standing |
| PartialOrder β | standing |
| SMul 𝕜 E | typing |
| SMul 𝕜 β | typing |
| s : Set E | source |
| f : E → β | source |
| Convex 𝕜 s, first conjunct | source |
| x : E | source |
| x ∈ s | source |
| y : E | source |
| y ∈ s | source |
| a : 𝕜 | source |
| b : 𝕜 | source |
| 0 ≤ a | source |
| 0 ≤ b | source |
| a + b = 1 | source |

## Comparison and definition checks

Verdict: PASS

Source against note: both require convexity of the set as well as the two-point inequality. The source overview contains a prose occurrence with the order of f and s interchanged, but its main-declaration list and the actual definition use `ConvexOn 𝕜 s f`, as does the note. No external textbook theorem is cited.

Note against Lean: `.lake/packages/mathlib/Mathlib/Analysis/Convex/Function.lean:57` is exactly `Convex 𝕜 s ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ a b, 0 ≤ a → 0 ≤ b → a+b=1 → ...`. All endpoints a=0 or b=0 are included. The Lean minimum is a semiring with a partial order and bare scalar operations, not order-compatible module axioms. The note's familiar ordered-module language describes the intended setting; its explicit operational definition still gives the exact predicate without using any extra compatibility law. No compatibility, continuity, differentiability, or finite-dimensionality is silently assumed in the inequality.

Definition body: PASS. Carrier/type: PASS, a predicate parameterized by the scalar operations and orders listed in the signature. Representative independence: PASS/not a quotient definition; equality of f on s suffices because convex combinations remain in s. Characterization: PASS, including the convex-domain conjunct, which rules out vacuously calling a function on a nonconvex set convex. Arbitrary choice: PASS, none occurs.

Vacuity: empty s makes both conjuncts true, intentionally and as documented. A nonempty example is a constant real function on ℝ. Conversely s={0,1} in ℝ is not convex, even for f=0, because its midpoint is missing. No fderiv, integral or division default occurs. The definition states the full intended property rather than a lemma about it; it makes no assertion about compact support, duality or L1 weak compactness.

## Mechanical checks and scope

All binders above are those of the pinned upstream declaration, with internal quantifiers listed where needed. Universe levels are typing parameters. No project-defined structure or bundle occurs, so there are no hidden project fields to classify; upstream Lp, continuous-linear-map, topology and measure bundles have their usual meanings described above. Default measure arguments are elaboration defaults, not extra hypotheses.

For mechanical warnings I ran the exact read-only `coherence.disguised_theorems` checker used by `mfg.py coherence`, restricted to these ten notes and the existing production export, without invoking its rebuild/record-loading wrapper. Each of the ten declarations is present and has an empty project-local closure; the checker returned no warnings. No argument-free project Prop is hidden in these definitions. I did not run a rebuild or read another auditor's comparison. These are upstream definitions with no challenge, not theorem proofs awaiting kernel validation.

The remaining known traps (compact support versus support inside an open domain, identification of the full L∞ dual, and weak subsequences from mere L1 boundedness) are not asserted here. Where relevant, vector-valued and representative issues are addressed explicitly above. No source misprint is being silently repaired, and no external paper correspondence is claimed.

Validation: `mfg.py audit-form` accepted this comparison. No audit record was written.
