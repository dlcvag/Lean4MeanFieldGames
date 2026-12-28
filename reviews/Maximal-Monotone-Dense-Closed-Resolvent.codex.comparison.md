# Fidelity comparison by codex

## Source reconstruction (written before opening Lean or the challenge)

Source: `literature/books/foundations/Brezis2011.pdf`, bibliography key
`brezisFunctionalAnalysisSobolev2010`. The PDF was read from the main checkout's
literature collection because this worktree has no literature directory.
Section 7.1, printed pp. 181–183, assumes throughout a Hilbert space H.
Section 5.1, pp. 131–132, defines this as a real inner-product space complete
in its induced norm. Section 2.6 defines an unbounded linear operator as a
linear map on a linear subspace D(A), with no prior density, closedness or
boundedness requirement. Closed means closed graph in H × H.
For every such A, monotonicity means (Av,v) ≥ 0 for every v in D(A).
Maximal monotonicity means this plus: for every f in H there exists u in D(A)
with u + Au = f. It is not an assumption of surjectivity at every positive scale.

Proposition 7.1, printed pp. 181–182: every maximal monotone A has dense
domain and closed graph. For every real λ > 0, I + λA is bijective from
D(A) onto H, and its inverse, regarded as H → H, is bounded linear with
operator norm at most 1. The inverse depends on A and λ, never on a further
assumption or a fixed chosen right-hand side. The constant 1 is universal.

## Binder and hypothesis classification

The project introduces four definitions, all in
`lean/AnalysisBase/Spec/Monotone/Linear.lean:34`–76, and no additional structure.
The two conjuncts of maximal monotonicity are expanded below rather than
being accepted as an opaque bundle. The upstream operator's fields are also
listed. Rows for definition parameters apply at each occurrence.

| Binder or hypothesis | Classification |
| --- | --- |
| Universe level of H | typing |
| H, the arbitrary ambient Hilbert space | standing |
| NormedAddCommGroup H | standing |
| InnerProductSpace ℝ H, with its compatible real norm | standing |
| CompleteSpace H | standing |
| A : LinearPMap ℝ H H | source |
| A.domain : Submodule ℝ H | source |
| Domain carrier, zero membership, closure under addition, closure under real scalar multiplication | source |
| A.toFun : A.domain →ₗ[ℝ] H | source |
| A.toFun underlying function | source |
| A.toFun preservation of addition | source |
| A.toFun preservation of scalar multiplication | source |
| hA : IsMaximalMonotoneLinear A | source |
| hA.1 : IsMonotoneLinear A | source |
| v : A.domain in IsMonotoneLinear | source |
| 0 ≤ inner ℝ (A v) v for every such v | source |
| hA.2 : surjectivity of I + A | source |
| f : H universally quantified in hA.2 | source |
| u : A.domain existentially quantified in hA.2 | source |
| u + A u = f in hA.2 | source |
| H and its norm and inner product in each Spec definition | standing |
| A parameter in each Spec definition | source |
| lam : ℝ in the resolvent definition, evaluated at positive scales here | source |
| 0 < lam in the resolvent branch condition (not an additional theorem premise) | source |
| J : H →L[ℝ] H existential in the resolvent branch | source |
| Linearity and continuity bundled into J | source |
| u : A.domain in J's left inverse condition | source |
| J (u + lam • A u) = u in that condition | source |
| f : H in J's right inverse condition | source |
| u : A.domain existential in J's right inverse condition | source |
| J f = u and u + lam • A u = f in that condition | source |
| h, the proof of the resolvent branch condition used for choose | typing |
| lam : ℝ in the conclusion | source |
| 0 < lam in the conclusion | source |
| u : A.domain in the map asserted bijective | source |
| u : A.domain in the explicit left inverse equation | source |
| f : H in the explicit right inverse equation | source |
| u : A.domain, the right inverse witness | source |
| Jλ f = u and u + λAu = f, witnessed conclusions | source |

## Source against note, and note against Lean

Verdict: PASS

The Statement gives all three parts of Proposition 7.1 without restriction.
Its clarification of the two inverse equations spells out, rather than weakens,
what the source's inverse means. The production signature at
`lean/AnalysisBase/Monotone/MaximalMonotoneLinear.lean:222` agrees byte for byte
with the challenge signature at
`Challenges/AnalysisBase/Monotone/MaximalMonotoneLinear.lean:28` (excluding proof).
The quantified positive real λ, subspace domain, density, graph closedness,
bijectivity, both inverse equations and universal operator norm bound 1 all
match the note. This is the complete proposition, not a weaker auxiliary lemma.

The right inverse witness u depends only on A, λ and f, and is unique by
injectivity. Jλ depends only on A and λ; the bound 1 depends on neither.
No witness is chosen before its permissible parameters. Closedness is graph
closedness, not the generally false assertion that D(A) is closed.

## Definitions and choice checks

- **Monotonicity:** body PASS, carrier PASS, representative independence PASS,
  characterization PASS, choice independence PASS. It is precisely the source's
  quadratic-form inequality on the domain. For linear operators it also gives
  the difference-pair formulation by applying it to u − v.
- **Maximal monotonicity:** body PASS, carrier PASS, representative independence
  PASS, characterization PASS, choice independence PASS. The definition at
  `lean/AnalysisBase/Spec/Monotone/Linear.lean:44` adds only surjectivity at 1.
  It does not assume density, closedness or the requested positive-scale results.
- **Resolvent:** body PASS on the stated positive maximal-monotone regime;
  carrier PASS (a continuous linear H → H map, with image in D(A)); representative
  independence PASS; characterization PASS; arbitrary-choice independence PASS
  on that regime. The branch at line 57 requires both inverse equations.
  If J and K satisfy them, write f = u + λAu using K's right inverse equation;
  Jf = u = Kf by J's left inverse equation. Thus `Classical.choose` selects a
  unique map. Its existence is a consequence, not an extra hypothesis.
  Monotonicity gives ||u|| ≤ ||u + λAu||. Starting with surjectivity at 1,
  the contraction u ↦ Jλ₀((λ₀/λ)f + (1 − λ₀/λ)u) proves surjectivity
  for λ > λ₀/2; iteration reaches every positive λ. The inverse is linear
  and contractive. The source proof and the helper at
  `lean/AnalysisBase/Monotone/MaximalMonotoneLinear.lean:182` both establish
  that the zero fallback is unreachable here. Outside this regime the
  definition is a documented totalization, not a mathematical inverse claim.
- **Domain and graph:** PASS. Upstream `LinearPMap` has exactly a submodule
  and a linear map on it (`mathlib/Mathlib/LinearAlgebra/LinearPMap.lean:41`).
  There is no implicit continuity, density or closedness field. Its graph
  consists of (u,Au) with u in its domain (line 791), and `IsClosed` means
  closedness of that graph in the product topology
  (`mathlib/Mathlib/Topology/Algebra/Module/LinearPMap.lean:59`). Subtype
  membership proofs do not change the vector or the application of A.

## Mechanical and scope checks

`mfg.py coherence` was run without writing. It printed no statement-specific
warning and no argument-free Prop warning. It exited 1 because
`docs/ledger.csv` is out of date, and reported 426 upstream declarations without
notes globally. Those are not evidence against these mathematical statements;
the ledger was deliberately not rewritten. Independently inspecting the local
closure shows that the only Prop definitions, IsMonotoneLinear and
IsMaximalMonotoneLinear, both take A and expand to the source hypotheses.
No hidden fixed proposition is assumed. This is a source/statement audit,
not a new build, kernel replay, or status certification.

The bibliography entry at `bibliography/mfgv10_nn.bib:2654` gives year 2011
and the correct book despite the key's suffix 2010. No source misprint affecting
these propositions was found. No other auditor's comparison was read.
The compact-support, L-infinity duality, L-one weak-compactness and
vector-valued integration traps do not occur: there are no integrals,
derivatives or dual identifications, and the vector setting is explicitly a
complete real inner-product space. No finite-dimensionality, separability or
boundedness of A is assumed. The zero-dimensional Hilbert space is legitimate.

## Vacuity and independent mathematical check

Take H = ℝ and A = 0 on all of H: monotonicity is 0 ≥ 0 and u = f solves
u + Au = f. Then Jλ = identity, its norm is 1, its two inverse equations
hold, and its domain and graph have the required properties. A = identity
also works and gives Jλ = (1 + λ)⁻¹ I. These are direct mathematical witnesses;
no new Lean witness file was introduced. In particular a zero fallback could
not satisfy the left inverse equation for A = 0 on ℝ with u = 1.

For density, an f perpendicular to D(A) has f = u + Au, so
0 = (f,u) ≥ ||u||² and therefore f = 0. Closedness follows because the graph
is exactly {(u,g) : J₁(u + g) = u}, a closed equalizer of continuous maps.
The positive-scale contraction argument above completes (c). Thus the source
premises really suffice. All hypotheses have their ordinary mathematical
meaning; no junk integral, derivative, zero denominator or inconsistent
hypothesis can make this conclusion vacuous.

Validation: `mfg.py audit-form` passed for this comparison.
