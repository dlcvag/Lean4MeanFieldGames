# Resolvent identity and commutation

## Source premises, reconstructed before reading the note and Lean

Evans, *Partial Differential Equations*, second edition, §7.4.1, pp. 434,
437–438, works in a real Banach space X. Subsection (c) takes a closed
linear operator A from a linear subspace D(A) into X. A real parameter λ
belongs to ρ(A) exactly when λI−A maps D(A) one-to-one onto X. Its inverse
Rλ takes X into D(A), and its composite with the inclusion into X is bounded
by the closed graph theorem. Given any two real parameters λ, μ in ρ(A),
Theorem 3(i), equations (12)–(13), asserts both the operator equality
Rλ−Rμ = (μ−λ)RλRμ and the equality RλRμ = RμRλ on all X. There is no
ordering, nonzero, or distinctness condition on the parameters. Density of
D(A), positivity of the parameters, and the existence of a generating
semigroup are unnecessary for these identities.

The bibliography entry `evansPartialDifferentialEquations2010` in
`bibliography/mfgv10_nn.bib` identifies the 2010 second edition. The local copy is
`literature/books/foundations/Evans2010.pdf`.
Printed pp. 434–439 correspond to PDF pages 448–453 (one-based).
The resolvent definitions are on PDF page 451 and Theorem 3 is on PDF page 452.

## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| Universe of `X` | typing |
| `X : Type*` | standing (§7.4.1, p. 434) |
| `[NormedAddCommGroup X]` | standing (additive and norm structure of X) |
| `[NormedSpace ℝ X]` | standing (real scalars) |
| `[CompleteSpace X]` | standing (Banach space) |
| `A : X →ₗ.[ℝ] X` | source (linear subspace domain and linear action on that domain, p. 437) |
| `hA : A.IsClosed` | source (closed graph, p. 437) |
| `l : ℝ` | source (λ, pp. 437–438) |
| `m : ℝ` | source (μ, pp. 437–438) |
| `hl : l ∈ unboundedResolventSet A` | source (λI−A is bijective) |
| `hm : m ∈ unboundedResolventSet A` | source (μI−A is bijective) |

## Source, note and formal target

The note's two operator identities agree with (12) and (13), including the sign μ−λ.
The challenge and production signatures use the same order for `.comp`, so the
rightmost operator acts first. Both sides are bounded maps on the entire Banach
space. The source explicitly introduces a general closed operator at the beginning
of subsection (c). This use includes operators before a semigroup has been
constructed. The Lean type `LinearPMap` is Mathlib's pair of a submodule domain
and a linear map out of that domain. It imposes neither density nor an actual
failure of boundedness. The note's Statement says “partially defined,” which
includes full-domain examples. There are no project-defined input bundles.

## Fields of the input and constructed operators

The first fields describe Mathlib's partially defined operator A. The last
fields describe each constructed resolvent, once at λ and once at μ.

| Binder or hypothesis | Classification |
|---|---|
| A's `domain` | source (subspace D(A), pp. 434, 437) |
| Domain's `carrier` | source (underlying subset D(A) of X) |
| Domain's `zero_mem'` | source (D(A) is a subspace) |
| Domain's `add_mem'` | source (D(A) is closed under addition) |
| Domain's `smul_mem'` | source (D(A) is closed under real scalars) |
| A's `toFun` linear map from D(A) to X | source (operator (2), p. 434) |
| A's underlying function `toFun` | source (action of A on each domain vector) |
| A's `map_add'` | source (additivity of A) |
| A's `map_smul'` | source (real homogeneity of A) |
| Resolvent `toLinearMap` | source (bounded inverse considered as a linear map into X, p. 437) |
| Resolvent linear map's `toFun` | source (unique shift preimage embedded in X) |
| Resolvent linear map's `map_add'` | typing (linearity of the inverse and inclusion gives the proof) |
| Resolvent linear map's `map_smul'` | typing (preservation of real scalars follows in the same way) |
| Resolvent `cont` | source (continuity derived by closed graph, p. 437) |

## Definitions used by the theorem

- **Body — passes.** In `AnalysisBase.Spec.TimeSpaces.Semigroup`,
  `unboundedResolventSet` tests bijectivity of `l • A.domain.subtype - A.toFun`.
  On the closed, bijective branch `unboundedResolvent` takes the inverse linear
  equivalence, composes with inclusion, and proves its continuity by closed graph.
- **Carriers — pass.** The set lies in ℝ. The shift maps D(A) to X. Its inverse
  lands in D(A) and inclusion gives an X-valued bounded operator with the norm of X.
- **Representatives — pass.** A domain element has an underlying vector and
  proof of membership. Subtype extensionality identifies elements with the same
  vector. The construction uses pointwise linear maps with no quotient choices.
- **Characterization — passes.** For a resolvent point, Rλx is the unique
  y∈D(A) with λy−Ay=x. Both inverse laws are also stated in
  `unboundedResolvent_spec`. The theorem assumes exactly the two memberships
  and closedness needed to exclude the zero branch of each resolvent.
- **Choice — passes.** Bijectivity gives a unique preimage for every x.
  Neither classical inversion nor the proof of continuity changes the map.
  Each resolvent depends only on A and its own parameter. The coefficient μ−λ
  is fixed and there are no existential constants in the conclusion.

## Algebra, nonvacuity and mechanical checks

For x∈X put y=Rμx, so y∈D(A) and (λI−A)y=x−(μ−λ)y. Applying Rλ gives
the first identity on x. Interchanging λ and μ yields the opposite order of
composition with the same coefficient. For μ≠λ one cancels that coefficient,
and for μ=λ the commutation equality is reflexive. Thus no division by a
possibly zero scalar is needed. X=ℝ and A=0 with full domain supply a
nonvacuous check. At λ=1 and μ=2 the first difference is ½I, and both
products equal ½I. The statement contains no integral, derivative, compact
support, duality, or weak compactness assertion.

The independent challenge imports Mathlib and the shared specification.
Its JSON names the same target in `AnalysisBase.TimeSpaces.SemigroupGenerator`.
Both source conclusions occur at operator level. The read-only coherence check
reported 1,069 notes and 0 problems. Its warnings included a generic count of
426 missing upstream declarations and unrelated paper warnings. None named
this note or flagged an argument-free proposition.

Verdict: PASS

The stated hypotheses give the genuine inverse at both parameters. The challenge
captures both of Evans's identities, including coincident parameters.
