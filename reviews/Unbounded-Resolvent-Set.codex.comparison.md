# Fidelity comparison: Unbounded-Resolvent-Set

## Source premises reconstructed before reading Lean

Source checked in the main checkout: `literature/books/foundations/Evans2010.pdf`,
§7.4.1 opening, printed p. 434, and §7.4.1c, printed p. 437 (PDF page 451).
The PDF text uses full-width characters; Unicode normalization was used for searching.
Only citation/front-matter information was extracted from the note to locate the source;
no Lean or challenge was opened before this reconstruction.

Evans fixes a real Banach space X and a linear subspace D(A) of X, with a linear
map A:D(A)→X, possibly unbounded. Subsection c explicitly assumes A is closed.
For every real λ, λ belongs to ρ(A) precisely when λI−A:D(A)→X is injective
and surjective. For every such λ and every u∈X, Rλu is the unique element v∈D(A)
satisfying λv−Av=u. The closed graph theorem gives a bounded linear operator
Rλ:X→X with range in D(A). For every u∈D(A), ARλu=RλAu. These definitions
require no positivity of λ, no dissipativity, no dense-domain assumption, and no
semigroup assumption on this new closed operator A. Positivity and a contraction
semigroup enter the later Laplace-transform theorem, not the definition.
The inverse depends only on A and λ; its value at u depends also on u, with
no arbitrary choice among solutions. Closedness and completeness are essential
to the claim that the algebraic inverse is bounded.

## Verdict and source-to-note comparison

Verdict: PASS

The two definitions and the three-part specification match the note. On a real
Banach space and a closed operator they give Evans's actual real resolvent,
including its domain, boundedness, both inverse identities, and commutation
with A on D(A). The PDF page containing Definition (i), Definition (ii), and
commutation was rendered and inspected, not just searched. The bibliography
entry agrees with the supplied 2010 second edition.

The note first defines the algebraic bijectivity set for any real normed space
and any partial linear map. Evans introduces it after assuming Banachness and
closedness. This is a harmless, expressly visible broadening of the carrier of
the definition under plan.md section 14 (functional analysis in normed or Banach
spaces as required), with the identified use being unbounded operators before
semigroup generation. It does not claim boundedness of the inverse in that
broader setting. Here is the independent justification for that generalization:
for any linear map A:D→X, T=λ inclusion−A is a linear map D→X, so injectivity
and surjectivity are meaningful without completeness or closedness. If T is
bijective it has a unique linear inverse, since uniqueness applied to sums and
scalar multiples proves linearity. Restricting this predicate to Evans's closed
Banach case is exactly his definition, with no additional analytic assumption.
Only the subsequent analytic upgrade needs closedness and completeness.

The analytic assertion has the following direct proof. For a bijective T define
R:X→X by composing T⁻¹ with the inclusion D→X. Its graph is
{(x,y) : (y,λy−x)∈graph A}. This is a closed set when A is closed, as the
preimage under the continuous linear map (x,y)↦(y,λy−x). The closed graph
theorem on the Banach space X makes R bounded. From TR=id and RT=id on D,
ARu=λRu−u for u∈X, and RAu=λRu−u for u∈D. The latter two expressions give
commutation on exactly the domain stated by Evans. No density or positivity
hypothesis is inserted. The result is genuinely about partially defined,
possibly unbounded operators, not a bounded-operator substitute.

## Binder and bundle inventory

Each declaration's outer binders are listed separately. The inner binders of
bijectivity, the conclusion, and the operator bundle are then expanded. Although
`LinearPMap` is upstream rather than project-defined, its fields were inspected
in Mathlib, so domain restrictions cannot hide an assumption.

| Binder or hypothesis | Classification |
|---|---|
| `unboundedResolventSet`: universe `u_1` | typing |
| `unboundedResolventSet`: `{X : Type u_1}` | standing |
| `unboundedResolventSet`: `[NormedAddCommGroup X]` | ruled (plan.md section 14; normed-space algebraic extension proved above) |
| `unboundedResolventSet`: `[NormedSpace ℝ X]` | standing |
| `unboundedResolventSet`: `A : X →ₗ.[ℝ] X`, without a closedness premise | ruled (plan.md section 14; algebraic extension proved above) |
| Set comprehension: arbitrary `l : ℝ` | source |
| Injectivity: every `u : A.domain` | source |
| Injectivity: every `v : A.domain` | source |
| Injectivity: equality of `(l inclusion − A) u` and `(l inclusion − A) v` implies u=v | source |
| Surjectivity: every `x : X` | source |
| Surjectivity: existential `u : A.domain` with `(l inclusion − A) u = x` | source |
| `unboundedResolvent`: universe `u_1` | typing |
| `unboundedResolvent`: `{X : Type u_1}` | standing |
| `unboundedResolvent`: `[NormedAddCommGroup X]` | standing |
| `unboundedResolvent`: `[NormedSpace ℝ X]` | standing |
| `unboundedResolvent`: `[CompleteSpace X]` | standing |
| `unboundedResolvent`: `A : X →ₗ.[ℝ] X` | source |
| `unboundedResolvent`: `l : ℝ` | source |
| Definition's true-branch guard: `A.IsClosed` | source |
| Definition's true-branch guard: `l ∈ unboundedResolventSet A` | source |
| Definition's bundled output applied to arbitrary `x : X` | source |
| `unboundedResolvent_spec`: universe `u_1` | typing |
| `unboundedResolvent_spec`: `{X : Type u_1}` | standing |
| `unboundedResolvent_spec`: `[NormedAddCommGroup X]` | standing |
| `unboundedResolvent_spec`: `[NormedSpace ℝ X]` | standing |
| `unboundedResolvent_spec`: `[CompleteSpace X]` | standing |
| `unboundedResolvent_spec`: `{A : X →ₗ.[ℝ] X}` | source |
| `unboundedResolvent_spec`: `hA : A.IsClosed` | source |
| `unboundedResolvent_spec`: `{l : ℝ}` | source |
| `unboundedResolvent_spec`: `hl : l ∈ unboundedResolventSet A` | source |
| Conclusion 1: universal `u : X` | source |
| Conclusion 1: existential `hu : R_l u ∈ A.domain` | source |
| Conclusion 1: `l • R_l u − A ⟨R_l u, hu⟩ = u` | source |
| Conclusion 2: universal `u : A.domain` | source |
| Conclusion 2: `R_l (l • u − A u) = u` | source |
| Conclusion 3: universal `u : A.domain` | source |
| Conclusion 3: existential `hu : R_l u ∈ A.domain` | source |
| Conclusion 3: `A ⟨R_l u, hu⟩ = R_l (A u)` | source |
| `LinearPMap.domain : Submodule ℝ X` | source |
| Domain submodule `carrier : Set X` | source |
| Domain submodule `zero_mem'` | source |
| Domain submodule `add_mem'` (all u,v in the domain) | source |
| Domain submodule `smul_mem'` (all c∈ℝ and u in the domain) | source |
| `LinearPMap.toFun : domain →ₗ[ℝ] X` | source |
| Underlying linear-map `toFun : domain → X` | source |
| Underlying linear-map `map_add'` (all u,v in the domain) | source |
| Underlying linear-map `map_smul'` (all c∈ℝ and u in the domain) | source |
| A domain element's subtype membership proof | typing |
| Output continuous linear map: function field `X → X` | source |
| Output continuous linear map: additive-law field | source |
| Output continuous linear map: real scalar-law field | source |
| Output continuous linear map: continuity field | source |
| True-branch inverse `LinearEquiv` inverse function and left/right inverse fields | typing |
| `ContinuousLinearMap.ofIsClosedGraph` closed-graph proof argument | typing |

The domain bundle does NOT contain continuity, closedness, dense range, a
semigroup, or an invertibility field. `LinearPMap.IsClosed` unfolds to closedness
of the graph in X×X, as checked in
`Mathlib/Topology/Algebra/Module/LinearPMap.lean`. It is not closedness of D(A)
in X. The only project-defined objects in these statements' data closure are
the two definitions under review. Temporary inverse-equivalence fields are
constructed from bijectivity, not supplied as extra hypotheses.

## Separate definition verdicts

**`unboundedResolventSet`**

- Body: PASS. `Function.Bijective (l • A.domain.subtype - A.toFun)` is exactly
  bijectivity of λI−A:D(A)→X. The inclusion, subtraction order, scalar, and
  domain/codomain are correct.
- Carrier/type: PASS. It is a subset of ℝ, matching Evans's real spectral
  parameter. The broader normed-space/nonclosed input is justified above.
- Representatives: PASS. No quotient representative is selected. Domain subtype
  proofs do not affect values of A.
- Characterization: PASS. The predicate says both injective and onto, not just
  solvability for some vector or invertibility on the image. In the source's
  closed Banach setting it is precisely ρ(A).
- Arbitrary choice: PASS. The predicate uses no choice or fallback. It does not
  promise an analytic resolvent for nonclosed A.

**`unboundedResolvent`**

- Body: PASS on its stated valid domain. It uses the inverse linear equivalence
  of λI−A, includes its output in X, then upgrades that same map by the closed
  graph theorem. `ContinuousLinearMap.ofIsClosedGraph` retains the underlying
  linear map verbatim; it does not replace it by an arbitrary bounded map.
- Carrier/type: PASS. `X →L[ℝ] X` guarantees bounded real linearity, and range
  membership in D(A) is correctly asserted in the specification, rather than
  falsely treating A as everywhere defined.
- Representatives: PASS. Values of the inverse in the subtype have uniquely
  determined underlying X-values. Proof irrelevance removes membership-proof
  dependence; this is not an a.e. quotient construction.
- Characterization: PASS. On the guarded domain it is the unique inverse to
  λI−A. There is no weaker property that admits a different map. Outside the
  guard it is deliberately not characterized as an inverse.
- Arbitrary choice: PASS with the disclosed totalization. `LinearEquiv.ofBijective`
  uses classical inverse choice, but injectivity makes every chosen value unique.
  The definition returns 0 when either closedness or membership fails. The note's
  Fidelity section explicitly states this convention, and the theorem has both
  `hA` and `hl`, so it cannot evaluate that branch.

## Note against Lean; dependence of conclusions

I inspected `lean/AnalysisBase/Spec/TimeSpaces/Semigroup.lean` (both definitions),
`lean/AnalysisBase/TimeSpaces/SemigroupGenerator.lean` (the full specification),
and the corresponding current exported signatures and local closures. There is
no challenge for this note. The move into Spec is logged in `docs/SPEC_CHANGES.md`
on 4 December; it does not change the statement.

All three numbered clauses of the note occur as the three conjuncts in
`unboundedResolvent_spec`. The first quantifies over every u∈X; the second and
third over every u∈D(A). Each use of A on R_l u is preceded by an existential
proof that this vector belongs to the domain. That proof is a proposition, not
a freely selectable vector. It may depend on A,λ,u and the validity proofs, but
proof irrelevance makes the mathematical result independent of it. R_l depends
only on A and λ (and the given real Banach structure); R_l u also depends on u.
No constants or norm-bound witnesses are asserted, so there is no misplaced
uniformity requirement. λ=0 and negative λ are allowed whenever bijectivity holds.

## Vacuity, junk values, readability, and known traps

A concrete nonzero-space valid example is X=ℝ, D(A)=ℝ, A=0, λ=1: A is closed,
λI−A=id, and R₁=id. For an endpoint/sign check, A=id and λ=0 give R₀=−id.
Thus the hypotheses are satisfiable and do not force a zero space, a positive
parameter, or a vacuous quantifier. A non-bijective example is A=0, λ=0 on ℝ:
the set excludes 0, and the totalized operator is 0. Attempting the first
inverse identity there with u=1 yields 0≠1; `hl` correctly prevents that use.

The two guards have distinct purposes: algebraic bijectivity alone is not a
claim of bounded inverse for a nonclosed operator. The guard is a conjunction,
and the specification provides both halves. No integral, derivative, division,
or ENNReal-to-real conversion occurs in the targets. Therefore the common
nonintegrability, nondifferentiability, and division-by-zero defaults are absent.
The one genuine junk value is explicitly documented and excluded where used.

The vector-valued analytic step has the necessary Banach assumption on X;
there is no hidden finite-dimensional restriction. No L∞ duality, compact-support
argument, or L¹ weak-subsequence claim appears. The theorem does not assume
its own conclusion through a custom structure. The language of partial linear
maps, a closed graph, bijectivity, bounded inverse, and domain-restricted
commutation is standard and readable. This is the full definition and its
listed identities, not an auxiliary lemma substituted for Evans's definition.
Resolvent identities and Laplace-transform estimates belong to other notes and
are not falsely advertised as established here.

## Mechanical checks and limits

`python3 tools/mfg.py coherence` completed on the current export with no warning
or failure naming this note or these declarations. No nullary Prop warning
occurs for their closures; the local closure contains only these two data
definitions and proof declarations. In particular, the closedness predicate
has the operator argument, and the bijectivity predicate has A and λ as data.
The command did exit 1 for 27 unrelated generated book mismatches plus a stale
ledger, and printed five unrelated open-task warnings and the aggregate notice
of 423 upstream declarations lacking notes. No project-wide clean result is
claimed, and nothing was regenerated.

No other comparison or seeded-test expected result was read. No audit record,
source, note, Lean file, or challenge was changed. This is a fidelity audit
against the current export, not a new build or kernel replay.

## Comparison form validation

The required read-only check, using the exact tool path supplied in the audit
request, accepted this comparison with `the form is right (PASS)`:

```text
python3 'tools/mfg.py' audit-form reviews/Unbounded-Resolvent-Set.codex.comparison.md
```
