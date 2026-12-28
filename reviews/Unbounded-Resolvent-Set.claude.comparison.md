# Unbounded-Resolvent-Set: Claude fidelity audit

Verdict: PASS

Audited on 7 December 2026, branch `spec/m1-m2-batches` (batch M2). Sources were read from the main checkout, `literature/books/foundations/Evans2010.pdf` (printed p. 437 is PDF page 451). The `mfg.py coherence` output will be attached by the recorder; I did not run it. Written from the current note and Lean, without reading any other system's comparison. Nothing was compiled and nothing audited was edited. This note has no challenge: its Lean items are two definitions in `Spec/` and a theorem in the production module.

What changed: the meaning did not change. `unboundedResolvent` moved with identical body, docstring, namespace and signature from `lean/AnalysisBase/TimeSpaces/SemigroupGenerator.lean` into `lean/AnalysisBase/Spec/TimeSpaces/Semigroup.lean`, next to `unboundedResolventSet` already there. `unboundedResolvent_spec` stays in the production module. The note's only change is the Review line.

## Premises from the source

Evans 2010, Section 7.4.1c, Definitions (i)-(ii), p. 437.

- Standing: `X` a real Banach space. "Let `A` be a closed linear operator on `X`, with domain `D(A)`."
- (i) A real number `lambda` belongs to `rho(A)`, the resolvent set, provided `lambda I - A : D(A) -> X` is one-to-one and onto. No boundedness of the inverse is required in the definition of `rho(A)` (it follows from closedness).
- (ii) For `lambda in rho(A)`, `R_lambda : X -> X` is `R_lambda u := (lambda I - A)^{-1} u`. By the Closed Graph Theorem, `R_lambda : X -> D(A) ⊆ X` is bounded linear, and `A R_lambda u = R_lambda A u` for `u in D(A)`. Evidently also `(lambda I - A) R_lambda u = u` for `u in X` and `R_lambda (lambda I - A) u = u` for `u in D(A)`.

## Source against note

The note states (i) for any partially defined linear operator on a real normed space, and (ii) for a closed operator on a real Banach space with properties 1-3 (the two inverse identities and commutation). All are the source's. The generalization of the setting for `rho(A)` (normed space, `A` not assumed closed) is a definitional convenience that coincides with Evans on Banach spaces with closed `A`; the note says so in its Statement ("real normed space", "partially defined"), so nothing is presented as the source's statement beyond what it is.

## Note against Lean

- `unboundedResolventSet A = {l : ℝ | Function.Bijective (l • A.domain.subtype - A.toFun)}`. Body: the map `lambda I - A : D(A) -> X`, `u |-> lambda u - Au`, is bijective, which is "one-to-one and onto" (Definition (i)). Carrier: `Set ℝ`, the reals as in the source. Well defined: the domain is a `Submodule` in a `LinearPMap`, so the map is canonical; no representatives or choices. It characterizes Evans's `rho(A)` exactly, and does not secretly include boundedness of the inverse, a domain restriction (domain is whatever `A.domain` is, possibly not dense, as the source allows), or closedness.
- `unboundedResolvent A l`: on `A.IsClosed /\ l in unboundedResolventSet A`, the inclusion `ι : D(A) -> X` composed with the inverse of the linear equivalence `LinearEquiv.ofBijective (l • ι - A)`, made continuous by `ContinuousLinearMap.ofIsClosedGraph` (the graph is the preimage of the closed graph of `A` under `(x, y) |-> (y, l y - x)`, which is continuous; the equality of sets is proved in the definition). Body: correct; carrier: `X →L[ℝ] X`, bounded as in the source; independence of choices: the inverse of a bijection is unique, and `ofIsClosedGraph` only repackages the same function. Characterizes the source's `R_lambda`: yes on the good branch.
- Junk value: outside `A.IsClosed /\ l in rho(A)` the value is `0`. This is an arbitrary totalization (not a `Classical.choose` of the value on the good branch; the classical decision is on a `Prop` only). It is stated in the docstring and the note's Fidelity. The note's Statement of the resolvent operator is conditioned on "X Banach, A closed, lambda in rho(A)", so the Statement is not true by a Lean convention it hides. Every theorem about `unboundedResolvent` that this project states assumes or proves both conditions: `unboundedResolvent_spec` and `unboundedResolvent_sub_and_comm` assume them, and `semigroupGenerator_unboundedResolvent` pins the value to the Laplace transform (non-zero on `X != 0`), as audited in that note.
- `unboundedResolvent_spec` (production module): for closed `A` and `l in rho(A)` it proves (1) `R_l u in D(A)` and `l R_l u - A(R_l u) = u`, (2) `R_l (l u - A u) = u` for `u in D(A)`, (3) `R_l u in D(A)` and `A (R_l u) = R_l (A u)` for `u in D(A)`. These match the note's items 1-3 and Evans's displayed properties.
- Definitions with no arguments: none (both take `A`; `unboundedResolvent` takes `A` and `l`).
- Quantifier order: the set is a function of `A`; the operator of `A` and `l` with `l` any real (in `rho(A)` for the good branch).
- Spec identity: the definitions in `Spec/` are the very ones the proofs use (the production module imports them; `unboundedResolvent` is no longer defined anywhere else).

## Binders and hypotheses

| Binder or hypothesis | Classification |
|---|---|
| `X`, `[NormedAddCommGroup X]`, `[NormedSpace ℝ X]` for `unboundedResolventSet` | ruled (plan.md, section 14): normed space instead of Banach for `rho(A)`, a generalization that only uses linear structure; sketch: bijectivity of `lambda I - A` on `D(A)` is a purely algebraic condition, so the definition is the same set on every real normed space and coincides with Evans's on Banach spaces |
| `A : X →ₗ.[ℝ] X` | source |
| `l : ℝ` | source |
| bijectivity of `l • A.domain.subtype - A.toFun` | source |
| `[CompleteSpace X]` for `unboundedResolvent` | source |
| `A.IsClosed` (in the condition of `unboundedResolvent`) | source |
| `l ∈ unboundedResolventSet A` (in the condition of `unboundedResolvent`) | source |
| `hA`, `hl` of `unboundedResolvent_spec` | source |

## Theorem constants and witnesses

`unboundedResolvent_spec` has no constants and no witnesses beyond the membership proofs `hu`, which are determined by `u`.

## Vacuity

`A = 0` on `X = ℝ`: the domain is all of `ℝ`, `lambda I - A = lambda id` is bijective for every `lambda != 0`, so `rho(A) = ℝ \ {0}` and `R_lambda = lambda⁻¹ id`, a genuine operator. The set can also be empty (as the source allows), which is not a vacuity of a hypothesis.

## Readability

Standard.

## Mechanical warnings

Coherence output will be attached by the recorder. By inspection, no `Prop`-valued definition without arguments occurs in the closure.

## Stale or wrong in the note

Nothing wrong. The generated block shows only `unboundedResolventSet` with its Lean signature although the front matter lists three Lean names (a rendering matter, not a statement matter). The Proof idea sentence "hence closed in `X × X`" refers to the closedness proof inside the definition, which exists.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit d885195a on 2026-12-07T10:37Z.

No warning or problem names this note.

Last line: coherence: 1069 notes, 0 problems
