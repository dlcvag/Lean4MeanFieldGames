# Sobolev-Restriction-Open-Sets — fidelity comparison

Audit by codex (OpenAI), 3 December 2026. Independent review; no other comparison or seeded-test fixture was read.

## Source premises (recorded before opening the note body or Lean)

The cited books were read in the shared checkout at `literature/books/foundations/`; this worktree has no literature directory. Bibliography keys and editions were checked against `bibliography/mfgv10_nn.bib`.

Evans2010.pdf §5.2.1 pp. 256–257 and §5.2.2 pp. 258–259: Sobolev functions are real-valued a.e. classes on an open Euclidean set with weak derivatives tested against compactly supported smooth functions. For arbitrary open U⊆Ω, every u∈W^{1,p}(Ω), 1≤p≤∞, restricts to W^{1,p}(U), with its weak derivatives restricted too. This last assertion is a direct consequence of the definitions, rather than a separately numbered operator theorem: extend a test function supported in U by zero to Ω and restrict the L^p integrals. Restriction is linear, bounded with norm at most one for the same Sobolev norm on the two domains, and independent of representatives. No compact containment, boundedness, boundary regularity, or finite p is needed.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level | typing | Universe polymorphism only. |
| E : Type | ruled | docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces. |
| MeasurableSpace E | typing | Supplies the measurable structure, identified with Borel below. |
| NormedAddCommGroup E | ruled | docs/SPEC_CHANGES.md, same setting ruling. |
| InnerProductSpace ℝ E | ruled | docs/SPEC_CHANGES.md, same setting ruling. |
| FiniteDimensional ℝ E | ruled | docs/SPEC_CHANGES.md, same setting ruling. |
| BorelSpace E | typing | Compatibility with the given topology. |
| mu : Measure E | ruled | docs/SPEC_CHANGES.md, same setting ruling, allowing Haar measure. |
| mu.IsAddHaarMeasure | ruled | docs/SPEC_CHANGES.md, same setting ruling. |
| Omega : Opens E, underlying set | source | The original open Sobolev domain. |
| Omega.isOpen | source | Openness needed for the original weak derivatives. |
| p : ENNReal | source | Sobolev exponent, including infinity. |
| Fact (1 ≤ p) | source | Exactly Evans's exponent range. |
| U : Opens E, underlying set | source | The smaller open domain. |
| U.isOpen | source | Test functions and weak derivatives on U. |
| hU : U ≤ Omega | source | Inclusion of domains, with no compact-containment assumption. |
| Map input u : W1p mu Omega p | source | Arbitrary Sobolev function to restrict. |
| Input Lp value field | source | Real function in Lp(Omega). |
| Input Lp gradient field | source | Weak gradient in Lp(Omega;E). |
| Input weak-derivative graph membership | source | Integration by parts in every direction against every test. |
| Weak derivative: ∀ v : E | source | All derivative directions. |
| Weak derivative test: toFun | source | Arbitrary scalar test function. |
| Weak derivative test: contDiff' | source | Smoothness. |
| Weak derivative test: hasCompactSupport' | source | Compact support. |
| Weak derivative test: tsupport_subset' | source | Closed support inside the tested domain. |
| Output Lp value field on U | source | Restriction of the value, still integrable. |
| Output Lp gradient field on U | source | Restriction of the gradient, still integrable. |
| Output weak-derivative graph membership on U | source | The restricted gradient really differentiates the restricted value. |
| Continuous linear map: toFun | typing | Packages the explicit jet restriction as a map. |
| Continuous linear map: map_add' | typing | Constructed proof of linearity, not a hypothesis imposed on u. |
| Continuous linear map: map_smul' | typing | Constructed proof of real scalar linearity. |
| Continuous linear map: continuity | typing | Proved by the uniform contraction bound, not assumed separately. |
| W1p submodule vector-operation closure fields | typing | Package the weak relation as a subspace. |

The interface section declares extra V and S variables for other results, but they do not occur in the exported signature of w1p_restrictL and are not parameters of this map. There is no finite-measure, bounded-domain, finite-p or boundary-chart hypothesis in its type.

## Source against note; note against Lean

`lean/AnalysisBase/Interface/Sobolev/Boundary.lean:216–217` is an abbreviation for `TauCeti.W1p.restrictL hU`, at the revision quoted in the note and pinned by the manifest. I followed it into `TauCeti/Analysis/Sobolev/W1p/Restriction.lean`, rather than inferring its action from its name. The ambient jet map is `Lp.LpToLpOfMeasureLeSMul` with factor 1 and the inequality mu.restrict U ≤ mu.restrict Omega. The W1p map composes this with the source subtype map and restricts the codomain to the Sobolev graph, using a proof of preservation of the weak derivative. It is not a freely chosen map of the right type, a projection to zero, or a restriction of value only.

The file proves the a.e. value and gradient identities and the norm contraction. These confirm all the note's claims, including the assertion that the weak gradient is restricted along with the value. Restriction of a test function on Omega need not have support inside U; the note correctly warns that restriction need not carry W_0^{1,p}(Omega) into W_0^{1,p}(U). For example take a smooth compactly supported bump on Omega=(−2,2) equal to 1 near [−1,1], and restrict to U=(−1,1). The restricted value is 1 and does not have zero endpoint values for finite p.

The source citation is substantively correct but has a minor locator imprecision: the actual weak-derivative definition is Evans §5.2.1 p. 256; p. 258 in §5.2.2 defines the Sobolev space in terms of those derivatives. The note explicitly says Evans uses restriction without naming this map. It does not attribute a nonexistent named theorem or claim coverage of a different printed result. This is a definition of the natural restriction operation, with the direct proof below.

## Independent construction and bound

For any real finite-dimensional E with Haar measure mu, let J be the Lp jet (u,g) on Omega. Restrict its a.e. class to U. If two representatives agree mu-a.e. on Omega they agree mu-a.e. on U because mu.restrict U ≤ mu.restrict Omega. For finite p, the integral of the pth power of the jet norm over U is bounded by the integral over Omega. For p=∞ the essential supremum over U is bounded by the essential supremum over Omega. Thus this jet restriction is a linear contraction at both endpoints.

For every smooth φ with compact support inside U, extend φ by zero outside U. It is smooth on the ambient space, since its closed support is compactly contained in U, and it is a test function for Omega. Its derivative also vanishes off U. The weak derivative identity over Omega is therefore exactly the identity over U. This proves that the restricted jet lies in W1p(U), without assuming regularity of either boundary. The resulting operator bound is the absolute number 1, independent of u, p, both domains, dimension, and the positive scaling of Haar measure. There are no extra constants allowed to depend on the input.

The same proof also justifies the recorded change from Euclidean Lebesgue measure to finite-dimensional inner-product E with Haar measure. Alternatively transport by an orthonormal isometry and cancel the positive constant multiplying Lebesgue measure. There is no infinite-dimensional or arbitrary-measure vacuity here.

## Separate definition judgments

- Body: PASS. The map explicitly restricts the entire value-gradient jet and proves membership in the smaller Sobolev graph.
- Carrier/type: PASS. Its domain is W1p(Omega), codomain W1p(U), over the same E, mu and exponent; the output is bundled as a continuous real linear map.
- Independence of representatives: PASS. Absolute continuity of the smaller restricted measure with respect to the larger one preserves all a.e. identifications. The choice of a proof of hU cannot change the resulting map.
- Characterization: PASS. Its value and gradient are those of the usual restriction, hence uniqueness of the represented jet identifies it with the mathematical operation. The contraction bound matches the note's norm convention.
- Arbitrary choice: PASS. Lp machinery may choose a representative internally, but the output class is fixed by the a.e. restriction identity. No arbitrary witness or fallback value determines the map.

## Vacuity, junk values, readability, and known traps

Taking U=Omega gives the identity map, and taking U empty gives the unique map into the zero Sobolev space. Nonempty intervals with a smaller nonempty interval give nontrivial examples. These are natural boundary cases, not impossible hypotheses.

The map restricts actual Lp jets, so it never relies on a junk integral for a function outside Lp. The proof of weak differentiation uses smooth tests and the upstream integrable pairings; no derivative is set to zero off its differentiability set to manufacture membership. The factor in the Lp restriction operator is exactly 1, so neither division by zero nor conversion of an infinite scale can enter. The support direction in the proof is U to Omega; reversing that direction would produce the zero-boundary error highlighted in the note. No assertion about L∞ duality, weak compactness of L1 bounded sequences, or an unqualified vector-valued Sobolev theorem is made.

The parameters are ordinary Sobolev data with an explicitly recorded ambient-setting ruling. The definition is the requested natural restriction, not a weak surrogate for an extension theorem. The claim “norm at most 1” was checked in the underlying implementation and by the proof above, rather than inferred merely from the continuous-linear-map type.

## Mechanical warning check and scope

`mfg.py coherence` could not acquire its shared memory lock in this sandbox. Streaming the existing production export's requested record for w1p_restrictL showed no non-theorem nullary Prop in its local closure. Direct inspection of the current interface and construction finds no such assumed claim. This was a source and stored-export check, not a fresh build or a successful full coherence run. No other comparison was read.

Verdict: PASS

The abbreviation is the genuine contractive restriction of both value and weak gradient, with all source-domain and exponent conditions preserved and the stated Haar generalization authorized. The minor source-page imprecision does not change the mathematics.
