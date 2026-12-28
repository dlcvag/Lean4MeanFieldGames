# Fidelity comparison: Cube-Torus-AE-Predicates

Auditor: codex. Date: 2026-11-24. This source-premises section was written before opening the note body, Lean implementation, or challenge. No other comparison was read.

## Source premises reconstructed first

The citation key `brezisFunctionalAnalysisSobolev2010` resolves to H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), available as `literature/books/foundations/Brezis2011.pdf`. The year in the key is not the publication year; the bibliography correctly gives 2011.

Brezis Chapter 4, pp. 89–92, fixes a measure space with a sigma-finite measure (expressly described as inessential), defines almost-everywhere assertions as assertions outside null sets, and identifies measurable functions modulo almost-everywhere equality. Real scalar Lp spaces have 1 <= p <= infinity; the finite-exponent norm is the pth integral root and the infinity norm the essential supremum. Chapter 4, comment 4, pp. 116–117, discusses vector-valued measurable functions in a Banach space and their Bochner integrals. It does not print a cube-to-torus transport theorem.

Brezis section 9.1, p. 263, fixes an open subset Omega of R^N and 1 <= p <= infinity. A scalar u in Lp belongs to W1p exactly when there exist g_i in Lp, one for every coordinate i, such that integral u partial_i(phi) = - integral g_i phi for every compactly supported smooth test phi in Omega. All u, g_i and tests are quantified independently as indicated; the derivative is unique almost everywhere. Section 8.4, Example 7, pp. 227–228, uses periodic endpoint conditions on (0,1), but gives no arbitrary-dimensional quotient-to-cell statement. Proposition 9.6, pp. 270–271, is a different change-of-variables theorem: C1 diffeomorphisms between open Euclidean sets with bounded Jacobian matrices and inverse matrices. A half-open fundamental cell and a torus quotient do not meet those hypotheses.

The project setting is separately authorized by plan.md section 14, “Torus trial”, and docs/SPEC_CHANGES.md, 3 November 2026, decisions D1–D4: use normalized Haar measure on the quotient torus, smooth periodic Euclidean tests, and a measure-preserving fundamental-cell bridge. This is a recorded model choice, not a claim that Brezis prints the bridge. For the present transport question the independently expected premises are a finite coordinate dimension d; the unit half-open cube [0,1)^d with restricted Lebesgue measure; the unit torus with normalized Haar measure; and the measurable representative map from the torus into that cube. No smoothness or periodicity of a general transported function is necessary. Smooth test transport additionally requires smoothness and integer periodicity; Sobolev transport additionally requires both the function and every proposed derivative in Lp and the periodic integration-by-parts identities. A conventional Bochner integral additionally requires integrability, or an explicitly stated totalized zero convention. A Banach target is sufficient for genuine vector-valued Bochner integration.


## Source against note

This is a project bridge result, not a theorem printed by Brezis. The note's Fidelity identifies that project role, so the Brezis citation can be read as background; it should not be credited as coverage of a printed theorem. However, the front matter lacks the `project-lemma` tag explicitly required by plan.md section 7, “Restricted statements and project lemmas”. This is a concrete unmet audit condition. The theorem's mathematical truth does not repair the missing provenance metadata. The precise bridge and its proof sketch are supplied below.

## Definitions and representative choices

For these dependency definitions the separate findings are: **body: sound; carrier/type: sound; representative independence: sound at the claimed level; characterization: sound; arbitrary-choice dependence: explicit and harmless at the claimed level.** `torusMeasure d` is the product of normalized Haar measures, not the pushforward of unrestricted Euclidean volume. `Cell d` is the subtype of coordinate tuples in `(0,1]^d`. `cellEquiv d` is Mathlib's measurable equivalence with that cell; `torusSection d` changes its coordinate norm to Euclidean. Thus `cubeToTorus f` is exactly evaluation of f at that fixed representative, with no zero fallback or `Classical.choose` selecting an unrelated object. It is a well-defined function on the torus for any f, but generally depends pointwise on the chosen section when f is nonperiodic. This is not a claim of quotient descent for arbitrary f. The measure assertions are independent of changes on the cube boundary, because `(0,1]^d` and `[0,1)^d` differ by a null set. In dimension zero both cells and the torus are singletons with mass one; the argument still works.

The stale Fidelity sentence saying `cubeToTorus` is outside `Spec/` is false in the current tree: it is in `lean/AnalysisBase/Spec/Domains/CubeTorus.lean`, recorded in docs/SPEC_CHANGES.md under the definition migration. This is an inaccurate explanation for the absent challenge, not a false mathematical hypothesis. The user's requested challenge status was respected; no challenge was invented or modified.

## Independent proof of the general bridge

Put s(t) = the coordinates of `torusSection d t`. The measurable equivalence `cellEquiv d` followed by subtype inclusion is a measurable embedding s. Its pushforward of product Haar probability measure is restricted Lebesgue measure on `(0,1]^d`; equality of that measure with restriction to `[0,1)^d` follows from the finite union of coordinate boundary hyperplanes having zero measure. Consequently s is a measurable embedding with exactly the required image measure. This proves both directions of almost-everywhere transport even for arbitrary predicates, not merely measurable ones. Transport of simple-function approximations proves the strong-measurability equivalence; transport of the nonnegative norm integrals and essential suprema proves Lp and integrability assertions. The measurable-embedding property is essential for reflection of arbitrary predicates and is actually proved in the implementation. This proof justifies the general target choices under plan.md section 14; no geometric regularity, periodicity, separability, reflexivity, or finiteness of target dimension is silently assumed.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason / ruling |
| --- | --- | --- |
| d : Nat | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4) |
| universe u_1 for E | typing | Universe polymorphism; no mathematical assumption. |
| E : Type u_1 | typing | Carrier for the universally quantified function. |
| f : coordinate space -> E | ruled | plan.md section 14, measure theory/Lp estimates and target spaces; arbitrary function in the embedding proof. |
| P : E -> Prop | ruled | plan.md section 14, measure theory/Lp estimates and target spaces; arbitrary value predicate, not a nullary fixed proposition. |
| `Cell d`.val: coordinate tuple in the fundamental cell | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4) |
| `Cell d`.property: every coordinate belongs to Ioc 0 1 | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4) |
| lower-bound conjunct in Cell.property: 0 < x i | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4); excludes the lower face. |
| upper-bound conjunct in Cell.property: x i <= 1 | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4); includes the upper face. |
| coordinate binder i : Fin d in the cell property | typing | Indexes the finitely many cell inequalities. |
| torus argument t of the section and transfer | typing | Evaluation variable, not an added regularity assumption. |
| x in the cube a.e. predicate | typing | Independent cube-measure evaluation variable. |

## Note against Lean and witness dependencies

The note and `cubeToTorus_ae_iff` both quantify over every target type E, function f and value predicate P. The two a.e. quantifiers are exactly those of the source and destination measures. P has an E argument; it does not assume an unproved fixed theorem. No measurability of P or f is needed because s is a measurable embedding.

No existential constant or witness is present, so there is no hidden dependence on f, d, p, or a target structure. All theorem parameters are universally quantified before the asserted identity/equivalence.

## The particular proof

Use the embedding's a.e. image-measure equivalence on the set {x : P(f(x))}. Although that set need not be measurable, a.e. is defined through null outer measure and the measurable embedding gives both implications. Constant true and constant false predicates give true↔true and false↔false respectively on these probability spaces, so the result does not covertly assert P.

## Vacuity, junk values, readability, and weak targets

The assumptions are inhabited: choose d = 1, a real target, and constant zero or one functions. No compact-support density assertion, scalar dual identification, or L1 weak compactness argument occurs. No fderiv or division is present in this statement. The conclusion is a useful bridge assertion, not a substitute for an unproved Sobolev embedding or PDE theorem. Its mathematical language is readable and the abstract target has the specific use of transporting scalar, vector, and pointwise constraints.


Verdict: FAIL
The mathematical transport equivalence is correct, but §7's `project-lemma` tag is missing. The concrete compliance counterexample is the actual tags list `analysis, domains, torus, measure-theory`. This is a metadata failure, not a counterexample to Lean's theorem.

## Mechanical warnings and verification scope

The root auditor ran `python3 tools/mfg.py coherence` during this audit. It emitted no warning specific to this declaration and no nullary-Prop closure warning. Its global failures were stale built book/status editions; unrelated open-task warnings and an aggregate 388 missing upstream declaration notes were also reported. Those global findings do not establish or refute the theorem. The statement and its project-defined dependencies were inspected directly; no build, audit recording, approval, git write, expected-verdict fixture, or other system's comparison was used. This comparison records mathematical fidelity, not a fresh kernel-build claim.
