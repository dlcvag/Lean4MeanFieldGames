# Fidelity comparison: Cube-Test-To-Smooth-Periodic

Auditor: codex. Date: 2026-11-24. This source-premises section was written before opening the note body, Lean implementation, or challenge. No other comparison was read.

## Source premises reconstructed first

The citation key `brezisFunctionalAnalysisSobolev2010` resolves to H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), available as `literature/books/foundations/Brezis2011.pdf`. The year in the key is not the publication year; the bibliography correctly gives 2011.

Brezis Chapter 4, pp. 89–92, fixes a measure space with a sigma-finite measure (expressly described as inessential), defines almost-everywhere assertions as assertions outside null sets, and identifies measurable functions modulo almost-everywhere equality. Real scalar Lp spaces have 1 <= p <= infinity; the finite-exponent norm is the pth integral root and the infinity norm the essential supremum. Chapter 4, comment 4, pp. 116–117, discusses vector-valued measurable functions in a Banach space and their Bochner integrals. It does not print a cube-to-torus transport theorem.

Brezis section 9.1, p. 263, fixes an open subset Omega of R^N and 1 <= p <= infinity. A scalar u in Lp belongs to W1p exactly when there exist g_i in Lp, one for every coordinate i, such that integral u partial_i(phi) = - integral g_i phi for every compactly supported smooth test phi in Omega. All u, g_i and tests are quantified independently as indicated; the derivative is unique almost everywhere. Section 8.4, Example 7, pp. 227–228, uses periodic endpoint conditions on (0,1), but gives no arbitrary-dimensional quotient-to-cell statement. Proposition 9.6, pp. 270–271, is a different change-of-variables theorem: C1 diffeomorphisms between open Euclidean sets with bounded Jacobian matrices and inverse matrices. A half-open fundamental cell and a torus quotient do not meet those hypotheses.

The project setting is separately authorized by plan.md section 14, “Torus trial”, and docs/SPEC_CHANGES.md, 3 November 2026, decisions D1–D4: use normalized Haar measure on the quotient torus, smooth periodic Euclidean tests, and a measure-preserving fundamental-cell bridge. This is a recorded model choice, not a claim that Brezis prints the bridge. For the present transport question the independently expected premises are a finite coordinate dimension d; the unit half-open cube [0,1)^d with restricted Lebesgue measure; the unit torus with normalized Haar measure; and the measurable representative map from the torus into that cube. No smoothness or periodicity of a general transported function is necessary. Smooth test transport additionally requires smoothness and integer periodicity; Sobolev transport additionally requires both the function and every proposed derivative in Lp and the periodic integration-by-parts identities. A conventional Bochner integral additionally requires integrability, or an explicitly stated totalized zero convention. A Banach target is sufficient for genuine vector-valued Bochner integration.


## Source against note

The source supplies the smooth-test and Sobolev context; it does not state a change between two norms on coordinate functions. The Fidelity calls this a project bridge theorem, accurately identifying its role instead of pretending it is Brezis Proposition 9.6. However, the front matter lacks the `project-lemma` tag required by plan.md section 7 for precisely such results. The definition of the model is separately ruled by section 14 and D1–D4; the note's project-lemma metadata is still required.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason / ruling |
| --- | --- | --- |
| d : Nat | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4) |
| phi : (Fin d -> Real) -> Real | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4); coordinate test function. |
| hphi : ContDiff Real infinity phi | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4); smoothness required for the periodic test model. |
| hper : integer periodicity of phi | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4); the adopted periodic test convention. |
| k : Fin d -> Int in hper | typing | Universal lattice vector. |
| x : Fin d -> Real in hper | typing | Universal coordinate evaluation point. |
| existential psi : SmoothPeriodic d | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4); transported test witness. |
| SmoothPeriodic.toFun | typing | Underlying real-valued Euclidean test function. |
| SmoothPeriodic.smooth | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4); smoothness of the transported function. |
| SmoothPeriodic.periodic | ruled | plan.md section 14, Torus trial, and docs/SPEC_CHANGES.md (3 November 2026, D1–D4); lattice periodicity of the transported function. |
| k in IsPeriodic | typing | Every integer lattice shift, not one selected shift. |
| x in IsPeriodic | typing | Every Euclidean evaluation point. |
| x in value agreement conclusion | typing | Universal coordinate point; equality is global. |
| i : Fin d in derivative agreement conclusion | typing | Universal coordinate direction. |
| x in derivative agreement conclusion | typing | Universal evaluation point for that derivative. |

## Note against Lean and challenge

The note, implementation `exists_smoothPeriodic_of_cube` in `lean/AnalysisBase/Domains/CubeTorus.lean`, and the independent `Challenges/AnalysisBase/Domains/CubeTorus.lean` all agree: a globally smooth scalar function in sup-norm coordinates, invariant under every integer shift, gives an existential Euclidean smooth periodic test with global pointwise value and coordinate derivative agreement. There are no compact-support hypotheses, no extra boundary conditions, no restricted subset of test functions, and no claim of differentiating a torus quotient as a normed vector space. The two occurrences of infinity in the elaborated smoothness type denote all finite differentiability orders; the signature matches `SmoothPeriodic.smooth`.

## Definitions and witness dependence

For `SmoothPeriodic`, the separate dependency findings are: **body: sound; carrier/type: sound; representative independence: sound; characterization: sound; arbitrary-choice dependence: none in this construction.** It contains exactly `toFun`, globally smooth, and integer-periodic. `IsPeriodic` explicitly quantifies all integer vectors and all base points. `partialDeriv i f x` is the genuine Fréchet derivative applied to the ith Euclidean unit vector when f is differentiable; smoothness provides that condition here. There is no hidden `Prop` field requiring an unrelated theorem. The witness psi may depend on phi and d and is in fact specified by psi(y)=phi(ofLp(y)); no bound or constant is requested. Its underlying function is uniquely forced by the global value equation, though the theorem does not assert uniqueness of proof fields.

## Independent proof sketch

The identity between sup-norm and Euclidean coordinate tuples is a continuous linear equivalence in finite dimension. Compose phi with its Euclidean-to-coordinate direction. The chain rule preserves every finite derivative order, so the composition is smooth. Applying the linear equivalence to an integer shift gives the corresponding coordinate integer vector, hence periodicity follows directly from hper. Applying its derivative to the ith Euclidean basis vector gives the ith coordinate basis vector, so the chain rule yields the exact displayed derivative equality. This is why the concrete finite-dimensional model authorized in plan.md section 14 suffices; no arbitrary Banach-space calculus generalization has been smuggled in.

## Vacuity, junk values, readability, and weak targets

Constants, and trigonometric periodic functions for positive d, satisfy the assumptions. At d = 0 both underlying coordinate spaces are singletons and the derivative conclusion has no coordinates, consistently. `ContDiff` guarantees `fderiv` is not using its nondifferentiable zero fallback. There are no integrals, divisions, representative choices or compact-support claims. The known scalar-duality, Banach-target and L1 weak-compactness traps do not arise. This is a useful bridge between the two concrete test classes; the wording does not substitute it for the full Sobolev theorem.

Verdict: FAIL
The mathematical statement, challenge, and note-to-Lean comparison pass. The failure is the explicit §7 provenance requirement: the actual tags are `analysis, domains, torus`, with no `project-lemma`. That concrete metadata omission is the counterexample to compliance; no mathematical counterexample to the transport theorem is alleged.

## Mechanical warnings and verification scope

The root auditor ran `python3 tools/mfg.py coherence` during this audit. It emitted no warning specific to this declaration and no nullary-Prop closure warning. Its global failures were stale built book/status editions; unrelated open-task warnings and an aggregate 388 missing upstream declaration notes were also reported. Those global findings do not establish or refute the theorem. The statement and its project-defined dependencies were inspected directly; no build, audit recording, approval, git write, expected-verdict fixture, or other system's comparison was used. This comparison records mathematical fidelity, not a fresh kernel-build claim.
