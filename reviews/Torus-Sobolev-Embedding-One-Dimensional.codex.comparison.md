# Fidelity comparison: Torus-Sobolev-Embedding-One-Dimensional

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before opening Lean or challenges

Brezis2011.pdf, Theorem 8.8, printed pp. 212–213: for an interval I, there is C depending only on its length (possibly infinite), simultaneously for every 1<=p<=infinity and every u in W^{1,p}(I), such that ||u||infinity <= C ||u||W1p. Additional compactness conclusions have separate restrictions and are not needed for the boundedness assertion. For a unit periodic interval, restricting to one cell gives the periodic version with all p including 1 and infinity. Sobolev functions are equivalence classes with genuine weak derivatives. The constant is independent of u; continuous representatives and compactness are extra conclusions, not assumptions.

Sources checked locally under `literature/books/foundations/`; bibliography keys were checked in `bibliography/mfgv10_nn.bib`. This section was written before reading the formal declarations. Other reviewers' comparisons were not read.

## Binder and bundle inventory

| Binder or hypothesis | Classification |
|---|---|
| p : ENNReal | source |
| Fact (1≤p), including its proof field out | source |
| existential C : ℝ, preceding u | source |
| 0<C | source |
| u : Torus.W1p 1 p (periodic graph model; docs/SPEC_CHANGES.md, 3 November D1–D4) | ruled |
| u.val.1 : Lp ℝ p (torusMeasure d), the value class | source |
| u.val.2 : Fin d → Lp ℝ p (torusMeasure d), gradient classes | source |
| u.property: membership in every weak-test kernel (periodic graph; docs/SPEC_CHANGES.md, 3 November D1–D4) | ruled |
| weak-test binder i : Fin d | standing |
| weak-test binder φ : SmoothPeriodic d (periodic tests; docs/SPEC_CHANGES.md, 3 November D1–D4) | ruled |
| φ.toFun : EuclideanSpace ℝ (Fin d) → ℝ | standing |
| φ.smooth : ContDiff ℝ ∞ φ.toFun | standing |
| φ.periodic : IsPeriodic φ.toFun (docs/SPEC_CHANGES.md, 3 November D1–D4) | ruled |
| IsPeriodic binder k : Fin d → ℤ (same recorded torus ruling) (docs/SPEC_CHANGES.md, 3 November D1–D4) | ruled |
| IsPeriodic binder x : EuclideanSpace ℝ (Fin d) | typing |
| weakGradientGraph carrier: intersection of the displayed kernels | typing |
| weakGradientGraph zero_mem/add_mem/smul_mem inherited from upstream kernel and infimum constructors | typing |
| integration/pairing variable on the unit torus | typing |
| implicit integrability of the value and gradient in the weak equations | standing |

The graph is a project-defined `Submodule`, not an assumption asserting the embedding. The table expands its carrier and the `SmoothPeriodic` bundle used to test it. Native Lp and continuous-linear-map structures are upstream. The pairing's conjugate-exponent Fact and bounded-test proofs are derived inside the definition, not user hypotheses. For dimension one all occurrences of d in the bundle inventory mean 1.

## Source against note, and note against Lean

The note explicitly extracts the L-infinity boundedness part of Brezis 8.8 and does not claim its separate compactness results. Its fixed unit torus is the recorded periodic model. All exponents from 1 through infinity survive in Lean. The source can choose a constant uniformly in p for the interval norm; the note only asserts a constant for each p, as ordinary continuous embedding does. This is an honest extraction of the boundedness result, not a claim of the sharper simultaneous quantifier. In fact the independent estimate below supplies the stronger uniform constant for the project norm too.

The production and challenge signatures in `TorusSobolevEmbedding.lean` agree exactly with the note. They assert both **MemLp** and an extended norm bound; they do not merely compare totalized real norms of nonmembers. C is a finite positive real selected before u, and can depend only on p (with geometry and dimension fixed), never on u or on its representatives. Proof arguments are propositions, not extra numerical data. `ENNReal.ofReal C * ENNReal.ofReal ‖u‖` is finite. The note links the Sobolev-space definition, which explicitly gives the equivalent maximum graph norm; it does not silently substitute a Hilbert norm.

## Definition checks and independent proof sketch

Inspected `Spec/Domains/Torus.lean`, `Spec/Sobolev/Torus.lean`, and the membership/norm identifications in `Sobolev/Torus.lean`. **Bodies PASS:** torusMeasure is the finite product of unit-circle Haar measures; the graph imposes integral g_i φ + integral u ∂ᵢφ=0 for every smooth periodic φ. **Carriers PASS:** the graph lies in Lp×(Fin d→Lp), with max norm, rather than the unconstrained product or just constants. **Representative independence PASS:** pairings, Lp norms and the conclusion are invariant almost everywhere; section choices differ by integer translations for tests. **Characterization PASS:** `mem_weakGradientGraph_iff`, `hasWeakDeriv`, `value_injective` and `norm_eq` express actual distributional derivatives, their uniqueness, and the maximum norm. Smooth compactly supported local tests can be periodized, giving the usual local Sobolev characterization. **Arbitrary-choice check PASS:** Lp representatives are chosen by upstream coercions but only their a.e. classes affect any conclusion; the explicit Ioc cell is a canonical measurable section, not a zero fallback.

The test functions and all their derivatives are bounded on a compact fundamental cell. Since p>=1 and the measure has mass one, u and each g_i are L1 and their products with tests are genuinely integrable, including p=infinity. Smooth tests have actual classical derivatives; the `partialDeriv` use of fderiv therefore never uses its nondifferentiability default. Integrability is proved by the graph construction and its interface, not assumed as an extra theorem. Nonvacuity holds for every constant and for smooth periodic sine functions with nonzero gradients.

Independent estimate: on a unit interval, the absolutely continuous representative of a W1,1 function satisfies |u(x)|≤integral|u|+integral|u′|. Taking essential supremum and using the maximum graph norm gives ||u||infinity≤2||u||W1,1. On the probability torus Lp norms dominate L1 norms for all p>=1, including infinity; the weak derivative equations are unchanged by lowering the exponent. Thus the same constant 2 works for every p. This avoids any claim of smooth norm density in W1,infinity. It verifies the periodic adaptation permitted by plan.md §14 and the recorded torus model.

There is no compactness assertion, no uniform bound at the missing critical L-infinity endpoint, and no dependence on a hidden fixed proposition. The headline target is the precise embedding the note promises, with a useful quantitative estimate.

Verdict: PASS

The explicitly adapted embedding, endpoint treatment, witness dependencies and genuine Sobolev graph agree with the source content used and with both formal declarations.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 because the generated book is out of date. It printed no warning for this statement, no zero-argument Prop warning in this batch, and five unrelated FGU/GPSM task-status warnings. No book or audit record was changed. This review inspected sources, definitions and declarations; it did not rebuild or replay proofs. Other reviewers' comparisons were not read. None of the restricted-measure compact-support, L-infinity-dual, vector-target or L1 weak-compactness traps is used here.
