# Fidelity comparison: Smooth-Periodic-Cube-Derivatives

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Project bridge, no printed theorem identified; source conventions reconstructed independently before reading implementation.

For every d, globally smooth real function φ on Euclidean R^d periodic under integer translations, coordinate i and point x, transferring φ along the coordinate identification between the sup norm and Euclidean norm preserves its i-th derivative. The identification is a bounded linear isomorphism and sends the coordinate vector e_i to the Euclidean e_i, so the chain rule proves the identity. No derivative is assigned at a nonsmooth point; no arbitrary representative is involved.

Verdict: FAIL

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | typing | Finite Euclidean coordinate dimension in the project bridge. |
| φ : SmoothPeriodic d | ruled | plan.md section 14 adopts the periodic Euclidean/cube bridge; the chain-rule proof below justifies this setting. The project bridge’s explicitly specified smooth periodic test. |
| SmoothPeriodic.toFun : EuclideanSpace ℝ (Fin d) → ℝ | ruled | plan.md section 14 adopts the periodic Euclidean/cube bridge; the chain-rule proof below justifies this setting. Literal real-valued test function. |
| SmoothPeriodic.smooth : ContDiff ℝ ∞ toFun | ruled | plan.md section 14 adopts the periodic Euclidean/cube bridge; the chain-rule proof below justifies this setting. Global smoothness stated in the note. |
| SmoothPeriodic.periodic : IsPeriodic toFun | ruled | plan.md section 14 adopts the periodic Euclidean/cube bridge; the chain-rule proof below justifies this setting. Integer periodicity stated in the note, expanded below. |
| k : Fin d → ℤ, universally quantified in IsPeriodic | ruled | plan.md section 14 adopts the periodic Euclidean/cube bridge; the chain-rule proof below justifies this setting. All integer lattice translations. |
| x : EuclideanSpace ℝ (Fin d), universally quantified in IsPeriodic | ruled | plan.md section 14 adopts the periodic Euclidean/cube bridge; the chain-rule proof below justifies this setting. Periodicity at every point. |
| IsPeriodic equality φ(x+k)=φ(x) | ruled | plan.md section 14 adopts the periodic Euclidean/cube bridge; the chain-rule proof below justifies this setting. Periodicity field, not an extra assumed derivative identity. |
| i : Fin d | ruled | plan.md section 14 adopts the periodic Euclidean/cube bridge; the chain-rule proof below justifies this setting. Coordinate direction. |
| x : Fin d → ℝ | ruled | plan.md section 14 adopts the periodic Euclidean/cube bridge; the chain-rule proof below justifies this setting. Arbitrary point, represented in the sup norm. |
| partialDeriv parameters d, i, f, x | typing | Definition evaluates the ordinary Fréchet derivative on the corresponding Euclidean basis vector. |

## Comparison and adversarial checks

Procedural disclosure: the initial source-location read displayed this note and its generated signature before the source-premise draft was written. Thus the requested strict source-before-note order was not fully met for this item. The implementation and challenge were read later, and no other auditor’s comparison was read.

Source → note: Fidelity accurately calls this a “Project bridge theorem”; Brezis does not state an identity between Lean’s WithLp and Pi norm representations. However the required `project-lemma` tag is absent, and Fidelity does not explicitly state that no printed source is being claimed. Under plan.md §7 this is not yet eligible for project-lemma approval. The cited book is background, not evidence of this precise statement. There is no reason to invent a source theorem number.

Note → Lean: actual theorem `Domains/CubeTorus.lean:162` and challenge line 54 agree. The standard basis `Pi.basisFun` is transferred by WithLp.toLp 2 to EuclideanSpace.single i 1, so the direction has exactly the source normalization, not a missing scale factor. Neither side differentiates on the quotient torus or on a discontinuous fundamental-cell section.

Project definitions from `Spec/Domains/Torus.lean:26–58`: body PASS, partialDeriv is fderiv evaluated on the Euclidean basis and IsPeriodic quantifies all integer shifts; carrier/type PASS, globally smooth functions on Euclidean ℝᵈ with finite coordinates; representative independence PASS, this theorem uses actual functions and no chosen quotient representative; characterization PASS, these are exactly the stated smooth integer-periodic tests; choice independence PASS, the coordinate conversion and basis are canonical and no Classical.choose is involved. SmoothPeriodic has exactly the three fields listed in the table, not an assumption of the conclusion.

Own proof: the coordinate conversion L:(Fin d→ℝ)→EuclideanSpace ℝ (Fin d) is a continuous linear equivalence. Smoothness implies differentiability of φ and φ∘L at every point. Chain rule gives D(φ∘L)(x)e_i=Dφ(Lx)(Le_i)=partialDeriv_i φ(Lx). Periodicity is not needed for this equality, but specifies the advertised class of test functions used by the torus/cube interface; §14 explicitly adopts that bridge. Constants φ are inhabitants in every dimension, and sin(2πx_i) supplies nonconstant examples when d>0. For d=0 there is no i:Fin 0, so the quantified coordinate identity has no directions, as expected.

No junk fderiv value is used: both functions are differentiable. No integrals, a.e. representatives, support conditions or duality/weak compactness assertions occur. There are no existential constants or witnesses and the equation is the full advertised bridge.

Failure is the unmet project-lemma documentation/approval requirement, not mathematical falsity. There is no mathematical counterexample under these premises, as the chain-rule proof shows; fabricating one would be misleading. For contrast, omission of smoothness would require a separate derivative convention analysis and is not justified by this audit. Add the required project-lemma tag and explicitly identify Brezis as background rather than a printed source before seeking approval. Only this comparison was changed.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.

