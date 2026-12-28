# Fidelity comparison: Caratheodory-Measurable-Version

Auditor: codex (OpenAI), 2026-12-04. No other comparison was read.

## Source premises reconstructed before opening Lean or challenge

Process limitation: the note was opened to locate its citation before the source was read. This departs from the requested source-before-note order. The reconstruction below was written after inspecting the source and before opening either Lean file.

Source checked visually: the main checkout's literature/books/foundations/EkelandTemam1999.pdf, PDF pages 246, 247, 249 (printed pp. 231, 232, 234). The worktree has no literature directory. Bibliography key Ekeland identifies Ekeland–Temam, Convex Analysis and Variational Problems, SIAM 1999.

Chapter VIII §1.1 fixes an open set Ω in R^n with Lebesgue measure. Measurable means Lebesgue measurable; Borel is separately specified. Definition 1.2 on p. 234 quantifies over every Borel subset B of R^p and every f: Ω × B → extended R. It assumes (1.6) for almost every x, continuity of the entire function f(x, ·) on B, and (1.7) for every a in B, measurability of f(·, a). The exceptional set for continuity is independent of a; the section hypothesis is separately quantified for each a.

Proposition 1.1 says every such f is a normal integrand. Definition 1.1 on p. 232 requires both almost-everywhere lower semicontinuity on B and a jointly Borel function f-tilde: Ω × B → extended R such that, for almost every x, f-tilde(x, ·) = f(x, ·). Thus the exceptional set for equality is independent of all parameters. The witness may depend on f, Ω and B and all the fixed measurable/topological data. No uniform numerical constants are asserted. The proof on p. 234 constructs Borel versions of countably many measurable sets and obtains precisely this simultaneous equality. No product-a.e. substitute is stated.

## Binder classification

The shared variable block is included. There are no project-defined structures or bundles in this statement. Each ruling below uses plan.md section 14's measure-theory setting, justified by the proof sketch below and the identified Hamiltonian application.

| Binder or hypothesis | Classification |
|---|---|
| X : Type* — (plan.md section 14, general base measure space) | ruled |
| S : Type* — (plan.md section 14, general parameter space) | ruled |
| β : Type* — (plan.md section 14, general target space) | ruled |
| MeasurableSpace X | typing |
| TopologicalSpace β | typing |
| PseudoMetrizableSpace β — (plan.md section 14, target admits measurable sequential limits) | ruled |
| MeasurableSpace β | typing |
| BorelSpace β — (plan.md section 14, Borel target convention extended from extended reals) | ruled |
| TopologicalSpace S | typing |
| MetrizableSpace S — (plan.md section 14, extends the subspace topology on B) | ruled |
| SecondCountableTopology S — (plan.md section 14, separability for metrizable parameters) | ruled |
| MeasurableSpace S | typing |
| OpensMeasurableSpace S — (plan.md section 14, permits a sigma-algebra larger than Borel) | ruled |
| Zero β — (plan.md section 14, an inhabited target with a chosen exceptional-set value) | ruled |
| μ : Measure X — (plan.md section 14, arbitrary measure without finiteness) | ruled |
| f : X → S → β — (plan.md section 14, function in the generalized setting) | ruled |
| hmeas : ∀ s, AEMeasurable (fun x => f x s) μ — (plan.md section 14, measurable representatives of individual sections) | ruled |
| hcont : ∀ᵐ x ∂μ, Continuous (f x) | source |
| g : X → S → β (existential conclusion witness) — (plan.md section 14, version witness in the generalized spaces) | ruled |

The existential conclusion binder g : X → S → β is the source's version witness in the generalized setting (ruled, plan.md section 14); its measurability and the a.e. equality of whole sections are the source conclusion, not extra hypotheses.

## Source against note; independent proof of the generalization

The citation is correct. The note explicitly takes only the measurable-version part of normality and does not claim the whole theory of normal integrands. Its generalizations are stated explicitly. No geometry is used: choose a countable dense D in S, measurable representatives f_d for d in D, and a measurable null hull N of the discontinuity set and all exceptional sets for f_d. Off N retain f; on N use the distinguished constant. Each parameter section at d in D is measurable. For arbitrary s choose d_n → s. Continuity off N and constancy on N give pointwise convergence of those measurable sections to g(·,s), which is measurable for a pseudometrizable Borel target. Then the usual Carathéodory joint-measurability theorem applies to g, which is continuous in s everywhere. This theorem can itself be obtained by measurable countably-valued approximations to the identity on S. The entire section equality off N is preserved by construction, not by interchanging an uncountable intersection with an a.e. quantifier.

This proof needs neither sigma-finiteness of μ nor completeness of β nor separability of β. Borel measurability is insensitive to zero-distance identifications in a pseudometric target; uniqueness of limits is not used. The generality serves the Hamiltonian application identified in the note and docs/GU_LEBESGUE_PLAN.md. Taking X with its Borel sigma-algebra and Lebesgue measure and S = B with its Borel sigma-algebra recovers the source's Borel version, including simultaneous equality for all parameters. Taking a larger base sigma-algebra gives the explicitly weaker notion of measurability specified by the note, not a falsely claimed Borel conclusion.

## Note against Lean and challenge

The production and challenge theorem signatures agree, including the shared instance block. SecondCountableTopology together with MetrizableSpace expresses the note's separable metrizable setting. OpensMeasurableSpace means every open set is measurable; it does not silently require equality with the Borel sigma-algebra. BorelSpace on β does require equality. AEMeasurable is explicitly an existential measurable representative equal almost everywhere (Mathlib MeasureSpaceDef.lean). The conclusion `∀ᵐ x ∂μ, g x = f x` is equality of functions on S, hence has exactly the intended quantifier order. Joint measurability is for the product sigma-algebra, not an unspecified completed product measure.

The witness g may depend on f, μ, the spaces and their structures, the dense set and representative choices, and the chosen point 0. No canonical version, uniqueness, numerical estimate, or restricted dependence is claimed. Its values on the exceptional null set are arbitrary, harmless and explicitly disclosed. This is not an integral or derivative with a default zero value.

## Definitions, vacuity, readability, and known traps

No new definition is being audited, so separate definition-body/carrier verdicts are inapplicable. All predicates in the statement are upstream objects, not local wrappers. The functions are ordinary functions, not quotient representatives. Zero β supplies a point only; no algebra is smuggled in. Constant f = 0 satisfies both assumptions for every μ and S and g = f witnesses the conclusion. Empty S or X and zero measures also give legitimate conclusions. There are no exponents, omitted endpoints, inverse powers, integrals or derivatives. The known compact-support, L-infinity duality, and L1 weak-compactness traps do not occur. The vector-target issue is addressed by the explicit pseudometrizable/Borel assumptions and the sequential-limit argument. The target is the promised measurable version itself, not a conditional lemma assuming its own conclusion. All hypotheses have standard mathematical readings.

## Mechanical checks and limits

Attempted `python3 tools/mfg.py coherence` without --write. It terminated before producing warnings: PermissionError opening ~/WorkLocal/lean4mfg/memory.lock. Thus a successful mechanical warning report is not claimed. Static inspection shows this file imports only Mathlib, and neither signature uses any project definition or project-defined zero-argument Prop. The specific disguised-theorem mechanism in tools/coherence.py therefore has no such project predicate here. No build, audit-recording command, or writing git command was run. This is a source/signature audit, not a fresh kernel check.

Verdict: PASS

The measurable-version assertion faithfully implements the explicitly described generalization of Ekeland–Temam VIII.1, with the crucial simultaneous a.e. equality intact. The process-order limitation and unavailable mechanical run are disclosed above.
