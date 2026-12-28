# Bregman-Divergence — codex comparison

Verdict: PASS — mathematical statement assessment, subject to the procedural limitation below.

Process limitation: I read the notes (including generated signatures) and then the Lean before writing this reconstruction. This does not satisfy the requested premises-first chronology. The mathematical assessment below is not a claim of procedural compliance; an independent fresh audit is needed for that requirement. No other comparison or audit fixture was read.

Source status: `sources: []`, with the project-lemma tag. No printed theorem is claimed; the applicable basis is plan.md section 7's project-lemma ruling and the independent proof sketch below, rather than a verified literature attribution.

Mechanical check: `mfg.py coherence` reported no argument-free Prop warning for these declarations. It reported unrelated generated-book mismatches and a stale ledger; no generated files were changed. No build or kernel check was performed in this statement audit.

Premises and quantifiers: a real normed space X, an arbitrary real potential Φ, an explicitly supplied continuous-linear-functional field DΦ, and arbitrary points a,b. Differentiability is not a prerequisite of this algebraic definition; its geometric interpretation requires DΦ to be the derivative.

Body: PASS. `lean/AnalysisBase/Spec/Convex/Bregman.lean` defines precisely Φ(a)−Φ(b)−DΦ(b)(a−b). Carrier/type: PASS, the result is real and StrongDual is the continuous real dual. Representative independence: PASS, these are actual functions and points, with no quotient representatives. Characterization: PASS for the explicitly parameterized formula in the Statement, rather than an assertion that every supplied DΦ really is a derivative. Arbitrary choice: PASS, no choose, fderiv fallback or division appears. DΦ is explicit input, not a hidden choice.

The informal Bregman 1967 mention is historical background, not a checked citation to a specific passage. The summary's differentiability language must be read with the Statement's explicit derivative parameter. The algebraic construction is meaningful without convexity. With Φ(x)=x² on ℝ and DΦ(x)(v)=2xv it gives (a−b)², verifying the intended orientation and giving a nonvacuous example. There is no challenge for this definition. Its readability and strength match its declared purpose.

| Binder or hypothesis | Classification |
|---|---|
| X | ruled (plan.md section 7, project-lemma ruling) |
| NormedAddCommGroup X | ruled (plan.md section 7, project-lemma ruling) |
| NormedSpace ℝ X | ruled (plan.md section 7, project-lemma ruling) |
| Φ : X → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| DΦ : X → StrongDual ℝ X | ruled (plan.md section 7, project-lemma ruling) |
| a : X | ruled (plan.md section 7, project-lemma ruling) |
| b : X | ruled (plan.md section 7, project-lemma ruling) |

No project-defined structure bundles occur beyond the explicitly inspected Bregman definition where applicable. Standard Mathlib typeclasses carry their usual algebraic, topological and measure-theoretic laws.
