# Bregman-Divergence-Properties — codex comparison

Verdict: PASS — mathematical statement assessment, subject to the procedural limitation below.

Process limitation: I read the notes (including generated signatures) and then the Lean before writing this reconstruction. This does not satisfy the requested premises-first chronology. The mathematical assessment below is not a claim of procedural compliance; an independent fresh audit is needed for that requirement. No other comparison or audit fixture was read.

Source status: `sources: []`, with the project-lemma tag. No printed theorem is claimed; the applicable basis is plan.md section 7's project-lemma ruling and the independent proof sketch below, rather than a verified literature attribution.

Mechanical check: `mfg.py coherence` reported no argument-free Prop warning for these declarations. It reported unrelated generated-book mismatches and a stale ledger; no generated files were changed. No build or kernel check was performed in this statement audit.

Premises and quantifiers: arbitrary real normed X and maps Φ,DΦ; arbitrary points. Self and three-point identities require only linearity of each DΦ(x). Nonnegativity assumes convexity on all X and that DΦ is the Fréchet derivative everywhere. The zero characterization replaces convexity by strict convexity, retaining the derivative assumption.

Independent proof: expand the formula for self and three-point identities, using linearity on a−c=(a−b)+(b−c). For nonnegativity restrict Φ to b+t(a−b); convexity bounds its derivative at zero by its secant slope to one. If equality holds for distinct a,b, strict midpoint convexity contradicts the supporting tangent inequality at the midpoint. This works in any real normed space without completeness or finite dimension.

The four signatures in `lean/AnalysisBase/Convex/Bregman.lean` and `Challenges/AnalysisBase/Convex/Bregman.lean` agree. All four note claims are present, with the correct three-point sign and base point. The global derivative hypothesis is explicitly stated, not a hidden assumption. No existential constants or witnesses occur. The definition has the exact formula checked in the companion comparison, with continuous dual carrier, no representatives and no arbitrary fallback. The real quadratic example satisfies strict convexity and gives squared distance; affine potentials explain why convexity alone cannot imply the zero characterization. No integral, division, compact-support, duality or weak-L1 trap applies. The claims are readable and are not weakened substitutes for an advertised source theorem.

Coherence additionally warns that CONVEX-BREGMAN-DIVERGENCE is open despite the note being proved; this is task bookkeeping, not a statement defect.

| Binder or hypothesis | Classification |
|---|---|
| X | ruled (plan.md section 7, project-lemma ruling) |
| NormedAddCommGroup X | ruled (plan.md section 7, project-lemma ruling) |
| NormedSpace ℝ X | ruled (plan.md section 7, project-lemma ruling) |
| Φ : X → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| DΦ : X → StrongDual ℝ X | ruled (plan.md section 7, project-lemma ruling) |
| a : X | ruled (plan.md section 7, project-lemma ruling) |
| b : X | ruled (plan.md section 7, project-lemma ruling) |
| c : X (three-point) | ruled (plan.md section 7, project-lemma ruling) |
| hconv : ConvexOn ℝ univ Φ (nonneg) | ruled (plan.md section 7, project-lemma ruling) |
| hconv : StrictConvexOn ℝ univ Φ (zero iff) | ruled (plan.md section 7, project-lemma ruling) |
| hd : ∀ x, HasFDerivAt Φ (DΦ x) x | ruled (plan.md section 7, project-lemma ruling) |
| x : X in hd | ruled (plan.md section 7, project-lemma ruling) |

No project-defined structure bundles occur beyond the explicitly inspected Bregman definition where applicable. Standard Mathlib typeclasses carry their usual algebraic, topological and measure-theoretic laws.
