# Fidelity audit: Mathlib-Integral

## Source premises, recorded before reading the note

The front matter names upstream Mathlib and has `sources: []`. Thus the primary source is the pinned upstream definition and its documentation, not an uncited textbook. No literature citation is claimed or needs attribution to a passage in `literature/`. Since the subject is itself an upstream Lean definition, reading that source is necessary to reconstruct its contract; this is not a separate project implementation. No other system’s comparison was read.

Source: `.lake/packages/mathlib/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean:148–161`.

For every measurable space α, measure μ, real normed vector space G and function f : α → G, define a G-valued total integral. On complete G and integrable f it is the integral of the L1 class; otherwise it is zero. Neither completeness nor integrability is a binder hypothesis.

## Binders and hypotheses

All type universes are typing parameters. Mathematical parameters below are arbitrary unless an internal conditional or existential is explicitly indicated.

| Binder or hypothesis | Classification |
| --- | --- |
| α : Type | source |
| G : Type | source |
| MeasurableSpace α | source |
| NormedAddCommGroup G | source |
| NormedSpace ℝ G | source |
| μ : Measure α | source |
| f : α → G | source |
| CompleteSpace G (internal branch condition) | source |
| Integrable f μ (internal branch condition) | source |

## Comparison

Verdict: PASS

Source against note: the Statement explicitly describes both branches, including incompleteness of G, and the simple-function extension. Note against Lean: the displayed signature matches the pinned declaration; completeness and integrability are tested inside the body rather than silently assumed. The set-integral notation uses `Measure.restrict`, as the source defines at lines 173–174. The simple integral and its continuous extension are implemented in `Mathlib/MeasureTheory/Integral/Bochner/L1.lean`.

Definition body: PASS. It integrates the L1 class only in the complete, integrable branch. Carrier/type: PASS, a real normed vector space G, without a completeness binder. Representative independence: PASS, the L1 integral is on a.e.-classes; integrability and the value are invariant under a.e. equality. Characterization: PASS, this is the usual Bochner integral on its intended domain with an expressly documented totalization. Arbitrary choice: PASS, classical branch decisions and quotient constructions do not change the result; the zero fallback is a convention, not an inferred analytic fact.

Vacuity and junk: real constant functions on a one-point probability space give nonzero integrals, so the useful branch is inhabited. The constant real function one on counting measure on the naturals is not integrable and has Lean integral zero, exactly as the note warns. In an incomplete real normed space even an integrable nonzero constant on a singleton is assigned zero; this too is disclosed. No reciprocal of a possibly zero exponent appears. The norm-to-integral passage requires integrability, not merely an equation involving the total integral.

Readability and traps: the target-space requirements and both fallbacks are readable in the Statement. The note claims no compact-support density theorem, dual identification, or weak compactness from L1 boundedness. There are no existential theorem constants whose dependence could be hidden.

## Mechanical check and scope

The read-only `coherence.disguised_theorems` check used by `mfg.py coherence` was run on these ten notes and the existing production/challenge exports: no warnings. This declaration is present in the export and its recorded local closure is empty. The full coherence command was not used because it may rebuild stale exports and change files. There is no project-defined structure hiding an extra hypothesis here. These are upstream definition notes, not project theorem restatements: no challenge, weaker substitute theorem, or new proof is claimed. No audit record or git write was made.

Validation: `mfg.py audit-form` checks this comparison's verdict and binder table. Source paths are relative to the repository root.
