# Fidelity audit: Mathlib-Normed-Space-Inclusion-In-Double-Dual

## Source premises, recorded before reading the note

The front matter names upstream Mathlib and has `sources: []`. Thus the primary source is the pinned upstream definition and its documentation, not an uncited textbook. No literature citation is claimed or needs attribution to a passage in `literature/`. Since the subject is itself an upstream Lean definition, reading that source is necessary to reconstruct its contract; this is not a separate project implementation. No other system’s comparison was read.

Source: `.lake/packages/mathlib/Mathlib/Analysis/Normed/Module/DoubleDual.lean:50–63`.

For every nontrivially normed field 𝕜 and seminormed additive commutative group E with a normed 𝕜-module structure, the evaluation map sends x to the functional φ ↦ φ(x) on the continuous dual. It is bundled as a continuous linear map to the strong bidual. Injectivity or surjectivity is not asserted in this generality.

## Binders and hypotheses

All type universes are typing parameters. Mathematical parameters below are arbitrary unless an internal conditional or existential is explicitly indicated.

| Binder or hypothesis | Classification |
| --- | --- |
| 𝕜 : Type | source |
| NontriviallyNormedField 𝕜 | source |
| E : Type | source |
| SeminormedAddCommGroup E | source |
| NormedSpace 𝕜 E | source |
| x : E (evaluation formula) | source |
| φ : StrongDual 𝕜 E (evaluation formula) | source |
| RCLike 𝕜 (isometry assertion) | source |
| E normed, rather than merely seminormed (isometric embedding claim) | source |
| 𝕜 = ℝ (surjectivity/completeness assertion) | source |
| Surjective (inclusionInDoubleDual ℝ E) (completeness assertion) | source |

## Comparison

Verdict: PASS

Source against note: the Statement exposes the full generality of evaluation on a seminormed space over a nontrivially normed field. Note against Lean: `DoubleDual.lean:58–59` is `ContinuousLinearMap.apply 𝕜 𝕜`; `dual_def` is exactly J(x)(φ)=φ(x). The bound ‖J‖≤1 is stated at line 72. Real/complex scalar hypotheses are kept for the Hahn–Banach isometry claim.

Definition body: PASS, canonical evaluation. Carrier/type: PASS, a continuous linear map to the strong bidual, using continuous functionals with their operator norm, not the algebraic dual or an unannounced weak topology. Representative independence: PASS, no quotient representative enters the construction. Characterization: PASS, values on all x and φ specify the map completely. Arbitrary choice: PASS, evaluation uses no chosen Hahn–Banach functional; such witnesses are used only to prove norm equality.

Vacuity and junk: for E=ℝ, J(1) evaluated at the identity functional is one. For a nonseparated seminormed space J can kill nonzero vectors of seminorm zero; the word inclusion is conventional here, and no injectivity is asserted in that general setting. For real normed E, Hahn–Banach gives an isometry, so surjectivity gives an isometric equivalence to the complete bidual and entails completeness of E. A dual into ℝ is complete regardless of completeness of its domain, which validates that extra Behaviour claim.

Readability and traps: the continuous dual is explicitly defined, scalar and target hypotheses are present, and surjectivity is a property used to state reflexivity rather than assumed for every E. There is no L∞-dual identification, L1 weak compactness claim, or support trap. The norm bound is universally one; no hidden dimension-dependent constant or arbitrary witness changes the map.

## Mechanical check and scope

The read-only `coherence.disguised_theorems` check used by `mfg.py coherence` was run on these ten notes and the existing production/challenge exports: no warnings. This declaration is present in the export and its recorded local closure is empty. The full coherence command was not used because it may rebuild stale exports and change files. There is no project-defined structure hiding an extra hypothesis here. These are upstream definition notes, not project theorem restatements: no challenge, weaker substitute theorem, or new proof is claimed. No audit record or git write was made.

Validation: `mfg.py audit-form` checks this comparison's verdict and binder table. Source paths are relative to the repository root.
