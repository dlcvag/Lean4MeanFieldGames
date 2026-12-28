# Fidelity audit: Mathlib-Uniform-Convex-Space

## Source premises, recorded before reading the note

The front matter names upstream Mathlib and has `sources: []`. Thus the primary source is the pinned upstream definition and its documentation, not an uncited textbook. No literature citation is claimed or needs attribution to a passage in `literature/`. Since the subject is itself an upstream Lean definition, reading that source is necessary to reconstruct its contract; this is not a separate project implementation. No other system’s comparison was read.

Source: `.lake/packages/mathlib/Mathlib/Analysis/Convex/Uniform.lean:35–42`.

For every seminormed additive commutative group E, the class requires: for every real ε>0 there exists real δ>0 such that for all x,y with norm exactly one and distance at least ε, norm(x+y)≤2−δ. The modulus may depend on E and ε but not x or y. Real scalar multiplication is needed later to pass from the sphere to the ball, not for this class.

## Binders and hypotheses

All type universes are typing parameters. Mathematical parameters below are arbitrary unless an internal conditional or existential is explicitly indicated.

| Binder or hypothesis | Classification |
| --- | --- |
| E : Type | source |
| SeminormedAddCommGroup E | source |
| uniform_convex (the sole class field) | source |
| ε : ℝ (universally quantified in the field) | source |
| 0 < ε | source |
| δ : ℝ (existential modulus) | source |
| 0 < δ | source |
| x : E | source |
| ‖x‖ = 1 | source |
| y : E | source |
| ‖y‖ = 1 | source |
| ε ≤ ‖x − y‖ | source |
| ‖x + y‖ ≤ 2 − δ (field conclusion) | source |
| NormedSpace ℝ E (sphere/ball equivalence claim) | source |

## Comparison

Verdict: PASS

Source against note: the note gives the precise sphere-based upstream class, not an unjustified closed-ball condition for arbitrary groups. Note against Lean: every binder of `uniform_convex` at `Analysis/Convex/Uniform.lean:40–42` appears with the same order. In particular δ depends on ε and E, not on x,y. The positivity is strict and separation uses ≥. The body of the only structure field is included in the table; it is not an opaque proposition concealing a theorem assumption.

Definition body: PASS. Carrier/type: PASS, a Prop class on seminormed additive commutative groups, without completeness or a scalar-action binder. Representative independence: PASS, no representatives or quotient are selected. Characterization: PASS for the upstream sphere condition; in real normed spaces the closed-ball version is established at lines 56 onward. The reverse implication simply restricts ball vectors to sphere vectors. The midpoint factor is correct by real homogeneity, so the stated classical equivalence has the right scaling. Arbitrary choice: PASS, existence of δ is a property; the class does not fix a numerical modulus or a chosen function of ε.

Vacuity and junk: the zero group has no unit vectors, as explicitly disclosed. More generally a group with an empty unit sphere satisfies this upstream class; it must not be mistaken for a normed real vector-space theorem without the scalar structure. Real Euclidean spaces provide substantive nonvacuous instances: the parallelogram identity gives ‖x+y‖²≤4−ε² for separated unit vectors when 0<ε≤2; for ε>2 no pair exists. There is no Bochner-integral fallback or division by a possibly zero parameter in the class.

Readability and traps: the setting and scalar assumption for the equivalence are explicit. The reference to Clarkson is a standard-form comparison, not a claim to have proved Milman–Pettis from nothing; the note only defines the class. No L∞ duality, support or L1 boundedness trap applies.

## Mechanical check and scope

The read-only `coherence.disguised_theorems` check used by `mfg.py coherence` was run on these ten notes and the existing production/challenge exports: no warnings. This declaration is present in the export and its recorded local closure is empty. The full coherence command was not used because it may rebuild stale exports and change files. There is no project-defined structure hiding an extra hypothesis here. These are upstream definition notes, not project theorem restatements: no challenge, weaker substitute theorem, or new proof is claimed. No audit record or git write was made.

Validation: `mfg.py audit-form` checks this comparison's verdict and binder table. Source paths are relative to the repository root.
