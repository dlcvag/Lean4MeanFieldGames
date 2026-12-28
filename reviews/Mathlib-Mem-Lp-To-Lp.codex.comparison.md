# Fidelity audit: Mathlib-Mem-Lp-To-Lp

## Source premises, recorded before reading the note

The front matter names upstream Mathlib and has `sources: []`. Thus the primary source is the pinned upstream definition and its documentation, not an uncited textbook. No literature citation is claimed or needs attribution to a passage in `literature/`. Since the subject is itself an upstream Lean definition, reading that source is necessary to reconstruct its contract; this is not a separate project implementation. No other system’s comparison was read.

Source: `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean:66–125`.

For measurable α, normed additive commutative group E, measure μ, exponent p in ℝ≥0∞ and function f with a proof of MemLp f p μ, form its a.e.-equivalence class in Lp E p μ. Equal a.e. representatives give the same element; no completeness or p≥1 is required.

## Binders and hypotheses

All type universes are typing parameters. Mathematical parameters below are arbitrary unless an internal conditional or existential is explicitly indicated.

| Binder or hypothesis | Classification |
| --- | --- |
| α : Type | source |
| E : Type | source |
| m : MeasurableSpace α | source |
| p : ℝ≥0∞ | source |
| μ : Measure α | source |
| NormedAddCommGroup E | source |
| f : α → E | source |
| h_mem_ℒp : MemLp f p μ | source |
| g : α → E (Behaviour equality) | source |
| hg : MemLp g p μ (Behaviour equality) | source |
| f =ᵐ[μ] g (equivalence relation) | source |

## Comparison

Verdict: PASS

Source against note: the canonical a.e. quotient map is exactly the upstream construction. Note against Lean: `LpSpace/Basic.lean:109–110` packages `AEEqFun.mk f` with the finite-norm proof; lines 115–125 establish a.e. agreement, congruence and equality iff a.e. equality. The norm formula is `norm_toLp` at line 245 and needs no hidden completeness or p≥1 hypothesis.

Definition body: PASS. Carrier/type: PASS, it is the subtype Lp of finite-norm a.e.-classes over a normed additive commutative target, for all p including zero and infinity. Representative independence: PASS, `toLp_eq_toLp_iff` is precisely the requisite characterization. Proof irrelevance removes dependence on h. Characterization: PASS, this is the full quotient projection, not an arbitrary element of Lp. Arbitrary choice: PASS for the Lp element; coercion back to an actual function uses a representative choice, and the note correctly promises only a.e. equality, not pointwise equality.

Vacuity and junk: zero functions give valid inputs on every measure space. At p=0 the finite-norm condition still demands a.e. strong measurability and all such classes have displayed norm zero, but distinct a.e.-classes are not identified by that norm. The note defines the quotient by a.e. equality, not by zero seminorm. At p=∞ the norm is finite by the input proof. Consequently `ENNReal.toReal` in the norm formula never silently converts infinity to zero.

Readability and traps: the Why-it-matters discussion about Banach-space uses is contextual, not a claim that every p and every target here produce a Banach space. The Statement retains only the hypotheses actually needed for the projection. No claim identifies the full dual of L∞ with L1 or deduces weak compactness from boundedness.

## Mechanical check and scope

The read-only `coherence.disguised_theorems` check used by `mfg.py coherence` was run on these ten notes and the existing production/challenge exports: no warnings. This declaration is present in the export and its recorded local closure is empty. The full coherence command was not used because it may rebuild stale exports and change files. There is no project-defined structure hiding an extra hypothesis here. These are upstream definition notes, not project theorem restatements: no challenge, weaker substitute theorem, or new proof is claimed. No audit record or git write was made.

Validation: `mfg.py audit-form` checks this comparison's verdict and binder table. Source paths are relative to the repository root.
