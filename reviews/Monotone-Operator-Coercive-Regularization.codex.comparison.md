# Fidelity comparison: Monotone-Operator-Coercive-Regularization

## Premises reconstructed before inspecting the target Lean

These are project lemmas: the metadata gives `sources: []` and explicitly disclaims a printed source theorem. Thus no source theorem with these exact binders can be reconstructed. The definition notes cite `ferreiraSolvingMeanFieldGames2025`, verified against bibliography/mfgv10_nn.bib and literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, subsection Monotone Operator Theory, definition `def:prelim`, lines 784–795. The bibliography key's 2025 suffix is not a claim about publication year (the entry records 2026).

That source fixes a reflexive Banach space X, its continuous dual X′, and an operator on a convex domain D. Monotonicity quantifies over every v₁,v₂∈D and requires (A(v₁)−A(v₂))(v₁−v₂)≥0. Hemicontinuity quantifies over every u,v∈D and every w∈X, and requires continuity on the closed interval [0,1] of t↦A((1−t)u+tv)(w). Coercivity existentially chooses a base point b∈D and then requires the quotient (A(v)−A(b))(v−b)/‖v‖ to tend to +∞ as v∈D tends to infinity in norm. The base point is chosen before the limit. Real scalars and the norm topology are the conventions used here.

Independent expected elementary consequences: scalar multiplication by any fixed real preserves scalar continuity; sums preserve it; sums and nonnegative multiples preserve nonnegative monotonicity pairings; restrictions preserve their universal inequalities; a positive multiple of a coercive operator remains coercive after adding a monotone one; norm continuity on every joining segment implies scalar continuity there. These require no compactness, reflexivity, completeness or convexity if the operator is explicitly defined also on the joining segments. Section 14 of plan.md permits this functional-analytic generality, subject to the proof sketches below. No source claims a uniform coercivity estimate as the positive scalar tends to zero.

Procedural note: source metadata and the coercive-regularization note (including its generated signature) were read while locating the common citation, before this record; target implementation and challenge files have not yet been opened. No other auditor's comparison was read.

## Binder and hypothesis accounting

Here `source` for theorem-specific data means the explicitly declared project-lemma specification, not an attribution of this theorem to the paper. For expanded predicates it means the definition in `def:prelim`. Generalizations of that definition’s standing setting are identified as rulings, with an independent proof below. All top-level binders are universal (explicitness affects elaboration only).

| Binder or hypothesis | Classification |
|---|---|
| universe u_1 | typing |
| X : Type u_1 | ruled (plan.md section 14; normed functional-analysis setting) |
| [NormedAddCommGroup X] | ruled (plan.md section 14; normed functional-analysis setting) |
| [NormedSpace ℝ X] | ruled (plan.md section 14; real normed-space structure) |
| D : Set X | ruled (plan.md section 14; no domain geometry needed) |
| A : X → StrongDual ℝ X | ruled (plan.md section 14; explicitly supplied total operator) |
| B : X → StrongDual ℝ X | ruled (plan.md section 14; explicitly supplied total operator) |
| ε : ℝ (implicit) | source |
| hε : 0 < ε | source |
| hA : IsMonotoneOperator D A | source |
| hB : IsCoerciveOperator D B | source |
| Monotonicity: v₁ : X | source |
| Monotonicity: v₁ ∈ D | source |
| Monotonicity: v₂ : X | source |
| Monotonicity: v₂ ∈ D | source |
| Monotonicity body: 0 ≤ (F v₁ − F v₂) (v₁ − v₂), for each relevant operator F | source |
| Coercivity: existential v₀ : X | source |
| Coercivity: v₀ ∈ D | source |
| Coercivity: v : X in the quotient function | source |
| Coercivity: Tendsto quotient (cobounded X ⊓ principal D) atTop | source |

There are no project-defined structures or bundled fields in this statement. The project predicates in Spec/Monotone/Basic.lean are transparent quantified propositions; their quantified contents are accounted for above. StrongDual is the actual continuous linear dual, with linearity and continuity intrinsic to its upstream type, not an additional hypothesis on the possibly nonlinear operator A.

## Source, note, Lean and independent proof

Inspected `AnalysisBase.Monotone.IsMonotoneOperator.add_smul_coercive`, its named challenge, the note Statement and Fidelity sections, and `lean/AnalysisBase/Spec/Monotone/Basic.lean`. The challenge and implementation signatures agree, including implicit space instances and all signs. The natural-language statement matches these quantifiers and the pointwise operations. These are openly identified local calculus lemmas, not purported transcriptions of a stronger printed theorem. The source’s reflexivity, completeness and convexity are not required by the following argument; the abstraction has the identified use of composing operators in variational inequalities and regularization.

Choose the base point b∈D from coercivity of B. For v∈D, monotonicity gives (A(v)−A(b))(v−b)≥0. The new normalized pairing is therefore at least ε(B(v)−B(b))(v−b)/‖v‖. Since ε>0 is fixed, this lower bound tends to +∞. The same base point proves the conclusion. This proof uses neither monotonicity of B nor any continuity, convexity, completeness or reflexivity.

## Definitions, witnesses, vacuity and traps

The coercivity body agrees exactly with the source’s base-point difference (not an uncentered pairing). The carrier is the real continuous dual; there are no representatives or arbitrary chosen extensions. `cobounded X` is escape to infinity in norm. A bounded nonempty D makes the limit filter bottom and the limit vacuous, as the definition explicitly documents; empty D is excluded by its existential base point. This is harmless here and also follows from the epsilon–radius interpretation of the source limit. A nonvacuous witness is X=ℝ, D=ℝ, A=0, B(x)(w)=xw, b=0, ε=1: the quotient away from zero is |x|. Division by ‖v‖ at v=0 is irrelevant on the tail ‖v‖>1. The output base point may be taken from B alone; radius thresholds may depend on B, D, ε, the base point and the requested lower bound. No uniformity in ε is asserted; ε=0 would fail with A=0 on ℝ.

Definition checks: body PASS; carrier/type PASS; independence of representatives PASS (ordinary functions and functionals); characterization PASS under the documented total-map convention; absence of arbitrary choice PASS. These are checks of predicates used by the theorem, not separate recorded audits. There are no integrals or derivatives, no compact-support issue, no L∞ dual identification, no L¹ compactness assertion, and no unsupported vector-target topology. The statements are readable basic calculus facts with their full advertised conclusions; they do not stand in for an existence or limit theorem.

## Mechanical checks and verdict

`python3 tools/mfg.py coherence` reported no warning for this statement or a nullary Prop in its closure. It exited 1 solely for stale built book and status editions; unrelated open-task warnings concerned FGU and GPSM results. It also reported 422 upstream declarations without notes globally, without attributing a warning to this target. The inspected local predicates all take the space, set and operator as parameters. No build or audit-recording command was run.

Verdict: PASS

The note and challenge state the same valid project lemma. The source-derived predicates have the intended meaning, and the broader setting is justified by the independent proof above.
