# Fidelity comparison — codex, 2026-11-28

## Premises reconstructed before reading the note statement or Lean

No printed source is listed in citation metadata. Independently, for a real inner product space E, a subset K, and a monotone operator A on K, every u∈K with ⟨A(u),v−u⟩≥0 for all v∈K satisfies ⟨A(v),v−u⟩≥0 for all v∈K. Add monotonicity ⟨A(v)−A(u),v−u⟩≥0 to the strong inequality. No continuity, closedness, convexity or completeness is needed.

## Binder inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X : Type* | typing | Carrier; universe level has no mathematical restriction. |
| [NormedAddCommGroup X] | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Real normed space structure. |
| [NormedSpace ℝ X] | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Real scalar structure, as allowed by §14. |
| K : Set X | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Arbitrary constraint set. |
| A : X → StrongDual ℝ X | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Operator valued in the continuous dual. |
| hA : IsMonotoneOperator K A | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Monotonicity on K. |
| u : X | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Candidate strong solution. |
| hu : u ∈ K | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Needed to apply monotonicity at u. |
| hstrong : ∀ v ∈ K, 0 ≤ A u (v−u) | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Strong variational inequality. |
| v : X in conclusion | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Universal test point. |
| v ∈ K in conclusion | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Test restricted to K. |
| v : X and v ∈ K inside hstrong | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Universal strong-test quantifier and membership. |
| v₁ : X inside IsMonotoneOperator | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. First universally quantified point. |
| v₁ ∈ K inside IsMonotoneOperator | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. First membership premise. |
| v₂ : X inside IsMonotoneOperator | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Second universally quantified point. |
| v₂ ∈ K inside IsMonotoneOperator | ruled | plan.md §7, “Restricted statements and project lemmas”: explicitly identified source-free project lemma; independent proof below. Second membership premise. |

## Source status, proof and comparison

The note is tagged `project-lemma` and explicitly disclaims a printed source, meeting plan.md §7. The initial independent reconstruction above used an inner-product version; the actual note is the more natural normed-space/dual-pairing version. The same proof uses only dual evaluation, so no Hilbert-space assumption is needed. For any v∈K, hA at (v,u) gives (A(v)−A(u))(v−u)≥0. Add A(u)(v−u)≥0 and use linearity to obtain A(v)(v−u)≥0. This is an independent proof for the full stated generality, permitted by §14 and used in the project's regularization argument.

Production `lean/AnalysisBase/Monotone/VanishingRegularization.lean:51`, its surrounding variables, and the challenge have identical mathematical binders. There is no unnoticed completeness, continuity, convexity or closedness assumption. The conclusion's `v` becoming an explicit binder in the generated display instead of a final ∀ changes nothing.

Definition-body check: PASS. `IsMonotoneOperator` in `Spec/Monotone/Basic.lean:32` is precisely ∀v₁,v₂∈K, (A(v₁)−A(v₂))(v₁−v₂)≥0. Carrier/type: PASS, dual pairing in a real normed space. Representative independence: PASS, ordinary points and continuous linear maps. Characterization: PASS, the full monotonicity inequality, not just a necessary consequence. Choice/default check: PASS, no choice or partial operation. It is a parameterized Prop with K,A and space parameters, not a nullary unproved claim. There are no project structures or hidden fields.

Non-vacuity: X=ℝ, K=univ, A(x)(y)=xy and u=0 satisfy all hypotheses. Membership hu matters: without it, take K={1}, u=0, A(0)=0 and A(1)(y)=−y; monotonicity on the singleton and the strong inequality at 0 hold, but the desired inequality at v=1 fails. Thus hu is substantive, not an artificial strengthening. There are no existential witnesses or uniform constants to misquantify. No integrals, derivatives, divisions or default suprema occur. The result is a clearly named elementary implication, not Minty's converse or an existence theorem. None of the four known traps applies.

Verdict: PASS — the declared project lemma, its dual-pairing definition and both Lean signatures agree, with a direct proof in the exact setting.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement or its definition closure, including no nullary Prop warning. It exited 1 for unrelated missing notes Box-C1-Face-Trace-Inequality-Top, Box-C1-Poincare-Face-Top, Box-C1-Slice-Holder-Top, and an out-of-date built book. Its five task-status warnings concern FGU/GPSM paper notes, not this statement. Thus this is not a claim that the repository-wide coherence gate passed. This review compares source text, note, actual Lean signature and definitions; no new build or kernel replay was run. No other comparison or audit fixture was read.

