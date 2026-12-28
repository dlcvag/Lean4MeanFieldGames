# Fidelity comparison — Exists-Strong-VI-Of-Regularized-Strong-VI

Auditor: codex. Date: 2026-11-24.

## Source premises recorded before note body or Lean

The citation metadata has `sources: []`. There is therefore no printed source whose premises or standing conventions can be reconstructed. Before reading the note body or formal statement, the mathematical question suggested by the title is recorded as a project lemma: pass from solutions of regularized variational inequalities to an unregularized variational inequality; this requires compactness, vanishing error and a valid limiting argument, and the witness may depend on the operator, constraint and regularized approximants. The audit must check the note explicitly discloses the absence of a printed source and supplies an independent proof sketch, under the project-lemma ruling in plan.md section 7 (22 November 2026). No source hypotheses are inferred from the later Lean binders.

## Note against source and permitted project scope

The Fidelity section says this is "standard and new to this project with no single source", and the citation list is empty. Thus it does not pretend to transcribe a printed result. The Statement fixes a real normed space with surjective canonical bidual embedding, a closed convex constraint K, monotone operators A and B into the continuous dual, positive regularization parameters tending to zero, a uniformly norm-bounded sequence u_n in K, and a strong regularized VI for every n and every test v in K. These are the premises of an auxiliary compactness-and-limit lemma; they do not establish existence or boundedness of the regularized approximants themselves. This limited scope is stated plainly.

The front matter nevertheless omits the mandatory `project-lemma` tag. Plan.md section 7, "Restricted statements and project lemmas", requires that tag for a source-free result. The independent proof below establishes mathematical soundness but cannot supply the missing note metadata.

## Binder classification

`ruled` below refers to plan.md section 7's project-lemma ruling and section 14's permitted normed/Banach-space functional analysis setting, justified by the proof below. The metadata failure is separate from any mathematical excess hypothesis.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe of X | typing | No mathematical restriction. |
| `X : Type*` | ruled | plan.md section 14 and the decision of 22 November 2026 in plan.md section 7; carrier of the real normed space. |
| `[NormedAddCommGroup X]` | ruled | plan.md section 14 and the decision of 22 November 2026 in plan.md section 7; normed additive structure. |
| `[NormedSpace ℝ X]` | ruled | plan.md section 14 and the decision of 22 November 2026 in plan.md section 7; real vector-space structure. |
| `hX : Surjective (inclusionInDoubleDual ℝ X)` | ruled | plan.md section 14 and the decision of 22 November 2026 in plan.md section 7; reflexivity supplies weak compactness. |
| `K : Set X` | ruled | the decision of 22 November 2026 in plan.md section 7; constraint set. |
| `hK : Convex ℝ K` | ruled | the decision of 22 November 2026 in plan.md section 7; convexity gives weak closedness together with norm closedness. |
| `hK_closed : IsClosed K` | ruled | the decision of 22 November 2026 in plan.md section 7; norm closedness of the constraint. |
| `A : X → StrongDual ℝ X` | ruled | plan.md section 14 and the decision of 22 November 2026 in plan.md section 7; target operator. |
| `B : X → StrongDual ℝ X` | ruled | plan.md section 14 and the decision of 22 November 2026 in plan.md section 7; perturbing operator. |
| `hA : IsMonotoneOperator K A` | ruled | the decision of 22 November 2026 in plan.md section 7; monotonicity on the constraint. |
| `v₁ : X` in expanded `hA` | ruled | the decision of 22 November 2026 in plan.md section 7; first test point. |
| Premise `v₁ ∈ K` in expanded `hA` | ruled | the decision of 22 November 2026 in plan.md section 7; first point is admissible. |
| `v₂ : X` in expanded `hA` | ruled | the decision of 22 November 2026 in plan.md section 7; second test point. |
| Premise `v₂ ∈ K` in expanded `hA` | ruled | the decision of 22 November 2026 in plan.md section 7; second point is admissible. |
| `0 ≤ (A v₁-A v₂)(v₁-v₂)` in expanded `hA` | ruled | the decision of 22 November 2026 in plan.md section 7; usual monotonicity pairing. |
| `hB : IsMonotoneOperator K B` | ruled | the decision of 22 November 2026 in plan.md section 7; monotonicity on the constraint. |
| `v₁ : X` in expanded `hB` | ruled | the decision of 22 November 2026 in plan.md section 7; first test point. |
| Premise `v₁ ∈ K` in expanded `hB` | ruled | the decision of 22 November 2026 in plan.md section 7; first point is admissible. |
| `v₂ : X` in expanded `hB` | ruled | the decision of 22 November 2026 in plan.md section 7; second test point. |
| Premise `v₂ ∈ K` in expanded `hB` | ruled | the decision of 22 November 2026 in plan.md section 7; second point is admissible. |
| `0 ≤ (B v₁-B v₂)(v₁-v₂)` in expanded `hB` | ruled | the decision of 22 November 2026 in plan.md section 7; usual monotonicity pairing. |
| `hA_hemi : IsHemicontinuousOperator K A` | ruled | the decision of 22 November 2026 in plan.md section 7; hemicontinuity needed for the Minty upgrade. |
| Segment endpoint `a : X` in expanded `hA_hemi` | ruled | the decision of 22 November 2026 in plan.md section 7; first endpoint. |
| Premise `a ∈ K` in expanded `hA_hemi` | ruled | the decision of 22 November 2026 in plan.md section 7; first endpoint is admissible. |
| Segment endpoint `b : X` in expanded `hA_hemi` | ruled | the decision of 22 November 2026 in plan.md section 7; second endpoint. |
| Premise `b ∈ K` in expanded `hA_hemi` | ruled | the decision of 22 November 2026 in plan.md section 7; second endpoint is admissible. |
| `w : X` in expanded `hA_hemi` | ruled | the decision of 22 November 2026 in plan.md section 7; every pairing direction is tested. |
| `ContinuousOn (fun t => A ((1-t) • a+t • b) w) (Icc 0 1)` | ruled | the decision of 22 November 2026 in plan.md section 7; pairing continuity, including segment endpoints. |
| `t : ℝ` in the hemicontinuity function | typing | Segment parameter. |
| `ε : ℕ → ℝ` | ruled | the decision of 22 November 2026 in plan.md section 7; regularization parameters. |
| `hε_pos : ∀ n, 0 < ε n` | ruled | the decision of 22 November 2026 in plan.md section 7; expressly disclosed positive-parameter case; nonnegative would suffice. |
| `hε : Tendsto ε atTop (nhds 0)` | ruled | the decision of 22 November 2026 in plan.md section 7; vanishing perturbation. |
| `u : ℕ → X` | ruled | the decision of 22 November 2026 in plan.md section 7; supplied approximants. |
| `hu : ∀ n, u n ∈ K` | ruled | the decision of 22 November 2026 in plan.md section 7; each approximant is feasible. |
| `n : ℕ` within `hε_pos` | typing | Every regularization parameter is positive. |
| `n : ℕ` within `hu` | typing | Every approximant belongs to K. |
| `hvi : ∀ n, ∀ v ∈ K, 0 ≤ ((A+ε n • B)(u n))(v-u n)` | ruled | the decision of 22 November 2026 in plan.md section 7; strong regularized VI supplied as input. |
| `n : ℕ` within `hvi` | typing | Every approximant is tested. |
| `v : X` within `hvi` | ruled | the decision of 22 November 2026 in plan.md section 7; arbitrary comparison vector. |
| Premise `v ∈ K` within `hvi` | ruled | the decision of 22 November 2026 in plan.md section 7; comparison vector is feasible. |
| `0 ≤ ((A+ε n • B)(u n))(v-u n)` within `hvi` | ruled | the decision of 22 November 2026 in plan.md section 7; VI is evaluated at u_n. |
| `C : ℝ` | ruled | the decision of 22 November 2026 in plan.md section 7; uniform bound supplied as data. |
| `hbound : ∀ n, ‖u n‖ ≤ C` | ruled | the decision of 22 November 2026 in plan.md section 7; bounded approximants yield weak sequential compactness. |
| `n : ℕ` within `hbound` | typing | Every approximant obeys the same bound. |
| Existential `u₀ : X` | ruled | the decision of 22 November 2026 in plan.md section 7; limit and solution witness. |
| Existential `φ : ℕ → ℕ` | ruled | the decision of 22 November 2026 in plan.md section 7; single subsequence. |
| `u₀ ∈ K` in the conclusion | ruled | the decision of 22 November 2026 in plan.md section 7; limit remains feasible. |
| `StrictMono φ` in the conclusion | ruled | the decision of 22 November 2026 in plan.md section 7; genuine subsequence. |
| `f : StrongDual ℝ X` in the weak limit | ruled | plan.md section 14 and the decision of 22 November 2026 in plan.md section 7; every continuous linear functional is tested. |
| `n : ℕ` in the weak-limit sequence | typing | Sequence index along φ. |
| `Tendsto (fun n => f (u (φ n))) atTop (nhds (f u₀))` | ruled | the decision of 22 November 2026 in plan.md section 7; weak convergence along that one subsequence. |
| `v : X` in the concluding VI | ruled | the decision of 22 November 2026 in plan.md section 7; every comparison point after the witnesses are chosen. |
| Premise `v ∈ K` in the concluding VI | ruled | the decision of 22 November 2026 in plan.md section 7; admissibility of the comparison point. |
| `0 ≤ (A u₀)(v-u₀)` in the conclusion | ruled | the decision of 22 November 2026 in plan.md section 7; the strong VI with its correct evaluation point. |

There is no project-defined structure or bundle in the signature. The project predicates `IsMonotoneOperator` and `IsHemicontinuousOperator` are expanded above; no fields are hidden. Neither predicate is a zero-argument proposition.

## Independent proof sketch

Surjectivity of the canonical bidual embedding implies completeness: the embedding is an isometry by Hahn–Banach, and its codomain X'' is Banach. Therefore X is a reflexive Banach space in the usual sense, even without an explicit CompleteSpace typeclass binder. The uniform bound yields a weakly convergent subsequence u_{φ(n)} ⇀ u₀ by Eberlein–Šmulian. Closed convex K is weakly closed by separation, so u₀∈K. Strict increase of φ implies φ(n)→∞ and hence ε_{φ(n)}→0.

For any fixed v∈K, positivity of ε_n makes A+ε_n B monotone. Adding its monotonicity inequality to the given strong VI yields

`0 ≤ ⟨A(v)+ε_n B(v), v-u_n⟩`.

Along the selected subsequence, ⟨A(v),u_n⟩→⟨A(v),u₀⟩, and ⟨B(v),v-u_n⟩ converges to a finite real number. Its product with ε_n tends to zero. Passing to the limit gives `0 ≤ ⟨A(v),v-u₀⟩`. This uses only the continuity of the individual functionals A(v) and B(v), not boundedness or continuity of the nonlinear map B and not control of B(u_n).

For any v∈K, set v_t=(1−t)u₀+t v for 0<t≤1. Convexity gives v_t∈K. The weak VI at v_t is `0≤t⟨A(v_t),v-u₀⟩`. Divide by positive t and take t↓0 using the stated hemicontinuity to get `0≤⟨A(u₀),v-u₀⟩`, the strong VI. No differentiability or coercivity is needed.

## Formal comparison and stress tests

The Statement agrees binder-for-binder with the target in `Challenges/AnalysisBase/Monotone/VanishingRegularization.lean` and the theorem in `lean/AnalysisBase/Monotone/VanishingRegularization.lean`. The challenge imports Mathlib and the definition-only `AnalysisBase.Spec.Monotone.Basic`, not its solution. The conclusion uses A(u₀) in the VI, exactly distinguishing the strong and weak notions. The same φ works for every dual functional, and the same u₀ satisfies every admissible test, rather than being chosen after a test.

Witness dependence: u₀ and φ may depend on X,K,A,B,ε and u. C is a supplied bound, not an asserted universal constant; its admissibility implies C≥0 because u(0) exists. There is no quantitative estimate or uniqueness claim. The result is an existence theorem conditional on the supplied regularized solutions, as its title says.

Nonvacuity: X=ℝ, K=ℝ, A=B=0, u_n=0, C=0 and ε_n=1/(n+1) satisfy all premises; u₀=0, φ(n)=n works. K cannot be empty because hu(0) supplies a point. There is no unsupported weak compactness of a bounded L1 sequence: reflexivity is explicit. The target spaces are real continuous duals, so there is no absent vector-valued completeness assumption and no identification of (L∞)* with L1.

Definition body verdict: the inspected `IsMonotoneOperator` is exactly nonnegative pairing of operator and input differences. `IsHemicontinuousOperator` is exactly continuity of every pairing along closed unit segments, so its body matches the note. Carrier verdict: maps are total X→X', constrained on K; convexity keeps segments in K. Representative-independence verdict: these are actual vectors, not equivalence-class representatives. Characterization verdict: the predicates impose the usual monotonicity and hemicontinuity, not a redundant theorem hidden as a field. Choice verdict: no definition chooses a witness or a fallback; subsequence selection is explicitly existential.

There is no fderiv, integral or division in the target and no junk-value loophole. The proof sketch divides only by t>0 in the strong case. No compact-support test class is involved. Standard Banach-space language makes every premise readable; no PDE geometry is abstracted away.

Mechanical warnings: the coordinating auditor ran `mfg.py coherence` without `--write`. It emitted no warning naming this statement and no zero-argument Prop warning. The unrelated output concerned GPSM tasks, upstream-note coverage and stale book/status editions.

Verdict: FAIL

The mathematical Statement, Lean and independent challenge agree and the proof sketch above validates the claim. The failure is the mandatory project-lemma identification, not a mathematical counterexample: the concrete counterexample to the claim that this note satisfies plan.md section 7 is its front-matter `tags: ["analysis", "monotone-operators"]`, which lacks `project-lemma` despite `sources: []` and its explicit no-single-source Fidelity paragraph. A mathematical refutation of the theorem would be inappropriate; the note can meet this requirement by adding the prescribed tag, without changing the theorem.
