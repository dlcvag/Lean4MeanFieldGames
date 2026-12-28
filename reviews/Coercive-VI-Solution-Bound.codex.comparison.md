# Fidelity audit: Coercive-VI-Solution-Bound

## Premises and quantifiers

All nine requested notes have empty sources lists and the project-lemma tag. No printed theorem is attributed to this result; plan.md section 7 permits an independent proof sketch. The related printed definition and midpoint argument were checked in literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex:784-839 (definition def:prelim(b), proof of thm:monotone.abstract-weak); bibliography key ferreiraSolvingMeanFieldGames2025 matches the registry. 

For every real normed space X, convex subset K, and operator A into the continuous dual, assume a base point v0 in K exists at which (A(v)-A(v0))(v-v0)/norm(v) tends to positive infinity along K at infinity. Seek a radius R depending on K and A, before quantifying over u in K satisfying A(v)(v-u)>=0 for every v in K. The source definition assumes a reflexive Banach space and a convex domain; its existence theorem additionally assumes monotonicity. The radius argument itself uses neither completeness, reflexivity nor monotonicity. It is an auxiliary bound, not the existence theorem for a solution in the closure of K.

Audit order disclosure: the initial note read also displayed its generated Lean signature. These premises were written before opening the implementation or challenge, but not before seeing that embedded signature. No other auditor comparison was read.

## Binder and hypothesis inventory

For these source-free auxiliary statements, `ruled` identifies the project-lemma rule, not an invented printed source. Nested quantifiers are included.

| Binder or hypothesis | Classification |
|---|---|
| X : Type* | typing |
| NormedAddCommGroup X | ruled (plan.md section 14, functional-analysis setting) |
| NormedSpace ℝ X | ruled (plan.md section 14, functional-analysis setting) |
| K : Set X | ruled (plan.md section 7, project lemmas) |
| A : X → StrongDual ℝ X (total extension off K) | typing |
| h : IsCoerciveOperator K A | ruled (plan.md section 7, project lemmas) |
| Inside h: existential v₀ : X | source |
| Inside h: v₀ ∈ K | source |
| Inside h: Tendsto of the normalized pairing to atTop | source |
| Inside that limit: v ranges over K outside bounded sets | source |
| hK : Convex ℝ K | ruled (plan.md section 7, project lemmas) |
| Convex: x,y ∈ K and nonnegative real weights α,β with α+β=1 | standing |
| R : ℝ, existential before all candidate solutions | ruled (plan.md section 7, project lemmas) |
| u : X, universally quantified after R | ruled (plan.md section 7, project lemmas) |
| u ∈ K | ruled (plan.md section 7, project lemmas) |
| v : X, universally quantified test point | ruled (plan.md section 7, project lemmas) |
| v ∈ K | ruled (plan.md section 7, project lemmas) |
| ∀ v ∈ K, 0 ≤ A(v)(v-u) | ruled (plan.md section 7, project lemmas) |

## Comparison and independent check

The note's Statement and Fidelity clearly describe an a priori bound for Minty solutions in K, not the paper's existence theorem for a point in closure(K). Its admitted auxiliary scope is appropriate. The quantifiers and signs in lean/AnalysisBase/Monotone/CoerciveBound.lean:108 agree with Challenges/AnalysisBase/Monotone/CoerciveBound.lean:41 and the note: one R precedes every u; A is evaluated at v, not u. Convexity puts (u+v₀)/2 in K, so the universal test inequality supplies the midpoint hypothesis. No monotonicity assumption is smuggled in.

The only project-defined predicate in the statement is `IsCoerciveOperator`, at lean/AnalysisBase/Spec/Monotone/Basic.lean:39; it is an existential conjunction, not a structure with hidden fields. Its body is exactly the normalized pairing in definition def:prelim(b). Body: PASS. Carrier: PASS, a real normed space and continuous dual suffice for this bound; extending A outside K changes no tested value. Representative independence: PASS, there is no quotient. Characterization: PASS, the filter says precisely eventual lower bounds of every real size along K at infinity. Choice: PASS, the base point is existential, not a chosen fallback. The norm in the denominator can vanish only at zero, which is excluded by taking a positive exterior radius. Nonempty bounded K gives the bottom filter intentionally, and is already bounded; empty K cannot satisfy the existential base-point condition.

An independent normed-space proof is as follows. Choose a coercivity base point v₀, write c=norm(A(v₀)), and take R₀≥1 so that the normalized pairing is at least c+1 for v in K with norm(v)≥R₀. At a qualifying midpoint m, m-u=-(m-v₀), so A(m)(m-v₀)≤0. Consequently (A(m)-A(v₀))(m-v₀)≤c(norm(m)+norm(v₀)). If norm(m)≥R₀, coercivity forces norm(m)≤c*norm(v₀). Thus norm(m)≤M=max(R₀,c*norm(v₀)) and norm(u)≤2M+norm(v₀). This proves the generalization allowed by plan.md section 14 without completeness, reflexivity or monotonicity. The bound depends on A,K and the chosen coercivity base point and threshold, never on u.

The hypotheses are satisfiable: on X=ℝ, K=ℝ, take A(v)(w)=v*w and v₀=0. The normalized pairing equals abs(v) away from zero; u=0 satisfies the inequality. For bounded nonempty K and A=0 the bound follows from boundedness of the midpoints. No integral, derivative, compact-support, dual-surjectivity or weak-subsequence trap is involved.

## Mechanical checks

The current export was confirmed before running the read-only `mfg.py coherence` check. The warning that task MONOTONE-COERCIVE-VI-BOUND is open is administrative, not a mathematical hypothesis. The corresponding generated book file also differs from the note; the audited note and Lean signatures agree, and that publication synchronization remains outside this write scope. No nullary project Prop warning was emitted for this statement. The run also reported unrelated book mismatches, a stale ledger, and a global upstream-note coverage count; these do not establish or refute this theorem. No build, audit recording, or record repair was performed. Implementation and challenge signatures were compared as text.

Verdict: PASS
