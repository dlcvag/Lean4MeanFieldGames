# Fidelity comparison — Mem-Of-Weakly-Tendsto

Auditor: codex (OpenAI). Date: 2026-11-28.

## Source premises recorded before Lean inspection

No printed source is listed. Independent project-lemma baseline recorded before reading Lean: in a real normed space, a norm-closed convex set contains every weak sequential limit of its points. All closed convex sets, sequences in them, and weak limits are universally quantified. Proof plan: Hahn–Banach strictly separates an exterior point from the closed convex set; convergence of that continuous linear functional contradicts separation. No completeness, reflexivity, boundedness or extraction of a subsequence is required.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| E : Type* | ruled | plan.md section 7 project-lemma ruling, plus section 14 normed functional analysis; independent proof below |
| NormedAddCommGroup E | standing | Real normed-space setting of the project lemma |
| NormedSpace ℝ E | standing | Real scalar setting |
| K : Set E | ruled | plan.md section 7 project-lemma ruling; arbitrary constraint set |
| hK : Convex ℝ K | ruled | plan.md section 7 project-lemma ruling; separation hypothesis |
| hK_closed : IsClosed K | ruled | plan.md section 7 project-lemma ruling; norm-closed constraint |
| u : ℕ → E | ruled | plan.md section 7 project-lemma ruling; sequence |
| hu: every n : ℕ, u n ∈ K | ruled | plan.md section 7 project-lemma ruling; constraint membership |
| x : E | ruled | plan.md section 7 project-lemma ruling; candidate weak limit |
| hweak: every f : StrongDual ℝ E | ruled | plan.md section 7 project-lemma ruling; all continuous linear tests |
| hweak: Tendsto (fun n => f (u n)) atTop (nhds (f x)) | ruled | plan.md section 7 project-lemma ruling; full weak convergence, not selected tests |

## Comparison and adversarial checks

The note has the required project-lemma tag and explicitly says no source prints the result. Therefore there is no unverifiable source attribution. The Statement agrees with `lean/AnalysisBase/FunctionalAnalysis/WeakProduct.lean:99`, and the challenge repeats the same signature. Real normed-space structure, convexity, norm-closedness, membership of every sequence term, and testing against every continuous real linear functional are all present. Completeness, reflexivity, boundedness, finite dimensionality and subsequence extraction are not smuggled into a bundle. There are no project definitions in the signature.

Independent proof under plan.md section 7: K is nonempty because u₀∈K. If x∉K, strict separation of a point from a norm-closed convex set in a real normed space gives a continuous linear functional f and a real a with f(y)≤a<f(x) for every y∈K (changing sign if necessary). Then f(u_n)≤a for all n, while hweak implies f(u_n)→f(x). Closedness of (-∞,a] forces f(x)≤a, a contradiction. Hahn–Banach separation requires no completeness. This also explains why testing only a proper subset of the dual would not suffice; the actual universal quantifier is correct.

There is no constant or witness in the conclusion. The separating f,a may depend on K and x inside the contradiction proof, which does not introduce a claimed uniform dependence. K=E with a constant sequence, or a closed ball with a constant sequence in it, witnesses satisfiability. K=∅ cannot satisfy hu, an appropriate boundary case. `StrongDual` is a continuous dual, not an identification with an L¹ space; no assertion about (L∞)* occurs. The result assumes a weak limit rather than deriving a weakly convergent subsequence from an L¹ bound. It imposes no unsupported vector-target compactness theorem. There is no derivative, integral, division or arbitrary-choice value in the conclusion. Convexity and norm closure are substantive mathematical hypotheses; the target is exactly this closure lemma, not a weakened replacement for a larger source theorem.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 986 notes and 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a fixed-Prop warning. No warning for this statement was printed. No argument-free project Prop occurs in its statement closure. This was a fidelity inspection, not a rebuild or a new proof-check certification. No other system’s comparison was read.
