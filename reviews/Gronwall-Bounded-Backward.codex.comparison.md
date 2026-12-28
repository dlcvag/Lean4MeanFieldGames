# Fidelity comparison: Gronwall-Bounded-Backward

## Premises recorded before opening Lean or the challenge

The note has `sources: []` and explicitly identifies a `project-lemma`. There is no printed theorem or bibliographic locator to reconstruct; `literature/` is absent in this checkout. The informal adaptation attribution is not a verifiable citation. Accordingly this audit uses the project-lemma ruling in plan.md section 7, not a claim of fidelity to an unidentified paper. I read the provenance and prose note to identify this scope, and recorded the following mathematical contract before opening either Lean statement.

For every real T,C0,K,M with C0,K≥0 and real function phi integrable for Lebesgue measure on (0,T], assume phi≤M on [0,T] and phi(t)≤C0+K integral_(t,T] phi for every t in [0,T]. Conclude phi(t)≤C0 exp(K(T-t)) for every such t. No sign assumption on phi, M, or T is needed.

These are the project contract's premises, not premises purportedly extracted from a printed source. The independent justification below supplies the evidence required for a project lemma.

## Binder and hypothesis table

All mathematical premises below belong to the explicitly declared project lemma, rather than an unidentified printed source. Each `ruled` entry uses section 7; the independent proof follows. Implicit Lean arguments are universally quantified.

| Binder or hypothesis | Classification |
|---|---|
| T : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| C₀ : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| K : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| M : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| φ : ℝ → ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hC₀ : 0 ≤ C₀ | ruled (plan.md section 7, project-lemma ruling) |
| hK : 0 ≤ K | ruled (plan.md section 7, project-lemma ruling) |
| hφ_int : IntegrableOn φ (Ioc 0 T) | ruled (plan.md section 7, project-lemma ruling) |
| hφ_le_M : ∀ t ∈ [0,T], φ(t) ≤ M | ruled (plan.md section 7, project-lemma ruling) |
| t : ℝ quantified inside hφ_le_M | ruled (plan.md section 7, project-lemma ruling) |
| t ∈ [0,T] inside hφ_le_M | ruled (plan.md section 7, project-lemma ruling) |
| hφ_rec : ∀ t ∈ [0,T], φ(t) ≤ C₀ + K integral_(t,T] φ | ruled (plan.md section 7, project-lemma ruling) |
| t : ℝ quantified inside hφ_rec | ruled (plan.md section 7, project-lemma ruling) |
| t ∈ [0,T] inside hφ_rec | ruled (plan.md section 7, project-lemma ruling) |
| t : ℝ in conclusion | ruled (plan.md section 7, project-lemma ruling) |
| t ∈ [0,T] in conclusion | ruled (plan.md section 7, project-lemma ruling) |

## Comparison and independent proof

Compared `vault/AnalysisBase/TimeSpaces/Gronwall-Bounded-Backward.md`, `lean/AnalysisBase/TimeSpaces/BoundedGronwall.lean:133` and `Challenges/AnalysisBase/TimeSpaces/BoundedGronwall.lean:30`. The note and challenge state the same mathematical hypotheses and conclusion as the production declaration. No additional mathematical premise is hidden in an implicit argument. The source-to-note comparison is the explicitly disclosed project-lemma case: no printed result is claimed as covered.

Independent proof of the forward estimate: for t∈[0,T], iterate the inequality N times, starting at φ≤M, to obtain φ(t)≤C₀∑_{k<N}(Kt)^k/k!+M(Kt)^N/N!. Every integration occurs on a subinterval where φ is integrable; multiplication by K preserves order. The polynomial majorants are integrable. The partial sums tend to exp(Kt) and the factorial remainder tends to zero even for negative M. Taking the limit proves the bound without assuming φ≥0. For the backward estimate set ψ(u)=φ(T−u). Reflection preserves Lebesgue measure and integrability. The reflected interval [T−u,T) differs from (T−u,T] by two null singletons, so the given recurrence becomes the forward one for ψ. Applying the established argument at u=T−t gives exactly exp(K(T−t)). The bound depends only on C₀,K and the elapsed time; M is an arbitrary finite upper bound used to control the remainder and disappears. There is no implicit existential constant.

## Semantic checks

The hypothesis and conclusion are pointwise on the closed interval, not merely almost everywhere. IntegrableOn uses restricted real Lebesgue measure. For every queried t, the integration interval is contained in (0,T], so the set integral cannot use its nonintegrable zero fallback. Values at endpoints do not affect integrals but remain constrained by the pointwise recurrence. T<0 makes the queried interval empty, a harmless included degenerate case rather than universal vacuity. At T=0 the integral is zero and the recurrence directly gives φ(0)≤C₀. Nonvacuity: T=1,φ=0,C₀=0,K=1,M=0 works. A sharp positive example is φ(t)=C₀ exp(Kt) for the forward form and φ(t)=C₀ exp(K(T−t)) for the backward form on [0,T], with M=C₀ exp(KT) when T≥0. There is no project-defined bundle, representative or arbitrary choice. No continuity, lower bound on φ or positivity of M has slipped into the target. The phrase bounded in the title means bounded above as explicitly stated, not an unmentioned absolute bound.

The Fidelity section mentions a stronger nonnegativity assumption in an unspecified adaptation source. That historical assertion cannot be verified without a citation; the proof above independently justifies dropping it for this project lemma.

## Mechanical checks and scope

`mfg.py coherence` completed with exit status 1 (28 project problems). For this note it reports that task `GRONWALL-BOUNDED-FORWARD-BACKWARD` points to an empty note field and names a different challenge. It also reports a stale `docs/ledger.csv`. It warns that this note is proved but its task remains claimed; that is workflow state, not an extra hypothesis. No zero-argument `Prop` warning was emitted for this statement. The overall warning about 369 upstream declarations without notes is a documentation backlog, not evidence of a hidden assumption in these signatures. I inspected the relevant definitions and explicit assumptions; no fixed unproved proposition is assumed. I did not change records or run a build, audit, approval, or review-recording command.

The known traps concerning compact support inside domains, L-infinity duality, and L1 weak compactness are absent. Vector-valued quantities, where present, are explicitly finite real vectors with the norm identified above; no unexpressed target-space regularity is needed. These are readable elementary estimates with an identified use in the note, not substitutes for an advertised PDE theorem. No other auditor's comparison was read.

Verdict: PASS — the stated project lemma is mathematically faithful to its prose contract, with the integration issues and provenance limit recorded above.

Form validation: `mfg.py audit-form` is run on this comparison with the other eleven requested comparisons.
