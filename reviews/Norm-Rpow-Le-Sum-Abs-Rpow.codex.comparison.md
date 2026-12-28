# Fidelity comparison: Norm-Rpow-Le-Sum-Abs-Rpow

## Premises recorded before opening Lean or the challenge

The note has `sources: []` and explicitly identifies a `project-lemma`. There is no printed theorem or bibliographic locator to reconstruct; `literature/` is absent in this checkout. The informal adaptation attribution is not a verifiable citation. Accordingly this audit uses the project-lemma ruling in plan.md section 7, not a claim of fidelity to an unidentified paper. I read the provenance and prose note to identify this scope, and recorded the following mathematical contract before opening either Lean statement.

For every natural dimension d, every Euclidean real vector p in dimension d and every real r>0, bound its norm to power r by (sqrt d)^r times the sum of coordinate powers. Include the empty dimension.

These are the project contract's premises, not premises purportedly extracted from a printed source. The independent justification below supplies the evidence required for a project lemma.

## Binder and hypothesis table

All mathematical premises below belong to the explicitly declared project lemma, rather than an unidentified printed source. Each `ruled` entry uses section 7; the independent proof follows. Implicit Lean arguments are universally quantified.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | ruled (plan.md section 7, project-lemma ruling) |
| p : EuclideanSpace ℝ (Fin d) | ruled (plan.md section 7, project-lemma ruling) |
| r : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hr : 0 < r | ruled (plan.md section 7, project-lemma ruling) |
| i : Fin d in the coordinate sum | ruled (plan.md section 7, project-lemma ruling) |

## Comparison and independent proof

Compared `vault/AnalysisBase/Lp/Norm-Rpow-Le-Sum-Abs-Rpow.md`, `lean/AnalysisBase/Lp/RpowElementary.lean:98` and `Challenges/AnalysisBase/Lp/RpowElementary.lean:35`. The note and challenge state the same mathematical hypotheses and conclusion as the production declaration. No additional mathematical premise is hidden in an implicit argument. The source-to-note comparison is the explicitly disclosed project-lemma case: no printed result is claimed as covered.

Independent proof: if d=0, both sides are zero since r>0. Otherwise let m=max_i |p_i|. The Euclidean norm is at most sqrt(d)m. Raise this to r>0 and use m^r≤∑|p_i|^r. The resulting constant (sqrt d)^r depends only on d and r, never on p.

## Semantic checks

The note explicitly distinguishes the Euclidean norm from the finite-function supremum norm; the Lean carrier implements the claimed one. The sum runs once over every coordinate (Fin d uses indices 0,…,d−1, an irrelevant relabeling of 1,…,d). At p=0 the estimate is 0≤0; d=1,r=2,p=(1) gives equality. Natural d is nonnegative, so sqrt d is genuine. All powers have nonnegative bases and positive exponent, and there are no division, derivative or integral fallbacks. r=0 cannot be included uniformly over all d: at d=0 its left side would be 0^0=1 and the empty-sum right side 0. Thus strict positivity is a genuine endpoint condition, not an arbitrary restriction. An infinite exponent is not an input to this scalar real-power estimate. There is no project-defined structure in the statement, and no arbitrary representative or choice.


## Mechanical checks and scope

`mfg.py coherence` completed with exit status 1 (28 project problems). For this note it reports that task `REAL-RPOW-ELEMENTARY-INEQUALITIES` points to an empty note field and names a different challenge. It also reports a stale `docs/ledger.csv`. It warns that this note is proved but its task remains claimed; that is workflow state, not an extra hypothesis. No zero-argument `Prop` warning was emitted for this statement. The overall warning about 369 upstream declarations without notes is a documentation backlog, not evidence of a hidden assumption in these signatures. I inspected the relevant definitions and explicit assumptions; no fixed unproved proposition is assumed. I did not change records or run a build, audit, approval, or review-recording command.

The known traps concerning compact support inside domains, L-infinity duality, and L1 weak compactness are absent. Vector-valued quantities, where present, are explicitly finite real vectors with the norm identified above; no unexpressed target-space regularity is needed. These are readable elementary estimates with an identified use in the note, not substitutes for an advertised PDE theorem. No other auditor's comparison was read.

Verdict: PASS — the stated project lemma is mathematically faithful to its prose contract, with the integration issues and provenance limit recorded above.

Form validation: `mfg.py audit-form` is run on this comparison with the other eleven requested comparisons.
