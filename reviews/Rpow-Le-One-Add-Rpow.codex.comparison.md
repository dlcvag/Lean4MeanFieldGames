# Fidelity comparison: Rpow-Le-One-Add-Rpow

## Premises recorded before opening Lean or the challenge

The note has `sources: []` and explicitly identifies a `project-lemma`. There is no printed theorem or bibliographic locator to reconstruct; `literature/` is absent in this checkout. The informal adaptation attribution is not a verifiable citation. Accordingly this audit uses the project-lemma ruling in plan.md section 7, not a claim of fidelity to an unidentified paper. I read the provenance and prose note to identify this scope, and recorded the following mathematical contract before opening either Lean statement.

For every nonnegative real x and real exponents 0≤a≤b, compare x^a with 1+x^b.

These are the project contract's premises, not premises purportedly extracted from a printed source. The independent justification below supplies the evidence required for a project lemma.

## Binder and hypothesis table

All mathematical premises below belong to the explicitly declared project lemma, rather than an unidentified printed source. Each `ruled` entry uses section 7; the independent proof follows. Implicit Lean arguments are universally quantified.

| Binder or hypothesis | Classification |
|---|---|
| x : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| a : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| b : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hx : 0 ≤ x | ruled (plan.md section 7, project-lemma ruling) |
| ha : 0 ≤ a | ruled (plan.md section 7, project-lemma ruling) |
| hab : a ≤ b | ruled (plan.md section 7, project-lemma ruling) |

## Comparison and independent proof

Compared `vault/AnalysisBase/Lp/Rpow-Le-One-Add-Rpow.md`, `lean/AnalysisBase/Lp/RpowElementary.lean:72` and `Challenges/AnalysisBase/Lp/RpowElementary.lean:25`. The note and challenge state the same mathematical hypotheses and conclusion as the production declaration. No additional mathematical premise is hidden in an implicit argument. The source-to-note comparison is the explicitly disclosed project-lemma case: no printed result is claimed as covered.

Independent proof: for 0≤x≤1 and a≥0, x^a≤1≤1+x^b. For x>1, monotonicity in the exponent and a≤b give x^a≤x^b≤1+x^b. The coefficient and additive constant are both exactly 1, independent of x,a,b.

## Semantic checks

At x=0 and a=0, Lean uses 0^0=1, and the inequality remains valid; when b>0 it is equality 1≤1. At a=b=0 it is 1≤2. This is the usual real-power endpoint convention recorded by the project notation, not a vanishing fallback that makes the result vacuous. x=1,a=0,b=1 witnesses all hypotheses. The condition b≥0 follows from ha and hab. The Fidelity warning about negative a is justified, for example x=1/4,a=−1,b=0 gives 4>2. No generalization to negative bases is claimed. There are no project-defined bundles or choice-dependent values. Infinite exponents are outside the scalar real-power operation.


## Mechanical checks and scope

`mfg.py coherence` completed with exit status 1 (28 project problems). For this note it reports that task `REAL-RPOW-ELEMENTARY-INEQUALITIES` points to an empty note field and names a different challenge. It also reports a stale `docs/ledger.csv`. It warns that this note is proved but its task remains claimed; that is workflow state, not an extra hypothesis. No zero-argument `Prop` warning was emitted for this statement. The overall warning about 369 upstream declarations without notes is a documentation backlog, not evidence of a hidden assumption in these signatures. I inspected the relevant definitions and explicit assumptions; no fixed unproved proposition is assumed. I did not change records or run a build, audit, approval, or review-recording command.

The known traps concerning compact support inside domains, L-infinity duality, and L1 weak compactness are absent. Vector-valued quantities, where present, are explicitly finite real vectors with the norm identified above; no unexpressed target-space regularity is needed. These are readable elementary estimates with an identified use in the note, not substitutes for an advertised PDE theorem. No other auditor's comparison was read.

Verdict: PASS — the stated project lemma is mathematically faithful to its prose contract, with the integration issues and provenance limit recorded above.

Form validation: `mfg.py audit-form` is run on this comparison with the other eleven requested comparisons.
