# Fidelity comparison: Add-Add-Rpow-Le-Three-Rpow-Mul

## Premises recorded before opening Lean or the challenge

The note has `sources: []` and explicitly identifies a `project-lemma`. There is no printed theorem or bibliographic locator to reconstruct; `literature/` is absent in this checkout. The informal adaptation attribution is not a verifiable citation. Accordingly this audit uses the project-lemma ruling in plan.md section 7, not a claim of fidelity to an unidentified paper. I read the provenance and prose note to identify this scope, and recorded the following mathematical contract before opening either Lean statement.

Universally quantify nonnegative real x,y,z and s. Compare (x+y+z)^s with 3^s times the sum of the three powers.

These are the project contract's premises, not premises purportedly extracted from a printed source. The independent justification below supplies the evidence required for a project lemma.

## Binder and hypothesis table

All mathematical premises below belong to the explicitly declared project lemma, rather than an unidentified printed source. Each `ruled` entry uses section 7; the independent proof follows. Implicit Lean arguments are universally quantified.

| Binder or hypothesis | Classification |
|---|---|
| x : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| y : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| z : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| s : ℝ | ruled (plan.md section 7, project-lemma ruling) |
| hx : 0 ≤ x | ruled (plan.md section 7, project-lemma ruling) |
| hy : 0 ≤ y | ruled (plan.md section 7, project-lemma ruling) |
| hz : 0 ≤ z | ruled (plan.md section 7, project-lemma ruling) |
| hs : 0 ≤ s | ruled (plan.md section 7, project-lemma ruling) |

## Comparison and independent proof

Compared `vault/AnalysisBase/Lp/Add-Add-Rpow-Le-Three-Rpow-Mul.md`, `lean/AnalysisBase/Lp/RpowElementary.lean:50` and `Challenges/AnalysisBase/Lp/RpowElementary.lean:20`. The note and challenge state the same mathematical hypotheses and conclusion as the production declaration. No additional mathematical premise is hidden in an implicit argument. The source-to-note comparison is the explicitly disclosed project-lemma case: no printed result is claimed as covered.

Independent proof: put m equal to the maximum of the 3 nonnegative summands. Their sum is at most 3m. For s≥0 monotonicity of real powers gives (sum)^s≤3^s m^s, and m is one of the summands, so m^s≤sum of powers. All other powers are nonnegative. The advertised constant is exactly 3^s, depending only on s and the fixed number of terms, never on the summands. Nonsharpness is disclosed and does not weaken a claim to a sharp source theorem.

## Semantic checks

The endpoint s=0 is included, with Lean/Notation real-power convention 0^0=1: the inequality is 1≤3, even when every summand vanishes. For s>0 and all summands zero, both sides are zero. Positive summands with s=1 give nontrivial witnesses. All bases are nonnegative; no negative-base real-power convention is used. There is no project-defined bundle or arbitrary choice. These are scalar real-power estimates, not Lp norm theorems with a missing infinity endpoint: infinity is not a real exponent and the displayed expression has no finite scalar-power value there.


## Mechanical checks and scope

`mfg.py coherence` completed with exit status 1 (28 project problems). For this note it reports that task `REAL-RPOW-ELEMENTARY-INEQUALITIES` points to an empty note field and names a different challenge. It also reports a stale `docs/ledger.csv`. It warns that this note is proved but its task remains claimed; that is workflow state, not an extra hypothesis. No zero-argument `Prop` warning was emitted for this statement. The overall warning about 369 upstream declarations without notes is a documentation backlog, not evidence of a hidden assumption in these signatures. I inspected the relevant definitions and explicit assumptions; no fixed unproved proposition is assumed. I did not change records or run a build, audit, approval, or review-recording command.

The known traps concerning compact support inside domains, L-infinity duality, and L1 weak compactness are absent. Vector-valued quantities, where present, are explicitly finite real vectors with the norm identified above; no unexpressed target-space regularity is needed. These are readable elementary estimates with an identified use in the note, not substitutes for an advertised PDE theorem. No other auditor's comparison was read.

Verdict: PASS — the stated project lemma is mathematically faithful to its prose contract, with the integration issues and provenance limit recorded above.

Form validation: `mfg.py audit-form` is run on this comparison with the other eleven requested comparisons.
