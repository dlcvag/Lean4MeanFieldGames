# Fidelity comparison: Ehrling-Lemma-Compact-Operator

Auditor: codex. 2026-12-04.

Source reconstruction (before target Lean/challenge)

No printed source is claimed: sources is empty and this is a project lemma. The mathematical premises to test independently are real normed spaces X,Y,Z, a compact bounded linear T:X→Y, an injective continuous linear J:Y→Z, and arbitrary ε>0. The claim must choose C≥0 before quantifying over all x; C may depend on T,J,ε and the normed spaces. Completeness is not needed because compactness supplies a limit in Y itself.

Verdict: PASS

The Statement and production/challenge signatures coincide. This is correctly tagged as a project lemma with no printed-source claim. Its normed-space generality is expressly permitted by plan.md §14 and does not require completeness.

Independent proof: if the estimate fails for some ε>0, for each integer k≥1 choose x_k with ‖Tx_k‖>ε‖x_k‖+k‖JTx_k‖. Then x_k≠0. Normalize y_k=x_k/‖x_k‖; now ‖y_k‖=1, ‖Ty_k‖>ε and ‖JTy_k‖≤‖T‖/k→0. Compactness of T puts Ty_k in a compact subset of Y; take a convergent subsequence with limit y∈Y. Continuity of J gives Jy=0; injectivity gives y=0. But convergence and ‖Ty_k‖>ε imply ‖y‖≥ε, contradiction. This uses compactness in Y, not just total boundedness in a possibly incomplete space. A negative candidate coefficient can be replaced by a nonnegative one.

Dependencies of witnesses: C may depend on X,Y,Z and their norms, T,J,ε; it is chosen before the universal x. The theorem does not claim a coefficient independent of J or ε. There is no inverse bound on J smuggled into its type: it is only injective and continuous. This is the desired operator Ehrling estimate, not a fixed-vector bound.

Definitions and vacuity: IsCompactOperator is Mathlib's actual compactness predicate for the image of a zero neighborhood, not a project bundle that assumes Ehrling's conclusion. No project-defined structure occurs in this statement. ContinuousLinearMap includes linearity and continuity, and NormedAddCommGroup is separated, so Jy=0 genuinely implies y=0. X=Y=Z=ℝ, T=J=id is a nonzero example (C=1 works); T=0 is also a legitimate degenerate case. The proof's normalization divides only by nonzero norms. No integral, derivative, finrank, conditional completeness, L∞ duality, or L¹ weak compactness trap occurs. Readability and the Sobolev embedding use described in the note justify the abstraction.

Binder inventory. Rows for definitions describe their universally or existentially quantified contents, as well as the outer theorem binders. Shared rows apply to each named declaration in this note where present.

| Binder or hypothesis | Classification | Ruling or explanation |
|---|---|---|
| X : Type u₁ | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| Y : Type u₂ | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| Z : Type u₃ | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| NormedAddCommGroup X | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| NormedSpace ℝ X | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| NormedAddCommGroup Y | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| NormedSpace ℝ Y | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| NormedAddCommGroup Z | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| NormedSpace ℝ Z | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| T : X →L[ℝ] Y | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| hT : IsCompactOperator T | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| J : Y →L[ℝ] Z | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| hJ : Function.Injective J | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| ε : ℝ | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| hε : 0 < ε | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| existential C : ℝ | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| 0 ≤ C | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| universal x : X | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| universe levels u₁,u₂,u₃ | typing | — |
| ContinuousLinearMap T: map, additivity, homogeneity, continuity | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| ContinuousLinearMap J: map, additivity, homogeneity, continuity | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |



Mechanical warnings and verification limits. `python3 tools/mfg.py coherence` was attempted without --write; it stopped at PermissionError for ~/WorkLocal/lean4mfg/memory.lock before producing warnings. I streamed the existing .lake/build/lean4mfg/production.json (dated December 3) and inspected all 17 requested declaration records and their local_closure entries: no non-theorem entry has prop=true. This is cached-export evidence, not a fresh coherence pass. Direct source inspection of the definitions agrees: IsBoundaryTrace, HasLipschitzBoundary, Fits and BoundaryLEOn all take arguments; none hides an assumed fixed theorem. No rebuild or fingerprint update was performed.

