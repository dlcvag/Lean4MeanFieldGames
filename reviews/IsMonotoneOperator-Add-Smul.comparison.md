# Fidelity comparison: IsMonotoneOperator-Add-Smul

Auditor: codex. Date: 2026-11-24.

## Premises reconstructed before reading the note body or Lean

The citation metadata has `sources: []`: no printed source is identified to reconstruct. Independent mathematical claim to test: for every real inner-product space H, every two single-valued monotone maps A,B : H → H, and every real ε ≥ 0, the pointwise map A + ε B is monotone. Monotonicity means that for every pair x,y the inner product of the increment of the operator with x−y is nonnegative. There is no existential witness or uniformity issue. The proof should expand the inner product into the sum of two nonnegative terms. This is a prospective project lemma, not a claim I can attribute to a printed source; section 7's disclosure requirements remain to be checked.

## Comparison after the source-first record

Verdict: FAIL

The theorem is mathematically correct and matches its note and independent challenge. The failure is the section 7 registration requirement for project lemmas: `sources: []` and the Fidelity disclosure of no single source are accompanied only by tags `analysis` and `monotone-operators`, with no required `project-lemma` tag (owner's decision of 22 November 2026). The actual tag list is the concrete counterexample to that compliance requirement. This is not a false Lean claim; a mathematical counterexample would contradict the elementary proof below, and none is asserted.

### Binder and hypothesis inventory

The pre-Lean mathematical reconstruction used the familiar Hilbert-space formulation. The note actually uses the more general dual-pairing formulation on a real normed space. Its independent proof below works there, so this is not an excess assumption or an unjustified mathematical generalization. The project-lemma decision and plan.md section 14 authorize this useful functional-analytic setting; they do not waive the tag requirement.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| Universe level `u_1` | typing | Universe bookkeeping. |
| `X : Type u_1` | ruled | Arbitrary real normed space carrier; plan.md section 14 and section 7 project-lemma decision. |
| `[NormedAddCommGroup X]` | ruled | Normed additive structure used to form the continuous dual; plan.md section 14. |
| `[NormedSpace ℝ X]` | ruled | Real scalar structure, as allowed by plan.md section 14. |
| `K : Set X` | ruled | Any subset, with no convexity or closure requirement; section 7 project-lemma decision. |
| `A : X → StrongDual ℝ X` | ruled | A single-valued dual-valued operator; section 7 decision and plan.md section 14. |
| `B : X → StrongDual ℝ X` | ruled | A second such operator; section 7 decision and plan.md section 14. |
| `hA : IsMonotoneOperator K A` | ruled | The first explicit premise of the project lemma; section 7 decision. |
| `hB : IsMonotoneOperator K B` | ruled | The second explicit premise; section 7 decision. |
| `c : ℝ` | ruled | Universal scalar parameter; section 7 project-lemma decision. |
| `hc : 0 ≤ c` | ruled | Nonnegative scalar hypothesis including zero; section 7 decision. |
| `v₁ : X` in hA | ruled | First universally tested point; plan.md section 7 project-lemma decision. |
| `v₁ ∈ K` in hA | ruled | First point lies in K; plan.md section 7 project-lemma decision. |
| `v₂ : X` in hA | ruled | Second universally tested point; plan.md section 7 project-lemma decision. |
| `v₂ ∈ K` in hA | ruled | Second point lies in K; plan.md section 7 project-lemma decision. |
| `v₁ : X` in hB | ruled | First universally tested point; plan.md section 7 project-lemma decision. |
| `v₁ ∈ K` in hB | ruled | First point lies in K; plan.md section 7 project-lemma decision. |
| `v₂ : X` in hB | ruled | Second universally tested point; plan.md section 7 project-lemma decision. |
| `v₂ ∈ K` in hB | ruled | Second point lies in K; plan.md section 7 project-lemma decision. |
| `v₁ : X` in the conclusion | ruled | First universally tested point; plan.md section 7 project-lemma decision. |
| `v₁ ∈ K` in the conclusion | ruled | First point lies in K; plan.md section 7 project-lemma decision. |
| `v₂ : X` in the conclusion | ruled | Second universally tested point; plan.md section 7 project-lemma decision. |
| `v₂ ∈ K` in the conclusion | ruled | Second point lies in K; plan.md section 7 project-lemma decision. |

`IsMonotoneOperator` is an unfolded predicate, not a bundle with omitted fields. No other project-defined bundle occurs. `StrongDual` is the upstream continuous real dual; individual functionals are linear and continuous, but the operator A itself is not assumed linear or continuous.

### Source against note; note against Lean

No source is cited, and the Fidelity paragraph discloses that fact. As a project lemma it has the stated application to regularization. The missing project-lemma tag prevents a complete section 7 pass; no mathematical source attribution is invented. The statement, theorem in `lean/AnalysisBase/Monotone/VanishingRegularization.lean`, and target in `Challenges/AnalysisBase/Monotone/VanishingRegularization.lean` all quantify over exactly the same real normed space, K, A, B and c. There is no completeness, nonempty-domain, maximal-monotonicity, coercivity or hemicontinuity hypothesis hidden in this target.

### Independent proof and definition checks

For v₁,v₂ ∈ K, put w=v₁−v₂. By linearity of evaluation in the continuous dual,

    ((A+cB)(v₁)−(A+cB)(v₂))(w)
      = (A(v₁)−A(v₂))(w) + c (B(v₁)−B(v₂))(w) ≥ 0.

The two pairings are nonnegative by hA and hB; the product preserves sign by hc. This establishes the normed-space statement directly, without identifying X with its dual or needing Hilbert geometry. It also shows that no geometric assumption on K is needed. The Lean proof performs exactly this expansion.

For `IsMonotoneOperator` in `Spec/Monotone/Basic.lean`: **body PASS** (the inequality is the standard dual-pairing definition with the correct sign); **carrier PASS** (total maps X→X′ with the condition restricted to K); **representative independence PASS/not applicable** (no quotient representatives); **characterization PASS** (it states the full two-point condition, not a one-sided consequence); **arbitrary-choice independence PASS** (no `Classical.choose` or fallback value). Values of A or B outside K never enter this predicate. These checks are local semantic checks for this theorem's vocabulary.

### Vacuity, dependencies, traps, and mechanical checks

A=B=0 satisfies both hypotheses on every K; for a nontrivial instance take X=ℝ, K=ℝ, and the identity pairing A(v)(w)=vw, whose increment pairing is (v₁−v₂)². Thus the premises are satisfiable in a nonempty domain. K=∅ gives a legitimate degenerate case, not hidden universal vacuity. The endpoint c=0 is included; a negative c would indeed fail in general, e.g. A=0 and B the identity, so the sign premise is meaningful. The conclusion is a universal inequality and chooses no constants or witnesses. No integrals, derivatives, divisions, support assertions, L∞ dual identifications, vector-target compactness claims, or L1 weak-subsequence claims arise. This is explicitly an elementary regularization lemma, not a substitute for a vanishing-regularization existence theorem.

Read-only `python3 tools/mfg.py coherence` produced no warning for this declaration or its predicate and no zero-argument Prop warning. Its two failures were stale generated book editions; the three task warnings were unrelated. No build or fresh kernel check was performed. No other system's comparison was read.
