# Fidelity comparison: Uniformly-Convex-Quotient

Auditor: codex. Date: 2026-11-23.

## Source reconstruction, recorded before opening the note body or Lean

Source: Brezis (2011), §11.2, Proposition 11.12, p. 355, in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` has year 2011. For every real uniformly convex Banach space E and every closed linear subspace M⊂E, the quotient E/M with its canonical quotient norm is uniformly convex. Expanded quantification: for each ε>0 a δ>0 works simultaneously for all quotient vectors u,v of norm ≤1 separated by at least ε (equivalently the source's strict-separation convention), giving ‖(u+v)/2‖≤1−δ. δ may depend on ε and E's uniform-convexity modulus, not u,v. The source uses reflexivity to pick minimum-norm representatives. Its proof line prints x−m2 in the second bound where y−m2 is needed; the theorem statement itself is unambiguous. Completeness belongs to the printed assumptions; a normed-space generalization would need its own justification.

These source premises were recorded before examining the note body, production declaration, or challenge. The citation-bearing front matter was inspected to locate the source.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | No mathematical restriction. |
| `{E : Type u_1}` | source | Arbitrary source space. |
| `[NormedAddCommGroup E]` | ruled | Completeness is removed under `plan.md` section 14; independent justification below. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention and norm compatibility. |
| `[UniformConvexSpace E]` | source | Source's uniform convexity assumption. |
| `(M : Submodule ℝ E)` | source | Arbitrary linear subspace. |
| `(hM : IsClosed (M : Set E))` | source | Source's closedness assumption. |
| `ε : ℝ` in the hypothesis definition | standing | Universal separation parameter for E. |
| `0 < ε` in the hypothesis definition | standing | Positive separation premise for E. |
| `δ : ℝ`, existential after ε in the hypothesis definition | standing | Modulus for E, uniform in vectors. |
| `0 < δ` in the hypothesis definition | standing | Positivity of the modulus for E. |
| `ε : ℝ` in the conclusion definition | standing | Universal separation parameter for E/M. |
| `0 < ε` in the conclusion definition | standing | Positive separation premise for E/M. |
| `δ : ℝ`, existential after ε in the conclusion definition | standing | Modulus for E/M, uniform in quotient vectors. |
| `0 < δ` in the conclusion definition | standing | Positivity of the modulus for E/M. |
| `x : E` in the hypothesis definition | standing | First vector. |
| `‖x‖=1` in the hypothesis definition | standing | Unit-sphere premise, equivalent to the standard closed-ball version. |
| `y : E` in the hypothesis definition | standing | Second vector. |
| `‖y‖=1` in the hypothesis definition | standing | Unit-sphere premise, equivalent to the standard closed-ball version. |
| `ε ≤ ‖x−y‖` in the hypothesis definition | standing | Uniform positive separation. |
| `x : E ⧸ M` in the conclusion definition | standing | First vector. |
| `‖x‖=1` in the conclusion definition | standing | Unit-sphere premise, equivalent to the standard closed-ball version. |
| `y : E ⧸ M` in the conclusion definition | standing | Second vector. |
| `‖y‖=1` in the conclusion definition | standing | Unit-sphere premise, equivalent to the standard closed-ball version. |
| `ε ≤ ‖x−y‖` in the conclusion definition | standing | Uniform quotient separation. |

There are no project-defined structures or bundles. Mathlib's `UniformConvexSpace.uniform_convex` field is expanded above: ∀ε>0 ∃δ>0 ∀ unit x,y separated by ε, ‖x+y‖≤2−δ. The sphere and closed-ball formulations are equivalent over real normed spaces, as also supplied by Mathlib's `exists_forall_closed_ball_dist_add_le_two_sub`.

## Source, note and formal statement

The note expressly states a uniformly convex real normed space and explains removal of completeness through near-minimizers. The production declaration at `lean/AnalysisBase/FunctionalAnalysis/Quotients.lean:251` and challenge at `Challenges/AnalysisBase/FunctionalAnalysis/Quotients.lean:56` agree exactly. There is no concealed completeness, finite-dimensionality or attainment assumption. Closedness of M ensures the usual quotient norm is definite; the ambient generic Mathlib seminormed quotient instance computes that same norm, rather than choosing a different one.

Independent proof of the generalized result under `plan.md` section 14: fix ε>0. For the closed unit ball of E choose δ>0 such that separation at least ε/2 gives ‖a+b‖≤2−δ; decrease δ to at most 1. Pick η>0 with η≤1 and 2η≤δ/2. For quotient vectors q,r of norm ≤1 choose representatives a,b with norms <1+η. Their distance is at least ‖q−r‖≥ε. After dividing by 1+η, their norms are ≤1 and separation is at least ε/2. Thus ‖q+r‖≤‖a+b‖≤(1+η)(2−δ)≤2−δ/2. The midpoint bound follows with modulus δ/4. No minimizing representative, reflexivity or completeness was used. This generalization serves the registered source result and the quotient constructions authorized by section 14.

The quotient norm is the infimum of norms over a nonempty coset, bounded below by zero, and is independent of representatives. Consequently its value is not an empty-infimum default. Uniform convexity is a genuine quantified property of this norm, not an argument-free local proposition. The resulting δ may be chosen using only ε and a modulus for E; it is uniform over quotient vectors and can even be independent of M. Both source and note require this order of quantifiers, and the Lean typeclass field enforces it. There is no arbitrary representative selection in the conclusion.

Nonvacuity: E=ℝ² with Euclidean norm and a coordinate-axis M gives a nonzero uniformly convex quotient. M=0 recovers E; M=E gives the zero space, correctly uniformly convex. For ε beyond the possible diameter there are no separated unit vectors, a legitimate part of the definition rather than a vacuity of the theorem. No junk integral or derivative occurs; divisions in the proof sketch are by positive constants. None of the compact-support, L∞ dual, vector-target or L¹ weak-subsequence traps arises. The target proves the full uniform-convexity conclusion, not merely strict convexity.

Source-proof erratum observed: printed p.355 in Proposition 11.12's proof says `‖x−m₂‖≤1` in the second representative bound; it needs `‖y−m₂‖≤1`, as shown by the immediately following midpoint. This does not alter the theorem statement. This audit uses the evident y reading only when describing the source proof, and its independent argument above avoids the typo entirely. No registry entry was edited because the user authorizes changes only to comparisons.

## Mechanical checks and verdict

The read-only `python3 tools/mfg.py coherence` run for this audit emitted no warning for this statement and no argument-free `Prop` warning in its closure. The overall command exited 1 because the built book edition is out of date; its open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not this theorem. The global upstream-declarations-without-notes count is informational. No build or audit-recording command was run, and this comparison does not claim a new kernel check. Source and challenge signatures were inspected directly.

Verdict: PASS

The note and formal target agree with the cited result in their explicitly stated setting; all hypotheses are accounted for above, and the stated restriction or generalization, where applicable, is justified under the project rules. No counterexample to the audited statement or mismatch was found.
