# Independent fidelity comparison: Norm-As-Maximum-Over-Dual-Ball

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source reconstruction written before reading the note or Lean

I first read plan.md sections 7 and 14 and the source, without opening the audited notes, their Lean or challenges, or any existing comparison. This file replaces any older comparison; its earlier contents were not read. Source: literature/books/foundations/Brezis2011.pdf, printed p. 4 (PDF p. 19), Corollary 1.4 equation (6); preceding conventions on printed p. 3 (PDF p. 18), and printed p. viii (PDF p. 9), Brief user's guide item 4. I inspected all these rendered pages and the text extraction.

The scalar field is real by the preface. E is any real normed vector space, without a completeness, nonzero, finite-dimensional or reflexivity assumption. E* consists of all continuous real linear functionals with operator norm as defined in equation (5). For every x in E, including zero, the supremum of |f(x)| over f in E* with ‖f‖ <= 1 is ‖x‖ and is attained. Thus the value set {|f(x)| : f in E*, ‖f‖ <= 1} has greatest element ‖x‖. The maximizing functional depends on E and x, and need not be unique. The source proof divides the Corollary 1.3 witness by ‖x‖ only after treating x = 0 separately; at zero choose f = 0. The maximum concerns the dual unit ball with x fixed, not attainment of the operator norm of each fixed functional over the primal ball. Remark 3 expressly distinguishes these statements.

This is the complete source target to compare against, before seeing project hypotheses.

## Project material inspected after the reconstruction

I read vault/AnalysisBase/FunctionalAnalysis/Norm-As-Maximum-Over-Dual-Ball.md, the target in lean/AnalysisBase/FunctionalAnalysis/HahnBanachBasics.lean, and the independent challenge Challenges/AnalysisBase/FunctionalAnalysis/HahnBanachBasics.lean. The statement is attributed to antigravity, a different model family. I inspected docs/SPEC_CHANGES.md and found no applicable change or ruling. I did not read another audit comparison or a seeded-audit fixture.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
| --- | --- |
| Universe level of E | typing |
| E : Type*, the arbitrary normed-space carrier on source p. 3 | standing |
| [NormedAddCommGroup E], the genuine norm and additive group | standing |
| [NormedSpace R E], real scalar structure and norm compatibility, preface p. viii item 4 | standing |
| x : E, universally quantified, Corollary 1.4 | source |
| f : StrongDual R E in the image map f -> abs(f(x)), equation (6) | source |
| f : StrongDual R E in the defining predicate for the dual unit ball, equation (6) | source |
| Ball predicate ‖f‖ <= 1, including its boundary | source |
| Greatest-element membership: existence of an admissible functional attaining ‖x‖ | source |
| Greatest-element upper bound: every admissible abs(f(x)) <= ‖x‖ | source |

No project-defined structure, bundle or predicate occurs in the target statement's dependency closure. The standard StrongDual fields are described below; there is no hidden project field to classify. No assumption of nonzero x or nontrivial E, completeness, reflexivity or finite dimension is present.

## Source, note and Lean comparison

The note expresses precisely the full maximum statement in equation (6), including both the upper bound and attainment. The production declaration and challenge match. IsGreatest of the image of the closed dual unit ball means that ‖x‖ belongs to this image and bounds it above. In the real order this entails both the supremum identity and the attained maximum printed by Brezis. Conversely the printed attained maximum gives exactly this IsGreatest assertion. Replacing a supremum formula by this order predicate loses no conclusion and avoids using a conditional supremum on an inappropriate set.

The absolute value is on f(x), not on the norm of the functional or the vector. The norm bound is <= 1, not < 1 or = 1, so the boundary and the zero-space case are intact. Real scalars and arbitrary normed E are the source's setting, also the setting allowed by plan.md section 14; neither a generalization nor a restricted-case ruling is required.

The maximizing witness may depend on E and x and is existential, without uniqueness or a global chosen selection. It is a maximum over the dual ball for one fixed x. The note correctly distinguishes this from the generally false claim that every fixed f attains its operator norm on the primal ball. It does not identify a general Banach dual, in particular (L-infinity)*, with an L1 space.

## Definitions and Mathlib-restatement claim

Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean defines StrongDual R E as E ->L[R] R, a linear map together with continuity. The carrier, evaluation and equality are those of continuous functionals, with no representative choice or quotient ambiguity. Mathlib/Analysis/Normed/Operator/Basic.lean equips these maps with the usual operator norm. Its sInf definition ranges over nonnegative uniform bounds, a nonempty set bounded below by zero (bounds_nonempty and bounds_bddBelow), and isLeast_opNorm proves it is the actual least bound. Thus the dual norm does not introduce an accidental zero fallback.

I inspected exists_dual_vector'' in Mathlib/Analysis/Normed/Module/HahnBanach.lean: for every x it produces g with ‖g‖ <= 1 and g(x) = ‖x‖, with no nonzero assumption. The local proof uses it directly for membership in the value set; abs(g(x)) = ‖x‖ follows from norm nonnegativity. For an arbitrary f in the ball, abs(f(x)) <= ‖f‖ ‖x‖ <= ‖x‖ follows from the operator norm bound. This verifies restates_mathlib as a thin order-predicate corollary of the named theorem, in the sense of the foundation Mathlib exception in plan.md section 7. The normalized positive witness and the absolute maximum statement are equivalent here: negate a negative-valued maximizing functional if needed. No independent stronger compactness or reflexivity theorem is hidden in this claim.

## Boundary cases, non-vacuity and mechanical warnings

At x = 0 every dual evaluation is zero and f = 0 belongs to the ball, including for the zero-dimensional/trivial space. For E = R and x = a, use t -> t for a >= 0 and t -> -t for a < 0; either has norm 1 and absolute evaluation |a|. The zero functional already ensures the ball is nonempty for every E. The operator inequality makes the value set bounded above by ‖x‖. These examples and bounds exclude vacuous premises and junk suprema.

There are no integrals, derivatives or divisions in the statement. The local proof never normalizes by a possibly zero norm. The only endpoint is the closed unit ball's norm-one boundary, which is included. The target is the full Brezis conclusion rather than a weaker estimate or a finite-dimensional substitute. All hypotheses have standard mathematical meaning.

The collector reports no statement or nullary-Prop warning for this target. Direct inspection confirms there is no project-defined fixed Prop in the statement. The unrelated stale-book failure, three GPSM task warnings and aggregate 331 upstream-note warnings do not change its meaning. No build, Git mutation or audit-recording command was run; the report is an independent semantic comparison of the source, note and existing Lean text.

No mathematical or fidelity defect was found.

Verdict: PASS
