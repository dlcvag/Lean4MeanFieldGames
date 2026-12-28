# Independent fidelity comparison: Norming-Functional

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source reconstruction written before reading the note or Lean

I first read plan.md sections 7 and 14 and the source, without opening the audited notes, their Lean or challenges, or any existing comparison. This file replaces any older comparison; its earlier contents were not read. Source: literature/books/foundations/Brezis2011.pdf, printed p. 3 (PDF p. 18), Corollary 1.3 and preceding normed-space and dual conventions; printed p. viii (PDF p. 9), Brief user's guide item 4. I inspected the rendered pages as well as the text extraction.

The standing scalar field is the real numbers. E is an arbitrary real normed vector space; E need not be complete, finite dimensional, nonzero, reflexive or strictly convex. E* means all continuous linear maps E -> R, with the usual operator norm (equation (5)). For each x0 in E, independently and including x0 = 0, there exists f0 in E* such that ‖f0‖ = ‖x0‖ and f0(x0) = ‖x0‖^2. The witness may depend on E and x0. No uniform choice or uniqueness is asserted. The source proof defines t x0 -> t ‖x0‖^2 on span{x0} and extends it with the same norm by Hahn-Banach; at zero the zero functional suffices. The following remark explicitly warns that f0 need not be unique.

This is the complete source target to compare against, before seeing project hypotheses.

## Project material inspected after the reconstruction

I read vault/AnalysisBase/FunctionalAnalysis/Norming-Functional.md, the target in lean/AnalysisBase/FunctionalAnalysis/HahnBanachBasics.lean, and its independently importing challenge Challenges/AnalysisBase/FunctionalAnalysis/HahnBanachBasics.lean. The note attributes its statement to antigravity, a different model family. I checked docs/SPEC_CHANGES.md; it contains no relevant change or ruling. No other audit comparison or seeded-audit fixture was read.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
| --- | --- |
| Universe level of E | typing |
| E : Type*, the arbitrary normed-space carrier of p. 3 | standing |
| [NormedAddCommGroup E], the additive group and genuine norm | standing |
| [NormedSpace R E], real scalar structure and norm compatibility; preface p. viii, item 4 | standing |
| x : E, universally quantified and possibly zero, Corollary 1.3 | source |
| f : StrongDual R E, existentially quantified in the conclusion, Corollary 1.3 | source |
| Conclusion ‖f‖ = ‖x‖ | source |
| Conclusion f(x) = ‖x‖^2 | source |

There is no project-defined structure or predicate in the statement's dependency closure, hence no project bundle field can hide a hypothesis. The standard StrongDual bundle is discussed explicitly below. There are no added nonzero, completeness, separability, finite-dimension or uniqueness hypotheses.

## Source, note and Lean comparison

The note's Statement expresses exactly the reconstructed Corollary 1.3. The production declaration and challenge have identical binders and conclusion. The exponent is the square, the functional's norm is exactly ‖x‖ rather than only bounded by it, and the value f(x) is the positive square rather than its absolute value. All are preserved. Real scalars are the source's convention, not an unexplained restriction. The general normed-space setting is both the source setting and the functional-analysis setting of plan.md section 14. No restricted-case or generalization ruling is needed.

The witness depends on E and x, exactly as in the source. The existential is inside the quantification over x. There is no uniqueness statement, no demand that one fixed functional work for all x, and no assertion that a chosen norming functional varies continuously with x. The full source corollary is stated, not a weaker bound or a proof lemma standing in for it.

## Definitions and Mathlib-restatement claim

I inspected Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean: StrongDual R E abbreviates E ->L[R] R, whose bundle contains an R-linear map and its continuity proof. Its carrier is the continuous dual, not the algebraic dual, weak dual with a different norm, or an Lp representative quotient. Its equality is equality of maps. There is no arbitrary representative or chosen functional in the definition.

The norm is the operator norm in Mathlib/Analysis/Normed/Operator/Basic.lean. Although its implementation uses sInf of nonnegative uniform bounds, that set is nonempty by continuity of a linear map between normed spaces and bounded below by zero. The same file proves bounds_nonempty, bounds_bddBelow and isLeast_opNorm. Thus this infimum is the genuine operator norm, equivalent to Brezis equation (5); it cannot be a junk value of an undefined bound.

I inspected exists_dual_vector'' in Mathlib/Analysis/Normed/Module/HahnBanach.lean. It says, for every x, there exists g in the continuous dual with ‖g‖ <= 1 and g(x) = ‖x‖, including zero and the trivial space. The local proof calls this declaration directly. Set f = ‖x‖ g. Then f(x) = ‖x‖^2 and ‖f‖ <= ‖x‖. The operator inequality gives ‖x‖^2 <= ‖f‖ ‖x‖; if ‖x‖ > 0, cancellation gives the reverse inequality, and if ‖x‖ = 0, f = 0. This is a thin rescaling corollary of the named Mathlib theorem using norm algebra, which verifies the restates_mathlib claim in the foundation-corollary sense of plan.md section 7. Conversely, Corollary 1.3 gives the normalized witness after dividing by ‖x‖ for nonzero x and choosing zero at x = 0.

## Boundary cases, non-vacuity and mechanical warnings

For x = 0 the zero functional has both required values, also when E is the zero vector space. For a concrete nonzero example E = R, x = a and f(t) = a t give ‖f‖ = |a| and f(a) = a^2 = |a|^2. These ordinary witnesses establish satisfiable hypotheses and conclusions. There are no integrals, derivatives, infimum values in the headline statement, or division by zero. The proof treats ‖x‖ = 0 separately before any cancellation. No exponent endpoint has been omitted; the scalar 2 is a fixed power, not an integrability exponent.

The collector reports no nullary-Prop or statement-coherence warning for this target. Direct inspection finds no project-defined assumed Prop at all. The unrelated stale-book failure, three GPSM task warnings and aggregate 331 missing upstream notes reported by the collector do not supply mathematical hypotheses and do not affect this comparison. I did not run a build, mutate Git, or record an audit; this report evaluates the statement and the inspected proof text, not a new kernel check.

Every hypothesis has a standard mathematical reading, and the conclusion is Brezis's full norming-functional result. No mathematical or fidelity defect was found.

Verdict: PASS
