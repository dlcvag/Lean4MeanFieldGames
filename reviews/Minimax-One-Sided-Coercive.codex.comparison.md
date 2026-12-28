# Independent fidelity comparison: Minimax-One-Sided-Coercive

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source reconstruction written before reading the note or Lean

I first read plan.md sections 7 and 14 and the source, without opening the audited notes, their Lean or challenges, or any existing comparison. This file replaces any older comparison; its earlier contents were not read. Source: literature/books/foundations/EkelandTemam1999.pdf, Chapter VI section 2.2, Proposition 2.3, printed pp. 175-176 (PDF pp. 190-191). I also inspected rendered printed p. 168 (PDF p. 183), hypotheses (1.13)-(1.16), and p. 173 (PDF p. 188), condition (2.10).

Standing hypotheses: V and Z are reflexive Banach spaces; A subset V and B subset Z are closed, convex and nonempty. L : A x B -> R is real valued. For every u in A the p-section on B is concave and upper semicontinuous; for every p in B the u-section on A is convex and lower semicontinuous. Proposition 2.3 assumes, in addition, that A is bounded OR that there exists p0 in B for which L(u,p0) tends to +infinity as u in A and ‖u‖ tends to infinity. This second option means for each real threshold M there is a radius R such that u in A and sufficiently large ‖u‖ imply L(u,p0) >= M. The one fixed p0 is independent of M and u.

Conclusion: min over u in A of sup over p in B of L(u,p) equals sup over p in B of inf over u in A of L(u,p). In particular, the minimax equality holds and the outer infimum on the left is attained at some ubar in A. There is no claim that the right-hand supremum is attained, hence no saddle-point assertion. The minimizer can depend on all data, with no prescribed uniqueness or uniform choice. The source allows the common value +infinity: the end of the proof on p. 176 expressly treats gamma = +infinity and observes that any ubar in A then attains the left-hand minimum. Neither B bounded nor coercivity in p is assumed. The symmetric statement in Remark 2.3 is separate.

This is the complete source target to compare against, before seeing project hypotheses.

## Project material inspected after the reconstruction

I read vault/AnalysisBase/Convex/Minimax-One-Sided-Coercive.md, the declaration and proof in lean/AnalysisBase/Convex/MinimaxCoercive.lean, and the independent target in Challenges/AnalysisBase/Convex/MinimaxCoercive.lean. Its authored_by field names antigravity, a different model family. I checked docs/SPEC_CHANGES.md, plan.md sections 7, 10 and 14, and the source's registry record. I read no other comparison or seeded-audit fixture. Additional source checks after the initial reconstruction were Chapter I's opening printed p. 3 (PDF p. 18), which states the real-scalar convention, and printed p. 174 (PDF p. 189), Remark 2.1, which explains the bounded/coercive combination used in the proof on p. 175.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
| --- | --- |
| Universe level of V | typing |
| Universe level of Z | typing |
| V : Type*, the first ambient vector space | standing |
| Z : Type*, the second ambient vector space | standing |
| [NormedAddCommGroup V], additive group and genuine norm on V | standing |
| [NormedSpace R V], real scalar action and norm compatibility | standing |
| [NormedAddCommGroup Z], additive group and genuine norm on Z | standing |
| [NormedSpace R Z], real scalar action and norm compatibility | standing |
| hV: surjectivity of the canonical evaluation map V -> V**, reflexivity on p. 168 | standing |
| hZ: surjectivity of the canonical evaluation map Z -> Z**, reflexivity on p. 168 | standing |
| A : Set V, the first admissible set | standing |
| B : Set Z, the second admissible set | standing |
| L : V -> Z -> R, the real-valued function data; ambient totalization is explained below | standing |
| hA_ne: A.Nonempty, equation (1.13) | standing |
| hA_closed: IsClosed A, equation (1.13) | standing |
| hA_conv: Convex R A, equation (1.13) | standing |
| hB_ne: B.Nonempty, equation (1.14) | standing |
| hB_closed: IsClosed B, equation (1.14) | standing |
| hB_conv: Convex R B, equation (1.14) | standing |
| p in the universal quantifier of hL_conv | standing |
| p in B in hL_conv, equation (1.16) | standing |
| ConvexOn R A (u -> L u p) in hL_conv, equation (1.16) | standing |
| u in the section lambda of hL_conv | typing |
| p in the universal quantifier of hL_lsc | standing |
| p in B in hL_lsc, equation (1.16) | standing |
| LowerSemicontinuousOn (u -> L u p) A in hL_lsc, equation (1.16) | standing |
| u in the section lambda of hL_lsc | typing |
| u in the universal quantifier of hL_conc | standing |
| u in A in hL_conc, equation (1.15) | standing |
| ConcaveOn R B (p -> L u p) in hL_conc, equation (1.15) | standing |
| p in the section lambda of hL_conc | typing |
| u in the universal quantifier of hL_usc | standing |
| u in A in hL_usc, equation (1.15) | standing |
| UpperSemicontinuousOn (p -> L u p) B in hL_usc, equation (1.15) | standing |
| p in the section lambda of hL_usc | typing |
| hcoer_u: boundedness of A OR coercivity of one fixed p-section, equation (2.26) | source |
| Bornology.IsBounded A, the first alternative of (2.26) | source |
| p0 : Z, existentially quantified in the second alternative, equation (2.10) | source |
| p0 in B, equation (2.10) | source |
| M : R, universally quantified threshold in the expansion of the limit in (2.10) | source |
| R : R, existential radius for each threshold in (2.10) | source |
| u : V, universally quantified after that radius | source |
| u in A, domain restriction in (2.10) | source |
| R < ‖u‖, sufficiently large norm in (2.10) | source |
| M < L(u,p0), tends to +infinity in (2.10) | source |
| u_bar : V, existential minimizer in (2.27) and Remark 2.2 | source |
| u_bar in A | source |
| p in the supremum defining the value at u_bar | source |
| p in B in that supremum | source |
| u in the first occurrence of the outer minimax infimum | source |
| u in A in that infimum | source |
| p in the inner supremum of that first minimax expression | source |
| p in B in that inner supremum | source |
| u in the second occurrence of the outer minimax infimum | source |
| u in A in that second infimum | source |
| p in the inner supremum of that second minimax expression | source |
| p in B in that second inner supremum | source |
| p in the maximin outer supremum | source |
| p in B in that outer supremum | source |
| u in the maximin inner infimum | source |
| u in A in that inner infimum | source |
| Equality between the value at u_bar and the minimax infimum, the minimum in (2.27) | source |
| Equality of minimax and maximin, equation (2.27) | source |

There is no project-defined bundle or predicate in this target's statement closure. In particular IsProper and IsSaddlePointOn, which occur in helpers or neighboring theorems, are not hypotheses of this target. There are no project bundle fields to expand or hidden nullary assumptions. ConvexOn and ConcaveOn are standard Mathlib predicates, each including convexity of its domain plus the appropriate convex-combination inequality; that domain-convexity conjunct only repeats hA_conv or hB_conv, already in (1.13)-(1.14).

## Source, note and Lean comparison

The note preserves (1.13)-(1.16), the disjunction (2.26), all the quantifier dependence in (2.10), and the full conclusion (2.27). The production theorem and challenge signatures agree. The two equalities in Lean, under one existential u_bar in A, are exactly attainment of the left-hand infimum and equality with the right-hand supremum. They neither claim a maximizing p_bar nor a saddle point. The source explicitly explains this distinction in Remark 2.2. Consequently this is the full one-sided theorem, not a weak target replacing it.

The note's 'reflexive real normed spaces' does not omit a mathematical completeness assumption from the source's 'reflexive Banach spaces'. Mathlib's inclusionInDoubleDual is the canonical evaluation map J(x)(f) = f(x), not merely some surjection. Mathlib/Analysis/Normed/Module/DoubleDual.lean defines it this way and proves that it is an isometry over R via inclusionInDoubleDualLi. A surjective J therefore makes the given normed space isometric to its bidual. The bidual is complete, since its scalar target R is complete; every Cauchy sequence in V or Z maps to a convergent sequence in its bidual and pulls back isometrically along J. Thus hV and hZ already imply completeness. These are equivalent presentations of the same class of spaces, not a broader theorem needing a generalization ruling. Plan.md section 14 permits precisely this abstract functional-analysis setting, and the registered book supplies the identified use.

The book defines L only on A x B; Lean uses an ambient curried function. No hypothesis or conclusion inspects it outside A x B. Any source L extends by zero outside the product, using the given value on the product, with no extension-continuity requirement. Conversely restriction of any Lean L to the product gives the book's data. Convexity concerns segments within A or B, and those sets are convex. On-set semicontinuity uses the relative topology. Totalization therefore adds no mathematical premise and does not lose source functions or introduce a representative choice in the result.

The strict threshold formulation of coercivity is equivalent to the source limit to +infinity. Given weak threshold bounds, use M + 1 to obtain a strict bound; radius conventions with strict versus weak inequalities are exchanged by increasing the radius by 1. Radius positivity is unnecessary because any radius can be enlarged to max(R,1). The one p0 is chosen before M; the radius may depend on p0, M, A, L and the ambient norm, but not on the subsequent u. The minimizer may depend on all data and neither the source nor the formal statement requires uniqueness or a continuous selection.

## Definitions, total values and boundary cases

I checked StrongDual as the continuous-linear-map abbreviation, its operator norm as a genuine least bound, and the evaluation definition of inclusionInDoubleDual in Mathlib. They have no arbitrary representative and exactly express the continuous bidual. A surjection onto an algebraic double dual is not being substituted. Bornology.IsBounded on the inherited norm metric is usual norm boundedness; the Mathlib norm-ball characterizations confirm this. ConvexOn/ConcaveOn are the standard inequalities with nonnegative coefficients summing to one. LowerSemicontinuousOn and UpperSemicontinuousOn are defined using neighborhoods within the set, so endpoints and relative boundary points are included correctly, without demanding ambient continuity outside the domain.

Mathlib/Data/EReal/Basic.lean defines EReal as WithBot (WithTop R), with a complete linear order. Every nested infimum and supremum in the target is explicitly EReal-valued. An inner supremum can therefore genuinely be +infinity, and an inner infimum can genuinely be -infinity. Proof-indexed restrictions to A and B give the usual extrema over these sets; excluded indices contribute neutral top/bottom elements, not extra real zeroes. Nonemptiness is explicit for both sets.

The common maximin value cannot be -infinity under these hypotheses. Choose p0 from coercivity, or any p0 in B when A is bounded. The real-valued convex lower semicontinuous slice L(.,p0) attains a finite minimum: by weak compactness when A is bounded, and by bounded sublevels plus reflexivity when the slice is coercive. Its minimum supplies a finite lower bound to the maximin value. This is also the argument hγ_bot in the existing proof. By contrast +infinity is allowed and is explicitly handled by hγ_top; no finite-value premise is smuggled into the main theorem.

Concrete satisfiable cases check the boundaries:

- Bounded alternative: V = Z = R, A = B = {0}, L = 0. Both values are zero and u_bar = 0.
- Unbounded coercive alternative: A = B = R, L(u,p) = u^2 - p^2. Choose p0 = 0; the common value is zero at u_bar = 0.
- Infinite-value case: A = {0}, B = R, L(u,p) = p. The hypotheses hold and both sides are +infinity. The sole point of A attains the extended minimum, exactly as on source p. 176.
- No dual attainment: A = {0}, B = [0,infinity), L(u,p) = -exp(-p). The p-section is concave and continuous. Both values are zero, attained on the primal side, while no p in B attains zero. The target correctly promises no maximizer.

There are no integrals, derivatives, exponent parameters or divisions in the headline statement. The squared norm in the proof regularization is not a new theorem hypothesis or an excluded exponent endpoint. Neither scalar-dual-identification traps nor L1 weak-subsequence claims enter the statement; weak subsequences in the proof are justified by reflexivity.

## Independent proof assessment

Let gamma be the EReal maximin value. The preceding lower-bound argument excludes -infinity. If gamma = +infinity, weak minimax forces the value at every u in A to be +infinity, so any u in the nonempty A works. Otherwise gamma is a real number. For epsilon_n = 1/(n+1), consider L_n(u,p) = L(u,p) - epsilon_n ‖p‖^2. A concave upper semicontinuous real function on a nonempty closed convex set has a continuous affine majorant, obtained by separating a point from the epigraph of its negative extended by +infinity. Consequently L_n(u0,.) tends to -infinity for any fixed u0 in A. Convexity/lower semicontinuity in u and the original bounded-or-coercive condition persist, while concavity/upper semicontinuity in p persist. The two-sided bounded/coercive saddle theorem gives (u_n,p_n).

The saddle inequalities yield, for each p in B, L(u_n,p) <= gamma + epsilon_n ‖p‖^2. Either A is bounded or specializing this bound at the fixed coercive p0 makes (u_n) bounded. Reflexivity gives a weakly convergent subsequence, with limit u_bar in A because A is norm closed and convex. For each fixed p, convexity and norm lower semicontinuity imply weak lower semicontinuity, hence L(u_bar,p) <= gamma. Taking the supremum over p, then combining with weak minimax and the fact that the infimum is no greater than the value at u_bar, gives both required equalities. This proof covers exactly the stated data and dependence. It is also the structure of the inspected local proof, without treating successful compilation as evidence of source fidelity.

## Source-proof and source-record follow-ups (not theorem defects)

The Fidelity section openly says that the source proof uses -epsilon ‖p‖ whereas Lean uses -epsilon ‖p‖^2. I checked the printed p. 175 rather than treating that assertion as authoritative. The printed proof asserts that the hypotheses of Proposition 2.2 hold for this linear regularization before restricting to gamma < +infinity. That unqualified intermediate claim fails, for example with V = Z = R, A = {0}, B = R and L(u,p) = p. All hypotheses of Proposition 2.3 hold, but for 0 < epsilon < 1, L_epsilon(0,p) = p - epsilon |p| tends to +infinity as p tends to +infinity and has no maximizing p or saddle point. Remark 2.1 on p. 174 does not supply the missing p-coercivity. This is a counterexample to that proof step, not to Proposition 2.3 or to the target: the target's values are both +infinity. Moving the trivial infinite-value case first avoids this particular example, but it does not by itself supply the missing coercivity justification in the remaining proof. The quadratic alternative provides a valid direct justification via the affine majorant. There is no source-statement hypothesis being added or repaired.

A separate definite typesetting/reference slip occurs on printed p. 176, immediately below (2.35): the prose refers to the inequalities of '(2.25)', although (2.25) is the bounded/coercive alternative on p. 174 and the inequalities just displayed are (2.35). The intended reference is (2.35).

The inspected paper_registry/EkelandTemam1999.toml does not record this regularization issue, and paper_registry/misprints/EkelandTemam1999.md is absent. Under plan.md section 10, the cross-reference slip should be listed and the proof issue should receive a neutral source-error/own-repair finding with the example and convention check, as appropriate. I have not written either record because this assignment permits only the three comparison files. These are source-record follow-ups: the note already discloses the proof change, and the audited theorem has exactly the source's premises and conclusion. Missing ancillary recording does not make this true, unrestricted and faithful statement a failed fidelity comparison under section 7; it must not be described as a refutation of the theorem.

## Mechanical warnings and verdict basis

The collector reports no warning for this target or any nullary Prop in its statement closure. Direct inspection confirms there is no project-defined assumed Prop or bundle in the statement. The unrelated stale-book failure, three GPSM task warnings and aggregate 331 missing upstream notes do not alter the target's premises. I ran no build, Git mutation, audit, approve or review command; no fresh kernel-check claim is made.

All assumptions can be stated in standard mathematical language; all source alternatives and extended-value cases are included. The note's word 'verbatim' is best understood as mathematical equivalence: its curry/totalization and explicit EReal representation are faithfully explained above, not literal identical notation. No added hypothesis, weakened conclusion, vacuous hypothesis, undefined quantity or hidden choice was found. The source-proof and registry observations are explicitly separate from this semantic verdict.

Verdict: PASS
