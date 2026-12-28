# Fidelity comparison: Frechet-Differentials-Convex

Auditor: codex (OpenAI), 2026-12-05.

## Source premises

Source premises reconstructed from literature/books/Tran2021/chapter1-HJ.tex,
Definition 1.7 (lines 392–399) and Proposition 1.10(a,b) (lines 491–500):
Ω is an open subset of R^n; u is any real-valued function on Ω; x is any
point of Ω. No continuity, differentiability or convexity of u is assumed.
For every vector p, membership is the punctured limsup ≤ 0 (super) or
liminf ≥ 0 (sub) of (u(y)-u(x)-p·(y-x))/|y-x| as y tends to x in Ω.
For every such u,x the two sets are convex, possibly empty, and
D+u(x) = -D-(-u)(x). Convex combinations quantify over both members and
nonnegative real weights adding to one; negation is a set image.

## Binder and definition inventory

The following rows apply to each theorem in this comparison. The four
project definitions are plain predicates/set comprehensions, not structures;
there are no hidden structure fields.

| Binder or hypothesis | Classification |
|---|---|
| Universe level | typing |
| E : Type | ruled (plan.md section 14, inner-product functional analysis generalization; proof below) |
| NormedAddCommGroup E | ruled (plan.md section 14, same generalization) |
| InnerProductSpace ℝ E | ruled (plan.md section 14, same generalization) |
| u : E → ℝ, globally extended from a source open domain | ruled (plan.md section 14, locality argument below) |
| x : E | source |
| p : E in IsSupergradient, IsSubgradient and the two set comprehensions | source |
| ε : ℝ in each differential predicate | source |
| 0 < ε | source |
| h : E, eventually near 0, in each predicate | source |
| u(x+h) ≤ u(x)+inner p h+ε‖h‖, or the reversed lower bound | source |

## Source, note and Lean

Checked the named theorem(s) in `lean/AnalysisBase/Convex/FrechetDifferentials.lean`
and `Challenges/AnalysisBase/Convex/FrechetDifferentials.lean`, including
section variables. They have identical hypotheses and conclusions. No
CompleteSpace assumption from the later gradient section leaks into these
statements. The note correctly identifies Tran Proposition 1.10 and spells
out the abstract setting. Its empty `sources` metadata does not erase the
explicit, locally verified citation in Fidelity.

The source's open-domain case is recovered by extending u arbitrarily
outside Ω: a ball about x lies in Ω, so the differential is unchanged.
The abstract extension uses only inner-product linearity and local norm
estimates. Section 14 permits this reusable functional-analysis setting;
the generalized gradients at nonsmooth points are the identified use.

Definition body: PASS for IsSupergradient and IsSubgradient. For h≠0,
divide the displayed inequality by ‖h‖>0 to obtain the ε characterization
of the source's extended limsup/liminf. At h=0 the inequality is equality,
so using the full neighborhood instead of the punctured one adds nothing.
The body of each frechet differential is exactly membership in that predicate:
PASS. Carrier/type: PASS, these are sets of slope vectors, not global convex
subgradients. Representative independence: PASS, actual functions and points
are used, with local equality invariance and no quotient representative.
Characterization: PASS, the ε equivalence works in both directions, including
unbounded difference quotients. Arbitrary choice: PASS, none of these four
definitions selects a witness or uses a default value. There is no real-valued
limsup fallback, division by zero, totalized derivative or integral in them.


Additional binders in the unfolded conclusion:

| Binder or hypothesis | Classification |
|---|---|
| p : E, first member of the respective differential | source |
| q : E, second member of the respective differential | source |
| p membership hypothesis | source |
| q membership hypothesis | source |
| a : ℝ | source |
| b : ℝ | source |
| 0 ≤ a | source |
| 0 ≤ b | source |
| a+b=1 | source |

Independent proof: given ε>0, intersect the two neighborhoods supplied by
the membership predicates at the same ε. Multiply their inequalities by
a,b and add. The left side becomes u(x+h), the slope becomes ap+bq,
and the error remains ε‖h‖ since a+b=1. Reverse inequalities for the
subdifferential. This proves the whole convexity claim, not a singleton case.
No completeness or finite dimension enters.

There are no conclusion constants or existential witnesses. The proof's
neighborhood may depend on u,x,p,q,ε; it need not be uniform in those data.
For u=0, both sets contain 0; for u(t)=-|t| at x=0 on R, the
superdifferential is [-1,1]. Empty differentials are permitted by both
source and Lean, and convexity of the empty set is intentional. Zero-dimensional
spaces also cause no defect. The statement is readable and the two targets
together cover precisely part (b). The compact-support, duality, vector-target
and L1 weak-compactness traps do not arise.

Verdict: PASS
The two convexity statements faithfully generalize Tran 1.10(b), with valid
local definitions and no added analytic hypotheses.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because
the built book and status editions are out of date. Its five task warnings
concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth,
GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters.
It also reports 423 upstream declarations without notes. None of these is a
warning for this statement; no argument-free Prop warning was printed for
its closure. The definitions inspected here hide no fixed proposition as
an assumption. No other system's comparison or seeded-test answer was read.
This is a statement audit, not a fresh compilation or kernel replay.
