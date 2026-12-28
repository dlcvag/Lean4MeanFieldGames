# Fidelity comparison: Frechet-Superdifferential-Negation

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
| y : E in the function y ↦ -u(y) | typing |
| p : E in the image defining set negation | source |
| p ∈ D-(-u)(x) in that image | source |

Independent proof: negate the supergradient inequality and use
inner(-p,h)=-inner(p,h). This is exactly the subgradient inequality for
-u,-p. Negating again proves the converse. Extensionality and the involution
p↦-p yield the equality of sets. This works in every real inner product
space, including incomplete ones, justifying the setting generalization.

There are no conclusion constants. An image witness is exactly the negative
of the given slope, so it has no arbitrary or illicit dependence. In particular
u=0 gives nonempty equal sets; u(t)=-|t| gives [-1,1] on each side after
negation. Empty sets agree as well. Set negation is elementwise negation,
not set complement. The conclusion is the full identity, not one inclusion;
no continuity assumption is smuggled in. It is readable and has no
compact-support, scalar-duality, vector-completeness or L1-compactness trap.

Verdict: PASS
The sign identity and its quantifiers agree with Tran 1.10(a), and the
inner-product generalization is justified directly.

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
