# Fidelity comparison: Euler–Lagrange equations

Auditor: codex. Date: 2026-11-24.

## Source premises recorded before reading the note body or Lean

Evans, *Partial Differential Equations*, second edition, §3.3.1, pp.115–117
(`literature/books/foundations/Evans2010.pdf`, PDF pp.131–133), introduces a smooth
Lagrangian L(v,x) on R^n × R^n. Fix arbitrary endpoints y,x and a positive final
time t. The admissible curves are C²([0,t];R^n) with those endpoints. For every
curve that minimizes the integral of L(w′(s),w(s)) over all such curves, Theorem 1
asserts d/ds D_v L(w′,w) = D_x L(w′,w) at every interior time. No convexity,
coercivity, or existence of a minimizer is assumed or concluded. The minimizer is
universally quantified subject to its minimizing property. Smooth endpoint-zero
variations are arbitrary. The displayed conclusion is a vector identity, with no
unspecified constants or choice of witnesses.

## Source-image correction and comparison

The initial text extraction dropped the equality marks on the endpoint inequalities.
Visual inspection of printed p.116 confirms **0≤s≤t**. The source uses derivatives
of curves on the closed interval; the note explicitly states the interior result
and explains the endpoint convention. This is the disclosed restricted case allowed
by plan.md §7, “Restricted statements and project lemmas”, rather than a claim to
cover endpoint derivatives. No exponent endpoint is omitted.

The citation key resolves to Evans's second edition in the canonical bibliography.
The note's Statement matches both `Challenges/PDEBase/Control/EulerLagrange.lean:22`
and `lean/PDEBase/Control/EulerLagrange.lean:571`. The order of arguments is velocity
then position, the sign is −p′+D_qL=0, and the extra differentiability conjunct
protects the outer derivative. The endpoints are recovered as x(0),x(t); this loses
no admissible curve. Ambient extensions outside [0,t] impose no extra regularity.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | ruled | plan.md section 14, explicit Euclidean calculus; permits the harmless zero-dimensional case, verified below. |
| `L : (R^n × R^n) → R` | source | The Lagrangian L(v,q). |
| `hL : ContDiff ℝ 2 L` | ruled | plan.md section 14, regularity actually needed; the C² generalization of smooth L is proved in the sketch below. |
| `t : ℝ` | source | Arbitrary final time. |
| `ht : 0 < t` | source | Source fixes positive final time. |
| `x : ℝ → R^n` | source | The candidate minimizing curve, read on [0,t]. |
| `hx_reg : ContDiffOn ℝ 2 x [0,t]` | source | Membership in the source admissible class. |
| `hx_min` | source | Minimum among all C² curves with the same endpoints. |
| `w` quantified in `hx_min` | source | Every competing curve. |
| `ContDiffOn ℝ 2 w [0,t]` | source | Competitor regularity. |
| `w 0 = x 0` | source | Fixed initial endpoint. |
| `w t = x t` | source | Fixed terminal endpoint. |
| Integration variable `s` in each action | typing | Bound variable for the source integral, not an extra assumption. |
| `s : ℝ` in the conclusion | source | Every time at which the equation is asserted. |
| `s ∈ Set.Ioo 0 t` | ruled | the decision of 22 November 2026 in plan.md section 7, “Restricted statements and project lemmas”: Statement and Fidelity explicitly limit the result to interior times. |
| `r : ℝ` in the momentum map | typing | Time evaluation variable, with no additional restriction. |
| `v : R^n` in the velocity partial gradient | typing | Differentiation variable in the first slot of L. |
| `q : R^n` in the position partial gradient | typing | Differentiation variable in the second slot of L. |

There are no project-defined structures or hypothesis bundles in this statement.
EuclideanSpace, ContDiffOn, gradients, and interval integrals are Mathlib objects.

## Independent proof sketch and semantic checks

For a C² variation η vanishing at both endpoints, x+εη is admissible. On a compact
parameter interval and [0,t], C² regularity of L and x makes the action integrand
and its ε derivative continuous and bounded; hence differentiation under the
integral is legitimate. Minimality gives
∫(D_vL·η′+D_qL·η)=0. The momentum is C¹ in the interval's interior. For η=ψe_j,
with ψ smooth and supported inside (0,t), integration by parts gives
∫(−p′+D_qL)_j ψ=0. The continuous fundamental lemma gives the equation pointwise.
This proves the stated C² generalization without completeness or hidden growth
hypotheses. In dimension zero all vectors are zero and the conclusion holds.

Vacuity: take n=1, L(v,q)=v²/2, t=1, x=0. Every action is nonnegative and x has
zero action. Junk values: positive t gives unique within-derivatives on [0,t];
C² curves have continuous within-velocities there, so all admissible action
integrands are integrable. Interior velocities and both partial gradients are
genuine derivatives. The conclusion explicitly proves differentiability of p,
so `deriv p s` cannot satisfy the equation merely through the default zero.

Definitions: no quotient, representative choice, or project carrier is introduced.
No constants or witnesses are selected in the conclusion; the identity depends
only on the given L,x,t,s. Readability is standard variational calculus. This is
an actual necessary condition for minimizers, not the first variation assumed
as a hypothesis. Compact-support tests in the proof are supported inside (0,t),
so the support-on-a-restricted-measure trap does not enter the target. The L∞
duality, vector-target, and L¹ weak-compactness traps are inapplicable.

## Mechanical warnings and verdict

`python3 tools/mfg.py coherence` (without `--write`) emitted no warning for this
statement and no zero-argument Prop warning. It exited 1 for two stale book
editions, with unrelated GPSM15/16 task warnings and a global upstream-note count.
No build or audit-recording command was run for this comparison.

Verdict: PASS
The stated interior Euler–Lagrange theorem matches Lean and its independent
challenge. The endpoint restriction is explicitly disclosed and permitted by
plan.md §7; the C² generalization has the independent proof above.
