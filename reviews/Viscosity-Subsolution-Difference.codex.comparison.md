# Fidelity comparison: Viscosity-Subsolution-Difference

Auditor: codex (OpenAI). Date: 2026-12-04.

## Source premises recorded before reading the note or Lean

Sources were read from the main checkout's `literature/` at
`literature/`;
this worktree has no literature directory. No other auditor's comparison was read.

Tran, chapter1-HJ.tex lines 1932–2002, finite-speed preparation lemma
(label `lem: finite speed 1`): H(x,p) is time independent. There is C>0 such
that for every x,y,p,q in ℝⁿ,
|H(x,p)-H(y,p)|≤C(1+|p|)|x-y| and
|H(x,p)-H(x,q)|≤C|p-q|. For any viscosity subsolution u and supersolution v
of u_t+H(x,Du)=0 on ℝⁿ×(0,∞), w=u-v is a viscosity subsolution of
w_t-C|Dw|=0 there. No initial condition is imposed in this lemma. The source's
BUC solution convention supplies continuity; the proof doubles space and
time variables and sends the penalty |x-y|²/ε²+|t-s|²/ε² to zero. The coefficient
in the conclusion is the SAME prescribed Lipschitz constant C, not a new
constant depending on u,v or a test. The finite-speed cone theorem is separate.

## Audited declarations

- `PDEBase.HamiltonJacobi.viscositySubsolution_sub_of_sub_sup`

## Verdict and source-to-note comparison

Verdict: PASS

Tran Lemma 1.40, label `lem: finite speed 1`, chapter1-HJ.tex:1963–2002,
is exactly the difference-subsolution result quoted in the note. The preceding
section explicitly imposes no initial condition for this lemma. The chapter
hash matches the registered source manifest. `sources: []` is empty metadata,
but the note supplies an unambiguous source citation that was checked.
The differences (open I instead of the half-line, local continuity instead
of the global source class, and C≥0 instead of C>0) are expressly stated.
The note does not substitute this lemma for the finite-speed cone theorem.

## Binder inventory

Both Lipschitz bounds are expanded, including all their universally bound
momenta and positions. Each project viscosity predicate is unfolded into
its test binders. There are no additional structure fields or assumptions.

In expanded predicate rows, `u` denotes the function argument of that
occurrence (for example `uk k`, `v`, `u-v`, or the translated function),
and the I in each row denotes its displayed time set. Each shared row applies
to every named declaration with that identical binder; no hypothesis is inferred
from a proof-internal helper.

| Binder or hypothesis | Classification | Reason / ruling |
|---|---|---|
| `d : ℕ` | standing | Finite-dimensional Euclidean space. |
| `I : Set ℝ` | ruled | plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| `hI : IsOpen I` | standing | Local tests and doubling occur in the interior. |
| `C : ℝ` | source | The prescribed common Lipschitz bound, also used in the conclusion. |
| `hC : 0 ≤ C` | ruled | Includes the valid endpoint C=0; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| `H₀ : (E →L[ℝ] ℝ) → E → ℝ` | source | Time-independent Hamiltonian; covectors are the Euclidean gradients under Riesz. |
| `hHp : ∀ p q x, abs(H₀ p x-H₀ q x) ≤ C * ‖p-q‖` | source | Uniform Lipschitz bound in momentum. |
| `hHp.p : E →L[ℝ] ℝ` | source | Every first momentum. |
| `hHp.q : E →L[ℝ] ℝ` | source | Every second momentum. |
| `hHp.x : E` | source | Every spatial point. |
| `hHx : ∀ p x y, abs(H₀ p x-H₀ p y) ≤ C * ‖x-y‖ * (1+‖p‖)` | source | Weighted Lipschitz bound in space, with exactly the source growth. |
| `hHx.p : E →L[ℝ] ℝ` | source | Every momentum. |
| `hHx.x : E` | source | Every first spatial point. |
| `hHx.y : E` | source | Every second spatial point. |
| `u : ℝ × E → ℝ` | source | The subsolution. |
| `v : ℝ × E → ℝ` | source | The supersolution. |
| `hu_cont : ContinuousOn u (I ×ˢ univ)` | standing | Source BUC class entails continuity; the localized proof needs only this. |
| `hv_cont : ContinuousOn v (I ×ˢ univ)` | standing | Same for the supersolution. |
| `hu_sub : IsViscositySubsolution I (fun _ x p => H₀ p x) u` | source | Upper PDE inequality for u. |
| `hv_sup : IsViscositySupersolution I (fun _ x p => H₀ p x) v` | source | Lower PDE inequality for v. |
| hu_sub body `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| hu_sub body `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| hu_sub body `t₀ : ℝ` | source | Every test time. |
| hu_sub body `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| hu_sub body `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| hu_sub body `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local maximum. |
| hv_sup body `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| hv_sup body `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| hv_sup body `t₀ : ℝ` | source | Every test time. |
| hv_sup body `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| hv_sup body `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| hv_sup body `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local minimum. |
| Difference conclusion `φ : ℝ × ℝ^d → ℝ` | source | Every scalar test function, not one selected test. |
| Difference conclusion `ContDiff ℝ 1 φ` | ruled | Equivalent local C¹ convention; plan.md section 14 (concrete Euclidean/cylinder setting); proof sketch below. |
| Difference conclusion `t₀ : ℝ` | source | Every test time. |
| Difference conclusion `ht₀ : t₀ ∈ I` | source | The contact lies in the stated time domain. |
| Difference conclusion `x₀ : EuclideanSpace ℝ (Fin d)` | source | Every spatial contact point. |
| Difference conclusion `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | On the open cylinder this is precisely an ambient local maximum. |


## Note-to-Lean and independent proof of the generalization

`FiniteSpeedLemmas.lean:98` matches the Statement: the Hamiltonian in the
conclusion is `fun _ _ p => -C * ‖p‖`, the function is `fun z => u z-v z`,
and the coefficient is the same C as in BOTH assumptions. Its signature
is text-identical, up to whitespace, to the requested target in
`Challenges/PDEBase/HamiltonJacobi/FiniteSpeedLemmas.lean`. That challenge
imports Mathlib and the viscosity Spec, not the proof module. The cone-bound
target elsewhere in that challenge is not the target of this comparison.

Here is a proof sketch independent of the implementation, verifying the
section 14 generalization. Given an upper test φ for u-v at z₀, strictify
with (t-t₀)²+‖x-x₀‖², of zero derivative at z₀. On a compact interior
ball K, maximize
u(z)-v(z′)-φ(z)-[‖x-y‖²+(t-s)²]/ε².
Continuity on K gives maximizers. Compactness, comparison with the diagonal
and strictness force z,z′→z₀ and the penalty to tend to zero. For small ε
both maximizers are interior. Fixing one variable gives C¹ upper and lower
tests for u and v respectively. Put P=2(x-y)/ε². Their time penalty
terms cancel on subtraction, yielding
φ_t(z)+H₀(P+D_xφ(z),x)-H₀(P,y)≤0.
The two source bounds imply
φ_t(z)-C‖D_xφ(z)‖ ≤ C‖x-y‖(1+‖P‖).
The right side is C‖x-y‖+2C‖x-y‖²/ε², which tends to zero by the
penalty estimate. Pass to the limit. Every step is local on K; global
boundedness or uniform continuity on the entire cylinder is unnecessary.
This works for disconnected open time sets too, since K stays in one contact
neighborhood. At C=0 the same argument has identically zero error; moreover
the two assumptions force H₀ to be constant in x,p. There is no division
by C, so the endpoint is valid and correctly included.

The carrier is E=EuclideanSpace ℝ (Fin d), not an arbitrary normed space.
The momentum is E→L[ℝ]ℝ, isometrically identified with E by the Euclidean
inner product; its operator norm is exactly the Euclidean gradient norm.
Ordering space-time as (t,x), rather than (x,t), changes no quantifier.
For a differentiable test, Dφ(1,0) is its time derivative and
Dφ∘inr is the spatial covector. The `1` in ContDiff is C¹, and `∞` in
ContDiffOn is smoothness, not analyticity. The product's equivalent norm
changes neither local extrema nor differentiability. No project-defined
structure bundles are hidden in these types.

## Constants, nonvacuity, derivatives and traps

No new constant or witness appears in the conclusion. In particular its
speed is exactly the given C, with no factor depending on dimension, u,v,
or the test. Compact balls and maximizing sequences are proof-local objects
and may depend on the contact and φ. The Euclidean-dual operator norm agrees
isometrically with the source gradient norm, so this representation introduces
no dimension-dependent norm-comparison factor.

I=(0,1), H₀=0, u=v=0 and any C≥0 satisfy all hypotheses. The resulting
zero difference obeys the test inequality by Fermat at interior contacts.
Empty I is a legitimate empty-domain case; d=0 still gives a valid scalar
time comparison. No continuity of H₀ is missing: hHp and hHx imply its
joint continuity locally, although the displayed estimates are what the
proof uses. No boundedness or Lipschitz regularity of u,v is hidden.

Every derivative in the predicate is of a globally C¹ test. The target has
no integral, supremum, division or arbitrary choice. The ε denominators in
the proof are strictly positive approximation parameters, not quantities
whose zero fallback changes the statement. Compactness is finite-dimensional
compact-ball compactness and is not weak compactness from an L¹ bound.
There is no compact-support or L∞ duality claim; all target spaces are
explicit. The displayed PDE is exactly the front-propagation subsolution
condition and has the correct minus sign. No relevant registered misprint
changes the statement of Lemma 1.40.

## Mechanical warnings and scope of verification

`python3 tools/mfg.py coherence` was attempted without `--write`. It stopped
before producing warnings with `PermissionError: Operation not permitted`
opening `~/WorkLocal/lean4mfg/memory.lock`. Thus this report does
not claim a successful coherence run or an empty mechanically computed warning
list. The shared lock was not bypassed. The statement closure was checked
manually: its only project-defined predicates are `IsViscositySubsolution`,
`IsViscositySupersolution` and, where used, their conjunction
`IsViscositySolution`. Each has arguments d,I,H,u. None is a zero-argument
Prop, a hidden theorem assumption, or a structure with unexamined fields.
The remaining carriers, derivatives, topology and linear maps are Mathlib
objects. This addresses the disguised-theorem test in
`tools/coherence.py:disguised_theorems` by source inspection; machine-wide
coherence remains unverified. No compilation or kernel replay was requested
or performed, and generated formal-status labels are not treated as proof of
fidelity. No other auditor's comparison was consulted.
