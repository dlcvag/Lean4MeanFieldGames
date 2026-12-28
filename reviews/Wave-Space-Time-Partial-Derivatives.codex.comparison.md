# Fidelity comparison — Wave-Space-Time-Partial-Derivatives

Auditor: codex. Date: 2026-11-30.

## Source premises (recorded before opening Lean or challenges)

Source: Evans2010.pdf, printed pp. 82–84, section 2.4.3. Local sources were inspected directly; no other comparison was read.

The source uses classical spatial and temporal derivatives of a C² wave solution on a space-time domain, with regularity up to the relevant boundary. In one space dimension the directions are (1,0) for x and (0,1) for t in coordinates (x,t). Interior derivatives are unique; a boundary interpretation requires a full-dimensional domain/unique limiting derivative. There is no source assertion that arbitrary sets give unique derivatives or that nonsmooth functions have classical derivatives equal to zero.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| u : ℝ × ℝ → ℝ, both definitions; one-dimensional spatial specialization, plan.md section 7 restricted cases and section 14 | ruled |
| s : Set (ℝ × ℝ), both definitions; domain for differentiation | source |
| p : ℝ × ℝ, both definitions | source |
| scalar field ℝ and directions (1,0),(0,1) | standing |

## Comparison

Verdict: PASS

Source against note: Evans pp. 82–84 uses classical derivatives of C² solutions on space-time domains. The note says explicitly that these wrappers use derivatives within a domain, distinguishes nonsmooth zero values from genuine derivatives, and explains nonuniqueness on thin sets. Its one-dimensional setting is explicit in the Statement and its identified use is one-dimensional wave energy and propagation, rather than a claim to state Evans's full n-dimensional theorem. The section 7 restricted-case rule and section 14 concrete calculus setting cover that specialization.

Note against Lean: `PDEBase/Spec/Hyperbolic/Wave.lean:84,90` evaluates `fderivWithin ℝ u s p` at (1,0) and (0,1), respectively. The order is (space,time), with no transposition. No extra derivative-existence or uniqueness assumption is hidden in these signatures, and there are no project-defined bundle fields. Inspecting Mathlib `Analysis/Calculus/FDeriv/Defs.lean:151` shows the precise implementation: choose zero if it is a valid within-derivative; otherwise choose a derivative when one exists; otherwise return zero.

Definition checks, separately:

- Body: PASS. Evaluation on the coordinate directions gives the stated partials of the chosen within-derivative.
- Carrier/type: PASS as total scalar-valued wrappers on ordinary R², with their mathematical derivative interpretation explicitly qualified.
- Representatives: PASS for ordinary functions; there are no quotient representatives. On a domain with unique derivative the values depend only on the local restriction of u to that domain.
- Characterization: PASS in the stated regularity/uniqueness regime. Differentiability within s plus UniqueDiffWithinAt forces the chosen derivative to be the actual linear differential. On an interior point this is the usual derivative; on a full-dimensional half-plane boundary it gives the one-sided time derivative when that regularity holds.
- Arbitrary choice: PASS with disclosed limitation. On thin sets there can be multiple derivative maps, and Classical.choose can select transverse components arbitrarily when zero is not a valid derivative. The Statement discusses this instead of asserting that these components are canonical. Nondifferentiable inputs return zero; that is not an existence theorem.

Independent interpretation check: for u(x,t)=a x+b t on the full plane, the derivative is (h,k)↦ah+bk, giving waveDx=a and waveDt=b. On convex rectangles of positive side lengths or the closed upper half-plane, the tangent directions span R² even at the boundary, ensuring uniqueness. The inspected `WaveEnergy.lean` regularity lemmas take both ContDiffOn and UniqueDiffOn. Thus the downstream interpretation has the required hypotheses rather than relying merely on a chosen derivative.

Thin-set diagnostic: at p=(0,0), s=R×{0}, u(x,t)=x, every map (h,k)↦h+ck is a derivative within s; zero is not one, and no intrinsic temporal derivative is specified by the restriction. The note acknowledges exactly this ambiguity. If instead s is a singleton, zero is a valid derivative and Mathlib deliberately selects it; this also agrees with the qualified description. These are not counterexamples to the note's current qualified claim. At points outside the closure of a domain, no classical derivative interpretation should be inferred; the source-use assertions concern points of the domain.

There are no integrals, divisions, exponents, output witnesses or constants. No compact-support confusion, vector-valued duality, L∞ representation or weak L¹ compactness claim occurs. This is readable one-dimensional derivative notation, not an auxiliary lemma presented as the wave theorem.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 because the built book and status editions are stale. Five warnings concern unrelated task statuses, and an aggregate notice reports 392 upstream declarations without notes. No warning for this note or its target closure, including a zero-argument Prop warning, was printed. No generated file was rewritten. This was a source/signature/body audit, without a new Lean build. No other comparison or seeded-test fixture was read.
