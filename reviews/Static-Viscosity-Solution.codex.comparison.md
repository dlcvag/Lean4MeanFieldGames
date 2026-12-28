# Fidelity comparison — Static-Viscosity-Solution

Auditor: codex. Date: 2026-12-05.

## Source reconstruction (written before opening notes, Lean, or challenges)

Source checked directly in `literature/books/Tran2021/`, against bibliography key `tranHamiltonJacobiEquationsTheory2021` (Tran, Hamilton–Jacobi Equations: Theory and Applications, AMS, 2021). No other comparison was read.

Definition 1.7 (`chapter1-HJ.tex`, lines 392–399) takes an open set Ω in real Euclidean n-space, a real function on Ω, and each x in Ω. D− and D+ quantify over all Euclidean covectors p and use, respectively, a nonnegative liminf and a nonpositive limsup of the first-order remainder divided by distance as y tends to x, y ≠ x. Definition 1.9 (lines 466–486) assumes Ω open, F continuous on Ω × ℝ × ℝⁿ, and u continuous on Ω. For every x in Ω and every p in D+u(x), the subsolution inequality is F(x,u(x),p) ≤ 0; for every p in D−u(x), the supersolution inequality is F(x,u(x),p) ≥ 0. A solution has both properties. There is no boundary condition in this definition. Remark 1.11 explicitly permits empty differentials to make the corresponding pointwise test vacuous.

The source solution predicate is exactly the conjunction of the two inequalities within the stated continuous/open setting; neither differentiability nor nonempty differentials are required.

## Verdict

Verdict: PASS — the definition, its stated scope, and its R13 extension agree with the inspected Lean.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, finite real Euclidean dimension; the zero-dimensional case is checked below | ruled (plan.md section 14, The setting; proof sketch below) |
| `Ω : Set (EuclideanSpace ℝ (Fin n))`, arbitrary domain rather than necessarily open | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| `F : ℝⁿ → ℝ → ℝⁿ → ℝ`, total equation with no bundled continuity | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| `u : ℝⁿ → ℝ`, total function with no bundled continuity | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Relative-differential helper carrier `E : Type*`, instantiated here as `EuclideanSpace ℝ (Fin n)` | typing |
| Helper instance `[NormedAddCommGroup E]`, the ordinary Euclidean additive normed group | typing |
| Helper instance `[InnerProductSpace ℝ E]`, the ordinary Euclidean real inner product | typing |
| Helper parameter `Ω : Set E`, the same domain as the predicate | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Helper parameter `u : E → ℝ`, the same function as the predicate | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Helper parameter `x : E`, the point tested by the predicate | source |
| D+ test: universally quantified `x : ℝⁿ` | source |
| D+ test: hypothesis `x ∈ Ω` | source |
| D+ test: universally quantified `p : ℝⁿ` | source |
| D+ test: hypothesis `p ∈ frechetSuperdiffWithin Ω u x`, with relative rather than ambient differential | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| D+ helper set-comprehension binder `p : E` | source |
| D+ helper: universally quantified `ε : ℝ` | source |
| D+ helper: hypothesis `0 < ε` | source |
| D+ helper: eventual binder `y : E` along `𝓝[Ω] x`; equivalently some radius δ>0, then every y∈Ω with distance less than δ | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| D− test: universally quantified `x : ℝⁿ` | source |
| D− test: hypothesis `x ∈ Ω` | source |
| D− test: universally quantified `p : ℝⁿ` | source |
| D− test: hypothesis `p ∈ frechetSubdiffWithin Ω u x`, with relative rather than ambient differential | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| D− helper set-comprehension binder `p : E` | source |
| D− helper: universally quantified `ε : ℝ` | source |
| D− helper: hypothesis `0 < ε` | source |
| D− helper: eventual binder `y : E` along `𝓝[Ω] x`; equivalently some radius δ>0, then every y∈Ω with distance less than δ | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026 static-viscosity entry) |
| Solution conjunction, first component `IsStaticViscositySubsolution Ω F u` | source |
| Solution conjunction, second component `IsStaticViscositySupersolution Ω F u` | source |

## Source → note → Lean

The note explicitly discloses both departures from Tran: the test is defined on arbitrary sets using relative differentials, and continuity of u and F remains outside the predicate. Those are authorized by R13, whose text I checked in `pending_decisions.md` and the dated entry in `docs/SPEC_CHANGES.md`. They are not excess assumptions and are not silently being attributed to Tran. The note's Statement matches the definition's outer binders, universal quantifiers and inequality signs. These definitions have no challenge target, as the audit request says. The proof of the open-set identification is given below; the n=0 extension has a direct finite-dimensional interpretation and requires no analytical theorem.

## Separate definition verdicts

- Body: PASS. The subsolution uses the upper differential and ≤0; the supersolution uses the lower differential and ≥0; the solution is their conjunction.
- Carrier/type: PASS. Real Euclidean functions and equations are exactly the source types, with total-function and arbitrary-set conventions explicitly covered by R13.
- Independence of representatives: PASS. Agreement of u on Ω preserves the predicate, by the direct within-filter argument below. There is no quotient-type ambiguity.
- Characterization: PASS for the defining formula. On open Ω with continuous u and F it is exactly the source definition, not merely a sufficient condition. Outside that setting it is the disclosed R13 extension.
- Arbitrary choices/junk values: PASS. No choice of extension, derivative fallback, or selected witness enters the body.

The Behaviour assertion that the equation holds at ambient differentiability points is a necessary-condition assertion and is correct even on arbitrary Ω: the derivative is an ambient differential, hence also a relative one, so both inequalities apply. It does not assert the converse at boundary points. The displayed ±absolute-value examples have precisely the stated differentials and signs. There is no weakened target or lost conclusion in this conjunction definition. Generality serves the R13 local-on-Ω convention, and every binder has an ordinary mathematical reading.

## Expanded definitions, vacuity, and traps

I unfolded the predicates and both `frechetSuperdiffWithin` and `frechetSubdiffWithin` in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean`, and checked the ambient definitions in `lean/AnalysisBase/Spec/Convex/FrechetDifferentials.lean`. There is no project-defined structure or bundle in these statement closures: the solution is an ordinary conjunction, and the two differential sets are explicit epsilon predicates. `IsCoerciveStaticHamiltonian`, although present in the same file, is not used; none of its fields is a hidden hypothesis. The table includes the helper binders and all point/test/error quantifiers, rather than treating those definitions as opaque.

For x∈Ω, if two total functions agree on Ω, their values at x and at every y considered by `𝓝[Ω] x` agree. Thus the relative differentials and the predicates agree. No extension outside Ω, quotient representative, almost-everywhere representative, or arbitrary choice affects them. On an open Ω, Ω is a neighbourhood of every tested x, so `𝓝[Ω] x = 𝓝 x`. Dividing the error inequality by the positive distance for y≠x gives precisely Tran's limsup/liminf condition. Conversely that condition gives the epsilon inequality eventually. The extra test y=x is an identity; it imposes no condition. This also proves the claimed open-set identification independently of the bridge lemmas in `StaticViscosity.lean`.

At an isolated x∈Ω every p belongs to both relative differentials, so both predicates really test all p there. On Ω=∅ all pointwise tests are vacuous, as a PDE on the empty domain should be. In dimension zero the unique vector is 0 and both differential sets at the unique point are {0}: no undefined direction or division is being used. In positive dimension empty differentials at corners create only the intentional pointwise vacuity described by Tran. For arbitrary Ω, F=0 supplies nontrivial satisfiable examples with every u; on Ω=ℝⁿ and u=0, F=1 fails the subsolution test and F=−1 fails the supersolution test. Thus the predicates are neither automatically true nor automatically false.

There is no `Classical.choose`, integral, infimum, supremum, or derivative fallback in these definitions, and the epsilon formulation contains no division. They use the local Fréchet differential, not the global convex subdifferential. The vector target has the required finite-dimensional real Euclidean structure. Compact-support/relative-measure density, L∞ duality, and L¹ weak compactness do not occur here; none of those known traps is invoked.

## Mechanical checks and limits

Ran `python3 -B tools/mfg.py coherence` without `--write`. It exited 1 (1045 notes, 86 project-wide problems). There were no argument-free-Prop warnings for this note. It did report the missing standalone notes for the relative-differential dependency/dependencies named below. I inspected their full bodies in this comparison; the missing notes remain a separate coherence/landing defect, not evidence that a mathematical inequality is false. No coherence success or new kernel build is claimed. No audit, approval, review, git write, or export was run. The requested existing-version fingerprints are left to the caller, as instructed.

Relevant coherence findings: `PDEBase.HamiltonJacobi.frechetSuperdiffWithin` has no note, `PDEBase.HamiltonJacobi.frechetSubdiffWithin` has no note.
