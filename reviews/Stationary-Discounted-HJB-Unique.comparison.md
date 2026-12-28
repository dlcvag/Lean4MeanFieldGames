# Fidelity comparison: Stationary-Discounted-HJB-Unique

Auditor: codex. Date: 2026-11-29.

## Source premises recorded before opening Lean or challenge

Evans, Partial Differential Equations (2010), §10.4, Problems 10–11, printed p.605 (PDF p.616), checked in literature/books/foundations/Evans2010.pdf, including the rendered page. For fixed control set A and controlled vector field f and running cost r under §10.3 boundedness/Lipschitz conventions, for each x in R^n and each measurable control on [0,infinity), solve the controlled ODE. Fix a discount lambda>0; take the infimum over controls of the discounted cost. Problem 10 asks boundedness and Lipschitz/Hölder regularity of this particular value function; Problem 11 asks that it solve lambda u - min_a(f(x,a)·Du+r(x,a))=0 in viscosity sense. These exercises do not state uniqueness for arbitrary periodic second-order equations. That distinction must survive the comparison.

The citation locators above were collected from note metadata/fidelity lines only; the substantive note and Lean comparison follows after this source-first record. No substantive text or reasoning from another comparison was consulted. A later filename-selection command checked author/date prefixes of review files and printed note contents only; it did not display other comparison arguments.

## Binder and hypothesis table

Each row classifies a binder or hypothesis; the explanation includes its nested quantifiers. Fields of project bundles are expanded below. `ruled` classifications use the concrete-setting generalization policy in plan.md section 14 and the independent proof sketch in this comparison; they do not claim a new owner decision.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| d : ℕ | standing | Concrete Euclidean dimension. |
| γ : ℝ | source | Discount parameter. |
| hγ : 0 < γ | source | Positive discount. |
| ν : ℝ | ruled | plan.md section 14: Nonnegative constant diffusion; maximum-principle sketch below. |
| hν : 0 ≤ ν | ruled | plan.md section 14: Includes the first-order endpoint ν=0. |
| H | ruled | plan.md section 14: Arbitrary real Hamiltonian evaluated at equal gradients at an extremum. |
| V | ruled | plan.md section 14: Arbitrary common right-hand side, cancels before any regularity argument. |
| u₁ | source | Universally quantified real function on Euclidean space. |
| u₂ | source | Universally quantified real function on Euclidean space. |
| hu₁_per | excess | Integer periodicity of u₁. |
| hu₁_reg | excess | C² classical regularity of u₁. |
| hHJB₁ | ruled | plan.md section 14: Equation for every x; same H,V,ν,γ. |
| hu₂_per | excess | Integer periodicity of u₂. |
| hu₂_reg | excess | C² classical regularity of u₂. |
| hHJB₂ | ruled | plan.md section 14: Equation for every x; same H,V,ν,γ. |
| IsPeriodic: k : Fin d → ℤ | standing | Every integer translation. |
| IsPeriodic: x | standing | Every Euclidean point. |
| partialDeriv: d | typing | Dimension inherited from the statement. |
| partialDeriv: i : Fin d | typing | Every coordinate direction. |
| partialDeriv: f | typing | The differentiated function, inherited from u or a test. |
| partialDeriv: x | typing | Derivative evaluation point. |
| spatialGrad: d | typing | Coordinate assembly; inherited d; no added hypothesis. |
| spatialGrad: u | typing | Coordinate assembly; inherited u; no added hypothesis. |
| spatialGrad: x | typing | Coordinate assembly; inherited x; no added hypothesis. |
| spatialLaplacian: d | typing | Classical Hessian trace; inherited d; no added hypothesis. |
| spatialLaplacian: u | typing | Classical Hessian trace; inherited u; no added hypothesis. |
| spatialLaplacian: x | typing | Classical Hessian trace; inherited x; no added hypothesis. |

## Source → note → Lean

The human Statement and the actual Lean signature agree, including the unrestricted H,V, the signs, the two independent universally quantified solutions, and the ν=0 and d=0 cases. There is no challenge. The citation does not substantiate the claimed theorem: Evans's two exercises concern a deterministic discounted control value function on R^n and its viscosity equation, not periodic C² uniqueness with diffusion. Neither the Fidelity section nor tags identify this as a project lemma without a printed source. The periodicity/C² restrictions do not qualify for the section 7 restricted-case exception because Fidelity never states what the exercises actually establish and what is omitted.

Concrete counterexample to source coverage (not to the true uniqueness implication): take one control, f=0, r(x)=sin x, γ=1. Evans's bounded Lipschitz data yield u(x)=sin x. It is a smooth discounted value function on R, but it is not integer-periodic and thus cannot instantiate the note. This is an actual source-admissible example lost by the purported attribution.

## Independent mathematical check

For w=u₁-u₂, choose a maximum on the compact periodic cell. At that point Dw=0 and Δw≤0, so the H terms cancel and γw=νΔw≤0. Thus u₁≤u₂; swapping indices yields equality. No regularity of H or V is needed for this argument. The conclusion contains no witness or estimate constant and depends on exactly the common equation data. A nonvacuous example is γ=1, ν=0, H=V=u₁=u₂=0. There are no integrals, logarithms or divisions in the target.

The project closure is `IsPeriodic f := ∀ k:Fin d→ℤ, ∀ x, f(x+k)=f(x)`; `partialDeriv i f x := fderiv ℝ f x (e_i)`; `spatialGrad` is the Euclidean vector of these partials; and `spatialLaplacian` is their iterated diagonal sum. These are actual coordinate derivatives under C² assumptions. Their only auxiliary binders are the dimension, function, evaluation point, coordinate index, and integer translation vector; no analytic premise is hidden. Periodicity is independent of a representative since integer translates have equal values. `euclideanCell d` is exactly the set of coordinates in (0,1]; it has volume one, including d=0. Continuity on all Euclidean space implies boundedness on the closed unit cube, hence genuine Bochner integrability over the cell; mere continuity on an open bounded set would not suffice. No `Classical.choose` defines the data or conclusions.



## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`: 989 notes, 0 problems. No warning named this statement; in particular no argument-free Prop warning was printed for it. The global notice about 388 upstream declarations lacking notes is not a warning that this theorem assumes any of those declarations as an unproved proposition. The relevant project definitions were also inspected directly. No build, audit/approval recording, or Git write was performed. The conclusion here concerns fidelity, not a fresh kernel replay. No expected seeded-test verdicts were read.

The compact-support/restricted-measure trap, L-infinity duality trap, weak compactness in L1, and infinite-dimensional vector-target trap do not occur: the statements use concrete finite-dimensional real spaces, finite sums, classical derivatives, and/or cell integrals. Where applicable, the separate integrability and derivative checks above address the totalization traps.

Verdict: FAIL — Correct classical uniqueness statement, but the cited exercises do not state it and the required restricted-case/project-lemma disclosure is absent.
