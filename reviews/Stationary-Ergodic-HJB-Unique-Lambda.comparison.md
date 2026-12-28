# Fidelity comparison: Stationary-Ergodic-HJB-Unique-Lambda

Auditor: codex. Date: 2026-11-29.

## Source premises recorded before opening Lean or challenge

Local GPV, literature/books/GomesPimentelVoskanyan2016.pdf, Chapter 3, (3.2), printed p.19: periodic stationary pairs (u,Hbar), with real Hbar and u:T^d→R, solve -epsilon Delta u+H(x,Du)=Hbar. Chapter 1 supplies the diffusion convention epsilon≥0. The classical comparison argument of Proposition 3.1 uses maxima/minima and equality of gradients there. The displayed stationary equation itself does not print a uniqueness theorem. Candidate stationary uniqueness is for every two classical solutions with the same Hamiltonian and diffusion; only their constants can be equal without normalizing u.

The citation locators above were collected from note metadata/fidelity lines only; the substantive note and Lean comparison follows after this source-first record. No substantive text or reasoning from another comparison was consulted. A later filename-selection command checked author/date prefixes of review files and printed note contents only; it did not display other comparison arguments.

## Binder and hypothesis table

Each row classifies a binder or hypothesis; the explanation includes its nested quantifiers. Fields of project bundles are expanded below. `ruled` classifications use the concrete-setting generalization policy in plan.md section 14 and the independent proof sketch in this comparison; they do not claim a new owner decision.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| d : ℕ | standing | Concrete Euclidean dimension. |
| ν : ℝ | ruled | plan.md section 14: Nonnegative constant diffusion; maximum-principle sketch below. |
| hν : 0 ≤ ν | ruled | plan.md section 14: Includes the first-order endpoint ν=0. |
| H | ruled | plan.md section 14: Arbitrary real Hamiltonian evaluated at equal gradients at an extremum. |
| V | ruled | plan.md section 14: Arbitrary common right-hand side, cancels before any regularity argument. |
| u₁ | source | Universally quantified real function on Euclidean space. |
| u₂ | source | Universally quantified real function on Euclidean space. |
| lam₁ | source | Real solution constant, universally quantified. |
| lam₂ | source | Real solution constant, universally quantified. |
| hu₁_per | standing | Integer periodicity of u₁. |
| hu₁_reg | standing | C² classical regularity of u₁. |
| hHJB₁ | ruled | plan.md section 14: Equation for every x; same H,V,ν. |
| hu₂_per | standing | Integer periodicity of u₂. |
| hu₂_reg | standing | C² classical regularity of u₂. |
| hHJB₂ | ruled | plan.md section 14: Equation for every x; same H,V,ν. |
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

The human Statement and the actual Lean signature agree, including the unrestricted H,V, the signs, the two independent universally quantified solutions, and the ν=0 and d=0 cases. There is no challenge. GPV (1.3) is a time-dependent system and (3.2) displays a stationary equation. Neither is a printed uniqueness assertion. The note calls this a “stationary counterpart” but does not plainly identify the uniqueness result as an unprinted project consequence and lacks the required `project-lemma` tag (plan.md §7). It can be repaired by documenting it as such; no theorem weakening is needed.

The concrete attribution mismatch is checkable at the cited locations: (1.3) is a time-dependent MFG system, while (3.2) is the single-pair equation -εΔu+H(x,Du)=Hbar. Neither passage asserts the two-pair uniqueness implication attributed here. This failure is documentary; there is no mathematical counterexample to the Lean implication, as the independent proof below demonstrates. In particular, u₁=0 and u₂=1 with H=V=ν=λ₁=λ₂=0 is a nonuniqueness example for u, not a refutation of uniqueness of λ; those claims must not be confused.

## Independent mathematical check

At a maximum of w=u₁-u₂ the gradients agree and Δw≤0. Subtracting equations gives λ₁-λ₂=νΔw≤0. Reverse the solutions to obtain the opposite inequality. The torus singleton d=0 gives the same equality directly. The conclusion contains no existential witness or estimate constant; the unique λ is relative to fixed H,V,ν, not universal across data. With H=V=0, ν=0, u₁=u₂=0 and both λ=0 the hypotheses hold. No integral or division is present.

The project closure is `IsPeriodic f := ∀ k:Fin d→ℤ, ∀ x, f(x+k)=f(x)`; `partialDeriv i f x := fderiv ℝ f x (e_i)`; `spatialGrad` is the Euclidean vector of these partials; and `spatialLaplacian` is their iterated diagonal sum. These are actual coordinate derivatives under C² assumptions. Their only auxiliary binders are the dimension, function, evaluation point, coordinate index, and integer translation vector; no analytic premise is hidden. Periodicity is independent of a representative since integer translates have equal values. `euclideanCell d` is exactly the set of coordinates in (0,1]; it has volume one, including d=0. Continuity on all Euclidean space implies boundedness on the closed unit cube, hence genuine Bochner integrability over the cell; mere continuity on an open bounded set would not suffice. No `Classical.choose` defines the data or conclusions.



## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`: 989 notes, 0 problems. No warning named this statement; in particular no argument-free Prop warning was printed for it. The global notice about 388 upstream declarations lacking notes is not a warning that this theorem assumes any of those declarations as an unproved proposition. The relevant project definitions were also inspected directly. No build, audit/approval recording, or Git write was performed. The conclusion here concerns fidelity, not a fresh kernel replay. No expected seeded-test verdicts were read.

The compact-support/restricted-measure trap, L-infinity duality trap, weak compactness in L1, and infinite-dimensional vector-target trap do not occur: the statements use concrete finite-dimensional real spaces, finite sums, classical derivatives, and/or cell integrals. Where applicable, the separate integrability and derivative checks above address the totalization traps.

Verdict: FAIL — True consequence of the stationary equation, but no printed uniqueness source is identified and the section 7 project-lemma requirements are unmet.
