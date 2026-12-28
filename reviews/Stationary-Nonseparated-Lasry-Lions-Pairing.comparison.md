# Fidelity comparison: Stationary-Nonseparated-Lasry-Lions-Pairing

Auditor: codex. Date: 2026-11-29.

## Source premises recorded before opening Lean or challenge

Local Ferreira–Gomes–Üçer manuscript literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, §2.4, Discussion on the Solution Concepts: the discounted first-order operator is A[m,u]=(-u-H(x,Du,m)+V, m-div(m DpH)-1). Its pairing uses the density and value differences. Standing Hamiltonian monotonicity gives nonnegativity; solution regularity and flux integrability are required for the weak transport tests. This does not directly print an ergodic second-order identity. The proposed stationary identity must instead be justified for every pair of periodic classical HJB/weak-FP solutions with identical data, normalized densities, and all admissible C² tests.

The citation locators above were collected from note metadata/fidelity lines only; the substantive note and Lean comparison follows after this source-first record. No substantive text or reasoning from another comparison was consulted. A later filename-selection command checked author/date prefixes of review files and printed note contents only; it did not display other comparison arguments.

## Binder and hypothesis table

Each row classifies a binder or hypothesis; the explanation includes its nested quantifiers. Fields of project bundles are expanded below. `ruled` classifications use the concrete-setting generalization policy in plan.md section 14 and the independent proof sketch in this comparison; they do not claim a new owner decision.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| d : ℕ | ruled | plan.md section 14: Concrete periodic Euclidean setting, including d=0. |
| γ : ℝ | ruled | plan.md section 14: Arbitrary discount coefficient; cancellation is algebraic. |
| ν : ℝ | ruled | plan.md section 14: Arbitrary diffusion coefficient; cancellation is algebraic. |
| H | ruled | plan.md section 14: Supplied real nonseparated Hamiltonian on all density arguments. |
| DpH | ruled | plan.md section 14: Supplied drift, not definitionally constrained to be a derivative. |
| V | ruled | plan.md section 14: Universally quantified data/candidate component of the generalized stationary system. |
| G | ruled | plan.md section 14: Universally quantified data/candidate component of the generalized stationary system. |
| u₁ | ruled | plan.md section 14: Universally quantified data/candidate component of the generalized stationary system. |
| u₂ | ruled | plan.md section 14: Universally quantified data/candidate component of the generalized stationary system. |
| m₁ | ruled | plan.md section 14: Universally quantified data/candidate component of the generalized stationary system. |
| m₂ | ruled | plan.md section 14: Universally quantified data/candidate component of the generalized stationary system. |
| lam₁ | ruled | plan.md section 14: Universally quantified data/candidate component of the generalized stationary system. |
| lam₂ | ruled | plan.md section 14: Universally quantified data/candidate component of the generalized stationary system. |
| hu₁_per | standing | Periodic value function. |
| hu₁_reg | excess | C² regularity, narrower than source Sobolev solutions. |
| hm₁_cont | excess | Continuous density, narrower than source Lebesgue solutions. |
| hu₂_per | standing | Periodic value function. |
| hu₂_reg | excess | C² regularity, narrower than source Sobolev solutions. |
| hm₂_cont | excess | Continuous density, narrower than source Lebesgue solutions. |
| hG_cont | excess | Continuous source, stronger than source bounded measurable data. |
| hH_cont | excess | For every C² u and every continuous real m, H(x,Du,m) continuous; includes zero/negative densities excluded by singular source models. |
| hDpH_cont | excess | For every such u,m and coordinate i, drift composition continuous; excludes source singular flux settings. |
| hlam_mass | ruled | plan.md section 14: Difference of constants times difference of cell masses is zero; exactly the compatibility needed for the generalized identity. |
| hHJB₁ | ruled | plan.md section 14: Equation for every x, not just a.e. |
| hFP₁ | ruled | plan.md section 14: Equation for every periodic C² test φ. |
| hFP₁: φ | standing | Every test function. |
| hFP₁: IsPeriodic φ | standing | Periodicity. |
| hFP₁: ContDiff ℝ 2 φ | standing | C² test class. |
| hHJB₂ | ruled | plan.md section 14: Equation for every x, not just a.e. |
| hFP₂ | ruled | plan.md section 14: Equation for every periodic C² test φ. |
| hFP₂: φ | standing | Every test function. |
| hFP₂: IsPeriodic φ | standing | Periodicity. |
| hFP₂: ContDiff ℝ 2 φ | standing | C² test class. |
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
| euclideanCell: d | standing | Unit periodic cell in dimension d. |
| euclideanCell: x | standing | Candidate point in the unit cell. |
| euclideanCell: i | standing | Every coordinate obeys 0 < x_i ≤ 1. |

## Source → note → Lean

The note exactly reproduces the actual signature and identity. In particular it does not falsely add periodicity of m, positivity of masses, unit normalization, or continuity of V; these are not Lean premises. The γ and ν coefficients can have either sign. There is no challenge and no hidden project bundle.

But the cited FGU §2.4 discusses an operator on Sobolev/Lebesgue solution spaces and nonseparated Hamiltonians whose density variable may be singular at zero. Its displayed argument concerns a discounted first-order system, with inequalities in the HJB equation on zero density. The note instead assumes global continuous compositions for every continuous real-valued m (including negative and zero functions), C² values, continuous densities/source and pointwise HJB equalities. Its Fidelity section never says that this is only a classical regular subclass and that the source also covers weak/singular cases. The second cited numerical example is also not a printed theorem of this generalized shape. For an unprinted auxiliary identity, the section 7 project-lemma disclosure/tag is absent as well.

Counterexample to source coverage: the standard logarithmic coupling gives H(x,p,m)=∥p∥²/2-log m on m>0. It satisfies the source pointwise monotonicity: its pairing is (log m₁-log m₂)(m₁-m₂)+(m₁+m₂)∥p₁-p₂∥²/2≥0. No finite real totalization at m=0 satisfies this note's hH_cont. Indeed in d=1 use u=0 and the continuous density test m(x)=x²; along nonzero x, H(x,0,m(x))=-2log|x| tends to +infinity at zero. There is no continuous real-valued extension there. This example is an obstruction to the claimed coverage of the source's density-dependent/singular framework, not a counterexample to the algebraic identity under its stronger hypotheses. The source Hamiltonian domain and monotonicity already establish the distinction; no claim that this particular Hamiltonian satisfies every growth hypothesis of an FGU existence theorem is needed.

## Independent proof, witnesses and vacuity

Let w=u₁-u₂. Subtract the two weak FP identities tested with w; the common G w cancels. Substitute γw-νΔw=-H₁+H₂-(λ₁-λ₂), obtained by subtracting HJB; the common V cancels pointwise without integrating V itself. This leaves the displayed pairing minus (λ₁-λ₂)∫(m₁-m₂). Integrability allows splitting the last integral, and hlam_mass removes it. Hence the target is mathematically correct for the larger algebraic range of γ,ν and for densities without positivity/periodicity. It does not require monotonicity or DpH being the derivative of H, and is not itself a uniqueness theorem.

There is no existential constant or witness. The same γ,ν,H,DpH,V,G must be used for both solutions; only λ,u,m may differ. Nonvacuity: all data zero, u₁=u₂=0 and m₁=m₂=1 meet the hypotheses. The compatibility condition is genuinely needed for the generalized system: at d=0, γ=ν=G=0, u₁=u₂=0, m₁=1,m₂=2,H(m)=m,V=0,λ₁=-1,λ₂=-2, HJB and FP hold but the pairing is -1 and the compatibility product is -1. This confirms the sign and necessity of that premise, not an accidental assumption of the conclusion.

## Definition and totalization checks

The project closure is `IsPeriodic f := ∀ k:Fin d→ℤ, ∀ x, f(x+k)=f(x)`; `partialDeriv i f x := fderiv ℝ f x (e_i)`; `spatialGrad` is the Euclidean vector of these partials; and `spatialLaplacian` is their iterated diagonal sum. These are actual coordinate derivatives under C² assumptions. Their only auxiliary binders are the dimension, function, evaluation point, coordinate index, and integer translation vector; no analytic premise is hidden. Periodicity is independent of a representative since integer translates have equal values. `euclideanCell d` is exactly the set of coordinates in (0,1]; it has volume one, including d=0. Continuity on all Euclidean space implies boundedness on the closed unit cube, hence genuine Bochner integrability over the cell; mere continuity on an open bounded set would not suffice. No `Classical.choose` defines the data or conclusions.

Global continuity of G and both H/drift compositions makes all FP and final integrands integrable on the closed-cell restriction. Thus an integral equal to zero is not exploiting the total integral fallback. The conclusion is an ordinary finite-dimensional real pairing. The text is readable as a classical auxiliary identity, but that accurate limited scope must be stated in Fidelity before passing it as a comparison with the cited weak-solution source.


## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`: 989 notes, 0 problems. No warning named this statement; in particular no argument-free Prop warning was printed for it. The global notice about 388 upstream declarations lacking notes is not a warning that this theorem assumes any of those declarations as an unproved proposition. The relevant project definitions were also inspected directly. No build, audit/approval recording, or Git write was performed. The conclusion here concerns fidelity, not a fresh kernel replay. No expected seeded-test verdicts were read.

The compact-support/restricted-measure trap, L-infinity duality trap, weak compactness in L1, and infinite-dimensional vector-target trap do not occur: the statements use concrete finite-dimensional real spaces, finite sums, classical derivatives, and/or cell integrals. Where applicable, the separate integrability and derivative checks above address the totalization traps.

Verdict: FAIL — True classical algebraic identity, but the stronger regularity/domain restrictions and unprinted project-lemma status are not disclosed under section 7.

Redacted on 29 November 2026: references to an unpublished manuscript, which the repository may not name, were removed from this comparison. Nothing else changed, and the verdict is unchanged.
