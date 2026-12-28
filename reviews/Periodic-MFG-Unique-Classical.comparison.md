# Fidelity comparison: Periodic-MFG-Unique-Classical

Auditor: codex (OpenAI). Date: 2026-11-29. Independent source-first review; no other comparison consulted.

## Source reconstruction (recorded first)

Source premises reconstructed before opening the Lean or challenge: `literature/books/GomesPimentelVoskanyan2016.pdf`, Chapter 1 section 1.1.5, Theorem 1.3, printed p.13, with (1.1)–(1.2), and the periodic convention on p.12. For a fixed horizon T>0 and fixed diffusion, two classical solutions of the same quadratic-Hamiltonian MFG have the same initial density and terminal value. Densities are nonnegative probability densities. The coupling is strictly Lasry–Lions monotone for every distinct admissible pair of densities, as in (1.22). Subtract the two HJB and FP equations, multiply by the opposite differences and integrate over the torus and time. Periodicity cancels boundary flux; the diffusion terms cancel by integration by parts. Strict monotonicity yields equality of densities; HJB comparison (Proposition 3.1, p.19, equations on [0,T)) with the common terminal datum yields equality of values. The proof uses the ordinary identity integral v Delta u = - integral Du dot Dv for periodic u in C2 and v in C1. This identity is an auxiliary calculus lemma, not separately numbered here. The printed uniqueness theorem is quadratic; a general convex time-dependent Hamiltonian, nonnegative rather than positive diffusion, and pair-specific spacetime monotonicity require an independent justification.

## Further source convention check

GPV's preface, printed p.3, says the book works with classical solutions, described as C-infinity or at least regular enough. In particular, printed p.9 explicitly takes epsilon>=0 in (1.1), and calls the epsilon=0 system first order on p.10. Thus the note's claim to generalize from strictly positive viscosity is inaccurate: zero viscosity is already in the source. These convention checks refine the initial reconstruction and were made from the source itself, not another review.

## Comparison and verdict

Verdict: FAIL

The actual Lean theorem is a correct uniqueness statement for its explicitly stronger smoothness regime, and the note's Statement faithfully prints that regime. It is not a full generalization of the cited source uniqueness theorem: all four candidate functions must be globally jointly C2 on R×R^d. The source's sufficiently regular first-order classical solutions are not all C2. The note's Fidelity discussion does not identify that loss of source coverage or a ruling authorizing it. Global smoothness of an ambient extension is also stronger than merely being classical on the finite cylinder. This failure concerns excess premises/source coverage, not the truth of the Lean implication.

Counterexample to source coverage: use the one-dimensional unit torus, T=1, nu=0, V=0 and the source quadratic Hamiltonian H₀(p)=p²/2, DpH₀=p. In the coordinate neighborhood (-1/4,1/4) of the torus origin, let f(x)=chi(x)|x|^(3/2), where chi is a smooth cutoff equal to one near 0 and supported in (-1/8,1/8); extend f periodically. Then f is C1 and is not C2 at 0. Choose a nonnegative smooth periodic probability density m₀ supported in (1/3,2/3), and define the continuous local coupling

    F(x,r) = (f′(x))²/2 + r - m₀(x).

It is strictly increasing in r; for distinct continuous densities the Lasry–Lions pairing equals integral (m₁-m₂)²>0. Set u(t,x)=f(x), m(t,x)=m₀(x), with terminal datum f and initial datum m₀. These are pointwise classical solutions of the first-order system: -u_t+(u_x)²/2=F(x,m₀), while m_t-(m u_x)_x=0 since m₀ f′ is identically zero. The flux is smooth (zero), so its divergence is a genuine derivative even at 0. All first-order terms exist continuously; no viscosity/Laplacian term is needed when nu=0. These are precisely regular-enough first-order solutions in the source's convention, but `hu₁_reg`/`hu₂_reg` cannot hold for two copies of u. There is no C2 representative agreeing with f on the torus. This refutes the claim of unrestricted source coverage, not uniqueness: the two candidates may be the same solution.

The density regularity rows are marked excess as well because the signature demands the same global joint C2 regularity of densities even in first-order equations, which only require the time derivative and the divergence of the flux. For a separate density example, take u=0, nu=0, H₀=p²/2, a positive periodic C1 non-C2 probability density m₀ (for instance 1+epsilon times a mean-zero periodic C1 cusp, with epsilon small), and F(x,r)=r-m₀(x). The stationary pair (0,m₀) solves both equations classically and has strictly monotone continuous coupling, but violates the density C2 premise. The source only assumes continuous F, so no missing source smoothness of F repairs either exclusion.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | standing | Periodic Euclidean dimension; the zero-dimensional case is harmless. |
| T : ℝ | source | Common time horizon. |
| ν : ℝ | source | Diffusion coefficient; source p.9 already permits zero. |
| hT : 0<T | source | Positive horizon. |
| hν : 0≤ν | source | Exactly the source diffusion range, not a new relaxation. |
| H₀ | ruled | plan.md section 14: concrete convex Hamiltonian generalization of the quadratic equation; independent pairing proof below. |
| DpH₀ | ruled | plan.md section 14: supporting gradient field in the generalized convex equation, verified below. |
| F | source | Local coupling case explicitly described as analogous on source p.13; time dependence is permitted by the proof below under plan.md section 14. |
| u₁ | source | First candidate value function. |
| u₂ | source | Second candidate value function. |
| m₁ | source | First candidate density. |
| m₂ | source | Second candidate density. |
| hu₁_per | standing | For every t in [0,T], integer-periodic spatial slice. |
| hu₁_reg : global joint C² | excess | The source needs sufficient classical regularity for its equations; global joint C2 is a stronger requirement, especially at ν=0. No recorded restriction in docs/SPEC_CHANGES.md or plan.md section 14 authorizes discarding the source example below. |
| hu₂_per | standing | For every t in [0,T], integer-periodic spatial slice. |
| hu₂_reg : global joint C² | excess | The source needs sufficient classical regularity for its equations; global joint C2 is a stronger requirement, especially at ν=0. No recorded restriction in docs/SPEC_CHANGES.md or plan.md section 14 authorizes discarding the source example below. |
| hm₁_per | standing | For every t in [0,T], integer-periodic spatial slice. |
| hm₁_reg : global joint C² | excess | The source needs sufficient classical regularity for its equations; global joint C2 is a stronger requirement, especially at ν=0. No recorded restriction in docs/SPEC_CHANGES.md or plan.md section 14 authorizes discarding the source example below. |
| hm₂_per | standing | For every t in [0,T], integer-periodic spatial slice. |
| hm₂_reg : global joint C² | excess | The source needs sufficient classical regularity for its equations; global joint C2 is a stronger requirement, especially at ν=0. No recorded restriction in docs/SPEC_CHANGES.md or plan.md section 14 authorizes discarding the source example below. |
| hm₁_nonneg | source | Pointwise nonnegativity of the first density on the closed interval. |
| hm₂_nonneg | source | Pointwise nonnegativity of the second density on the closed interval. |
| hm₀_eq | source | Same prescribed initial density, for all spatial points. |
| huT_eq | source | Same prescribed terminal value, for all spatial points. |
| hH₀_cont | ruled | plan.md section 14: continuity of the generalized Hamiltonian; source quadratic Hamiltonian has this. |
| hDpH₀_c1 | ruled | plan.md section 14: C1 vector field for the classical divergence in the generalized equation; the source field p is smooth. |
| hDpH₀_per | standing | Periodic coefficient/flux convention, for every momentum and interior time. |
| hF_cont | source | Source continuous coupling, with a continuous extension to negative densities and outside the time interval used as an ambient representative. |
| hH₀_conv | ruled | plan.md section 14: every p,q obey the supporting-plane inequality; generalizes the quadratic nonnegative Bregman remainder. |
| hF_strict | ruled | plan.md section 14: pair-specific integrated strictness is the precise weaker premise the Lasry–Lions proof uses; independent justification below. |
| hHJB₁ | source | First Hamilton–Jacobi equation for every x and t in [0,T), consistent with source Proposition 3.1. |
| hHJB₂ | source | Second Hamilton–Jacobi equation on the same region. |
| hFP₁ | source | First Fokker–Planck equation for all x and t in (0,T). |
| hFP₂ | source | Second Fokker–Planck equation for all x and t in (0,T). |
| t (both universal conclusions) | source | Every t in the closed interval, including both endpoints. |
| t ∈ [0,T] (conclusion restriction) | source | The complete source time domain. |
| x (both universal conclusions) | source | Every spatial point, not only almost every point. |
| k,x (IsPeriodic body) | standing | All integer translations at all spatial points. |
| i,x (partialDeriv/spatialLaplacian/spatialGrad bodies) | typing | Coordinate indices and evaluation points of the ordinary derivatives. |
| i (euclideanCell body) | typing | All coordinates in the fixed cell (0,1]^d. |

Independent proof check of the mathematical generalization in the admitted C2 regime: let delta u=u₁-u₂, delta m=m₁-m₂. Differentiate the cell integral of delta u delta m. Substitute HJB and FP and integrate each diffusion/flux term by parts. Spatial periodicity cancels opposite faces and the two diffusion contributions cancel. The common initial density and terminal value make the time-boundary pairing zero. The remaining identity is

    integral_space-time (F(m₁)-F(m₂))(m₁-m₂)
    + integral_space-time [m₁ B_H(p₂,p₁)+m₂ B_H(p₁,p₂)] = 0,

where p_k=Du_k and B_H(q,p)=H₀(q)-H₀(p)-DpH₀(p)·(q-p). The supporting-plane hypothesis makes both remainders nonnegative, and m_k>=0 preserves the sign. Pair-specific strictness therefore forces equality of densities at every time/point. It is not equality assumed in disguise: it follows from ordinary pointwise strictly increasing couplings, and the pairing identity provides the contradictory nonpositive integral independently. Given equal densities, compare the two HJB equations backward from the common terminal value. At a positive maximum of a strict time-perturbed difference, the two spatial gradients coincide and the Hamiltonians cancel, while nu>=0 supplies the second-order sign. This yields equality of values without strict convexity, a normalization of u, or a positive lower bound on m. These arguments justify the convex/time-dependent generalization under plan.md section 14, but do not justify discarding less regular source solutions.

There is no hidden free choice of DpH₀: for each fixed t,x, the supporting inequality at p and p+h gives lower and upper bounds for H₀(p+h)-H₀(p) by DpH₀(p)·h and DpH₀(p+h)·h. Continuity of DpH₀ squeezes the remainder to o(||h||), so it really is the gradient on interior times. Thus no separate derivative equation is missing in the statement. Dropping mass-one normalization is a legitimate strengthening: the displayed proof never uses it. The local-coupling scope is explicitly printed in the note and is expressly mentioned as analogous in the source; the theorem does not formalize arbitrary nonlocal couplings.

Note-to-Lean check: the production signature in `lean/MFG/Uniqueness/TimeDependent.lean:790` matches every displayed premise, the [0,T) versus (0,T) distinction, and both pointwise conclusions. The strictness premise integrates over open time and the half-open unit cell; continuity and periodicity ensure that any unequal endpoint or spatial representative is detectable on a positive-measure interior neighborhood. The conclusion has no existential constants or witnesses and no claim of equality beyond [0,T]. There is no challenge for this declaration in the requested scope.

Definition/junk checks: `IsPeriodic`, `partialDeriv`, `euclideanCell` were opened in `AnalysisBase.Spec.Domains.Torus`; `spatialLaplacian` and `spatialGrad` in `MFG.Spec.Uniqueness.Basic`. They are literal lattice periodicity, coordinate Fréchet derivatives, the unit cell, the coordinate Laplacian and Euclidean gradient. There is no hidden project bundle or fixed Prop. In the admitted C2 regime all derivatives are genuine, and all pairing integrands are continuous on compact closures, so the cell/time integrals are actual finite integrals. Their values do not rely on a zero fallback. Integer periodicity of DpH₀ and u makes the flux periodic. The statement contains no representatives chosen by Classical.choose, no division, and no support/duality/weak-compactness inference. Dimension zero gives zero spatial sums and a valid scalar-time argument, not a positive-dimensional integral mistaken for zero.

Nonvacuity: u₁=u₂=0, m₁=m₂=1, H₀=||p||²/2, DpH₀=p and F(t,x,r)=r-1 satisfy the complete Lean premise list for T=1 and any nu>=0. The strictness implication is appropriately vacuous only when the densities already agree. The theorem still concludes both density and value uniqueness; the defect is its regularity restriction relative to the source, not a weak equality conclusion or failure of the pairing method.

Mechanical check: `mfg.py coherence` printed no warning for this declaration or nullary Prop. It exited 1 for the stale ledger, with unrelated task warnings and an aggregate upstream-note count. The note's explanation for omitting a challenge is outdated because the spatial operators now live in Spec. No build, source edit, audit record, or fresh kernel check was made. Recommended resolution is to separate the accurately scoped C2 theorem from the broader source claim, obtain an explicit scope ruling, or weaken regularity with the required genuine-derivative premises; this audit changed none of those contracts.
