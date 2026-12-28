# Fidelity comparison: Adjoint-Conserved-Quantities

Auditor: codex. Scope: the requested statement and its defining predicates.

## Source premises reconstructed first

GPV, literature/books/GomesPimentelVoskanyan2016.pdf, §5.2, printed pp. 52–53: H and F are C¹ functions of (x,p); Hamilton's equations are x′=-D_pH, p′=D_xH; {F,H}=D_xF·D_pH-D_pF·D_xH. Proposition 5.5 takes u ∈ C²(T^d×[0,T]) solving -u_t+H(x,Du)=0 and an adjoint solution ρ_t-div(D_pH(x,Du)ρ)=0. For a conserved F, equivalently vanishing Poisson bracket for every (x,p), the derivative of the pairing of F(x,Du) with ρ is zero. H is the particular case F=H. Periodic spatial integration is required by the surrounding torus setting and integration by parts; the printed R^d integral would generally diverge for periodic functions. No Dirac condition is stated in Proposition 5.5 itself. No uniform estimate constant is involved.

These source premises were recorded before opening the target Lean or challenge and before reading the full note.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| T : ℝ | source |
| hT : 0 < T | source |
| u : R^d × ℝ → ℝ | source |
| ρ : R^d × ℝ → ℝ | source |
| H : R^d × R^d → ℝ | source |
| F : R^d × R^d → ℝ; only in conserved_quantity | source |
| hu : joint C² on the slab | source |
| hu_per : periodic u | standing |
| hρ : joint C¹ on the slab | ruled (plan.md section 7, disclosed classical regularity restriction) |
| hρ_per : periodic ρ | standing |
| hH : H is C², stronger than the printed C¹ | ruled (plan.md section 7, disclosed classical regularity restriction) |
| hH_per : H periodic in x for every momentum | standing |
| hF : F is C¹; only in conserved_quantity | source |
| hF_per : F periodic in x for every momentum | standing |
| h_hj : -u_t+H(x,Du)=0 throughout the closed slab | source |
| h_adj : ρ_t-div(D_pH(x,Du)ρ)=0 throughout the closed slab | source |
| hpoisson : {H,F}(x,p)=0 for all x,p; only in conserved_quantity | source |
| x : R^d in the equations; every spatial point | source |
| p : R^d in hpoisson and coefficient periodicity; every momentum | source |
| t : ℝ in slice hypotheses; t ∈ Icc 0 T | source |
| t : ℝ in conclusion; t ∈ Ioo 0 T | source |
| IsPeriodic.k : Fin d → ℤ; every lattice vector | standing |
| IsPeriodic.x : R^d; every base point | standing |
| coordinate sum indices i,j : Fin d | typing |
| euclideanCell index i : Fin d; 0 < x_i ≤ 1 | standing |
| integration variable x and differentiation variable s | typing |

## Source against note and Lean

The signatures at `lean/PDEBase/FokkerPlanck/AdjointEstimates/ConservedQuantities.lean:451` and `:774` match their respective targets in `Challenges/PDEBase/FokkerPlanck/AdjointEstimates.lean`. The first asserts `HasDerivAt ... 0 t`, not merely a totalized derivative equal to zero; the second is the F=H specialization and has no residual F or Poisson-bracket premise. The note's Statement spells out the stronger C² assumption on H and C¹ density assumption, while its Fidelity names the source's C¹ setting. This is a disclosed classical restriction under plan.md section 7.

The replacement of the source's printed R^d integrals by a torus integral is recorded in `paper_registry/misprints/GomesPimentelVoskanyan2016.md`, row 2. It agrees with the source's stated torus domain. For example H≡1, u=t, ρ=1 would have infinite whole-space integral in positive dimension, illustrating why one cannot interpret the printed domain literally for periodic densities. The chosen half-open cell has volume one and is a fundamental domain.

## Independent derivation and definitions

Differentiate A(t)=∫_Q F(x,Du)ρ. Substitute ρ_t=div(D_pHρ) and u_t=H(x,Du). Periodic integration by parts transforms ∫F div(D_pHρ) into -∫D_x[F(x,Du)]·D_pH ρ. Expanding the two compositions gives the explicit terms D_pF·D_xH-D_xF·D_pH, plus two Hessian terms that cancel by symmetry of D²u. Thus A′=∫{H,F}(x,Du)ρ=0. Taking F=H makes each summand zero. This proves the claimed conservation without any sign or unit-mass assumption on ρ.

`partialDeriv`, `WithLp.toLp 2` and the directions `(e_i,0)` and `(0,e_i)` encode respectively the spatial gradient, its Euclidean vector, and the x/p derivatives of the Hamiltonian. The displayed bracket has exactly the source's {H,F} orientation. `IsPeriodic` is lattice invariance; `euclideanCell` is (0,1]^d. No project structure with hidden hypothesis is used. H C² and u C² make the adjoint drift C¹ in space, so its divergence is genuine. F C¹ suffices for the conservation calculation; no unnecessary second derivative of F is assumed.

## Constants, vacuity, junk and traps

No estimate constant or chosen witness occurs. The product integrand is jointly C¹ on interior compact slabs, hence spatially integrable and differentiable under the integral sign. The conclusion itself asserts differentiability. u,ρ are continuous up to times 0,T, so the interior zero derivative also implies that the pairing is constant on the whole closed interval; this justifies the summary's wording. The endpoint `derivWithin` uses a nondegenerate interval because T>0.

Example: H=|p|²/2+c, u=ct, any C¹ periodic time-independent ρ, and any C¹ F(p) realize the hypotheses and nonzero pairings. No signed-density restriction is hidden. d=0 reduces to an ordinary time identity. The theorem concerns finite-dimensional scalar calculus, not weak compactness, L∞ duality or approximation by compactly supported tests. C² regularity prevents junk `fderiv` values, and compact-cell integration prevents junk integrals. The genuine conservation theorem, rather than an assumed conservation premise, is the target.

## Mechanical checks

`mfg.py coherence` reported the stale built book and status editions, and 475 upstream declarations without notes. It emitted no target-specific zero-argument Prop warning. No other comparison was read and no build or recording command was run.

Verdict: PASS — both conservation statements match the disclosed classical torus version; no conservation law is hidden in a bundle or totalized derivative.

Validation: `mfg.py audit-form` checked this comparison after the final edits.
