# Fidelity comparison: Viscous-HJ-Classical-Uniqueness

Auditor: codex. Date: 2026-11-29.

## Source premises and quantifiers — recorded before reading Lean

GPV, literature/books/GomesPimentelVoskanyan2016.pdf, printed/PDF p. 19, equation (3.1) and Proposition 3.1; p. 9 fixes T^d=R^d/Z^d and ε≥0. For each d,T>0,ε≥0,H and two classical periodic solutions of −u_t+H(x,Du)=εΔu on the terminal cylinder, equal terminal values imply equality throughout the cylinder by applying comparison twice. This is an immediate corollary, not a separately numbered source theorem. Regularity is classical, and all spatial points and all times in [0,T] are quantified; no choice of a constant or witness is involved.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| d : ℕ | ruled | plan.md section 14: concrete Euclidean periodic setting, including d=0; proof below. |
| T : ℝ | standing | Finite terminal time. |
| ε : ℝ | standing | Nonnegative viscosity parameter, GPV p. 9. |
| hT : 0 < T | standing | Terminal-cylinder convention. |
| hε : 0 ≤ ε | standing | Includes the first-order case ε=0. |
| H : ℝᵈ → ℝ → ℝᵈ → ℝ | ruled | plan.md section 14: concrete time-dependent Hamiltonian for MFG use; cancellation proof below. |
| u : ℝᵈ × ℝ → ℝ | typing | Ambient representative of a function on the cylinder; no outside regularity. |
| v : ℝᵈ × ℝ → ℝ | typing | Same representative convention. |
| hu_cont | source | Classical u is continuous on the closed cylinder. |
| hv_cont | source | Classical v is continuous on the closed cylinder. |
| hu_per | standing | u represents a function on the standard torus. |
| hv_per | standing | v represents a function on the standard torus. |
| hux | ruled | plan.md section 14: spatial C² only for 0<t<T; sufficient by the proof below. |
| hvx | ruled | plan.md section 14: same for v. |
| hut | ruled | plan.md section 14: time differentiability only for 0<t<T; endpoints by continuity. |
| hvt | ruled | plan.md section 14: same for v. |
| t and t∈[0,T] in hu_per, hv_per | standing | Every time slice of a torus function is periodic. |
| k : Fin d → ℤ in each IsPeriodic | standing | Every integer-lattice translation. |
| x : ℝᵈ in each IsPeriodic | standing | Equality for every spatial point. |
| t and 0<t<T in hux, hvx, hut, hvt | ruled | plan.md section 14: interior regularity version, justified below. |
| x in hut and hvt | source | Regularity at every spatial point. |
| i : Fin d in the gradient and Laplacian | typing | Each coordinate; partialDeriv evaluates fderiv on EuclideanSpace.single i 1. No extra assumption. |
| hu_eq | source | u satisfies the Hamilton–Jacobi equation. |
| hv_eq | source | v satisfies the identical equation. |
| x in hu_eq, hv_eq | source | Every spatial point. |
| t and 0<t<T in hu_eq, hv_eq | ruled | plan.md section 14: time-dependent interior formulation, proved below. |
| hT_eq | source | Equal terminal data for the uniqueness corollary. |
| x in hT_eq | source | Equality at every terminal point. |
| x in the conclusion | source | Equality at every spatial point. |
| t in the conclusion | source | Equality at every cylinder time. |
| t∈[0,T] in the conclusion | ruled | plan.md section 14: closure by continuity, terminal equality given. |

## Source against note; note against Lean

Checked `lean/PDEBase/HamiltonJacobi/ClassicalComparison.lean`, the named declarations in `Challenges/PDEBase/HamiltonJacobi/ClassicalComparison.lean`, and `lean/AnalysisBase/Spec/Domains/Torus.lean`. The challenge and implementation signatures agree. The note discloses time dependence, explicit periodic Euclidean representatives, interior time regularity, d=0 and ε=0. These are genuine classical comparison results, not claims about viscosity or weak solutions. `IsPeriodic` quantifies all integer translations, and `partialDeriv` is the actual Euclidean directional derivative. No project structure hides additional hypotheses.

Independent proof of the generalized comparison: put w=u−v. A negative value at t*>0 persists for w+δ/t for sufficiently small δ>0. Periodicity and continuity give a uniform bound on w on a compact fundamental cell times [0,T]. Choose 0<τ<t* making w+δ/τ positive. At T the barrier is positive by the terminal order. A negative minimum on the compact truncated cylinder therefore occurs at an interior time; periodicity makes its spatial minimum an unrestricted local minimum even if its representative is on a cell face. There Du=Dv, Δw≥0 and w_t=δ/t²>0. The combined operator inequality gives 0≤−w_t−εΔw<0, a contradiction. Let t↓0 for the remaining endpoint. H cancels at the same (x,t,gradient); no continuity, periodicity or convexity of H is needed. In dimension zero the same argument is simply scalar ODE comparison. This verifies the plan.md section 14 generalizations without relying on the implementation proof.

GPV p. 52 Remark 5.3, p. 62 Proposition 6.2 and p. 86 Propositions 9.6–9.7 were also checked as applications; they do not supply a new regularity premise on H. The printed proof on p. 19 uses δ/t (confirmed visually), not δt. Its displayed minimization set excludes T although the text permits the minimizer to be at T; the correct compact truncated interval is [τ,T]. This proof-text defect does not affect the proposition or the audited formulation.

Source-side misprint recorded here because this task permits only comparison-file edits: GPV Remark 5.3, p. 52, prints the second bound as u(x,t)≥‖V‖∞(T−t)+‖u_T‖∞. Its intended upper-bound sign is ≤. For example V=0 and u=u_T=−1 solve the equation but make the printed inequality −1≥1 false. This ancillary application is not used as a premise of either audited theorem. Together with the minimization-interval defect above, this should be carried into the source misprint registry in a separately authorized edit; no registry file was changed here.

## Vacuity, junk values, dependence and readability

Spatial C² ensures both levels of partial derivatives exist; temporal differentiability covers every occurrence of deriv. Endpoints have no derivative evaluations in the assumptions. No integrals, quotient representatives, variable divisions or arbitrary witnesses enter the statement. The conclusion is pointwise for every x and every t∈[0,T], with no hidden constants. The hypotheses have their usual mathematical meanings and the arbitrary time dependence serves the density-coupled MFG application. Neither compact-support/density traps, L∞ dual identification, missing vector-space structure, nor weak subsequence extraction is involved.

For uniqueness, the two equalities imply residual order in both directions. Apply the comparison proof twice and use antisymmetry. Thus the source-to-note passage is an explicitly identified corollary, not a fabricated numbered result. No existence assertion is hidden. Nonvacuity: H≡0 and u=v≡0 satisfy all assumptions. The explicit heat-mode example in the note also has the correct backward-time sign.


## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1: unrelated missing notes `Box-C1-Poincare-Wirtinger-Top` and `Interval-C1-Poincare-Top`; five unrelated paper/task status warnings; aggregate notice of 388 upstream declarations without notes. It printed no warning for this statement, including no argument-free `Prop` warning. The project definitions used here were inspected directly. No other auditor’s comparison or seeded-test fixture was read. This is a source/statement audit, not a fresh build or proof-certification claim. Only the requested comparison files were written in the repository.
