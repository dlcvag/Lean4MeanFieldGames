# Independent fidelity comparison (codex)

## Source reconstruction, written before reading the note or Lean

Source: `literature/books/Tran2021/chapter1-HJ.tex`, from the shared
literature directory, bibliography key `tranHamiltonJacobiEquationsTheory2021`
(Tran, *Hamilton--Jacobi Equations: Theory and Applications*, AMS, 2021).
The worktree has no literature directory; the source was read in the main
checkout. No other system's comparison was read.

Theorem 1.25, source label `thm: gradient bounds by Bernstein`, lines
1264–1409: fix a finite spatial dimension n and a time-independent Hamiltonian
H on R^n × R^n. Assume H is C²; H and D_p H are bounded and uniformly
continuous on every momentum strip R^n × B(0,R), R>0; and
(1/2)H(x,p)² + D_x H(x,p)·p tends to +infinity as |p| tends to infinity,
uniformly in x. Initial data u₀ is C² with finite global C² norm.
For every 0<epsilon<1, u^epsilon is the unique sufficiently smooth solution
of u_t + H(x,Du)=epsilon Δu, with u(x,0)=u₀(x). The preceding classical
existence paragraph supplies these solutions and a possibly epsilon-dependent
gradient bound; Remark following the proof also recalls bounded u_t and Du
for fixed epsilon. The conclusion is one C>0, independent of epsilon, x and
t>=0, bounding |u_t^epsilon(x,t)|+|Du^epsilon(x,t)|. C may depend on n, H,
and u₀. No a priori epsilon-uniform derivative bound is a premise.
The proof initially treats epsilon<1/n; this is a proof detail to distinguish
from the printed theorem's interval (0,1).

## Source against note; note against Lean

Verdict: PASS

This passes as the explicitly restricted, existence-proving version, not as
coverage of every hypothesis and epsilon in the printed Theorem 1.25. The
Statement itself names C³ bounded derivatives and epsilon*n<1; its Fidelity
section correctly identifies both restrictions. The dated decisions actually
appear in `docs/TRAN2021_PLAN.md`, sections 14 and 16. Requiring all derivatives
through order three to be bounded is stronger than merely upgrading C² to C³;
the note discloses this too. Derivative bounds on a slightly larger momentum
ball imply the book's BUC assumptions by the mean value inequality.

The source's fixed-epsilon classical solution assumptions become existence
and uniqueness conclusions. The note's five items match
`lean/PDEBase/Parabolic/ViscousHJCauchyExistence.lean:134` and
`Challenges/PDEBase/Parabolic/ViscousHJCauchyExistence.lean:42`. In particular
C is chosen before epsilon and the solution, and the estimate includes both
u_t and Du. No maximum-attainment or already-uniform derivative hypothesis
was smuggled into a bundle.

The recorded viscosity-range issue is row 29 of
`paper_registry/misprints/Tran2021.md`. This audit verifies the narrower
proved scope; it does not infer that the book's wider claim is false merely
because its displayed proof uses epsilon<1/n. C≥0 instead of C>0 is harmless:
replace C by C+1.

## Binder and hypothesis inventory

Rows include output witnesses and the hypotheses on competitors, as well as
all project bundle fields. Repeated occurrences of a bound variable in the
same clause have the same role. A ruled output regularity property is a
proved part of the chosen solution class, not an extra input assumption.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` (implicit spatial dimension) | source |
| `hn : 0 < n` | standing |
| `H : Eucl n → Eucl n → ℝ` | source |
| `hH : IsBoundedHamiltonian 3 H` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| `IsBoundedHamiltonian.contDiff`: C³ uncurried H | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| `IsBoundedHamiltonian.bounded`: for each real radius R a constant C, all x,p with norm p≤R and all orders j≤3 | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Hamiltonian boundedness radius `R : ℝ`, universally quantified | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Hamiltonian boundedness witness `C : ℝ`, chosen after R | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Hamiltonian boundedness position `x : Eucl n` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Hamiltonian boundedness momentum `p : Eucl n` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Hamiltonian boundedness condition `norm p ≤ R` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Hamiltonian derivative order `j : ℕ` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Hamiltonian derivative-order condition `j ≤ 3` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| `hΦ : IsCoercivePhi H` | source |
| Coercivity threshold `N : ℝ`, universally quantified | source |
| Coercivity radius `R : ℝ`, existential after N | source |
| Coercivity `0 ≤ R` | typing |
| Coercivity `x : Eucl n`, all positions | source |
| Coercivity `p : Eucl n`, all momenta | source |
| Coercivity test `R ≤ norm p` and lower bound N≤Φ | source |
| `u₀ : Eucl n → ℝ` | source |
| `A0 : ℝ`, chosen bound for u₀ | source |
| `A1 : ℝ`, chosen bound for Du₀ | source |
| `A2 : ℝ`, chosen bound for D²u₀ | source |
| `hu₀ : InitialDatum u₀ A0 A1 A2` (fields below) | source |
| `InitialDatum.contDiff`: C² datum | source |
| `InitialDatum.bound0`: every y, norm of u₀(y) ≤ A0 | source |
| `InitialDatum.bound1`: every y, operator norm of Du₀(y) ≤ A1 | source |
| `InitialDatum.bound2`: every y, operator norm of D²u₀(y) ≤ A2 | source |
| Output `C : ℝ` before epsilon | source |
| Output `0 ≤ C` | source |
| `ε : ℝ` | source |
| `0 < ε` | source |
| `ε*n < 1` | ruled (docs/TRAN2021_PLAN.md, section 16, decision of 7 December 2026) |
| Output `u : Eucl n × ℝ → ℝ` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) |
| Positive time `t : ℝ` in the C³ assertion | source |
| `0 < t` and spatial C³ of the constructed u | standing |
| `T : ℝ` in every finite-strip assertion | standing |
| `0 < T` in every finite-strip assertion | standing |
| Competing `v : Eucl n × ℝ → ℝ` | source |
| Competitor hypothesis: for every T>0, IsViscousHJSolutionL | standing |
| Competitor hypothesis: every x, v(x,0)=u₀(x) | source |
| `x : Eucl n` in uniqueness and derivative bounds | source |
| `t : ℝ` in uniqueness | source |
| `0 ≤ t` in uniqueness | source |
| `t : ℝ` in derivative bounds | source |
| `0 < t` in derivative bounds; right endpoint interpretation explained below | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `IsGlobalHJSolution` parameters n, ε, H, u₀, u; `lam = 0` here | typing |
| `IsGlobalHJSolution.init`: every x, u(x,0)=u₀(x) | source |
| `IsGlobalHJSolution.closed`: every real T>0, existence of closed-solution bounds | standing |
| `closed` existential A0 (on each T, for each solution) | standing |
| `closed` existential A1 (on each T, for each solution) | standing |
| `closed` existential A2 (on each T, for each solution) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) |
| `IsClosedHJSolution` parameters n, ε, lam=0, H, T, u, A0, A1, A2 | typing |
| `IsClosedHJSolution.heat`: classical parabolic regularity, fields below | standing |
| `IsClosedHJSolution.smooth`: each t∈[0,T], spatial C² | standing |
| `IsClosedHJSolution.eq`: every (x,t)∈Rⁿ×(0,T), u_t−εΔu+H(x,Du)=0 | source |
| `IsClosedHJSolution.dx1_cont`: continuity of Du on the closed strip | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) |
| `IsClosedHJSolution.dx2_cont`: continuity of D²u on the closed strip | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) |
| `IsClosedHJSolution.bound0`: every x and t∈[0,T], norm u ≤ A0 | standing |
| `IsClosedHJSolution.bound1`: every x and t∈[0,T], norm Du ≤ A1 | standing |
| `IsClosedHJSolution.bound2`: every x and t∈[0,T], norm D²u ≤ A2 | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) |
| `IsHeatRegular` parameters n,T,u | typing |
| `IsHeatRegular.x_smooth`: every t∈(0,T], spatial C² | standing |
| `IsHeatRegular.t_smooth`: every x, temporal C¹ on (0,T] | standing |
| `IsHeatRegular.dx_cont`: every coordinate i, continuity of first space derivatives | standing |
| `IsHeatRegular.dxx_cont`: every i,j, continuity of second space derivatives | standing |
| `IsHeatRegular.dt_cont`: continuity of the within-time derivative on the positive strip | standing |
| `IsHeatRegular.cont`: continuity on the closed strip | standing |
| `IsViscousHJSolutionL` parameters n, ε, lam=0, H, T, u (or v) | typing |
| `IsViscousHJSolutionL.x_smooth`: each t∈(0,T], spatial C² | standing |
| `IsViscousHJSolutionL.t_smooth`: each x, temporal C¹ on (0,T] | standing |
| `IsViscousHJSolutionL.cont`: continuity on the closed strip | standing |
| `IsViscousHJSolutionL.bdd`: some C for this solution and T, all points of the closed strip | standing |
| `IsViscousHJSolutionL.grad_bdd`: some G for this solution and T, all points of the positive strip | standing |
| `IsViscousHJSolutionL.eq`: every positive-strip point, the classical PDE with derivWithin | source |
| `dx1`, `dx2`: function w, point x and time t used to form spatial slices | typing |
| Finite coordinate indices i,j and basis vectors in the Laplacian and regularity fields | typing |
| Dummy slice variables y,s and product point p; Euclidean scalar and linear-map instances | typing |


## Definitions, junk values, and readability

The definitions are in `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:38`.
Separate definition verdicts, as used by this theorem:

- **Bodies: PASS.** `Eucl` is EuclideanSpace, `hamF H` is uncurrying; `hjPhi`
  uses the derivative of H in direction (p,0), exactly D_x H·p.
  `InitialDatum` states C² and three genuine operator-norm bounds. `dx1`, `dx2`
  are the first and second spatial derivatives. The PDE has the correct sign
  of diffusion and the trace is in an orthonormal basis.
- **Carriers/types: PASS.** Real finite-dimensional Euclidean spaces and
  real-valued functions; λ is instantiated as zero. Solution functions are
  defined on all real times only for typing; assertions concern nonnegative
  times. No claim of uniqueness on negative times is made.
- **Representatives: PASS.** These are pointwise functions, not equivalence
  classes modulo null sets. Changing the negative-time extension does not
  change the positive-time or within-domain tests.
- **Characterization: PASS with the stated scope.** The bundles expand to
  the explicit classical solution classes advertised in the note. Every
  field is listed above. Their qualitative bounds depend on the solution,
  epsilon and T; none asserts the epsilon-uniform estimate as a premise.
  C³/bounded-derivative Hamiltonians are the disclosed ruled subclass, not
  a purported equivalence to all Hamiltonians satisfying the printed C²/BUC
  assumptions. The coercivity quantifiers put R after N but before x,p.
- **Choice dependence: PASS.** No definition selects a solution or supplies a
  fallback. `rieszSymm` is the inverse Riesz isomorphism, characterized by
  its inner products, not an arbitrary vector. Existential solutions may
  be selected in proofs; uniqueness fixes their values at nonnegative times.

At each t>0 choose a horizon T>t. The heat-regularity fields give an actual
temporal derivative there, and spatial C² makes both Frechet derivatives
genuine. At t=T the within derivative is legitimate on the nontrivial interval;
using all T avoids any ambient endpoint ambiguity. No junk integral or
ill-defined supremum appears. At t=0 the statement intentionally uses the
initial trace, not the two-sided derivative of an arbitrary extension. Its
spatial bound follows by continuity. The PDE and continuity of D_xu,D²_xu
up to zero give a limit for u_t; integrating in time gives the right derivative
at zero and its same bound. Thus the source's initial-time estimate has its
one-sided interpretation, with no counterexample hidden at t=0.

The finite-dimensional scalar setting has none of the compact-support,
L-infinity duality, vector-target, or weak-L¹ compactness traps. The hypotheses
translate to ordinary classical PDE language; the expanded table explains
the nested bundles.

## Dependence, non-vacuity, and proof check

The constant may depend on n,H,u₀ and supplied bounds A0,A1,A2, but not
on epsilon,x,t,T. Bounds A0,A1,A2 simply witness finite norms of u₀; choosing
canonical norm bounds removes any apparent dependence beyond u₀. The proof
chooses a bound C0 for H on the initial gradient ball, then C₀=C0+n*A2,
and a coercivity radius R for threshold C₀², before choosing epsilon. It takes
C=C₀+max(A1,R). Finite-strip comparison bounds time translations, Bernstein's
maximum principle bounds Du, and continuation supplies global solutions.
This reconstructs the promised uniformity, rather than substituting a
conditional gradient-bound lemma for the theorem.

A concrete satisfiable instance is n=1, H(x,p)=p², u₀=0, A0=A1=A2=0.
Every required bounded-momentum derivative bound is finite; Φ=p⁴/2 is coercive.
For every allowed epsilon, u=0 is a classical solution with all bundle fields
and the uniform estimate C=0. Choosing epsilon=1/2 confirms the quantified
viscosity interval is nonempty. This is a mathematical witness, not a newly
compiled Lean example. As a separate check on the time domain,
H(x,p)=1+p² and u₀=0 admit u(x,t)=−t with C=1. Its values are bounded
on each finite strip, as the bundles require, though not on all time.

## Mechanical checks and limits of this audit

All target theorem signatures were compared as text with their challenge signatures,
normalizing whitespace only, and matched. The challenges import Mathlib and Spec
modules, not the solutions. I read the project definitions in the exported local
closures. Running the exact `coherence.disguised_theorems` warning function on the
existing production/challenge exports and these notes produced **zero warnings**
for every target. No argument-free project proposition is an assumed theorem.
The notes have no task field needing an unclosed-task warning. I did not run the
full `mfg.py coherence` command: it calls `ensure_current` and may rebuild/write
exports, contrary to this audit's four-file-only scope. No new compilation or
kernel replay is claimed. The final comparison form is checked with `mfg.py audit-form`.
