# Fidelity audit: Periodic-Fokker-Planck-Midpoint-Scheme

Auditor: codex.

## Premises reconstructed before opening Lean or the challenge

The mathematical brief in `tasks/SCHEMES-PERIODIC-FP-MIDPOINT.toml:20`
is the available independent specification. It describes a private formalization,
not a printed theorem. This checkout has no `literature/` directory; no printed
citation can therefore be verified here. Initial source-discovery search exposed
snippets of the notes, including their no-printed-source declarations, before this
record was written; no Lean or challenge has yet been opened. This audit uses
`plan.md` section 7's project-lemma rule and supplies an independent derivation,
not a claim of fidelity to an unavailable paper or private implementation.

The brief quantifies universally over an integer N >= 1, a uniform periodic grid
Z/N, real mesh h, real time increment dt, and real grid functions nu, b, U, m.
For genuine finite differences h is nonzero; for a genuine time quotient dt is
nonzero. Positivity requires h > 0 and dt > 0. No smoothness, normalization,
constant-coefficient assumption, or positivity of arbitrary test functions is
implicit. Indices and their shifts are modulo N. The coordinate x_i = xMin + h i
uses representatives 0,...,N-1 and is not a periodic affine coordinate.

The specified operators are Dc U_i = (U_(i+1)-U_(i-1))/(2h),
Delta U_i = (U_(i+1)-2U_i+U_(i-1))/h^2,
H U_i = -nu_i Delta U_i - b_i Dc U_i, and
F m_i = -Delta(nu m)_i + Dc(b m)_i. Stabilization uses
nu_i = max(nu, h |b_i|/2). The matrix must represent F, including coinciding
neighbors when N = 1 or 2. Mass is h sum m; moments are h sum x m and h sum x^2 m.
A midpoint step universally quantifies three grid functions m0, mh, m1 subject
exactly to mh = (m0+m1)/2 and (m1-m0)/dt + F mh = 0 at every node.

Expected conclusions: adjointness and zero sums for arbitrary grid functions;
mass preservation for every such step with dt != 0; midpoint nonnegativity
under h,dt > 0, m0 >= 0 and h|b_j|/2 <= nu_j for every j; endpoint
nonnegativity additionally under dt nu_j/h^2 <= 1. Linear and quadratic test
identities require h != 0 and interior indices i != 0,-1. Moment balances
require the midpoint density to vanish at both seam nodes 0,-1, not periodicity
of the affine coordinate. Expected first-moment rate is h sum b mh and
second-moment rate is 2h sum (nu + x b) mh. Two-dimensional mass is
h^2 sum_(i,j) m_ij. A Strang step consists of a first-coordinate dt/2 step,
a second-coordinate dt step, and a first-coordinate dt/2 step, with separate
coefficient functions, intermediate densities and midpoint densities. Mass and
nonnegativity follow with the corresponding hypotheses for every slice and
substep. No constant depending secretly on the density or grid is allowed;
the two examples are fixed five-node existential witnesses, one positive,
nonstationary and mass one, the other interior-supported with nonzero moment rates.

Verdict: PASS

All fifteen targets match the declared project results. The hypotheses are
explicit, satisfiable in the claimed regimes, and sufficient by independent
finite-dimensional arguments. No printed-source equivalence is asserted.

## Source against note and audit scope

Both front matters have `sources: []` and the `project-lemma` tag. Both Fidelity
sections expressly disclaim a printed source. `mfg.py references --note ... --check`
was run separately for each note and reported no reference errors and zero checked
anchors for these source-free notes. Thus no paper citation, coverage claim or
misprint correction is being silently accepted. The task record is treated only as
mathematical specification data, not as authority to execute its porting directions.
`docs/SPEC_CHANGES.md:1284` records creation of the Spec module, explicitly without
approving it. The pass below rests on direct comparison and independent mathematics.

In the tables, `source` means the mathematical brief reconstructed above, including
the definition of a midpoint step and its Strang composition; it does not mean a
printed publication. `standing` denotes N >= 1 and its `NeZero N` encoding.
The predicates are conjunctions rather than structures: their full components are
expanded as fields below. There are no hidden regularity or invertibility fields.
All names are in `NumericsBase.Schemes`.

## Theorem binder table

The same named binder is listed separately for each theorem. The two witnesses
have fixed let-bound data, not arbitrary universal densities or existential choices.

| Binder or hypothesis | Classification |
|---|---|
| `periodicFPMatrix_mulVec`: `N : ℕ` | source |
| `periodicFPMatrix_mulVec`: `[NeZero N]` | standing |
| `periodicFPMatrix_mulVec`: `h : ℝ` | source |
| `periodicFPMatrix_mulVec`: `ν : ZMod N → ℝ` | source |
| `periodicFPMatrix_mulVec`: `b : ZMod N → ℝ` | source |
| `periodicFPMatrix_mulVec`: `m : ZMod N → ℝ` | source |
| `periodicFPOp_adjoint`: `N : ℕ` | source |
| `periodicFPOp_adjoint`: `[NeZero N]` | standing |
| `periodicFPOp_adjoint`: `h : ℝ` | source |
| `periodicFPOp_adjoint`: `ν : ZMod N → ℝ` | source |
| `periodicFPOp_adjoint`: `b : ZMod N → ℝ` | source |
| `periodicFPOp_adjoint`: `U : ZMod N → ℝ` | source |
| `periodicFPOp_adjoint`: `m : ZMod N → ℝ` | source |
| `sum_periodicFPOp`: `N : ℕ` | source |
| `sum_periodicFPOp`: `[NeZero N]` | standing |
| `sum_periodicFPOp`: `h : ℝ` | source |
| `sum_periodicFPOp`: `ν : ZMod N → ℝ` | source |
| `sum_periodicFPOp`: `b : ZMod N → ℝ` | source |
| `sum_periodicFPOp`: `m : ZMod N → ℝ` | source |
| `sum_col_periodicFPMatrix`: `N : ℕ` | source |
| `sum_col_periodicFPMatrix`: `[NeZero N]` | standing |
| `sum_col_periodicFPMatrix`: `h : ℝ` | source |
| `sum_col_periodicFPMatrix`: `ν : ZMod N → ℝ` | source |
| `sum_col_periodicFPMatrix`: `b : ZMod N → ℝ` | source |
| `sum_col_periodicFPMatrix`: `j : ZMod N` | source |
| `IsPeriodicFPMidpointStep.mass_eq`: `N : ℕ` | source |
| `IsPeriodicFPMidpointStep.mass_eq`: `[NeZero N]` | standing |
| `IsPeriodicFPMidpointStep.mass_eq`: `h : ℝ` | source |
| `IsPeriodicFPMidpointStep.mass_eq`: `Δt : ℝ` | source |
| `IsPeriodicFPMidpointStep.mass_eq`: `hΔt : Δt ≠ 0` | source |
| `IsPeriodicFPMidpointStep.mass_eq`: `ν : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.mass_eq`: `b : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.mass_eq`: `m0 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.mass_eq`: `mHalf : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.mass_eq`: `m1 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.mass_eq`: `hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1` | source |
| `periodicGridViscosity_peclet`: `h : ℝ` | source |
| `periodicGridViscosity_peclet`: `ν : ℝ` | source |
| `periodicGridViscosity_peclet`: `b : ℝ` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `N : ℕ` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `[NeZero N]` | standing |
| `IsPeriodicFPMidpointStep.half_nonneg`: `h : ℝ` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `Δt : ℝ` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `hh : 0 < h` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `hΔt : 0 < Δt` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `ν : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `b : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `m0 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `mHalf : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `m1 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `hPec : ∀ j, h * abs(b j)/2 ≤ ν j` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `hm0 : ∀ i, 0 ≤ m0 i` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `j : ZMod N in hPec` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `i : ZMod N in hm0` | source |
| `IsPeriodicFPMidpointStep.half_nonneg`: `i : ZMod N in conclusion` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `N : ℕ` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `[NeZero N]` | standing |
| `IsPeriodicFPMidpointStep.nonneg`: `h : ℝ` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `Δt : ℝ` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `hh : 0 < h` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `hΔt : 0 < Δt` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `ν : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `b : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `m0 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `mHalf : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `m1 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `hPec : ∀ j, h * abs(b j)/2 ≤ ν j` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `hCFL : ∀ j, Δt * ν j / h^2 ≤ 1` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `hm0 : ∀ i, 0 ≤ m0 i` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `j : ZMod N in hPec` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `i : ZMod N in hm0` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `i : ZMod N in conclusion` | source |
| `IsPeriodicFPMidpointStep.nonneg`: `j : ZMod N in hCFL` | source |
| `periodicCentralDiff_laplacian_quad_interior`: `N : ℕ` | source |
| `periodicCentralDiff_laplacian_quad_interior`: `[NeZero N]` | standing |
| `periodicCentralDiff_laplacian_quad_interior`: `xMin : ℝ` | source |
| `periodicCentralDiff_laplacian_quad_interior`: `h : ℝ` | source |
| `periodicCentralDiff_laplacian_quad_interior`: `hh : h ≠ 0` | source |
| `periodicCentralDiff_laplacian_quad_interior`: `i : ZMod N` | source |
| `periodicCentralDiff_laplacian_quad_interior`: `hi0 : i ≠ 0` | source |
| `periodicCentralDiff_laplacian_quad_interior`: `hi1 : i ≠ -1` | source |
| `periodicCentralDiff_laplacian_quad_interior`: `j : ZMod N in each of the four test-function lambdas` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `N : ℕ` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `[NeZero N]` | standing |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `xMin : ℝ` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `h : ℝ` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `Δt : ℝ` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `hh : h ≠ 0` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `hΔt : Δt ≠ 0` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `ν : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `b : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `m0 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `mHalf : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `m1 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `hbnd : mHalf 0 = 0 ∧ mHalf (-1) = 0` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `hbnd.1 : mHalf 0 = 0` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `hbnd.2 : mHalf (-1) = 0` | source |
| `IsPeriodicFPMidpointStep.firstMoment_balance`: `i : ZMod N in each explicit conclusion sum` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `N : ℕ` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `[NeZero N]` | standing |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `xMin : ℝ` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `h : ℝ` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `Δt : ℝ` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `hh : h ≠ 0` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `hΔt : Δt ≠ 0` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `ν : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `b : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `m0 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `mHalf : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `m1 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `hstep : IsPeriodicFPMidpointStep h Δt ν b m0 mHalf m1` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `hbnd : mHalf 0 = 0 ∧ mHalf (-1) = 0` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `hbnd.1 : mHalf 0 = 0` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `hbnd.2 : mHalf (-1) = 0` | source |
| `IsPeriodicFPMidpointStep.secondMoment_balance`: `i : ZMod N in each explicit conclusion sum` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `N : ℕ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `[NeZero N]` | standing |
| `IsPeriodicStrangStep2D.mass_eq`: `h : ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `Δt : ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `hh : h ≠ 0` | ruled (plan.md section 7, Restricted statements and project lemmas; explicitly restricted in Statement item 5) |
| `IsPeriodicStrangStep2D.mass_eq`: `hΔt : Δt ≠ 0` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `ν₁ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `b₁ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `ν₂ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `b₂ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `ν₁' : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `b₁' : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `m0 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `m13 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `mHalf1 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `m23 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `mHalf2 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `m1 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `mHalf3 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.mass_eq`: `hstep : IsPeriodicStrangStep2D with these thirteen grids` | source |
| `IsPeriodicStrangStep2D.nonneg`: `N : ℕ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `[NeZero N]` | standing |
| `IsPeriodicStrangStep2D.nonneg`: `h : ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `Δt : ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `hh : 0 < h` | source |
| `IsPeriodicStrangStep2D.nonneg`: `hΔt : 0 < Δt` | source |
| `IsPeriodicStrangStep2D.nonneg`: `ν₁ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `b₁ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `ν₂ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `b₂ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `ν₁' : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `b₁' : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `m0 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `m13 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `mHalf1 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `m23 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `mHalf2 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `m1 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `mHalf3 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D.nonneg`: `hPec1 : ∀ i j, h * abs(b₁ i j)/2 ≤ ν₁ i j` | source |
| `IsPeriodicStrangStep2D.nonneg`: `hPec2 : ∀ i j, h * abs(b₂ i j)/2 ≤ ν₂ i j` | source |
| `IsPeriodicStrangStep2D.nonneg`: `hPec1′ : ∀ i j, h * abs(b₁′ i j)/2 ≤ ν₁′ i j` | source |
| `IsPeriodicStrangStep2D.nonneg`: `hCFL1 : ∀ i j, (Δt/2) * ν₁ i j/h^2 ≤ 1` | source |
| `IsPeriodicStrangStep2D.nonneg`: `hCFL2 : ∀ i j, Δt * ν₂ i j/h^2 ≤ 1` | source |
| `IsPeriodicStrangStep2D.nonneg`: `hCFL1′ : ∀ i j, (Δt/2) * ν₁′ i j/h^2 ≤ 1` | source |
| `IsPeriodicStrangStep2D.nonneg`: `hm0 : ∀ i j, 0 ≤ m0 i j` | source |
| `IsPeriodicStrangStep2D.nonneg`: `hstep : IsPeriodicStrangStep2D with these thirteen grids` | source |
| `IsPeriodicStrangStep2D.nonneg`: `i : ZMod N in hPec1` | source |
| `IsPeriodicStrangStep2D.nonneg`: `j : ZMod N in hPec1` | source |
| `IsPeriodicStrangStep2D.nonneg`: `i : ZMod N in hPec2` | source |
| `IsPeriodicStrangStep2D.nonneg`: `j : ZMod N in hPec2` | source |
| `IsPeriodicStrangStep2D.nonneg`: `i : ZMod N in hPec1′` | source |
| `IsPeriodicStrangStep2D.nonneg`: `j : ZMod N in hPec1′` | source |
| `IsPeriodicStrangStep2D.nonneg`: `i : ZMod N in hCFL1` | source |
| `IsPeriodicStrangStep2D.nonneg`: `j : ZMod N in hCFL1` | source |
| `IsPeriodicStrangStep2D.nonneg`: `i : ZMod N in hCFL2` | source |
| `IsPeriodicStrangStep2D.nonneg`: `j : ZMod N in hCFL2` | source |
| `IsPeriodicStrangStep2D.nonneg`: `i : ZMod N in hCFL1′` | source |
| `IsPeriodicStrangStep2D.nonneg`: `j : ZMod N in hCFL1′` | source |
| `IsPeriodicStrangStep2D.nonneg`: `i : ZMod N in hm0` | source |
| `IsPeriodicStrangStep2D.nonneg`: `j : ZMod N in hm0` | source |
| `IsPeriodicStrangStep2D.nonneg`: `i : ZMod N in conclusion` | source |
| `IsPeriodicStrangStep2D.nonneg`: `j : ZMod N in conclusion` | source |
| `periodicFPOp_adjoint`: `i : ZMod N in each conclusion sum` | source |
| `sum_periodicFPOp`: `i : ZMod N in each conclusion sum` | source |
| `sum_col_periodicFPMatrix`: `i : ZMod N in each conclusion sum` | source |
| `periodicFPMidpointStep_witness_positive`: `let mHalf : ZMod 5 → ℝ = (1,2,4,2,1)/10` | source |
| `periodicFPMidpointStep_witness_positive`: `let m0 : ZMod 5 → ℝ = mHalf + F(mHalf)/8` | source |
| `periodicFPMidpointStep_witness_positive`: `let m1 : ZMod 5 → ℝ = mHalf - F(mHalf)/8` | source |
| `periodicFPMidpointStep_witness_positive`: `i : ZMod 5 in mHalf lambda` | source |
| `periodicFPMidpointStep_witness_positive`: `i : ZMod 5 in m0 lambda` | source |
| `periodicFPMidpointStep_witness_positive`: `i : ZMod 5 in m1 lambda` | source |
| `periodicFPMidpointStep_witness_positive`: `anonymous ZMod 5 index in each constant ν=1 lambda` | source |
| `periodicFPMidpointStep_witness_positive`: `anonymous ZMod 5 index in each constant b=0 lambda` | source |
| `periodicFPMidpointStep_witness_positive`: `i : ZMod 5 in m0 positivity conclusion` | source |
| `periodicFPMidpointStep_witness_positive`: `i : ZMod 5 in m1 positivity conclusion` | source |
| `periodicFPMidpointStep_witness_moments`: `let mHalf : ZMod 5 → ℝ = δ₂` | source |
| `periodicFPMidpointStep_witness_moments`: `let m0 : ZMod 5 → ℝ = mHalf + F(mHalf)/8` | source |
| `periodicFPMidpointStep_witness_moments`: `let m1 : ZMod 5 → ℝ = mHalf - F(mHalf)/8` | source |
| `periodicFPMidpointStep_witness_moments`: `i : ZMod 5 in mHalf lambda` | source |
| `periodicFPMidpointStep_witness_moments`: `i : ZMod 5 in m0 lambda` | source |
| `periodicFPMidpointStep_witness_moments`: `i : ZMod 5 in m1 lambda` | source |
| `periodicFPMidpointStep_witness_moments`: `anonymous ZMod 5 index in each constant ν=1 lambda` | source |
| `periodicFPMidpointStep_witness_moments`: `anonymous ZMod 5 index in each constant b=1 lambda` | source |
| `periodicFPMidpointStep_witness_moments`: `i : ZMod 5 in second-moment conclusion sum` | source |

## Definition closure and all predicate fields

The following table also applies to each theorem using the named definition.
In particular every `hstep` expands into the midpoint and evolution fields below;
a Strang `hstep` expands into all six equations, not just a mass relation.
The Mathlib `NeZero N` class has its single field `N ≠ 0`, exactly the standing
positive-grid-size condition, and introduces no additional project hypothesis.

| Binder or hypothesis | Classification |
|---|---|
| `periodicCentralDiff`: `N : ℕ` | source |
| `periodicCentralDiff`: `h : ℝ` | source |
| `periodicCentralDiff`: `U : ZMod N → ℝ` | source |
| `periodicCentralDiff`: `i : ZMod N` | source |
| `periodicLaplacian`: `N : ℕ` | source |
| `periodicLaplacian`: `h : ℝ` | source |
| `periodicLaplacian`: `U : ZMod N → ℝ` | source |
| `periodicLaplacian`: `i : ZMod N` | source |
| `periodicGridViscosity`: `h : ℝ` | source |
| `periodicGridViscosity`: `ν : ℝ` | source |
| `periodicGridViscosity`: `b : ℝ` | source |
| `periodicHJBOp`: `N : ℕ` | source |
| `periodicHJBOp`: `h : ℝ` | source |
| `periodicHJBOp`: `ν : ZMod N → ℝ` | source |
| `periodicHJBOp`: `b : ZMod N → ℝ` | source |
| `periodicHJBOp`: `U : ZMod N → ℝ` | source |
| `periodicHJBOp`: `i : ZMod N` | source |
| `periodicFPOp`: `N : ℕ` | source |
| `periodicFPOp`: `h : ℝ` | source |
| `periodicFPOp`: `ν : ZMod N → ℝ` | source |
| `periodicFPOp`: `b : ZMod N → ℝ` | source |
| `periodicFPOp`: `m : ZMod N → ℝ` | source |
| `periodicFPOp`: `i : ZMod N` | source |
| `periodicFPMatrix`: `N : ℕ` | source |
| `periodicFPMatrix`: `h : ℝ` | source |
| `periodicFPMatrix`: `ν : ZMod N → ℝ` | source |
| `periodicFPMatrix`: `b : ZMod N → ℝ` | source |
| `periodicGridNode`: `N : ℕ` | source |
| `periodicGridNode`: `xMin : ℝ` | source |
| `periodicGridNode`: `h : ℝ` | source |
| `periodicGridNode`: `i : ZMod N` | source |
| `periodicMass`: `N : ℕ` | source |
| `periodicMass`: `[NeZero N]` | standing |
| `periodicMass`: `h : ℝ` | source |
| `periodicMass`: `m : ZMod N → ℝ` | source |
| `periodicFirstMoment`: `N : ℕ` | source |
| `periodicFirstMoment`: `[NeZero N]` | standing |
| `periodicFirstMoment`: `xMin : ℝ` | source |
| `periodicFirstMoment`: `h : ℝ` | source |
| `periodicFirstMoment`: `m : ZMod N → ℝ` | source |
| `periodicSecondMoment`: `N : ℕ` | source |
| `periodicSecondMoment`: `[NeZero N]` | standing |
| `periodicSecondMoment`: `xMin : ℝ` | source |
| `periodicSecondMoment`: `h : ℝ` | source |
| `periodicSecondMoment`: `m : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep`: `N : ℕ` | source |
| `IsPeriodicFPMidpointStep`: `h : ℝ` | source |
| `IsPeriodicFPMidpointStep`: `Δt : ℝ` | source |
| `IsPeriodicFPMidpointStep`: `ν : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep`: `b : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep`: `m0 : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep`: `mHalf : ZMod N → ℝ` | source |
| `IsPeriodicFPMidpointStep`: `m1 : ZMod N → ℝ` | source |
| `periodicMass2D`: `N : ℕ` | source |
| `periodicMass2D`: `[NeZero N]` | standing |
| `periodicMass2D`: `h : ℝ` | source |
| `periodicMass2D`: `m : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `N : ℕ` | source |
| `IsPeriodicStrangStep2D`: `h : ℝ` | source |
| `IsPeriodicStrangStep2D`: `Δt : ℝ` | source |
| `IsPeriodicStrangStep2D`: `ν₁ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `b₁ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `ν₂ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `b₂ : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `ν₁' : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `b₁' : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `m0 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `m13 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `mHalf1 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `m23 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `mHalf2 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `m1 : ZMod N → ZMod N → ℝ` | source |
| `IsPeriodicStrangStep2D`: `mHalf3 : ZMod N → ZMod N → ℝ` | source |
| `periodicFPOp`: j : ZMod N in ν j * m j | source |
| `periodicFPOp`: j : ZMod N in b j * m j | source |
| `periodicFPMatrix`: i : ZMod N, row argument | source |
| `periodicFPMatrix`: j : ZMod N, column argument | source |
| `periodicMass`: i : ZMod N, finite-sum index | source |
| `periodicFirstMoment`: i : ZMod N, finite-sum index | source |
| `periodicSecondMoment`: i : ZMod N, finite-sum index | source |
| `periodicMass2D`: i : ZMod N, outer-sum index | source |
| `periodicMass2D`: j : ZMod N, inner-sum index | source |
| `IsPeriodicFPMidpointStep`: first conjunct: ∀ i, mHalf i = (m0 i + m1 i)/2 | source |
| `IsPeriodicFPMidpointStep`: i : ZMod N in first conjunct | source |
| `IsPeriodicFPMidpointStep`: second conjunct: ∀ i, (m1 i - m0 i)/Δt + F mHalf i = 0 | source |
| `IsPeriodicFPMidpointStep`: i : ZMod N in second conjunct | source |
| `IsPeriodicStrangStep2D`: first conjunct: ∀ j, first-coordinate step m0 → m13 of length Δt/2 | source |
| `IsPeriodicStrangStep2D`: j : ZMod N, first-substep slice | source |
| `IsPeriodicStrangStep2D`: i : ZMod N, each first-substep coefficient and density slice | source |
| `IsPeriodicStrangStep2D`: second conjunct: ∀ i, second-coordinate step m13 → m23 of length Δt | source |
| `IsPeriodicStrangStep2D`: i : ZMod N, second-substep slice | source |
| `IsPeriodicStrangStep2D`: j : ZMod N, second-substep coordinate | source |
| `IsPeriodicStrangStep2D`: third conjunct: ∀ j, first-coordinate step m23 → m1 of length Δt/2 | source |
| `IsPeriodicStrangStep2D`: j : ZMod N, third-substep slice | source |
| `IsPeriodicStrangStep2D`: i : ZMod N, each third-substep coefficient and density slice | source |
| `IsPeriodicStrangStep2D`: first-substep midpoint field: mHalf1 i j = (m0 i j + m13 i j)/2 | source |
| `IsPeriodicStrangStep2D`: first-substep equation field: (m13 i j - m0 i j)/(Δt/2) + F₁(mHalf1) i j = 0 | source |
| `IsPeriodicStrangStep2D`: second-substep midpoint field: mHalf2 i j = (m13 i j + m23 i j)/2 | source |
| `IsPeriodicStrangStep2D`: second-substep equation field: (m23 i j - m13 i j)/Δt + F₂(mHalf2) i j = 0 | source |
| `IsPeriodicStrangStep2D`: third-substep midpoint field: mHalf3 i j = (m23 i j + m1 i j)/2 | source |
| `IsPeriodicStrangStep2D`: third-substep equation field: (m1 i j - m23 i j)/(Δt/2) + F₁′(mHalf3) i j = 0 | source |

## Definition-by-definition checks

The bodies are in `lean/NumericsBase/Spec/Schemes/PeriodicFokkerPlanck.lean`.
The following separate verdicts apply to each definition. “Representation PASS”
means intrinsic arithmetic on the grid, or the explicitly specified canonical
coordinate section; it does not assert invariance under changing that section.

| Definition and line | Body | Carrier/type | Representatives | Characterization | Arbitrary choice |
|---|---|---|---|---|---|
| `periodicCentralDiff`:38 | PASS: numerator U(i+1)-U(i-1), denominator 2h | PASS: real stencil on ZMod N | PASS: modular shifts | PASS: exact centred difference for h != 0 | PASS: no choice; disclosed zero division |
| `periodicLaplacian`:43 | PASS: coefficients 1,-2,1 over h² | PASS: real stencil | PASS: modular shifts | PASS: second difference for h != 0 | PASS: same disclosed totalization |
| `periodicGridViscosity`:48 | PASS: max(ν,h abs(b)/2) | PASS: scalar real coefficients, applied pointwise when needed | PASS: no representative involved | PASS: exact specified stabilization | PASS: max is unique and explicit |
| `periodicHJBOp`:53 | PASS: -ν Delta U - b Dc U | PASS: coefficient grid functions and real output | PASS: modular | PASS: stated frozen HJB operator, including drift sign | PASS: no selection |
| `periodicFPOp`:57 | PASS: -Delta(ν m) + Dc(b m) | PASS: real density and coefficient grids | PASS: modular | PASS: coefficients are inside differences, as required | PASS: no selection |
| `periodicFPMatrix`:61 | PASS: sum of three indicators with column-j coefficients | PASS: square real matrix | PASS: equalities are in ZMod N | PASS: its action equals F, even for coincident neighbors | PASS: equality decisions do not choose mathematics |
| `periodicGridNode`:68 | PASS: xMin + h * i.val | PASS: real coordinate of canonical index | PASS: unique least nonnegative representative when N > 0 | PASS: the specified cut coordinate, not an intrinsic affine torus coordinate | PASS: fixed canonical section, no arbitrary representative |
| `periodicMass`:72 | PASS: h sum m | PASS: finite real sum, N > 0 | PASS: index enumeration independent | PASS: quadrature mass, with physical interpretation for h > 0 | PASS: no choice |
| `periodicFirstMoment`:76 | PASS: h sum x m | PASS: finite real sum | PASS: fixed coordinate section explicitly used | PASS: unnormalized first moment about the stated origin | PASS: depends openly on xMin and the cut |
| `periodicSecondMoment`:80 | PASS: h sum x² m | PASS: finite real sum | PASS: fixed coordinate section explicitly used | PASS: raw second moment, not centered variance | PASS: depends openly on xMin and the cut |
| `IsPeriodicFPMidpointStep`:85 | PASS: midpoint equality AND full step equation | PASS: parameterized Prop | PASS: equations at all modular nodes | PASS: exactly both equations, not merely a necessary conservation law | PASS: no chosen solution or inverse; dt=0 convention disclosed |
| `periodicMass2D`:90 | PASS: h² double sum | PASS: square finite grid | PASS: finite enumeration independent | PASS: square-mesh quadrature mass | PASS: no choice |
| `IsPeriodicStrangStep2D`:98 | PASS: x half-step, y full-step, x half-step | PASS: seven density grids and six coefficient grids, parameterized Prop | PASS: row/column slicing on the product grid | PASS: exact stated composition with separate frozen coefficients | PASS: no choice of intermediate solution hidden in the predicate |

### Independent derivation and edge cases

Expanding F at i gives coefficients 2ν_i/h² at i,
-ν_(i+1)/h² + b_(i+1)/(2h) at i+1 and
-ν_(i-1)/h² - b_(i-1)/(2h) at i-1. The matrix ADDS the
three indicator terms, rather than selecting mutually exclusive branches. For N=1
the diagonal contributions cancel and the whole operator is zero. For N=2 the
two neighbors coincide, so the drift cancels and their diffusion coefficients add.
These are genuine small grids, not empty domains.

Finite index shifts give sum U Dc v = -sum (Dc U) v and
sum U Delta v = sum (Delta U) v. Substituting v=νm or bm proves
the claimed adjoint relation with exactly these signs. Testing by U=1 gives
zero column sums. The scalar max is at least its second argument, so stabilization
satisfies Péclet. These computations establish the mathematical characterization
independently of the production proofs, as required for a project construction.

The pointwise definitions do not carry `NeZero N`; they also have total Lean
values at N=0 (`ZMod 0` is the integers). In particular `ZMod.val` there is
`Int.natAbs`, not a representative in [0,N). No assertion about such an N=0
periodic grid is made in either note: their standing domain is N >= 1. Finite
sums and all grid theorems require `NeZero N`. In the stated domain, `i.val`
is unique, and x is a function on the residue classes, but the affine formula
on integer lifts is not periodic across the chosen cut. Changing the cut/origin
can change moments; the notes explicitly fix them rather than claiming invariance.

For h=0 all stencil divisions return zero, as do both masses and moments.
For dt=0 the predicate requires only the midpoint equation and F(mHalf)=0;
it is NOT an identity step. The note explicitly gives the valid N=3, h=1,
ν=b=0, m0=0, mHalf=1, m1=2 example, whose masses are 0 and 6.
For h=0 and dt != 0, by contrast, the step equation forces m1=m0.
These totalized values are disclosed in the Statement, not passed off as physical
differences. There is no `Classical.choose`, no default solution and no inverse
in any audited definition. The use of noncomputable real arithmetic introduces
no mathematical choice dependence.

The two conjuncts of a step neither assume mass preservation nor positivity.
Likewise the six equations of the Strang predicate do not encode its advertised
conclusions. Taking constant coefficients and equal constant nonnegative grids
satisfies all the step relations; the nonstationary five-node example below
also gives a substantive witness. No field smuggles a theorem into a hypothesis.

The note's CFL statement is a sufficient uniform guarantee, not a sharp necessary
condition for every individual solution: constant solutions remain positive for
arbitrarily large dt. Its example does correctly show that Péclet alone gives no
uniform endpoint guarantee. Read “only under ... as well” in Behaviour with the
precise sufficient statement in the theorem note, not as an iff characterization.
The theorem docstring's “no condition on Δt” likewise means no additional upper
bound, after its explicit Δt > 0 hypothesis. These wording cautions do not change
the formal claims being approved.

## Note against Lean and challenge, target by target

The production file is `lean/NumericsBase/Schemes/PeriodicFokkerPlanck.lean`;
the challenge is `Challenges/NumericsBase/Schemes/PeriodicFokkerPlanck.lean`.
Direct text comparison of all fifteen signatures, including the full let-bound
witness statements, found equality after whitespace normalization. This is a
source-level comparison, not a fresh run of the compiled challenge comparator.
The challenge imports only Mathlib and the Spec module, not its solution.

| Target | Production line | Challenge line | Comparison |
|---|---|---|---|
| `periodicFPMatrix_mulVec` | 89 | 29 | PASS: equality of functions, hence action at every node, for arbitrary real coefficients and density |
| `periodicFPOp_adjoint` | 100 | 35 | PASS: unweighted sum duality, all U,m, correct minus sign in HJB drift |
| `sum_periodicFPOp` | 148 | 41 | PASS: arbitrary density and coefficients, exact zero |
| `sum_col_periodicFPMatrix` | 157 | 46 | PASS: sums over row i with fixed arbitrary column j |
| `IsPeriodicFPMidpointStep.mass_eq` | 176 | 51 | PASS: dt != 0, no sign or nonzero condition on h, exact h-weighted mass |
| `periodicGridViscosity_peclet` | 193 | 57 | PASS: all real h,ν,b, no implicit positivity restriction |
| `IsPeriodicFPMidpointStep.half_nonneg` | 217 | 62 | PASS: h,dt > 0, all-node Péclet and initial nonnegativity, no CFL |
| `IsPeriodicFPMidpointStep.nonneg` | 256 | 70 | PASS: adds all-node CFL with dt, not dt/2, in its bound |
| `periodicCentralDiff_laplacian_quad_interior` | 323 | 78 | PASS: all four exactness identities, arbitrary xMin, h != 0, both excluded seam nodes |
| `IsPeriodicFPMidpointStep.firstMoment_balance` | 336 | 89 | PASS: both boundary equalities, h and dt nonzero, drift-weighted rate with factor h |
| `IsPeriodicFPMidpointStep.secondMoment_balance` | 375 | 99 | PASS: same hypotheses, raw second-moment rate and factor 2h, ν + x b on the right |
| `IsPeriodicStrangStep2D.mass_eq` | 413 | 108 | PASS: all three steps with separate coefficients, h != 0 and dt != 0 explicitly stated in note item 5 |
| `IsPeriodicStrangStep2D.nonneg` | 443 | 116 | PASS: Péclet and CFL for each substep, lengths dt/2,dt,dt/2, only initial m0 assumed nonnegative |
| `periodicFPMidpointStep_witness_positive` | 498 | 131 | PASS: explicit five-node densities, both masses one, strict positivity and inequality m1 != m0 |
| `periodicFPMidpointStep_witness_moments` | 541 | 148 | PASS: explicit delta midpoint, both seam values zero, moment rates 1 and 2 |

The theorem note's opening step context is relevant only to step assertions:
adjointness and the matrix identities quantify independently over arbitrary U,m.
Its numbered items and Lean agree on this. All conclusions are exact equalities or
pointwise nonnegativity assertions, not bounds with unspecified constants. The
coefficients may vary at every grid point; none is silently frozen to a scalar.
The Strang construction allows the third coefficient pair to differ from the first,
exactly as specified. No second-order convergence claim follows merely from this name.

### Independent proof sketches and dependencies of conclusions

1. **Matrix, adjointness and zero sums.** Expand the three stencil coefficients
as above and sum their three independent indicator terms against m. Each modular
shift is a permutation, so the difference operator is skew-adjoint and the
Laplacian self-adjoint for the finite sum. This yields sum U Fm = sum (HU)m.
Putting U=1 gives sum Fm=0. Alternatively summing each column directly cancels
2ν_j/h² - ν_j/h² - ν_j/h² and the two opposite drift coefficients.
For h=0 every division has the disclosed zero value and the identities still hold.
No hidden nonzero denominator is used in that case.

2. **Mass.** For dt != 0, the step gives m1-m0 = -dt F(mHalf).
Summing and multiplying by h gives equality of masses. Initial positivity and
normalization are not needed. At h=0 this is merely equality of zeros, expressly
acknowledged in the Statement. dt=0 cannot be canceled; the counterexample in
the definition note establishes that its exclusion is substantive.

3. **Midpoint positivity.** Set A=I+(dt/2)F_matrix. The two step equations give
A mHalf = m0. Since h>0, Péclet implies abs(b_j)/(2h) <= ν_j/h²;
therefore all off-diagonal entries of A are nonpositive, and its column sums
are exactly 1. This is enough for invertibility and an entrywise nonnegative
inverse, without assuming either in the theorem. Independently, choose a real
s at least max(1,max_j A_jj) and set B=sI-A. Then B has nonnegative entries and
every column sum is s-1. Thus the induced l1 norm of B/s is (s-1)/s < 1, so
A inverse = (1/s) sum_(k>=0) (B/s)^k exists and is nonnegative. Hence
mHalf=A inverse m0 >= 0. The proof's use of a matrix inverse is therefore
not its singular-matrix fallback. The scalar s is internal proof data, not an
extra hypothesis or a conclusion constant. The production proof uses the equivalent
Z-matrix comparison argument for the transpose, constructing its fields rather
than asking the caller to supply an inverse-positivity theorem.

4. **Endpoint positivity.** The step implies m1=mHalf-(dt/2)F(mHalf).
At i its three coefficients are 1-dt ν_i/h²,
(dt/2)(ν_(i+1)/h²-b_(i+1)/(2h)), and
(dt/2)(ν_(i-1)/h²+b_(i-1)/(2h)). CFL makes the first nonnegative
and Péclet makes the other two nonnegative. Coincident nodes for N=1,2 do
not invalidate a sum of nonnegative terms. The conditions are sufficient,
not claimed to characterize all data giving positive endpoints. Equality in
Péclet or CFL is allowed, as in the brief; zero diffusion and drift are allowed.
The stabilization claim is simply a <= max(ν,a), a=h abs(b)/2, for every real
parameter, independent of the positivity arguments.

5. **Polynomial exactness and moments.** At an interior node the chosen
representatives satisfy x_(i+1)=x_i+h and x_(i-1)=x_i-h. Substitution gives
Dc x=1, Delta x=0, Dc(x²)=2x and Delta(x²)=2 for every nonzero h,
including negative h, with no bound or sign assumption on xMin. Multiply the
step increment by x or x² and sum. Adjointness yields minus Hx=b and
minus H(x²)=2ν+2xb at the interior nodes. At the two exceptional nodes the
summands vanish by the two separate components of hbnd. Dividing by the
nonzero dt and multiplying by h yields exactly the two printed rates.
The second moment definition is not explicitly used by the target, but
(h/dt) sum x²(m1-m0) equals (M2(m1)-M2(m0))/dt by finite distributivity.

The boundary condition is a real restriction, not a consequence of periodicity.
For example N=5, h=1, dt=1/4, ν=b=1 and m0=mHalf=m1=1 is a valid
stationary step. Its first-moment rate is zero, whereas h sum b mHalf=5.
Thus dropping hbnd would make the advertised first-moment formula false.
For N=1,2 there is no interior index: the exactness assertion then has no
instances, while hbnd forces the whole midpoint density to zero. Those small
cases do not make the general results vacuous; the five-node example below
has nonzero rates. The note explicitly describes the boundary restriction and
the representative convention.

6. **Strang mass and positivity.** Apply the one-dimensional mass identity
to each column of the first substep, each row of the second, and each column
of the third. Multiply by the remaining factor h and interchange the finite
sums. All three time increments are nonzero when dt != 0. This actually
proves the two-dimensional mass result for h=0 as well (then both masses
vanish); the target's extra h != 0 is a declared restriction to genuine meshes,
classified under the restricted-project-lemma ruling, not an unreported source
hypothesis. It is not an excluded analytic exponent endpoint. For positivity,
first obtain m13 >= 0 from m0 >= 0, then m23 >= 0, then m1 >= 0. The first
and third CFL bounds use dt/2, and the second uses dt. The intermediate
nonnegativities are derived, never assumed in hstep. All arrays are universally
quantified; no endpoint or intermediate array depends on an unstated witness.

7. **Fixed witnesses.** The witness targets have no input binders or
existential choices: their three lets give explicit data. The first has
F(mHalf)=(-1,-1,4,-1,-1)/10 and
m0=(7,15,36,15,7)/80, m1=(9,17,28,17,9)/80.
Both are strictly positive, sum to one, and differ. h=1, dt=1/4, ν=1,b=0
satisfy Péclet and CFL. The second has midpoint δ₂, F(mHalf)=(0,-1/2,2,-3/2,0),
m0=(0,-1/16,5/4,-3/16,0) and m1=(0,1/16,3/4,3/16,0).
With xMin=-2, the first-moment difference is 1/4 and the second-moment
difference is 1/2, giving rates 1 and 2. Both examples satisfy the midpoint
and evolution equations by their construction m0=mHalf+F/8,
m1=mHalf-F/8. These arrays and rates were independently checked using exact
rational arithmetic. The moment example has negative initial entries, which
is permitted: the moment theorem assumes no initial nonnegativity. It does
not purport to witness positivity and boundary-vanishing simultaneously.

There is no arbitrary conclusion constant in any of the fifteen results. The
factors 1,2,h,dt are fixed by the definitions and the supplied parameters.
The numbers in the witnesses depend only on their displayed fixed five-node
data. The project brief's mention of examples is met by explicit witnesses,
stronger than bare existence. None of the structural results is replaced by
an example, an assumed duality identity, a mere scalar implication, or a
conservation clause built into the definition of a step.

## Mechanical checks, readability and known traps

`mfg.py coherence` completed with `1614 notes, 0 problems`. Its only statement-related
warning was `Periodic-Fokker-Planck-Midpoint-Scheme is proved, but task
SCHEMES-PERIODIC-FP-MIDPOINT is claimed`. That is workflow metadata, not a mathematical
assumption, and is left unchanged. It also reported 374 upstream declarations
without notes project-wide, without attributing a failure to these notes.
It printed no argument-free Prop-definition warning. Direct inspection confirms
that both step predicates depend on their grid/coefficient/density arguments;
the closed witness propositions are proved theorems, never assumed definitions.

There are no integrals, derivatives, Sobolev supports, dual-space identifications,
compactness claims, infinite-dimensional target spaces or weak subsequence
arguments here. Thus none of the four listed functional-analytic traps is used.
Finite real sums require neither integrability nor a convergence hypothesis.
The relevant traps are totalized division, modular neighbor coincidences,
column versus row sums, and the nonperiodic coordinate cut; each is addressed
explicitly above. Hypotheses translate directly into numerical analysis language.
No mesh normalization h=1/N, smoothness, unit mass or hidden strict positivity is
assumed. This is a finite-grid scheme and its algebraic properties, not a claim
of consistency order, convergence to a PDE, or existence of a nonlinear MFG solution.

No other auditor's comparison or seeded-test fixture was read. No audit record,
source, note, challenge or proof was edited, and no git write was run. The check
is a statement audit with exact-arithmetic verification, not a new Lean build or
kernel replay. `mfg.py audit-form` is the final read-only comparison-form check.
