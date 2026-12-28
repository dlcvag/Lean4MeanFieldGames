# FGU-Exact-Theorem-Weak-Growth — fidelity audit

## Premises from the source

I used literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex and the matching PDF.
Problem 1.1 uses any natural dimension d, the flat periodic torus with volume dx, a real
potential V, and real H(x,p,r) for Euclidean momenta p and strictly positive densities r.
By (H1), H is measurable and for almost every x both H and its actual p-gradient are
continuous jointly in (p,r). Assumption 2.2 adds monotonicity of (−H,rDₚH) in (r,p)
for all pairs at each such x.

Theorem 1.7 assumes 2.2 and 2.6.
For each choice of growth witnesses C > 0, α > 1, β > 0 the bounds hold for a.e. x
simultaneously for all p and r > 0, with H(x,0,r) ≤ C − r^β/C. With b = β+1 and
g = αb/β by (2.11), every V in L^(b/β) must admit some pair in L^b × W^(1,g).
Require H ≥ |p|^α/C − C(r^β+1) and |DₚH| ≤ f(p,r) for one continuous real
majorant on ℝᵈ × (0,∞) independent of x. The pair must be weak.

Definition 1.4 uses Assumption 2.2 and measurable V. For m ≥ 0 in L¹ and u in W¹,¹,
require the integral of (−v−H(x,Dv,μ)+V)(μ−m) + μDₚH(x,Dv,μ)·(Dv−Du) + (μ−1)(v−u)
to be nonnegative for every essentially bounded μ with positive essential infimum and
every W¹,∞ function v. The displayed pairing must make sense.

## Binders and fields

| Binder or hypothesis | Classification |
| --- | --- |
| d, natural spatial dimension | standing |
| V, potential on the cube | source |
| H, Hamiltonian | source |
| DpH, momentum gradient | source |
| Total extensions to ambient coordinates and real density arguments | typing |
| C, common constant | source |
| α, momentum exponent | source |
| β, density exponent | source |
| hmon, Assumption 2.2 | source |
| HypothesisMonotone.toRegularityH | source |
| RegularityH.aemeasurable_H on the positive-density product | source |
| RegularityH.continuous_H | source |
| RegularityH.gradient_H, actual Fréchet derivative | source |
| RegularityH.continuous_DpH | source |
| HypothesisMonotone.monotone | source |
| p₁, first momentum | source |
| m₁, first density | source |
| m₁ > 0 | source |
| p₂, second momentum | source |
| m₂, second density | source |
| m₂ > 0 | source |
| hgrowth, WeakGrowth | source |
| WeakGrowth.C_pos | source |
| WeakGrowth.one_lt_α | source |
| WeakGrowth.β_pos | source |
| WeakGrowth.upper at zero momentum | source |
| WeakGrowth.gradient_upper | source |
| WeakGrowth.lower | source |
| r > 0 in all growth estimates | source |
| f, one majorant before the a.e. quantifier | ruled (author decision of 16 December 2026, paper_registry/FerreiraGomesUcer2025.toml, FGU-UNIFORM-BOUND) |
| Continuity of f on positive densities | source |
| Pointwise majorization by f for all p and positive r at a.e. x | source |
| hV, V in L^((β+1)/β) | source |
| m, density | source |
| u, value | source |
| Du, spatial weak derivative | source |
| x, a.e. cube coordinate | standing |
| p, arbitrary momentum | standing |
| r, density argument | standing |
| i, arbitrary spatial coordinate | standing |
| k, integer translation | standing |
| Sobolev exponent, 1 for the candidate and as specified in each use | source |
| HasSobolevGradient.function_memLp | source |
| HasSobolevGradient.gradient_memLp, each i | source |
| HasSobolevGradient.integration_by_parts, all φ and i | source |
| φ, arbitrary smooth periodic test | source |
| SmoothPeriodic.toFun | source |
| SmoothPeriodic.smooth | source |
| SmoothPeriodic.periodic | source |
| IsWeakSolution.density_integrable | source |
| IsWeakSolution.value_sobolev | source |
| IsWeakSolution.density_nonneg | source |
| IsWeakSolution.variational, all admissible tests | source |
| μ, test density | source |
| υ, test value | source |
| Dυ, its gradient | source |
| μ in L∞ | source |
| c, lower bound | source |
| c > 0 | source |
| c ≤ μ a.e. | source |
| HasSobolevGradient at ∞ for υ and Dυ | source |
| Integrability of the full variational integrand | ruled (docs/SPEC_CHANGES.md, 11 November 2026) |
| Nonnegativity of its integral | source |
| m in L^(β+1) | source |
| HasSobolevGradient for the same u and Du at α(β+1)/β | source |

Verdict: PASS

**Source and note.** Theorem 1.7 (source lines 327–329 and 477–492) uses (H1) through
Assumption 2.2. The note passes this through its monotone Hamiltonian link. The
positive-density domain is open, with the a.e. quantifier before the state variables.
The Euclidean norm is the square root of the sum of squares. Lebesgue measurability
is for the product restricted to this domain. No Borel or global periodicity
assumption is imposed on the supplied data.

The continuous f is chosen before x. This agrees with the use of essential
boundedness in the proof at source line 1963 and the recorded author clarification.
It is enough to bound f on the compact range containing Dυ and μ, with μ bounded
away from zero. The upper and lower bounds at zero momentum and integration of
DₚH along segments then bound H at the test pair. Hölder with exponents b and b/β
controls Vm. Thus the full variational integrand is integrable. The inequality
uses all W¹,∞ values and all L∞ densities of positive essential infimum, with
no smoothness or common positive lower bound imposed on the densities.

**Note and Lean.** `exists_weakSolution_of_weakGrowth` in
`examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Exact/Main.lean:270`
matches the target in `examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean`.
I compared the definitions with `Spec/Exact.lean` in the same paper package and
checked the current exported signature and passing target record. The generated
signature in the note still shows `[Fact (0 < d)]`. The Statement, challenge and
current theorem all cover zero. The proof introduces that instance only after
the singleton case, where m = 1, Du is empty and u = V − H(x,0,1).
Here the weak residual is (H(x,0,1)−H(x,0,μ))(μ−1) ≥ 0 by monotonicity.

**Witnesses and strength.** For every admissible choice of data and growth
parameters, m, u and Du may depend on all of them. The same three witnesses
satisfy Definition 1.4 and both higher integrability conclusions. The Sobolev
bundle includes u itself. No estimate uniform in the input data or uniqueness
is claimed. This is the full existence conclusion.

**Nonvacuity and total operations.** Take V = 0, H = |p|²/2 − r, DₚH = p, m = 1, u = 1, Du = 0. The monotonicity
pairing is (r₁−r₂)² + (r₁+r₂)|p₁−p₂|²/2.
C = 2, α = 2 and β = 1, with f(p,r) = |p|, work. The weak integrand is (μ−1)² + (μ+1)|Dυ|²/2.
All denominators are positive where used, and the three Lᵖ exponents exceed 1
before conversion to extended nonnegative reals. The derivative field is certified
by `HasFDerivAt`. Only positive test densities enter H and DₚH a.e.
The explicit integrability conjunct prevents a default zero integral.

The cube with restricted volume is a fundamental domain. Smooth periodic tests encode
the identifications at its faces. Their derivatives are genuine and bounded on the
closed cube, so the two Sobolev integrals are finite by L¹ inclusion on finite volume.
Componentwise bounds describe the finite-dimensional vector space. No compact-support
claim on a restricted measure, identification of the dual of L∞, or extraction of a
weakly convergent sequence from L¹ boundedness is involved.

## Mechanical checks

`mfg.py coherence` emitted no statement-specific warning. No argument-free local Prop
appears as a hidden assumption. Coherence reports a mismatch for this note’s generated
book entry and a stale ledger. I assessed the Statement and the current export.
