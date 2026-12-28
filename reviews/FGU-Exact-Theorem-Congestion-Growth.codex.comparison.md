# FGU-Exact-Theorem-Congestion-Growth — fidelity audit

## Premises from the source

I used literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex and the matching PDF.
Problem 1.1 uses any natural dimension d, the flat periodic torus with volume dx, a real
potential V, and real H(x,p,r) for Euclidean momenta p and strictly positive densities r.
By (H1), H is measurable and for almost every x both H and its actual p-gradient are
continuous jointly in (p,r). Assumption 2.2 adds monotonicity of (−H,rDₚH) in (r,p)
for all pairs at each such x.

Theorem 1.6 assumes 2.2 and 2.5 including (H3).
For each choice of growth witnesses C > 0, α > 1, β > 0 the bounds hold for a.e. x
simultaneously for all p and r > 0, with H(x,0,r) ≤ C − r^β/C. With b = β+1 and
g = αb/β by (2.11), every V in L^(b/β) must admit some pair in L^b × W^(1,g).
For τ ∈ [0,1] and k = α(1+τ/β), require H ≥ |p|^k/(C(1+r^τ)) − C(r^β+1)
and |DₚH| ≤ C[(1/r+1/r^τ)|p|^(k−1)+r^(β−β/α)+1/r]. The pair must be strong.

Definition 1.2 requires measurable V, (H1) and the right limits at zero for every
p at almost every x, H possibly +∞ and flux finite with jointly continuous extension
(H2–H3). For m ≥ 0 in L¹ and u in W¹,¹ require integrable flux J, u + H(x,Du,m) ≤ V
a.e. with equality a.e. on m > 0, and ∫((m−1)φ + J·Dφ) = 0 for every smooth periodic φ.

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
| τ, congestion parameter | source |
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
| hgrowth, CongestionGrowth | source |
| CongestionGrowth.C_pos | source |
| CongestionGrowth.one_lt_α | source |
| CongestionGrowth.β_pos | source |
| CongestionGrowth.upper at zero momentum | source |
| CongestionGrowth.gradient_upper | source |
| CongestionGrowth.lower | source |
| r > 0 in all growth estimates | source |
| CongestionGrowth.τ_mem, both endpoints | source |
| CongestionGrowth.toFluxLimit | source |
| FluxLimit.exists_limit for all p | source |
| FluxLimit.continuous_flux up to zero | source |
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
| IsStrongSolution.density_integrable | source |
| IsStrongSolution.value_sobolev | source |
| IsStrongSolution.density_nonneg | source |
| IsStrongSolution.flux_integrable | source |
| IsStrongSolution.hamilton_jacobi_le | source |
| IsStrongSolution.hamilton_jacobi_eq, restricted to m > 0 | source |
| IsStrongSolution.transport, for every φ | source |
| s ↓ 0, right-hand density variable for both limits | source |
| L, the corresponding extended scalar or finite vector limit | source |
| m in L^(β+1) | source |
| HasSobolevGradient for the same u and Du at α(β+1)/β | source |

Verdict: PASS

**Source and note.** Theorem 1.6 (source lines 320–322 and 468–475) uses (H1) through
Assumption 2.2. The note passes this through its monotone Hamiltonian link. The
positive-density domain is open, with the a.e. quantifier before the state variables.
The Euclidean norm is the square root of the sum of squares. Lebesgue measurability
is for the product restricted to this domain. No Borel or global periodicity
assumption is imposed on the supplied data.

The note preserves the singular bound, including the sum of reciprocals in the
gradient estimate and the single reciprocal of 1+r^τ in the lower bound. The powers
are k−1 and k respectively. Both τ = 0 and τ = 1 are admitted. The growth structure
inherits both fields of (H3), including joint continuity through zero. A finite flux
limit need not vanish, so using the limit in transport is essential.

**Note and Lean.** `exists_strongSolution_of_congestionGrowth` in
`examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Exact/Main.lean:177`
matches the target in `examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean`.
I compared the definitions with `Spec/Exact.lean` in the same paper package and
checked the current exported signature and passing target record. The generated
signature in the note still shows `[Fact (0 < d)]`. The Statement, challenge and
current theorem all cover zero. The proof introduces that instance only after
the singleton case, where m = 1, Du is empty and u = V − H(x,0,1).
Here the HJ equation is exact and both transport terms vanish.

**Witnesses and strength.** For every admissible choice of data and growth
parameters, m, u and Du may depend on all of them. The same three witnesses
satisfy Definition 1.2 and both higher integrability conclusions. The Sobolev
bundle includes u itself. No estimate uniform in the input data or uniqueness
is claimed. This is the full existence conclusion.

**Nonvacuity and total operations.** Take V = 0, H = |p|²/2 − r, DₚH = p, m = 1, u = 1, Du = 0. The monotonicity
pairing is (r₁−r₂)² + (r₁+r₂)|p₁−p₂|²/2.
C = 2, α = 2 and β = 1, with τ = 0, work. The flux is zero at the candidate and the HJ equation holds.
All denominators are positive where used, and the three Lᵖ exponents exceed 1
before conversion to extended nonnegative reals. The derivative field is certified
by `HasFDerivAt`. Monotonicity makes H nonincreasing in r, so its right limit is
the supremum, possibly +∞. The HJ upper bound excludes +∞ a.e. Both limits
are unique a.e. for all p. Flux and density in L¹ make transport finite.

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
