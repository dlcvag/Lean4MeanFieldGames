# Fidelity comparison: Evaluation-Cone-Weak-Limit

## Source premises (recorded before opening the note or Lean)

Source: `literature/books/Tran2021/chapter-convextorus.tex:97–153,306–332,424–447`, lemma `lem: measures stab`. Fix a positive control radius h, compact phase space Tⁿ×closedBall(0,h), and z∈Tⁿ. For every natural j, λ_j>0, λ_j→0, and μ_j is a finite Radon measure nonnegative on G_{z,λ_j}; assume weak convergence against continuous test functions to a finite Radon μ. Then μ is nonnegative on G₀. These dual cones force positivity, but NOT mass one. G_{z,λ} consists of φ−λu(z), where u is a continuous periodic viscosity subsolution of λu+H_φ(y,Du)≤0 and H_φ=max_{|v|≤h}(p·v−φ(y,v)). G₀ uses λ=0. The proof tests φ+λ_j(u−u(z)) and passes to limits; it does not require an original Hamiltonian, minimizing measure, or coercivity beyond the control-ball construction.

## Comparison and verdict

Verdict: PASS

This verdict is for the stated theorem’s fidelity. The additional nonzero example in the note’s Fidelity paragraph 3 is false; a counterexample and a correction are recorded below. That error is not a missing theorem hypothesis or a counterexample to the audited implication.

`Challenges/PDEBase/HamiltonJacobi/VanishingDiscountSelection.lean:43` exactly asserts the source’s limit implication. The functional formulation loses neither finite masses nor tests. In particular there is no hidden normalization ℓ(1)=1. In `lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean:41–96`, the space contains functions on all of ℝⁿ×ℝⁿ, unrestricted off the control slab. It is not literally the compact-space C(K). Nevertheless the cone conditions force the appropriate quotient: if g vanishes on the slab, then both g and −g lie in every evaluation cone, using u=0. Thus every ℓⱼ annihilates g, and the pointwise limit ℓ₀ does too. All costs nonnegative on the slab also belong to every cone, using u=0. Hence these functionals descend to positive functionals on C(Tⁿ×closedBall(0,h)); the estimate `abs(ℓ(f)) ≤ ‖f‖∞ ℓ(1)` makes them continuous and the Riesz theorem gives precisely the finite positive Radon measures of the source. Every continuous compact-space cost has such a lift/extension. The source itself proves positivity of dual-cone measures at `chapter-convextorus.tex:147–153`, so using unsigned positive functionals here loses no signed measure from its cone. This does not claim that every algebraic linear functional on the unrestricted carrier is a measure.

Definition checks under hh and carrier membership: body PASS, carrier PASS after the quotient just explained, representative independence PASS, characterization PASS, choice independence PASS. `evalHamiltonian` takes a supremum over a nonempty compact ball of a continuous function and therefore gives a genuine attained maximum. All cones use the same viscosity equation and sign as the source. Continuity of u is included, not silently dropped. The carrier has the three usual submodule closure fields and no mathematical assumption beyond continuity and periodicity. No arbitrary representative, epsilon choice or integral is used in the Lean statement.

Independent proof: for f∈G₀ choose its continuous periodic subsolution u. The cost U(y,v)=u(y) belongs to the carrier. For every j, `f+λⱼ(U−u(z))` belongs to G_{z,λⱼ}, since adding λⱼU to the cost subtracts λⱼu from its Hamiltonian. Linearity gives `ℓⱼ(f) ≥ λⱼ ℓⱼ(u(z)−U)`. The second factor converges by the stated pointwise convergence, hence its product with λⱼ tends to zero. Passing to the limit gives ℓ₀(f)≥0. This proof works on the actual unquotiented carrier and does not assume continuity of a linear map. There is no conclusion constant or selected subsequence; the supplied λ-sequence and limit functional remain universally quantified. The result is the complete source lemma.

Nonvacuity and correction to the note: ℓⱼ=ℓ₀=0, λⱼ=1/(j+1), h=1 satisfy the hypotheses. However the claimed witness `ℓ(f)=∫₀¹ f(y,0)dy`, nonnegative on every discounted cone, is incorrect. Take n=1, h=1, z=0, any λ>0 and u(y)=cos(2πy). Put `φ(y,v)=λu(y)+v u′(y)`. Then `H_φ(y,p)=abs(p−u′(y))−λu(y)`, so u is a classical solution of λu+H_φ(y,Du)=0. Thus `f=φ−λu(0)` lies in G_{0,λ}, but

`ℓ(f)=λ∫₀¹(cos(2πy)−1)dy=−λ<0`.

All functions in this example are continuous and periodic on the slab; all integrals are finite, and the failure holds for arbitrarily small positive λ. Remove that claimed nonzero example or replace it with an actually discounted dual measure. The zero witness already establishes satisfiability, and the independent proof above establishes the theorem. No source misprint is implicated by this note-only error.

The measure reasoning is on a compact phase space with weak convergence explicitly assumed; it never infers weak compactness from an L¹ bound. Riesz is applied to C(K), not to L∞. Scalar codomains and finite-dimensional Euclidean geometry are explicit. Compact-support density and vector-valued traps do not arise. In n=0 the argument reduces to scalar costs and the same limit inequality.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `h : ℝ` | source |
| `hh : 0 < h` | standing |
| `z : ℝⁿ` (a torus lift) | source |
| `lam : ℕ → ℝ` | source |
| `hlam_pos`: every j, lam j>0 | source |
| `hlam`: lam j→0 | source |
| `ℓ : ℕ → PeriodicContinuousBall n h →ₗ[ℝ] ℝ` | source |
| Linearity of each ℓⱼ: addition and real scalar multiplication | source |
| `hℓ`: every j and carrier f, membership in G_{z,lam j} implies nonnegativity | source |
| `ℓ₀` and its addition/scalar linearity | source |
| `hconv`: every carrier cost f, scalar convergence ℓⱼ(f)→ℓ₀(f) | source |
| Conclusion f in the carrier | source |
| Conclusion hypothesis f∈G₀ | source |
| `PeriodicContinuousBall` carrier: all real-valued functions on ℝⁿ×ℝⁿ with the following restrictions | typing |
| Carrier predicate `ContinuousOn` the closed control slab | standing |
| Carrier predicate: periodic in y for every v in the closed ball | standing |
| `IsPeriodic`: every integer vector k and point y, equality under translation | standing |
| Submodule field `zero_mem'`: zero belongs to the carrier | typing |
| Submodule field `add_mem'`: closure under addition | typing |
| Submodule field `smul_mem'`: closure under real scalar multiplication | typing |
| `evalHamiltonian`: all controls v in the closed h-ball, supremum of p·v−φ(y,v) | source |
| `evalSet`: cost φ satisfying the carrier predicate | source |
| `evalSet`: continuous u | source |
| `evalSet`: periodic u | source |
| `evalSet`: static viscosity subsolution of λu+H_φ≤0 | source |
| Subsolution predicate: every y, every Fréchet supergradient, inequality ≤0 | source |
| Fréchet supergradient: every positive error and its eventual local inequality | source |
| `evalCone`: witnesses φ,u in evalSet and f=φ−λu(z) | source |
| `evalSetZero`, `evalConeZero`: same fields with λ=0 and a witness u | source |

## Mechanical checks and scope

`mfg.py coherence` printed no argument-free `Prop` warning for this target or its definition closure. It reported two unrelated failures: the built book edition and built status edition are out of date, plus an informational count of 376 undocumented upstream declarations. No generated file was rewritten. These targets occur only in their challenge files, with `sorry`; the solution modules named in the challenge comments do not yet exist. This is a statement-fidelity audit, not proof or build certification. No other system’s comparison was read. Validation: `mfg.py audit-form` accepted all seven requested comparisons (exit 0).
