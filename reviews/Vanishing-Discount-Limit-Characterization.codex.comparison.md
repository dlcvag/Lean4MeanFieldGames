# Fidelity comparison: Vanishing-Discount-Limit-Characterization

## Source premises (recorded before opening the note or Lean)

Source: `literature/books/Tran2021/chapter-convextorus.tex:17–40,97–110,517–607`, theorem `thm: selection problem vanishing discount with characterization`. Under continuous periodic uniformly coercive momentum-convex H, vλ+Hbar(0)/λ tends uniformly as λ→0+ to the pointwise supremum of critical subsolutions w of H(y,Dw)≤Hbar(0) satisfying ∫w dμ≤0 for every minimizing probability measure μ. In the compact-control representation H(y,p)=max_{|v|≤h}(p·v−L(y,v)), h>0 and L continuous, minimizers are probabilities in G₀′ with ∫L dμ=−Hbar(0). The source permits reduction to this representation. All critical subsolutions and all minimizing measures are quantified; no chosen minimizer is built into the envelope.

## Comparison and verdict

Verdict: PASS

`Challenges/PDEBase/HamiltonJacobi/VanishingDiscountSelection.lean:85` faithfully states the explicitly disclosed compact-control case of Theorem 6.10. The note’s Statement assumes H=H_L, and its Fidelity says it covers Hamiltonians already of that form rather than proving the reduction for arbitrary H. This is an admissible restricted result under plan.md section 7, “Restricted statements and project lemmas”; it should not be counted as a proof of the unrestricted source theorem’s reduction. The source itself defines its minimizing measures after that reduction at `chapter-convextorus.tex:97–110,518–525`. There is no unsupported smoothness or strict-convexity assumption.

Definition checks: body PASS, carrier PASS, representative independence PASS, characterization PASS, arbitrary-choice independence PASS under the stated assumptions. The periodic coercive bundle has only continuity, periodicity and uniform coercivity (`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43`). The actual cell constant is used, with existence/uniqueness at `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485–504`. The positive-discount selected solution is the unique bounded continuous viscosity solution, by `lean/PDEBase/HamiltonJacobi/DiscountedCellEstimates.lean:416–478`. The `Classical.epsilon` definitions cannot choose junk values under these hypotheses. Their implementation changes are logged in `docs/SPEC_CHANGES.md` under 11 and 12 December 2026.

The cost carrier and cones at `lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean:41–96` need care: off-ball values are unrestricted. If g vanishes on the slab, ±g belong to G₀ with subsolution 0, so any ℓ∈M₀ annihilates g. If f is nonnegative on the slab, f∈G₀ with subsolution 0, so ℓ is positive. The normalization in the target applies to every representative of the constant-one cost. It consequently gives mass exactly one on the quotient C(Tⁿ×closedBall(0,h)), and positivity gives norm continuity by `abs(ℓ(f))≤‖f‖∞`. Riesz identifies exactly probability measures, not arbitrary algebraic dual elements. The last condition `ℓ L=−Hbar(0)` is the source’s minimizing condition with the correct sign. It is a definition of the set of minimizers, not an assumed existence of a special measure. All compact-space continuous functions admit lifts in the carrier.

`periodicLipschitzSubsolutions` at `lean/PDEBase/Spec/HamiltonJacobi/AubrySet.lean:43` asks for Lipschitz regularity, periodicity and the viscosity subsolution inequality H(y,Dv)−c≤0. At the critical level, coercivity makes every continuous periodic subsolution Lipschitz, so no source subsolution is lost. The universally quantified `hv` in the pairing is not a vacuity loophole: Lipschitz continuity and periodicity produce that proof for each v already in this set. Proof irrelevance means all choices of hv give the same subtype element. Thus E really imposes the nonpositive pairing with every minimizer, and its pointwise image is the source envelope.

Junk-value check for the envelope, independent of the theorem’s claimed convergence: M₀ is nonempty by the source’s minimum representation theorem (`chapter-convextorus.tex:338–345`). A critical solution w exists. Subtracting max w makes w nonpositive pointwise and leaves its gradient unchanged, so w−max w belongs to E. Coercivity gives all critical subsolutions one common Lipschitz bound, hence one common oscillation bound D on the torus. For v∈E, pairing with any μ∈M₀ gives inf v≤∫v dμ≤0, so v(y)≤D for every y. Thus the value set is nonempty and bounded above at every y; `sSup` is genuine. These arguments are necessary: the note’s assertion that convergence to a real `sSup` alone could guarantee nonemptiness/boundedness is not a valid logical safeguard. For instance a family identically zero converges to `sSup ∅ = 0`; the required guarantees here come from the actual hypotheses just checked.

The conclusion identifies the entire positive-discount limit; no subsequence or selected minimizer is built into the envelope. It is uniform in y, and `𝓝[>] 0` excludes the fallback solution and zero denominator at λ=0. The limit may depend on H and the supplied L,h, but all such representations are quantified. No constant is required uniform over different representations. Nonvacuity: choose h=1, L=0, H(y,p)=‖p‖. Then Hbar(0)=0, vλ=0, the critical subsolutions are constants, M₀ includes the zero-velocity probabilities, E consists of constants ≤0 and its envelope is zero. The n=0 case likewise reduces to scalar constants.

There is no integral with unproved integrability in the statement; its pairings correspond to continuous functions on a compact phase space. No L∞ dual identification or L¹ compactness inference is made. The vector-target and compact-support traps are absent. The hypotheses and three minimizer conditions have standard mathematical meanings despite the long Lean `let` expressions.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | standing |
| `H : ℝⁿ → ℝⁿ → ℝ` | source |
| `hH : IsPeriodicCoerciveHamiltonian H` | standing |
| `hH.continuous`: joint continuity | standing |
| `hH.periodic`: every integer vector k and points y,p, invariance of H in y | standing |
| `hH.coercive`: every real M, some R, all y,p beyond R | standing |
| `hconv`: every y, `ConvexOn ℝ univ (H y)` | source |
| `h : ℝ` | standing |
| `hh : 0 < h` | standing |
| `L : PeriodicContinuousBall n h` | standing |
| `hHL`: H(y,p)=H_L(y,p) for all y,p | ruled (plan.md section 7, explicitly disclosed restricted statements) |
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
| Cell constant: continuous periodic witness v | source |
| Cell constant: both viscosity inequalities for H(y,p+Dv)−c | source |
| `IsPeriodic` of v: every integer translate and spatial point | standing |
| Viscosity components: every spatial point and Fréchet super/subgradient, with the appropriate sign | source |
| Fréchet differential tests: every positive error and eventual local inequality | source |
| Discounted solution predicate: continuous v | source |
| Discounted solution predicate: bounded range of v | standing |
| Discounted solution predicate: both viscosity inequalities for λv+H(y,p+Dv) | source |
| Positive λ guard of the chosen discounted solution | source |
| `M₀` variable ℓ: real-linear functional, addition and scalar laws | source |
| `M₀` nonnegativity: every carrier f in G₀ | source |
| `M₀` normalization: every carrier f equal to 1 at all y,v with ‖v‖≤h | source |
| `M₀` minimizing equality ℓ(L)=−Hbar(0) | source |
| `E` variable v: real-valued spatial function | source |
| `E` subsolution field: some NNReal Lipschitz bound K | standing |
| `E` subsolution field: periodicity under every integer translate | standing |
| `E` subsolution field: critical viscosity inequality | source |
| `E` constraint: every ℓ∈M₀ | source |
| `hv`: every proof that (y,w)↦v(y) belongs to the carrier | typing |
| `E` pairing bound ℓ(v)≤0 | source |
| Envelope at every spatial y: sSup of values v(y) with v∈E | source |
| Positive-discount filter parameter λ and all spatial y in uniform convergence | source |

## Mechanical checks and scope

`mfg.py coherence` printed no argument-free `Prop` warning for this target or its definition closure. It reported two unrelated failures: the built book edition and built status edition are out of date, plus an informational count of 376 undocumented upstream declarations. No generated file was rewritten. These targets occur only in their challenge files, with `sorry`; the solution modules named in the challenge comments do not yet exist. This is a statement-fidelity audit, not proof or build certification. No other system’s comparison was read. Validation: `mfg.py audit-form` accepted all seven requested comparisons (exit 0).
