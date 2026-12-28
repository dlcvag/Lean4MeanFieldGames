# Fidelity audit: Effective-Hamiltonian-Split-No-Flat-Part

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex:1348–1366` (Tran2021, author source).

Example 4.25 fixes dimension two, V(y₁,y₂)=Vtilde(y₁), Vtilde continuous periodic with minimum zero and zero set {1/2} in the cell. For all (p₁,p₂), Hbar=Kbar(p₁)+p₂²/2. Thus the minimum level has empty interior, and the zero set is not trapped inside the open square. The singleton zero assumption is unnecessary for the splitting and nonflatness: any nonnegative periodic Vtilde attaining zero has the same conclusions.

## Binder and hypothesis inventory

Rows shared by several listed targets apply to every occurrence; target-specific rows are identified.

| Binder or hypothesis | Classification |
|---|---|
| V₀ : ℝ → ℝ, general potential rather than singleton zero set | ruled (plan.md section 14) |
| formula: p : ℝ² | source |
| nonflatness: hV₀ : Continuous V₀ | source |
| nonflatness: hV₀nn : ∀ t, 0 ≤ V₀ t | source |
| nonflatness: t₀ : ℝ | source |
| nonflatness: ht₀ : V₀ t₀ = 0 | source |
| not_trap: h : V₀(1/2)=0 | source |
| not_trap conclusion: every y : ℝ² | source |
| not_trap conclusion: every i : Fin 2 and yᵢ ∈ [0,1] | source |
| not_trap conclusion: V₀(y₀)=0 | source |
| not_trap conclusion: every i and yᵢ ∈ (0,1) | source |
| hK (dimension one) : IsPeriodicCoerciveHamiltonian for the indicated Hamiltonian | standing |
| hK (dimension one).continuous : joint continuity | standing |
| hK (dimension one).periodic : all integer shifts k, positions y and momenta p | standing |
| hK (dimension one).coercive : ∀ M, ∃ R, ∀ y,p, R≤‖p‖ → M≤H(y,p) | standing |
| hH (dimension two) : IsPeriodicCoerciveHamiltonian for the indicated Hamiltonian | standing |
| hH (dimension two).continuous : joint continuity | standing |
| hH (dimension two).periodic : all integer shifts k, positions y and momenta p | standing |
| hH (dimension two).coercive : ∀ M, ∃ R, ∀ y,p, R≤‖p‖ → M≤H(y,p) | standing |
| effectiveHamiltonian: chosen cell constant c | source |
| IsCellConstant: witness v : ℝⁿ → ℝ | source |
| IsCellConstant: Continuous v | source |
| IsCellConstant: IsPeriodic v | source |
| IsPeriodic: every integer shift k and position y | standing |
| IsCellConstant: IsCellSolution at the specified momentum and level | source |
| IsCellSolution: static subsolution inequality for every y and supergradient q | source |
| IsCellSolution: static supersolution inequality for every y and subgradient q | source |
| Fréchet differential tests: every positive error η and sufficiently close point z | source |
| HasFlatPartAtMin: all comparison points q for each candidate minimizer p | source |
| HasFlatPartAtMin: nonempty interior of the global minimizer set | source |

## Source against note; note against Lean

The note discloses the generalization from Example 4.25's singleton zero at 1/2. The signatures at `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianFlatParts.lean:60`, `:74`, and `:86` match the implementation at `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianFlatParts.lean:522`, `:600`, and `:641`, including the dimension-one hK and dimension-two hH that the generated note display abbreviates. I checked the coordinate lifting and the final nonflatness argument. The unused-looking hV₀ is redundant continuity, not a new regularity demand.

Proof sketch supporting the disclosed section-14 generalization: lift any continuous periodic one-dimensional corrector w by v(y₁,y₂)=w(y₁). Its second super- and subgradient coordinates vanish. The two-dimensional equation therefore has level Kbar(p₁)+p₂²/2, identified by cell-constant uniqueness. This uses no special zero-set geometry or normalization. If V₀≥0 attains zero, Kbar≥0 and Kbar(0)=0. Every minimizer of Hbar must have p₂=0. Perturbing its second coordinate yields a positive value inside any neighbourhood, so the minimizer set has empty interior. For the last target the point (1/2,0) is a zero in the closed square and is not in the open square. No periodicity is needed for this elementary last assertion.

## Constants, definitions, and traps

There are no existential estimate constants. The effective Hamiltonians are unique cell constants under hK,hH, not Classical.epsilon fallback values; the supplied dimensions and EuclideanSpace.single select the first coordinate without changing the norm. HasFlatPartAtMin tests global minima. The no-flatness conclusion concerns every possible open set of minimizers, not just a neighbourhood of the origin. This matters because failure to be flat near one minimizer alone would not prove the target.

A genuine witness is V₀(t)=1+cos(2πt), which vanishes at 1/2 modulo integers. All three claims are nonvacuous. The general splitting also allows negative or shifted potentials, as it should. There are no integral, unguarded derivative, zero denominator or sInf terms in the targets. Cell-solution differentials are set-defined inequalities. The support/duality/weak-compactness traps do not arise, and the full example, not a preliminary lemma, is stated.

Verdict: PASS

Mechanical warnings: `mfg.py coherence` reported 1421 notes, 0 problems, plus the informational 349 upstream declarations without notes. No zero-argument Prop warning was printed. The inspected closure has no fixed theorem assumed as a Prop field. Final form verification is `mfg.py audit-form`; no new build or proof audit is claimed.
