# Fidelity audit: Effective-Hamiltonian-Radial-Wells

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex:2039–2101, 2130–2152` (Tran2021, author source).

Under the full profile and branch assumptions just stated at displays general radial 1 and following bullets, V is arbitrary continuous periodic. For each p, Hbar_m=max(Kbar_(m−1),Phibar_(2m),φ(s₂ₘ)−min V), and Kbar_(m−1)=min(Hbar_(m−1),Phibar_(2m−1),φ(s₂ₘ₋₁)−max V). Both are even. If osc V≥φ(s₂ₘ₋₁)−φ(s₂ₘ), Hbar_m=max(Phibar_(2m),φ(s₂ₘ)−min V) and is quasiconvex. These are claims about actual effective cell constants, including the anti-coercive branches.

## Binder and hypothesis inventory

Each repeated binder is classified identically in all listed targets; rows marked formula or evenness identify their narrower occurrence.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | source |
| m : ℕ | source |
| s : ℕ → ℝ, only finite used indices | typing |
| φ : ℝ → ℝ, only nonnegative radii | typing |
| φs : ℕ → ℝ → ℝ, only used branches and radii | typing |
| V : ℝⁿ → ℝ | source |
| hφ : IsRadialWellProfile | source |
| hφs : IsRadialWellBranches | source |
| hφ.one_le : 1≤m | source |
| hφ.s_zero : s 0=0 | source |
| hφ.s_lt : ∀ i<2m, s i<s(i+1) | source |
| hφ.continuousOn : continuous φ on [0,∞) | source |
| hφ.strictMonoOn : ∀ i<m, increase on even interval | source |
| hφ.strictMonoOn_last : increase on terminal ray | source |
| hφ.strictAntiOn : ∀ i<m, decrease on odd interval | source |
| hφ.min_lt : ∀ i<m, successive minima strictly decrease | source |
| hφ.max_lt : ∀ i, i+1<m → successive maxima strictly increase | source |
| hφ.tendsto_atTop : φ→+∞ | source |
| hφs.continuousOn_even : ∀ i≤m, even branch continuous | source |
| hφs.strictMonoOn_even : ∀ i≤m, even branch strictly increasing | source |
| hφs.eqOn_even : ∀ i<m, even branch agrees on its interval | source |
| hφs.eqOn_last : final branch agrees on the terminal ray | source |
| hφs.tendsto_even : ∀ i≤m, even branch→+∞ | source |
| hφs.even_le : ∀ i<m, ∀ r≥0, next even branch ≤ previous | source |
| hφs.continuousOn_odd : ∀ i<m, odd branch continuous | source |
| hφs.strictAntiOn_odd : ∀ i<m, odd branch strictly decreasing | source |
| hφs.eqOn_odd : ∀ i<m, odd branch agrees on its interval | source |
| hφs.tendsto_odd : ∀ i<m, odd branch→−∞ | source |
| hφs.odd_le : ∀ i, i+1<m → ∀ r≥0, previous odd branch ≤ next | source |
| i : ℕ in all indexed fields | source |
| r : ℝ, 0≤r in branch comparison fields | source |
| a,b in each monotonicity interval and a<b | source |
| r in each EqOn interval | source |
| hV : continuous V | source |
| hVp : periodic V | source |
| formula/large-oscillation y₀ : minimum point | source |
| formula/large-oscillation y₁ : maximum point | source |
| hy₀ : ∀ y, V y₀≤V y | source |
| hy₁ : ∀ y, V y≤V y₁ | source |
| formula p : ℝⁿ | source |
| formula k : ℝ, inner cell level | source |
| formula c : ℝ, odd-branch cell level | source |
| hk : IsCellConstant for min(φ,φs(2m−1))−V at p,k | source |
| hc : IsCellConstant for φs(2m−1)−V at p,c | source |
| evenness: every p : ℝⁿ | source |
| evenness: every k : ℝ and its cell-constant premise | source |
| large-oscillation hosc : φ(s(2m−1))−φ(s(2m))≤V y₁−V y₀ | source |
| large-oscillation: all p in the conclusion | source |
| hHV (all three targets).bundle : IsPeriodicCoerciveHamiltonian | standing |
| hHV (all three targets).continuous : joint continuity | standing |
| hHV (all three targets).periodic : all k : Fin n → ℤ, y,p | standing |
| hHV (all three targets).coercive : ∀ M, ∃ R, ∀ y,p, R≤‖p‖ → M≤H(y,p) | standing |
| hΦV (formula and large-oscillation).bundle : IsPeriodicCoerciveHamiltonian | standing |
| hΦV (formula and large-oscillation).continuous : joint continuity | standing |
| hΦV (formula and large-oscillation).periodic : all k : Fin n → ℤ, y,p | standing |
| hΦV (formula and large-oscillation).coercive : ∀ M, ∃ R, ∀ y,p, R≤‖p‖ → M≤H(y,p) | standing |
| hHm1V (formula only).bundle : IsPeriodicCoerciveHamiltonian | standing |
| hHm1V (formula only).continuous : joint continuity | standing |
| hHm1V (formula only).periodic : all k : Fin n → ℤ, y,p | standing |
| hHm1V (formula only).coercive : ∀ M, ∃ R, ∀ y,p, R≤‖p‖ → M≤H(y,p) | standing |
| IsCellConstant: witness v : ℝⁿ → ℝ | source |
| IsCellConstant: Continuous v | source |
| IsCellConstant: IsPeriodic v | source |
| IsPeriodic: every integer shift k and point y | standing |
| IsCellConstant: IsCellSolution at the specified momentum and level | source |
| IsCellSolution: every y and supergradient q satisfy the subsolution inequality | source |
| IsCellSolution: every y and subgradient q satisfy the supersolution inequality | source |
| Fréchet differential: every η>0 and sufficiently nearby z | source |

## Source against note; note against Lean

The three declarations at `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianRadialWells.lean:40`, `:60`, and `:75` state both recursive identities, both evenness assertions, and the large-oscillation formula with quasiconvexity. The note accurately distinguishes Theorem 4.35 from Remark 4.36(ii) and explicitly leaves the relaxed-monotonicity variant (i) out. This is not a claim to have formalized all of Remark 4.36.

I unfolded the profile and branch structures in `lean/PDEBase/Spec/HamiltonJacobi/RadialWells.lean:37` and `:55`. Their complete fields are above. They express strict alternation, ordered extrema, the unbounded last ray, extension agreement, and pointwise ordering of the branches. In particular, no conclusion of the theorem is a hidden structure field. The finite open intervals in the source can be closed by continuity and strict increase/decrease, as seen by inserting interior points between endpoints. m≥1 prevents natural-number subtraction from turning 2m−2 or 2m−1 into an unintended zero.

The actual max/min arguments and their signs match the source: the last minimum value uses −min V, and the last maximum value uses −max V. The first target includes the separate equation for k; it is not merely equality after applying an outer maximum. The evenness target describes both Hbar and the set of inner cell constants. Explicit extremizers encode actual finite maxima/minima, rather than junk extrema.

## Cell constants, nonvacuity and dependencies

Replacing anti-coercive effective Hamiltonians by their cell constants is mathematically faithful here. For any continuous spatially periodic anti-coercive F, define G(y,q)=−F(y,−q). G is coercive. If w solves its cell equation at −p with constant d, then v=−w solves F's equation at p with constant −d: negation interchanges the sub- and supersolution tests. The coercive existence/uniqueness result therefore yields existence and uniqueness on the anti-coercive side. Thus the universal hk,hc clauses are not empty assumptions. The minimum with the terminal odd branch is anti-coercive because that branch tends to −∞, and its negative has uniform coercivity after subtracting bounded V.

The three positive-coercivity bundles are consequences of the supplied profile/branch limits, continuity and periodic V; they add no restriction. Their epsilon-selected constants are genuine, by `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485`. Extremizer and corrector choices do not change the constants. There is no existential quantitative bound to track.

A concrete profile witness is m=1, s₀=0,s₁=1,s₂=2, φ(r)=1+r on [0,1], 4−2r on [1,2], and r−2 beyond 2. Branches φs₀=1+r, φs₁=4−2r, φs₂=r−2 satisfy all the fields on the nonnegative ray. With V=0, constants are the momentum values. A continuous periodic V with oscillation at least 2 witnesses the large-oscillation case in positive dimension. In n=0 the formulas reduce to scalar identities; the positive peak-to-minimum threshold excludes large oscillation, correctly. The body of the profile predicates is sound even though its separate note contains an incorrect illustrative example; that example is not used here.

There are no analytic derivatives, integrals, or denominators in these targets. The set-based cell notion and the proved existence regime avoid fallback values. The standard support, L∞ duality and L¹ compactness traps are absent. The statements are long but readable as the standard list of radial branch hypotheses, and are full source targets rather than intermediate lemmas.

Verdict: PASS

Mechanical warnings: `mfg.py coherence` reported 1421 notes, 0 problems, plus an informational count of 349 upstream declarations without notes. No zero-argument Prop warning was printed. I inspected the actual structure fields as well. Final form verification is `mfg.py audit-form`; these are queued challenge statements, not newly verified proofs.
