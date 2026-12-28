# Fidelity comparison: Effective-Hamiltonian-Two-Wells

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex:1882–1907`.

For every positive dimension n, take the profile and three branches satisfying the preceding radial hypotheses. V is a continuous unit-periodic potential with minimum zero. H(p)=φ(|p|), Hi(p)=φi(|p|). Hbar and Hbari are the effective Hamiltonians of H−V and Hi−V. Then for every p, Hbar(p)=max(0,Hbar₁(p),min(Hbar₂(p),Hbar₃(p),φ(1)−max V)); Hbar is even. The source also identifies the intermediate K=min(H₂,H₃) and proves its effective Hamiltonian even. The branch H₂ tends to −∞, so a definition of effective Hamiltonian must genuinely handle that sign rather than returning a coercivity fallback.

This source reconstruction was written before reading the audited notes, declarations or challenges.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| n : finite spatial dimension | source |
| φ : radial profile | source |
| φ₁ : first branch | source |
| φ₂ : second branch | source |
| φ₃ : third branch | source |
| V : periodic potential | source |
| hφ : continuous on nonnegative radii | source |
| hφ0 : φ(0)>0 | source |
| hφ2 : φ(2)=0 | source |
| hφ_lim : φ tends to +∞ | source |
| hφ_mono₁ : strictly increasing on [0,1] | source |
| hφ_mono₂ : strictly increasing on [2,∞) | source |
| hφ_anti : strictly decreasing on [1,2] | source |
| hφ₁ : continuous on nonnegative radii | source |
| hφ₁_eq : agrees with φ on [2,∞) | source |
| hφ₁_mono : strictly increasing on [0,2] | source |
| hφ₂ : continuous on nonnegative radii | source |
| hφ₂_eq : agrees with φ on [1,2] | source |
| hφ₂_anti₁ : strictly decreasing on [0,1] | source |
| hφ₂_anti₂ : strictly decreasing on [2,∞) | source |
| hφ₂_lim : φ₂ tends to −∞ | source |
| hφ₃ : continuous on nonnegative radii | source |
| hφ₃_eq : agrees with φ on [0,1] | source |
| hφ₃_mono : strictly increasing on [1,∞) | source |
| hφ₃_gt : every r>1 has φ(r)<φ₃(r) | source |
| hV : continuous V | source |
| hVp : IsPeriodic V, every integer shift and every point | source |
| hVnn : every y has V(y)≥0 | source |
| y₀ : minimizing point | source |
| y₁ : maximizing point | source |
| hy₀ : V(y₀)=0 | source |
| hy₁ : every y has V(y)≤V(y₁) | source |
| p : arbitrary momentum (both theorem conclusions) | source |
| c₂ : cell level of branch 2, first theorem | source |
| k : cell level of K, first theorem and second conclusion | source |
| hc₂ : IsCellConstant for branch 2 | source |
| hk : IsCellConstant for K | source |
| Nested cell witness v : continuous periodic corrector | source |
| Continuity of each cell witness | source |
| Periodicity of each witness for every integer shift and point | source |
| Cell subsolution component: every y and every supergradient q | source |
| Cell supersolution component: every y and every subgradient q | source |
| Differential memberships: every δ>0, inequalities at all sufficiently nearby points | source |
| hHV : IsPeriodicCoerciveHamiltonian for its specified separable Hamiltonian | standing |
| hHV.continuous : joint continuity | standing |
| hHV.periodic : every integer shift and every y,q | standing |
| hHV.coercive : every M admits R uniform in all y,q with R≤norm q | standing |
| hH₁V : IsPeriodicCoerciveHamiltonian for its specified separable Hamiltonian | standing |
| hH₁V.continuous : joint continuity | standing |
| hH₁V.periodic : every integer shift and every y,q | standing |
| hH₁V.coercive : every M admits R uniform in all y,q with R≤norm q | standing |
| hH₃V : IsPeriodicCoerciveHamiltonian for its specified separable Hamiltonian | standing |
| hH₃V.continuous : joint continuity | standing |
| hH₃V.periodic : every integer shift and every y,q | standing |
| hH₃V.coercive : every M admits R uniform in all y,q with R≤norm q | standing |

## Comparison and checks

Both live targets at `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianTwoWells.lean:45` and `:74` were checked. The table lists their common hypotheses once and identifies parameters specific to a conclusion. The formula target returns both equalities as a conjunction; the evenness target returns evenness of Hbar and preservation of every cell constant of K under p↦−p. The order of nested min and max is precisely max(0,Hbar₁,min(c₂,Hbar₃,φ(1)−max V)). The theorem does not accidentally assert spatial evenness of V.

The source and note match, including the intermediate K and its evenness. The three hH bundles add no effective restriction: continuity and periodicity follow from the profiles and V; V is bounded on the torus; φ and φ₁ tend to +∞, and φ₃>φ on the tail gives the third coercivity bound. Thus all their fields are standing consequences, not excess premises. The extremal points y₀,y₁ exist by compactness of the torus, and their values, not arbitrary selected representatives, enter the formula. There is no estimated C whose dependence might be hidden.

Cell constants are used for the anti-coercive branch and K, appropriately avoiding applying the coercive effective-Hamiltonian definition to them. Existence and uniqueness follow by replacing F(y,q) with −F(y,−q), which is continuous periodic coercive; if w solves its cell problem at −p, then v=−w solves the original at p with the negative level, since sub- and supersolution tests interchange. This shows the universally quantified cell-constant premises are not a vacuous substitute for a missing effective Hamiltonian. The coercive effective Hamiltonians are the unique cell constants by `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:482–505`, so their Classical.epsilon choices cannot change the formulas.

Nonvacuity witness: on r≥0 let φ=1+r for r≤1, φ=4−2r for 1≤r≤2, and φ=r−2 thereafter; choose φ₁=r−2, φ₂=4−2r, and φ₃=1+r for r≤1 and 2r for r≥1. Take V=0 and arbitrary negative-radius extensions. All hypotheses hold. Constant correctors give levels equal to the corresponding radial values at norm(p). At radii 0,1,2 the formula yields respectively 1,2,0, and its evenness is literal radial symmetry. In dimension zero V=0 follows from its minimum condition and the formula reduces to the same radius-zero identity.

The source's proof cannot use quasiconcavity of K itself: K increases between radii 0 and 1, and is neither quasiconvex nor quasiconcave. The note correctly uses the truncated decreasing branch and the alternative Kbar=Hbar₃. Nor does evenness follow in general merely from pointwise momentum symmetry of a nonconvex H; it follows here from these particular decomposition formulas and the monotone pieces. These checks guard against a materially false proof interpretation. All radii tested are nonnegative; there are no derivative or integral junk values and no weakening to a single chosen momentum.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical statement agrees with the source reading and handwritten Statement for the reasons above; no excess hypothesis was found.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.
