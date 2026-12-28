# Fidelity audit: Power-Growth-Product-Space

## Source premises recorded before reading the note or Lean

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, notation (lines 365–372), H1–H3 (380–415), monotonicity (421–429), power growth (458–465), exponents (488–493), and Section 3, equation `defAepsi` (924–934). The source was read from the main checkout's literature directory, which is absent from this worktree.

The spatial variable ranges over the unit flat torus; momentum is Euclidean and mass is strictly positive until the boundary extension is taken. H1 requires measurable H and, outside one null set in x, continuity of H and its momentum gradient in all (p,m) with m>0. Monotonicity quantifies a.e. x BEFORE both positive-mass pairs. Power growth has fixed C>0, alpha>1, beta>0 BEFORE a.e. x and all p,m>0, with H(x,0,m)<=-m^beta/C+C, |DpH|<=C(|p|^(alpha-1)+m^(beta-beta/alpha)+1), H>=|p|^alpha/C-C(m^beta+1). The exponents are b=beta+1, g=alpha*(beta+1)/beta and b'=b/(b-1). They are finite and strictly greater than one.

Section 3 uses X=Lb times W1g and K=nonnegative densities times W1g. There is no mass-one or mean-zero constraint. Equation defAepsi pairs A[m,u] against every (eta,nu): integral (-u-H+V)eta plus integral (m DpH dot Dnu+(m-1)nu), plus epsilon times the isotropic gradient and scalar value power terms. V belongs to Lb-prime. Holder and growth must guarantee integrability; all operations on classes must be representative independent. The reference state in prop:coercAepsi is (1,0). The coercivity bound controls density energy plus epsilon times Sobolev energy; the full theorem thm:apriori-simple.power.growth (lines 1190–1269) controls both without the epsilon factor using HJ and transport equations. Its constant depends only on problem data, uniformly over epsilon and the chosen solutions. A split-constant preliminary lemma must disclose its lesser scope.

Source identity checked against `paper_registry/FerreiraGomesUcer2025.toml`: SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`. The bibliography key is present in `bibliography/mfgv10_nn.bib`; the key retains 2025 while its published bibliographic year is 2026.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| H : Point d → Point d → ℝ → ℝ | source |
| DpH : Point d → Point d → ℝ → Point d | source |
| hpow : HypothesisPowerGrowth H DpH | source |
| hpow.C : ℝ | source |
| hpow.α : ℝ | source |
| hpow.β : ℝ | source |
| hpow.hC : 0<hpow.C | source |
| hpow.hα : 1<hpow.α | source |
| hpow.hβ : 0<hpow.β | source |
| hpow.H_zero_momentum_upper: a.e. x, every m>0 | source |
| hpow.DpH_upper: a.e. x, every p,m>0; sup-norm bound | ruled (docs/SPEC_CHANGES.md, 4 November 2026, retained coordinate-norm convention) |
| hpow.H_lower: a.e. x, every p,m>0; sup-norm bound | ruled (docs/SPEC_CHANGES.md, 4 November 2026, retained coordinate-norm convention) |
| w : X hpow in representatives | source |
| x : Point d, representative argument | standing |
| i : Fin d, gradientRep coordinate | typing |
| K predicate: 0≤density almost everywhere | source |
| X density class in L(betaBar) | source |
| X Sobolev value class in L(gammaBar) | source |
| X Sobolev coordinate-gradient classes in L(gammaBar) | source |
| W1p graph-membership proof: all weak integration-by-parts tests | standing |
| SmoothPeriodic.toFun, scalar Euclidean test | standing |
| SmoothPeriodic.smooth, ContDiff ℝ ∞ | standing |
| SmoothPeriodic.periodic, integer lattice invariance | standing |
| i : Fin d in the weak-gradient graph tests | standing |
| φ : SmoothPeriodic d in the weak-gradient graph tests | standing |
| densityExponentFact: 1≤ofReal(betaBar), deduced from hpow.hβ | typing |
| gradientExponentFact: 1≤ofReal(gammaBar), deduced from hpow.hα and hpow.hβ | typing |

## Source, note and Lean

The source's K at the start of Section 3 consists of all nonnegative densities with the stated Sobolev values. `lean/MFG/Spec/Weak/PowerGrowthSpace.lean:52` and `:57` preserve this space and cone: they add neither total mass one nor a mean-zero restriction. The representatives at `:61`, `:65`, `:69` compose the native Lp representatives with the torus quotient, as the note describes. The whole power-growth structure is a convenient parameter bundle; the bodies of X and K use only its exponents, not its Hamiltonian bounds.

Bodies: PASS for X, K and all three representatives. Carriers/types: PASS, real Lp classes times the weak-gradient graph with the product maximum norm. Representative independence: PASS for X/K and all a.e. quantities; the three explicitly chosen functions need not agree pointwise under a different choice, exactly as disclosed. Characterization: PASS, the graph tests identify true periodic weak derivatives, and no arbitrary vector field can replace them. Arbitrary choice: PASS, the native choice of representatives changes only null-set values; it is not asserted to preserve addition pointwise.

The measure-preserving quotient pulls a.e. equality on the torus back to a.e. equality on Q. `lean/MFG/Weak/PowerGrowthSpace.lean:241` and the following representative add/sub/smul lemmas explicitly use a.e., not pointwise, equalities. The value/gradient are both Lp classes, so smooth bounded tests have integrable products. Their derivative is genuine since the tests are smooth. The maximum graph norm is equivalent to the usual Sobolev norm in fixed finite dimension; this changes constants but not the space or cone.

Zero and constant density-one/value-zero pairs witness that X and K are inhabited. For d=0 the derivative tuple is empty and X is a product of scalar spaces on a one-point probability space. Exponents exceed one by the fields shown, so reflexivity claims in Behaviour concern finite real Lp exponents, never L1 weak compactness or an L-infinity duality identification. This defines the full source space, not a smooth restriction.

## Mechanical checks and scope

`mfg.py coherence` completed with 1401 notes and 0 problems. The current export contains all requested declarations, and `disguised_theorems` reports no parameter-free Prop warning for this note. The global notice about 350 upstream declarations without notes is an inventory notice, not a hypothesis. No challenge is assigned. No new build or kernel replay was run; the audit inspected source, definitions, exported signatures and the relevant proof dependencies. No other system's comparison or seeded-test fixture was read.

Verdict: PASS

The note matches the Lean statement and the source within its disclosed scope and the recorded setting choices. The explicit dependency and nonvacuity checks above justify this verdict.
