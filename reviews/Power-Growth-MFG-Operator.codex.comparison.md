# Fidelity audit: Power-Growth-MFG-Operator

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
| hmon : HypothesisMonotone H DpH | source |
| hmon.toRegularityH | source |
| hmon.periodic_H: every p,m>0, integer periodicity in x | standing |
| hmon.measurable_H: joint Borel measurability on positive mass | ruled (docs/SPEC_CHANGES.md, 2 November 2026, Borel first) |
| hmon.continuous_H_pm: a.e. x, continuous on all positive mass | source |
| hmon.hasFDerivAt_H_p: a.e. x, every p,m>0, actual prescribed derivative | standing |
| hmon.continuous_DpH_pm: a.e. x, continuous on all positive mass | source |
| hmon.monotone: a.e. x, all p₁,m₁>0,p₂,m₂>0, Lasry–Lions inequality | source |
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
| V : Field d | source |
| hV : MemLpPer (ofReal betaBar') V | source |
| w : X hpow | source |
| hw : w∈K, the internal definition branch | source |
| z : X hpow, argument of the chosen functional | source |
| x in a.e. bundle clauses, with cubeMeasure | standing |
| p in positive-mass bundle clauses | source |
| m in positive-mass bundle clauses | source |
| 0<m in those clauses | source |
| p₁ in monotonicity | source |
| p₂ in monotonicity | source |
| m₁ in monotonicity | source |
| m₂ in monotonicity | source |
| 0<m₁ in monotonicity | source |
| 0<m₂ in monotonicity | source |
| k : Fin d → ℤ in periodicity | standing |
| xpm in the measurable-map lambda | typing |
| q in the differentiated function lambda | typing |
| derivative argument in dotFunctional | typing |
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

Source defAepsi at epsilon=0 has the same three terms and signs as the note. `lean/MFG/Spec/Weak/PowerGrowthOperator.lean:38` branches on w∈K and chooses the functional furnished by exists_operator_functional; otherwise it is zero. I checked that existential theorem in `lean/MFG/Weak/PowerGrowthPairing.lean:110`: it specifies the value for EVERY z in X, not merely z in K. Thus this is an extensional definition of a unique continuous linear functional.

Body: PASS, including its explicit zero extension off K. Carrier/type: PASS, X to the full continuous dual X*, not the dual of a nonnegative cone. Representative independence: PASS; integrands agree a.e. after changing representatives. Characterization: PASS on K, the source domain; the definition imposes no solution equation on w and is not identically zero there. Arbitrary choice: PASS, if two witnesses satisfy the specification they agree at every z, hence are equal by continuous-linear-map extensionality. Classical.choose does not select mathematically different operators.

The integrability check is substantive. The density coefficient is in L(b'), the flux is in L(g'), and m-1 is in L(g') since b>g' on this probability space. They pair respectively with eta in Lb, Dv in Lg and v in Lg. Holder makes all three terms integrable; `integrable_operator_terms` and `integrable_operator_integrand` at lines 70 and 94 have these exact hypotheses. The proof of the existential functional constructs these three bounded pairings and combines them. Thus no default zero Bochner integral can create an operator or solve an equation spuriously. Hfin is finite a.e. by monotonicity and power growth, and simpleFlux has the correct zero-mass limit.

The spatial bridge uses the quotient of restricted cube volume, which is normalized Haar measure. Changing all representative functions on a common spatial null set preserves the integrands. The a.e. quantifier in H1 and every bound is outside the quantifiers over momentum and mass, so substitution of measurable density and gradient fields is legitimate. Sup and Euclidean coordinate norms are equivalent with constants depending only on d; the dot product is unchanged. The inherited Borel restriction is the recorded first-stage decision in docs/SPEC_CHANGES.md, 2 November 2026, not a proof of the full Lebesgue-measurable case.

For a nonzero-value stress test take H=norm(p)_2^2/2-m, DpH=p, V=0 and w=(1,0): the density coefficient is 1, so A(w) is not the zero functional. Zero lies in K too; negative densities outside K receive zero by an explicitly documented extension and are never accepted as solutions. No L1 weak-compactness, vector-duality or compact-support shortcut is involved. This is the source operator, not a theorem asserting an existence result.

## Mechanical checks and scope

`mfg.py coherence` completed with 1401 notes and 0 problems. The current export contains all requested declarations, and `disguised_theorems` reports no parameter-free Prop warning for this note. The global notice about 350 upstream declarations without notes is an inventory notice, not a hypothesis. No challenge is assigned. No new build or kernel replay was run; the audit inspected source, definitions, exported signatures and the relevant proof dependencies. No other system's comparison or seeded-test fixture was read.

Verdict: PASS

The note matches the Lean statement and the source within its disclosed scope and the recorded setting choices. The explicit dependency and nonvacuity checks above justify this verdict.
