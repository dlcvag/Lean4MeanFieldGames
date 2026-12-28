# GomesUcer2026: numbered items 1-39 and their Lean declarations

Date: 3 December 2026. Read-only map made by reading files only (no build, no `mfg.py`); nothing was
compiled or checked. Paper pinned to arXiv:2606.28378v1
(`literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`). Entries 1-39 of the `[[theorem]]` list of
`paper_registry/GomesUcer2026.toml`, in file order; entries 40-78 are mapped elsewhere.

Path abbreviations. `PKG/` = `examples/GomesUcer2026/lean/Papers/GomesUcer2026/`. `AB/` = `lean/AnalysisBase/`.
`SPEC` = `PKG/Spec/Definitions.lean`, which is an identical copy of the definitions of
`examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/MainTheorems.lean` (same line numbers, so a
`SPEC:n` citation is also the challenge line). The package proves in two layers: the challenge statements
(namespace `TimeDependentMFGChallenge`, sup norm on momenta, functions on the unit cube) and an internal
"cylinder model" on `ℝ × 𝕋ᵈ` (`Data` in `PKG/Regularized.lean:57`, Euclidean norm). `BridgeData.lean`,
`BridgeConv*.lean`, `BridgeMax*.lean` carry hypotheses and conclusions between the two. Assumptions 3-6 are
stated in the challenge as structures over `hpow : HypothesisPowerGrowth`, so they share its `C`, `V`, `α`, `β`.

Match classes: stated, restricted, generalized, inside a proof, library, not used, unclear.

| # | Label | Item | Req | Description | Lean declaration(s) | Match | Depends on |
|---|---|---|---|---|---|---|---|
| 1 | prob.mfg | Problem 1 | yes | First-order MFG system on (0,T) x torus with data assumptions (H measurable, continuity of H and D_pH in (p,m), m_0 continuous, u_T C^1). | `ProblemSetting` SPEC:152 (data and regularity hypotheses, with `dotFunctional` SPEC:143 tying `DpH` to the p-derivative of `H`); the system itself is encoded by `IsMFGSolution` SPEC:327 | stated (as a hypothesis record, no standalone "problem") | none |
| 2 | def.strong.sol | Definition 1.1 | yes | MFG-solution: integrability, HJ inequality with equality on {m>0}, transport equation, terminal inequality, extra energy inequality. | `IsMFGSolution` SPEC:327; cylinder model `IsMFGSolutionCyl` PKG/StrongDefs.lean:49; transfer `isMFGSolution_of_lean` PKG/BridgeConvMFG.lean:93 | stated | Problem 1 |
| 3 | prob.vi | Problem 2 | yes | Find a pair satisfying the monotonicity variational inequality of Def 1.3. | no standalone declaration; the problem is the predicate `IsVISolution` SPEC:375 | stated (as predicate) | Def 1.3 |
| 4 | def.weak.sol | Definition 1.3 | yes | VI-solution: m in L^1, u in BV with Du in L^1, inequality for all admissible (mu, upsilon), all terms well defined. | `IsVISolution` SPEC:375, `IsVITestPair` SPEC:353, `viIntegrand` SPEC:362; cylinder model `FiniteVI` PKG/MintyTest.lean:42; transfer `isVISolution_of_lean` PKG/BridgeVI.lean:76 | stated | Problem 2, Remark 1.4 |
| 5 | lines 341 to 346 | Remark 1.4 | yes | Convention: first integral of the VI is an extended integral in (-inf,+inf], other terms finite. | the `variational` field of `IsVISolution` SPEC:375-394 (measurable, negative part integrable, inequality required only when the integrand is integrable); other terms finite via `value_bv` (`IsBVCylinder` SPEC:102) | stated (inside the definition) | Def 1.3 |
| 6 | weak.exists | Theorem 1.5 | yes | Existence of a VI-solution with the four integrability bounds, plus the H bound under Assumption 3; Assumptions 1, 2 and 7A or 7B. | `Theorems.weak_exists` PKG/MainTheorems.lean:56 (challenge statement MainTheorems.lean:438); core on cylinder model `weak_exists` PKG/RegExistWeak.lean:41, `weak_exists_of_regularized` PKG/WeakExistence.lean:40 | stated | A1, A2, A3, A7A/7B, Thm 2.12 (via `regularized_exists` PKG/RegExistExists.lean:126), Rem 2.1 |
| 7 | weak.is.strong | Theorem 1.6 | yes | VI-solution with the integrability bounds is an MFG-solution under A1, A2, A5. | `Theorems.weak_is_strong` PKG/MainTheorems.lean:88 (challenge MainTheorems.lean:453); core `weak_is_strong` PKG/StrongStep2Final.lean:446 | stated | A1, A2, A5, Lemma 2.3, Lemma 2.14, Lemma 2.15/2.16 (mollification), Rem 2.1 |
| 8 | def:u-classes-at-given-m | Definition 1.7 | yes | Classes U(m) (solutions with bounds) and S(m) (admissible HJ subsolutions), U contained in S. | `ValueClassU` SPEC:408 (via `IsRegularMFGPair` SPEC:396), `SubsolutionClassS` SPEC:416; cylinder model `ValueClassCyl` PKG/MaximalDefs.lean:48, `SubsolutionClassCyl` MaximalDefs.lean:54 | stated (MFG form only; the equivalent VI form is not a separate declaration, it follows from Thm 1.6 and Lemma 2.2) | Def 1.1, Thm 1.5 bounds; finding GU-EQUIVALENT-CONDITIONS |
| 9 | maximal-u-exists | Theorem 1.8 | yes | (I) maximal u* in U(m) dominating S(m), and characterization of U(m); (II) at most one density with U(m) nonempty. | `Theorems.maximal_u_exists` PKG/MainTheorems.lean:126 (challenge MainTheorems.lean:472); core (I) `maximal_u_exists` PKG/MaximalIMax.lean:124, bridged by `maximal_u_exists_I` PKG/BridgeMaxMain.lean:104; (II) `unique_density` PKG/UniquenessMain.lean:42, bridged by `maximal_u_exists_II` BridgeMaxMain.lean:168 | stated | A1, A2, A5, A3, A4, A1+, A6, Thm 1.6, Lemma 2.2, Rem 2.5, Lemma 2.4 |
| 10 | strong.exists | Corollary 1.9 | yes | Unique maximal MFG-solution under A1+, A2, A6 and 7A or 7B. | `Theorems.strong_exists` PKG/MainTheorems.lean:164 (challenge MainTheorems.lean:498); core `strong_exists` PKG/MainResults.lean:91, bridged by `strong_exists_chal` PKG/BridgeMaxMain.lean:185 | stated (the conclusion is the maximality clause; uniqueness up to null sets is derived, as the challenge docstring says) | Thm 1.5, 1.6, 1.8, Rem 2.5 |
| 11 | lines 500 to 531 | Section 2.1 notation | yes | R^+_0, closed cylinder, parts, u_t and Du for BV, Lebesgue decomposition of du_t, interior traces, constant C. | `UnitCube`, `cubeMeasure`, `cylinder`, `cylMeasure` SPEC:47-71; `IsBVCylinder` SPEC:102; `IsInitialTrace` SPEC:119; `timeDerivAC` SPEC:125; `SingularPartNonneg` SPEC:129; `integralSigned` SPEC:93 | stated (as definitions; the convention on C is not a declaration) | none |
| 12 | onH.monotone | Assumption 1 | yes | Lasry-Lions monotonicity of H, D_pH. | `HypothesisMonotone` SPEC:177; cylinder model field `monotone_HG` of `Data` PKG/Regularized.lean:57 | stated | none |
| 13 | rmk:cxty | Remark 2.1 | no | Under A1, H nonincreasing in m and convex in p (also at m=0). | `H_antitone_density` PKG/StrongConvex.lean:42, `H_tangent` StrongConvex.lean:55, `H_convexOn` StrongConvex.lean:71; case m=0 `H_zero_tangent` PKG/FifthPointwise.lean:83 | stated (cylinder model only) | A1 |
| 14 | strong.is.weak | Lemma 2.2 | no | Under A1 every MFG-solution is a VI-solution. | `strong_is_weak_cyl` PKG/StrongIsWeak.lean:172 (cylinder model, in the finite-integral form `FiniteVI`; needs the integrability bounds `FourBounds` PKG/LimitFour.lean:38 as hypothesis); pointwise core `pointwise_vi` StrongIsWeak.lean:90 | stated (cylinder model, with the extra bounds as hypotheses; no challenge-level statement) | A1, Def 1.1, Def 1.3 |
| 15 | onH.strict-monotone | Assumption 1+ | yes | A1 with strict inequality when m1 differs from m2. | `HypothesisSemiStrictMonotone` SPEC:187; cylinder model `StrictMonotoneHG` PKG/MaximalUnique.lean:46 (bridge `strictMonotoneHG_ofChallenge` PKG/BridgeMaxHyp.lean:130) | stated | A1 |
| 16 | eq:alpha.beta | Exponents alpha, beta > 1, beta' | yes | alpha > 1, beta > 1, beta' = beta/(beta-1). | fields `hα`, `hβ` of `HypothesisPowerGrowth` SPEC:200; `betaConj` SPEC:147; cylinder model `bp` PKG/Regularized.lean:38, `gamma` Regularized.lean:41, fields `hα`, `hβ` of `Data` | stated | none |
| 17 | onH.powergrowth | Assumption 2 | yes | Upper bound at p=0, bound on D_pH, coercive lower bound, with V >= 1 in L^beta'. | `HypothesisPowerGrowth` SPEC:200 (includes `V_ge_one`, `V_memLp`, `V_integral_le` for eq:assH.potential); cylinder model fields `growth`, `potential*` of `Data`; derived bounds `upper_from_gradient` PKG/GrowthBounds.lean:79 and `lagrangian_lower_of_gradient` GrowthBounds.lean:161 | stated (the two derived bounds res:H.upper.simple and dphdotp-minus-h.lower.bound are proved in GrowthBounds, which the paper only cites) | A1, Ferreira-Gomes-Ucer Lemma 2.11 and Remark 2.12 |
| 18 | onH.high-order-p.has-no-m | Assumption 3 | yes | H(p,m) - H(p,0) bounded by a power of p of lower order plus m^(beta-1) plus V. | `HypothesisNoDensityHighOrder` SPEC:222; cylinder model `DensityDeviation` PKG/FifthBound.lean:38, `DensityDeviationWith` PKG/MaximalDeviation.lean:69; bridge `densityDeviation_ofChallenge` PKG/BridgeDensity.lean:39 | stated | A2 (constants, V) |
| 19 | onH.remedy-bound | Assumption 4 | yes | H(t,x,p,0) - H(t',x',p,0) bounded by a lower-order power of p plus V at both points. | `HypothesisNoTimeSpaceHighOrder` SPEC:232; cylinder model `RemedyBound` PKG/MaximalDeviation.lean:64 (existential constant); bridge `remedyBound_ofChallenge` PKG/BridgeMaxHyp.lean:49 | stated | A2 |
| 20 | onH.highest-order-p.has-no-txm | Assumption 5 | yes | |H(t,x,p,m) - H(t',x',p,0)| <= C R(m) (|p|^alpha + V + V')^(1-1/C). | `HypothesisHighestOrderFree` SPEC:242; cylinder model `HighestOrderFree` PKG/StrongDefs.lean:41; bridge `highestOrderFree_ofChallenge` PKG/BridgeConvHigh.lean:56 | stated | A2 |
| 21 | lem:deviation-bound | Lemma 2.3 | no | Under A5, bound on |H(p1,m1) - H(p2,m2)| with R(m1+m2) + |p1-p2| and a power below 1. | `deviation_quadruple` PKG/StrongDeviation.lean:100 (cylinder model; the constant is an existential `c > 1`, matching the paper's "C possibly redefined") | stated | A5; used by Thm 1.6 step (`StrongStep2Bound.lean`) |
| 22 | onH.high-order-pm.has-no-tx | Assumption 6 | yes | Triple-difference bound for H(t,x,p,m) - H(tbar,xbar,p,0) - H(ttilde,xtilde,0,m). | `HypothesisJointHighOrderFree` SPEC:254; cylinder model `TripleDeviation` PKG/MaximalDeviation.lean:56; bridge `tripleDeviation_ofChallenge` PKG/BridgeMaxHyp.lean:75 | stated | A2 |
| 23 | lem:highest-order-m.separated | Lemma 2.4 | no | Under A6 there is a continuous f with |f(m)| <= C(m^(beta-1)+1) such that H + f has a pair bound in m1, m2. | `exists_separated_f` PKG/UniquenessSeparated.lean:214 with `SeparatedDeviation` UniquenessSeparated.lean:97; helper `exists_fixed_base` UniquenessSeparated.lean:125 and Fubini swap `ae_ae_ae_swap` UniquenessSeparated.lean:59 | stated (cylinder model; module docstring repairs the order of the a.e. quantifiers in the paper's proof) | A6 |
| 24 | rmk:last-deviation-implies-the-earlier-two | Remark 2.5 | no | Under A2, A6 implies A3, A4, A5 (with R(m) = m^(beta-1)+1). | `remedyBound_of_tripleDeviation` PKG/MaximalDeviation.lean:184 (A6 gives A4), `densityDeviationWith_of_tripleDeviation` MaximalDeviation.lean:221 (A3), `highestOrderFree_of_tripleDeviation` MaximalDeviation.lean:280 (A5, with R(m) = (2K1 + 2M0)(1 + m^(beta-1)), a constant multiple of the paper's R); used in `strong_exists` PKG/MainResults.lean:105 | stated (cylinder model; needs `1 ≤ D.C`, see surprises) | A2, A6, Lemma 2.4 |
| 25 | onH.Lagrangianlowerbound | Assumption 7A | yes | ess sup of H(t,x,0,0) over Q is finite. | `HypothesisLagrangianLowerBound` SPEC:265; cylinder model left branch of `Alternative` PKG/BulkBound.lean:33; bridge `Data.alternative_ofChallenge` PKG/BridgeData.lean:268 | stated | none |
| 26 | onm0.lowerbound | Assumption 7B | yes | m_0 > 0 everywhere. | `HypothesisPositiveInitialDensity` SPEC:270; right branch of `Alternative` BulkBound.lean:33 | stated | none |
| 27 | exH0 | Condition (H_0) | no | Principal Hamiltonian H_0 is C^1, convex, with growth and coercivity bounds. | none found (no declaration for the decomposition H = H_0 - f + g) | not used | feeds Lemma 2.6 only |
| 28 | exf | Condition (f) | no | Coupling f continuous, strictly increasing, with two-sided power bounds. | none found | not used | feeds Lemma 2.6 only |
| 29 | exg | Condition (g) | no | Lower-order term g Caratheodory with monotonicity, growth and upper bounds. | none found | not used | feeds Lemma 2.6 only |
| 30 | lem:H0fg-implies | Lemma 2.6 | no | H = H_0 - f + g satisfies A1+, A2, A3, A4, A5, A6, 7A. | none found (searched the package and `Challenges/` for H_0, "Lemma 2.6", "sufficient"; no hit) | not used (it shows the main theorems are not vacuous for a class of H; no formal proof depends on it) | (H_0), (f), (g), Rem 2.5 |
| 31 | exm:sep | Example 2.7 | no | Separable g = -w1 m^sigma - w2 satisfies the conditions on g. | none found | not used (an example, not used later in the paper) | (g) |
| 32 | exm:nonsep | Example 2.8 | no | Non-separable g = w |p|^sigma/(1+m)^tau satisfies the conditions on g (Schur complement). | none found | not used (an example) | (g) |
| 33 | def:prelim | Definition 2.9 | no | Monotone, coercive, hemicontinuous operators from a convex K in z_0 + X to X'. | `AnalysisBase.Monotone.IsMonotoneOperator` AB/Spec/Monotone/Basic.lean:32, `IsCoerciveOperator` Basic.lean:39, `IsHemicontinuousOperator` Basic.lean:45 | library (project library `AnalysisBase`, not Mathlib; K in X itself, coercivity normalized by ‖v‖ with a base point v0, not by ‖v - v0‖; affine translate handled by a coordinate change) | none |
| 34 | def:abstract-vi | Definition 2.10 | no | Weak VI (u in closure K, test A at v) and strong VI (u in K, A at u). | no named definition; written inline as `∃ u ∈ closure K, ∀ v ∈ K, 0 ≤ A v (v - u)` and `∃ u ∈ K, ∀ v ∈ K, 0 ≤ A u (v - u)` in `AnalysisBase.Monotone.exists_weak_vi` AB/Monotone/VariationalInequality.lean:358 and `exists_strong_vi` VariationalInequality.lean:460 | library (inline) | Def 2.9 |
| 35 | rmk:hemicontinuous-upgrade | Remark 2.11 | no | Strong implies weak by monotonicity; weak in K implies strong for hemicontinuous A. | `AnalysisBase.Monotone.weak_vi_of_strong_vi` AB/Monotone/VanishingRegularization.lean:51; `strong_vi_of_weak_vi` AB/Monotone/VariationalInequality.lean:427 (Minty's lemma) | library | Def 2.10 |
| 36 | thm:monotone.abstract-weak | Theorem 2.12 | no | Monotone coercive A on convex K has a weak solution in the closure; plus hemicontinuous and K closed gives a strong solution. | `exists_weak_vi` AB/Monotone/VariationalInequality.lean:358 (reflexive normed X, nonempty convex K via the coercivity witness), `exists_strong_vi` VariationalInequality.lean:460; affine strong form `exists_strong_vi_affine` AB/Monotone/AffineVariationalInequality.lean:27; applied in `regularized_exists` PKG/RegExistExists.lean:126 on X = L^beta x W^{1,gamma}_T | library (the affine case is stated only for the strong VI; the application shifts by hand, not through the affine lemma) | Def 2.9, 2.10, Rem 2.11 |
| 37 | lem:dense.restr-cont | Lemma 2.14 | no | A nonnegative Borel function is an a.e. limit of continuous ones with prescribed values on a compact set off the measures. | `exists_continuous_approx` PKG/StrongApprox.lean:76; used at `PKG/StrongBorel.lean:327` | restricted (one finite measure, bounded f, K closed and null for that measure; the unbounded case and several measures are not stated, the use combines the measures into `approxMeasure` StrongBorel.lean:278; Tietze replaced by an explicit cutoff) | none |
| 38 | kernel-mollification | Mollification kernel K_{xi,tau} | no | One-sided space-time kernel from two bump functions, supported in [t,t+tau) x B_xi(x). | `AnalysisBase.BoundedVariation.halfKernel` AB/BoundedVariation/HalfMollifier.lean:192 (function of the displacement v = (t'-t, x'-x)); support `halfKernel_mem_halfCylinder` AB/BoundedVariation/HalfKernelLebesgue.lean:39; bump functions `Mollifiers` PKG/StrongStep2Seq.lean:39; sequence `Kn` PKG/StrongStep2Jensen.lean:122 | stated | none |
| 39 | lem:HL-max-analogue-weak-1-1 | Lemma 2.15 | no | Weak type (1,1) bound with constant 3^(d+1) for the maximal function over the cylinders C_{xi_n,tau_n}. | `AnalysisBase.Lp.AdaptedMaximal.adaptedMax_weak_type` AB/Lp/AdaptedMaximal.lean:117 (with `halfCylinder` AdaptedMaximal.lean:41, `adaptedMax` AdaptedMaximal.lean:47); used in `adaptedMax_lebesgue` AdaptedMaximal.lean:371 | generalized (on all of ℝ x ℝ^d with Euclidean balls and ℝ≥0∞-valued f, via Mathlib's Vitali covering; the torus case is by lifting, per the file's docstring, which I did not trace) | none (Lemma 2.16 uses it) |

## Summary

Counts by match class (39 items): stated 27 (items 1-26 and 38), restricted 1 (item 37), generalized 1 (item 39),
library 4 (items 33-36), not used 6 (items 27-32), inside a proof 0, unclear 0.

Items marked `not used`: 27 (H_0), 28 (f), 29 (g), 30 (Lemma 2.6), 31 (Example 2.7), 32 (Example 2.8). They are
the sufficient-conditions section, which shows the assumptions are satisfiable and is not needed by any proof of
the four main results. No Lean declaration for any of them was found (greps for "Lemma 2.6", `H0`, `Example`,
"separable", "Schur" over the package, `Challenges/` and `lean/AnalysisBase`). `unclear`: none.

Items that are `stated` only on the cylinder model (not in the challenge): 13 (Remark 2.1), 14 (Lemma 2.2),
21 (Lemma 2.3), 23 (Lemma 2.4), 24 (Remark 2.5). The challenge file contains definitions and the four target
theorems only.

## Surprises and points to check

1. Norm. The challenge uses the supremum norm for `|p|` and `‖DpH‖` (docstring of `Point`); the paper is
   Euclidean. The package bridges by enlarging the constant (`ofChallengeConstant` PKG/BridgeData.lean:43). This
   affects items 12-26 and the statements of Theorems 1.5-1.9 (all hypotheses and conclusions are said to be
   insensitive to it).
2. Constant C. `HypothesisPowerGrowth` has only `0 < C`, but the exponent `1 - 1/C` in Assumptions 5 and 6 is
   used as in the paper, which tacitly needs `C >= 1`. Remark 2.5 in Lean needs `1 ≤ D.C` explicitly
   (`MaximalDeviation.lean:184, 221, 280`); the bridge enlarges the constant to get `1 ≤ C`
   (`Data.ofChallenge_one_le` PKG/BridgeData.lean:244). Also A3 and A4 derived from A6 come with their own
   constants (`RemedyBound` is existential, `DensityDeviationWith`), not the same `C` as the paper's "possibly
   redefined".
3. Lemma 2.4 proof gap repaired. `UniquenessSeparated.lean` says the paper's proof swaps the order of an
   iterated a.e. quantifier (fixing the base points first), which needs a Fubini argument with a measurability
   reduction to a dense sequence; this is proved in Lean (`ae_ae_ae_swap`, `exists_fixed_base`).
4. Definition 1.3 as formalized is slightly different in form: test functions `μ`, `υ` are continuous / C^1 on
   all of ℝ x ℝ^d (`TestFunction`, `IsVITestPair`), nonnegative only for t in [0,T], where the paper has
   C(Q-bar) and C^1(Q-bar). The package shows the cylinder-model comparison pairs extend to the challenge pairs
   (`BridgeConvVI.lean` docstring: extension of `ρ` outside [0,T]), and that integrability of the integrand
   follows from the bounds, so the weaker challenge form (measurable, negative part integrable) is not needed.
5. Elements of U(m) and S(m) are functions, not a.e. classes (docstring of `ValueClassU`); the Theorem 1.8
   statement is phrased with a.e. equality accordingly. Definition 1.7's equivalence "MFG-solution iff
   VI-solution" is not a separate declaration; `ValueClassU` is defined by MFG-solutions only.
6. Extra hypotheses in the challenge theorems not spelled out in the paper statements: `Fact (0 < d)`, and
   `ProblemSetting` (which includes `0 < T`, periodicity of `H`, and that `DpH` is the p-derivative of `H` for
   every p and m >= 0).
7. Theorem 1.8 (II) and Corollary 1.9 take Assumption 5 differently: Theorem 1.8 lists A5 as a hypothesis
   (`hhigh`) alongside A6, while Corollary 1.9 omits it and derives it from A6 through Remark 2.5, as the paper
   says.
8. Theorem 2.12 and Definition 2.9 in the library differ in form from the paper: the operator is on a normed
   space X (not on an affine translate of X), coercivity divides by `‖v‖` with `∃ v0 ∈ K` and not by `‖v - v0‖`
   (equivalent asymptotically). The weak-VI existence theorem has no affine variant; the package avoids the
   affine form by shifting by `u_T` inside `regularized_exists`.
9. No text addressed to an agent was found in any file read.
