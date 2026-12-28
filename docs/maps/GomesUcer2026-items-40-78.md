# GomesUcer2026: map from paper items 40-78 to Lean declarations

Read-only map, written 3 December 2026, for the paper pinned to arXiv:2606.28378v1
(`literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`). It covers the last 39
`[[theorem]]` entries of `paper_registry/GomesUcer2026.toml`, in file order (entries 40 to 78); the
first 39 are mapped in a separate file. Nothing was compiled or fingerprinted: the map comes from
reading the paper, module and declaration docstrings, and signatures. "Match" classes: `stated`,
`restricted`, `generalized`, `inside a proof`, `library`, `not used`, `unclear`.

Paths are relative to `examples/GomesUcer2026/lean/Papers/GomesUcer2026/` unless they start with
`lean/` (library). "Item" numbers are the paper's. Entries 1-39 are named in "Depends on" by their
paper number (Ass = Assumption, Thm/Lem/Prop/Cor/Rmk = paper numbering; Problem 1, Defs 1.1 and 1.3).
The "Depends on" column is read from the `\ref`s in the paper's proof and is approximate.

Standing caveat for rows marked `restricted` because of `FiniteVI`: the Lean hypothesis
"VI-solution" is `FiniteVI` (`MintyTest.lean:42`), the finite-integral subclass of Definition 1.3
(tested only against continuous `rho` and `C^1` `phi`, with `m` integrable and all integrals
finite), and Lean packages the paper's integrability bounds as `FourBounds` (`LimitFour.lean:38`)
and `FifthBound` (`FifthBound.lean:43`), stated through Jordan parts.

| # | Label | Item (kind and number) | Required | One-line description | Lean declaration(s) | Match | Depends on |
|---|---|---|---|---|---|---|---|
| 40 | lem:mollification-convergence-with-adapted.Lebesgue | Lemma 2.16 | no | One-sided mollification of F(t,x,theta) converges at a.e. point, for theta in L^sigma and F of sigma-growth in the last variable | `lean/AnalysisBase/BoundedVariation/HalfKernelLebesgueCylinder.lean:35` `tendsto_halfMollify_halfKernel_cylinder` (a.e. form); `lean/AnalysisBase/BoundedVariation/HalfKernelLebesgue.lean:84` `tendsto_halfMollify_halfKernel_comp` (pointwise at a Lebesgue point; `G` may depend on the point); `lean/AnalysisBase/Lp/AdaptedMaximal.lean:371` `adaptedMax_lebesgue`; `lean/AnalysisBase/BoundedVariation/PeriodicLiftLp.lean:124` `lebesgue_point_cylinder`; used at `StrongStep2Conv.lean:79` `tendsto_jensen_ae`, `UniquenessConv.lean` | restricted | Lem 2.15 |
| 41 | lub-lemma | Lemma 2.17 | no | Nonempty family of measurable functions has a countable subfamily whose running maxima converge a.e. to an a.e. upper bound of the family | `MaximalLub.lean:125` `exists_seq_sup`; assembled into `MaximalLub.lean:277` `exists_max_element`; the needed bound is `MaximalIBound.lean` `exists_bound_subsolutionClass` | restricted | none (cites Bogachev) |
| 42 | lem:bv-chain | Lemma 2.18 | no | Chain rule for BV functions with a Lipschitz outer function, with the jump-point average | none stated; not formalized | not used | none (cites AFP) |
| 43 | cor:bv-chain | Corollary 2.19 | no | Maximum of two BV functions has derivative h Du1 + (1-h) Du2 with h in [0,1] and {0<h<1} null | replaced by `lean/AnalysisBase/BoundedVariation/CylinderBVMax.lean:206` `HasAnisotropicBV.max_exists`, `CylinderBVMaxLower.lean:67` `max_ge`, `:203` `max_singularPart_nonneg`, and `CylinderBVMaxSpace.lean:86` `hasWeakSpaceDeriv_max_grad`; applied at `MaximalMax.lean:50` | not used | Lem 2.18 |
| 44 | lines 1450 to 1459 | Setting of section 3.1 (unnumbered) | no | gamma = alpha beta', space W^{1,gamma}_T of zero-terminal functions, X = L^beta x W^{1,gamma}_T, base point (0,u_T), convex set K of nonnegative densities | `Regularized.lean:41` `gamma`; `lean/AnalysisBase/Sobolev/Cylinder.lean:236` `terminalWeakGraph`; `BasicLift.lean:53` `liftT`; `RegExistMonotone.lean:43` `toSob`, `:54` `liftU`; `RegExistExists.lean:97` `convex_admissible`, `:107` `isClosed_admissible`, `:112` `reflexive_X` | stated | Problem 1, Ass 1, 2 |
| 45 | defA | Equation defA (section 3.1) | no | Operator A on K: pairing of A[mu,upsilon] with (eta,nu) as three integrals minus the initial-trace term | `Regularized.lean:121` `form` taken at epsilon = 0 (with `hj` :99, `transport` :104, `boundary` :116); `RegExistMonotone.lean:64` `regOp` | generalized | Problem 1, Ass 1, 2 |
| 46 | lines 1468 to 1470 | Proposition 3.1 (unlabeled) | no | A is well defined into the dual of X, monotone and hemicontinuous on K | `RegExistOperator.lean:116` `exists_functional` (well defined, any epsilon); `RegExistCoeff.lean:95` `memLp_hj`, `:117` `memLp_drift`; `RegExistMonotone.lean:94` `regOp_monotone` (epsilon >= 0); `RegExistHemi.lean:81` `regOp_hemicontinuous` (any epsilon) | generalized | Ass 1, 2, defA |
| 47 | defAepsi | Equation defAepsi | no | Regularized operator A_epsilon = A plus epsilon times the gamma-Laplacian terms in Dupsilon and upsilon_t | `Regularized.lean:121` `form`, `:110` `regularizer`; `RegExistMonotone.lean:64` `regOp`, `:70` `regOp_apply` | stated | none |
| 48 | prop:regularized-solutions | Proposition 3.2 | no | For epsilon > 0, A_epsilon is monotone, coercive, hemicontinuous, so a solution of the strong VI exists in K | `RegExistExists.lean:126` `regularized_exists`; coercivity `RegExistExists.lean:52` `regOp_coercive` (with `RegExistCoercive.lean`, `RegExistCoercive2.lean:113` `coercive_integral_bound`); solution notion `Regularized.lean:129` `Regularized`; abstract theorem `lean/AnalysisBase/Monotone/VariationalInequality.lean:460` `exists_strong_vi` | stated | Ass 1, 2, Thm 2.12, defA, defAepsi |
| 49 | lem:strong-epsi | Lemma 3.3 | no | The regularized solution satisfies the HJ inequality a.e. with equality where m_epsilon > 0, and the regularized transport equation for all zero-terminal tests | `StrongRegularized.lean:156` `hj_complementarity`; `:267` `regularized_transport` | stated | Prop 3.2, defA, defAepsi |
| 50 | prop:uinitial.and.m.bound | Proposition 3.4 | no | epsilon-uniform bounds: m_0 u^-(0), m ‖Du‖^alpha, m in L^beta, epsilon times gamma-norms, (u_t)^- in L^beta', sup_s u^+(s) in L^beta' | `BasicEstimates.lean:53` `basic_estimates` (all six bounds in one statement); steps `BasicEnergy.lean:572` `energy_estimate`, `BasicSlices.lean:132` `neg_dt_bound`, `:144` `slice_pos_bound` | stated | Ass 1, 2, Prop 3.2 |
| 51 | prop:uepsi-lower-bound-A | Proposition 3.5 | no | Under Ass 7A, u_epsilon^- is bounded in L^infinity uniformly in epsilon and time | `LowerA.lean:79` `lower_bound_A` (hypothesis: exists c, H(.,0,0) <= c a.e.); aux `LowerAAux.lean` | stated | Ass 1, 2, 7A, Prop 3.2, Prop 3.4 |
| 52 | prop:uepsi-lower-bound-B | Proposition 3.7 | no | Under Ass 7B, the L^1 norm of u_epsilon^-(s) is bounded uniformly in epsilon and s | `BasicEstimates.lean:200` `lower_bound_B` (hypothesis: m_0 > 0 everywhere) | stated | Ass 1, 2, 7B, Prop 3.2 |
| 53 | prop:uinitial.lower | Corollary 3.8 | no | Under 7A or 7B the uniform L^1 bound of u_epsilon^- holds | `BulkBound.lean:114` `lower_L1_uniform`; alternative `BulkBound.lean:33` `Alternative` | stated | Prop 3.5, Prop 3.7 |
| 54 | prop:Du.bound | Proposition 3.9 | no | Under 7A or 7B, ((u_epsilon)_t)^+ in L^1 and Du_epsilon in L^alpha, uniformly in epsilon | `BulkBound.lean:131` `derivative_estimates` (also adds a bulk L^1 bound on u); steps `DerivativeEstimates.lean:73` `pos_dt_bound`, `:202` `du_bound` | stated | Ass 1, 2, 7A/7B, Prop 3.2, Cor 3.8 |
| 55 | cross-estimate | Proposition 3.10 | no | Shifted energy bound for m_{epsilon'} against Du_epsilon, uniform in epsilon >= epsilon' and shift | `CrossEstimate.lean:47` `shifted_cross_estimate` (delta <= epsilon <= 1); steps `CrossEquality.lean`, `CrossCrude.lean`, `ShiftedTest.lean`; limit passage `LimitFour.lean` `four_bounds_limit` | stated | Ass 1, 2, Thm 1.5, Prop 3.2, Cor 3.8 |
| 56 | lines 1954 to 1960 | Proposition 3.11 (unlabeled) | no | epsilon-uniform bound on the integral of (u_epsilon^+)^{beta'-1} ‖Du_epsilon‖^alpha | none found (searched the package for this exponent pattern); paper says it is unused | not used | Ass 1, 2, Prop 3.2 |
| 57 | lines 2001 to 2017 | Proposition 3.12 (unlabeled) | no | Poincare-Sobolev bounds on u_epsilon in L^alpha(0,T;L^{alpha*}) and, for tau > 0, on sup over s >= tau of the L^q norm of u_epsilon^- | none found (no Sobolev-exponent bound in the package); paper says it is unused | not used | Prop 3.2, Cor 3.8, Prop 3.9 |
| 58 | lem:mu-improved | Lemma 4.1 | no | For a VI-solution with m in L^beta, Du in L^alpha: u_t^s >= 0, u(T) <= u_T, and the VI extends to bounded Borel densities | `StrongSingular.lean:91` `mu_improved_singular`; `StrongMuImproved.lean:141` `mu_improved_terminal`, `:85` `mu_improved_Linfty`; `StrongBorel.lean:290` `vi_borel`; density approximation `StrongApprox.lean` (Lem 2.14) | restricted | Ass 1, 2, Def 1.3, Lem 2.14 |
| 59 | lem:upsilon-improved | Lemma 4.2 | no | VI extends to pairs (mu in L^infinity, upsilon in BV) satisfying the four conditions (Dupsilon in L^alpha, upsilon_t^s >= 0 and upsilon(T) <= u_T, HJ upper bound with slack, shifted integrability) | `StrongUpsilon.lean:55` `AdmissibleBV` (the four conditions), `:88` `UpsilonImproved` (the conclusion as a Prop); proved at `StrongStep2Final.lean:437` `upsilon_improved`; assembly `StrongStep2Assembly.lean:177` `upsilon_improved_of_approx` | restricted | Ass 1, 2, 5, Defs 1.3, Prop 4.5, Prop 4.6 |
| 60 | rmk:m-upsilon-t-integrable | Remark 4.4 | no | Every admissible upsilon of Lemma 4.2 has m times the abs. continuous part of upsilon_t in L^1 | `StrongFinal.lean:97` `m_mul_upsilon_t_integrable`; conditional form `StrongFull.lean:186` `m_mul_upsilon_t_integrable_of_upsilonImproved` | restricted | Lem 4.2, Rmk 2.1 |
| 61 | eq:upsilon-mollified | Construction before Proposition 4.5 | no | Extension of the test by u_T after time T, then one-sided mollification with the half kernel | `lean/AnalysisBase/BoundedVariation/TerminalExtension.lean:32` `extendTerminal`; `lean/AnalysisBase/BoundedVariation/HalfMollifier.lean:143` `halfMollify`, `:192` `halfKernel`; mollifier data `StrongStep2Seq.lean:39` `Mollifiers` | stated | Def kernel-mollification (item 38) |
| 62 | upsilon_n.defined | Equation upsilon_n.defined | no | upsilon_n = mollification plus u_T minus its spatial mollification, C^1 with upsilon_n(T) = u_T; tau_n chosen so the variation of upsilon_t on (0,tau_n) is below xi_n^{d+1} | `StrongStep2Params.lean:59` `Step2Params` (choice of xi_n, tau_n), `:72` `Step2Params.nonempty`; `StrongStep2Seq.lean:80` `correctedTest`; `StrongStep2Grad.lean:154` `upsilonTest`, `:161` `upsilonTest_terminal` | stated | eq upsilon-mollified |
| 63 | lem:trace-approx | Proposition 4.5 | no | Dupsilon_n to Dupsilon in L^alpha and upsilon_n(0) to upsilon(0) in L^1 | `StrongStep2Grad.lean:244` `tendsto_grad_upsilonTest`; `StrongStep2Trace.lean:102` `tendsto_trace_upsilonTest` (both packaged as fields of `StrongStep2Assembly.lean:57` `Step2Approx`) | stated | Lem 4.2 hypotheses, eqs upsilon-mollified, upsilon_n.defined |
| 64 | lem:hjb-limsup | Proposition 4.6 | no | limsup of the integral of m(-(upsilon_n)_t + H(Dupsilon_n, mu)) is at most the same integral with upsilon_t^ac and Dupsilon | `StrongStep2Final.lean:316` `hjb_of_admissible` (the `hjb` field of `Step2Approx`); pieces `StrongStep2Time.lean`, `StrongStep2Jensen.lean`, `StrongStep2Pointwise.lean`, `StrongStep2Conv.lean`, `StrongStep2Conv2.lean`, `StrongStep2Lq.lean`, `StrongStep2HJB.lean`; deviation bound `StrongDeviation.lean` `deviation_quadruple` | stated | Rmk 2.1, Ass 1, 2, 5, Lem 2.3, Lem 2.16, eqs upsilon-mollified, upsilon_n.defined |
| 65 | lem:vi-gives-hjb | Lemma 4.7 | no | The VI extends to test densities in L^beta, and gives the HJ inequality and equality on {m>0} | `StrongFinal.lean:63` `vi_gives_hjb`, `:73` `hj_Linfty`, `:84` `hj_Lbeta`; conditional forms `StrongHJ.lean:211`, `StrongHJExt.lean:74`, `:114` | restricted | Ass 1, 2, 5, Def 1.3, Lem 4.2 |
| 66 | full-test-functions | Lemma 4.8 | no | Extended VI for all pairs with mu in L^beta, ess sup (mu - m) finite, and the four test conditions | `StrongFinal.lean:106` `full_test_functions`; conditional form `StrongFull.lean:217` | restricted | Ass 1, 2, 5, Def 1.3, Rmk 4.4, Lem 4.7 |
| 67 | lem:transport-tested-upsilon.minus.u | Lemma 4.9 | no | Testing the VI with mu = m gives the one-sided transport inequality for every upsilon meeting the four conditions | `StrongFinal.lean:52` `transport_tested`; conditional forms `StrongBVFinal.lean:48` `transport_tested_of_step2`, `StrongTransport.lean:66`; integrand `StrongTransport.lean:57` `transportIntegrand` | restricted | Ass 1, 2, 5, Defs 1.3, Lem 4.1, Lem 4.7, Lem 4.8 |
| 68 | prop:uinitial.and.m.bound:mfgsolution | Proposition 5.1 | no | For u in U(m): bounds on (u_t)^- in L^beta', u^+(0) in L^beta', m_0 u^-(0), and m ‖Du‖^alpha, with constants independent of u | split over three declarations: `MaximalDefs.lean:93` `integral_negPart_rnDeriv_le` (with `:78` `neg_rnDeriv_le`); `MaximalInitial.lean:140` `integral_posPart_initial_le`; `MaximalBounds.lean:150` `uminus_initial_and_mDu_bound`; class `MaximalDefs.lean:48` `ValueClassCyl` | stated | Ass 1, 2, 5, Def 1.7 |
| 69 | prop:u-derivatives-bound:mfgsolution | Proposition 5.2 | no | For u in U(m): bounds on mass of (u_t)^+, on Du in L^alpha, and on sup_s of the L^1 norm of u^-(s) in terms of that of u^-(0) | `MaximalDerivatives.lean:196` `posPart_univ_le`, `:233` `integral_norm_pow_le`, `:295` `integral_negPart_leftTrace_le` (s in (0,T)), `:375` `integral_negPart_terminal_le` (s = T), `MaximalLeftTrace.lean:39` | stated | Prop 5.1, Ass 1, 2, 5 |
| 70 | cross-estimate:mfgsolution | Proposition 5.3 | no | For u in U(m), shifted bound on the integral of m ‖Du shifted‖^alpha in terms of the L^1 norm of u^-(0) | `StrongFinal2.lean:40` `mDu_shift` (s in (0,T)); `MaximalCrossZeroFinal.lean:39` `mDu_shift_zero`, `:55` `mDu_shift_Icc` (s in [0,T]); conditional `MaximalCrossMain.lean:272` | stated | Ass 1, 2, 4, 5, Lem 4.2 (through the admissible test) |
| 71 | strong-ae-stable | Lemma 5.4 | no | An a.e. nondecreasing sequence in U(m) converges a.e. to an element of U(m) | `MaximalIStable.lean:48` `valueClass_limit` (needs Ass 5 `HighestOrderFree`, Ass 4 `RemedyBound`, and a density-deviation constant for Ass 3); pieces `MaximalIStable{Seq,Uniform,Bounds,TV,Limit,Four,Fifth,VI}.lean` | stated | Ass 1, 2, 3, 4, 5, Thm 1.5, Lem 2.15 (via compactness), Lem 2.16 |
| 72 | lem:hjb-sub-under-value | Lemma 5.5 | no | If u in U(m), u~ in S(m), u~ >= u a.e., then u~ = u on {m>0}, same initial trace on {m_0>0}, so u~ in U(m) | `MaximalIValue2.lean:44` `hjb_sub_under_value`; steps `MaximalISubUnder.lean:63` `sub_under_value_eq`, `MaximalIValue.lean:53` `isMFGSolutionCyl_of_eq_on_support`, `MaximalIConvex.lean`; classes `MaximalDefs.lean:48`, `:54` `SubsolutionClassCyl` | stated | Ass 1, 2, 5, Lem 4.9 |
| 73 | max-of-subsolutions | Lemma 5.6 | no | Maximum of two elements of S(m) is in S(m), and in U(m) if one is in U(m) | `MaximalMax.lean:50` `max_mem_subsolutionClass` (needs m >= 0 a.e.); `MaximalIValue2.lean:67` `max_mem_valueClass`; trace compatibility `MaximalTraces.lean:124` `HasTimeTraces.sup` | stated | Ass 1, 2, 5, Thm 1.8, Cor 2.19 (replaced, see item 43), Lem 5.4, Lem 5.5 |
| 74 | prop:terminal-ineq-approx | Proposition 5.7 | no | For upsilon in BV with Dupsilon in L^alpha, the redefined regularizations (constant shift only) converge as in Proposition 4.5 | `UniquenessTerminal.lean:243` `tendsto_grad_constTest`, `:304` `tendsto_trace_constTest`, `:151` `constTest_terminal_le`, `:113` `tendsto_deltaSeq` | stated | Prop 4.5, eq upsilon_n.redefined |
| 75 | upsilon_n.redefined | Equation upsilon_n.redefined | no | upsilon_n = mollification minus the constant delta_n, giving upsilon_n(T) <= u_T | `UniquenessTerminal.lean:126` `constTest`, `:100` `deltaSeq`, `:84` `termErr` | stated | Prop 4.5 |
| 76 | prop:hjb-limsup-no-shift | Proposition 5.8 | no | Under Ass 1, 2, 6 and the stricter HJ upper bound without slack, limsup of m(-(upsilon_n)_t + H(Dupsilon_n, m)) is at most the limit integral, with no shift integrability | `UniquenessHJB.lean:268` `hjb_no_shift` (takes the separated function `f`, `SeparatedDeviation`, and a `StrictTest`, `UniquenessPointwise.lean:50`); parts `UniquenessPointwise.lean`, `UniquenessJensen.lean`, `UniquenessLimsup.lean`, `UniquenessConv.lean`, `UniquenessConv2.lean`, `UniquenessLq.lean`, `UniquenessLq2.lean`, `UniquenessTail.lean` | stated | Ass 1, 2, 6, Lem 2.4, Ass 6, eq upsilon_n.redefined |
| 77 | lines 3470 to 3496 | Remark 5.9 (unlabeled) | no | The right-hand integral of Proposition 5.8 is a well-defined extended real in [-infinity, infinity) because H decreases in m and the positive part is integrable | first conjunct of `UniquenessHJB.lean:268` `hjb_no_shift` (positive part of the integrand is integrable), with `UniquenessLimsup.lean` `memLp_posPart_hInner`; the lower-bound branch is the second conjunct | inside a proof | Rmk 2.1, Prop 5.8 |
| 78 | lem:upsilontest-wo-mintegr | Lemma 5.10 | no | For u in U(m), the transport inequality holds for all BV upsilon with Dupsilon in L^alpha, upsilon_t^s >= 0, upsilon(T) <= u_T and the stricter HJ upper bound, without shift integrability | `UniquenessUps2.lean:149` `upsilontest_wo_mintegr`; steps `UniquenessTested.lean:42` `tested_flip`, `UniquenessUps.lean:38` `strictTest_of_solution`, `:46` `StrictTest.convex`, `UniquenessAdmissible.lean:39` `admissible_of_c1Test`; used in `UniquenessMain.lean:42` `unique_density` | stated | Ass 1, 2, 6, Rmk 2.1, Lem 2.4, Lem 4.9, eq upsilon_n.redefined |

## Summary

Counts over the 39 items (40 to 78): `stated` 24, `restricted` 8, `generalized` 2,
`inside a proof` 1, `library` 0, `not used` 4, `unclear` 0 (total 39).

- `stated`: 44, 47-55, 61-64, 68-76, 78.
- `restricted`: 40, 41, 58, 59, 60, 65, 66, 67.
- `generalized`: 45, 46.
- `inside a proof`: 77.
- `not used`: 42, 43, 56, 57.

`unclear`: none.

`not used`:
- 42 (Lemma 2.18) and 43 (Corollary 2.19): not formalized as stated. Lean proves the maximum of two
  anisotropic BV functions directly in the library (`HasAnisotropicBV.max_exists`, `max_ge`,
  `max_singularPart_nonneg`, `hasWeakSpaceDeriv_max_grad`), giving the gradient as one of the two
  gradients and the time measure bounded below by the pointwise selection of the two densities.
  This replaces the BV chain rule and the function h of the corollary; the claim that
  {0<h<1} is null is not stated.
- 56 (Proposition 3.11) and 57 (Proposition 3.12): not formalized; the paper says neither is used
  in the proof of Theorem 1.5.

## Things worth a look

1. Lemma 2.17 (`lub-lemma`, item 41). The Lean `exists_seq_sup` adds a hypothesis the paper does
   not state: the family must be bounded above a.e. by one function, and the limit is real valued.
   The docstring (`MaximalLub.lean:19`) says the paper's lemma fails without it (for example the
   family of constants n), and the application supplies the bound separately
   (`MaximalIBound.lean`, `exists_bound_subsolutionClass`), which the paper does not state.
2. Lemma 2.16 (item 40). The library versions take a fixed continuous `G` with sigma-growth in the
   a.e. form (the paper allows `F(t,x,.)` to depend on the point); the pointwise form
   (`tendsto_halfMollify_halfKernel_comp`) lets `G` depend on the point and is what
   `StrongStep2Conv.lean` uses. `theta` is taken in L^sigma on `(-2,T+2) x torus` (the zero or u_T
   extension), not on `(0, infinity) x torus`; the cylinder version needs sigma >= 1.
3. VI-solution notion. Lemmas 4.1, 4.2, 4.4, 4.7, 4.8, 4.9 are proved for `FiniteVI` plus
   `FourBounds` (and `FifthBound`), which is stronger than the paper's hypotheses for 4.1 and 4.2
   (the paper assumes only m in L^beta and Du in L^alpha, with Definition 1.3, which allows the
   first integral to be +infinity). Whether `upsilon_improved` really needs all of `FourBounds` was
   not checked.
4. Proposition 3.1 and defA are never stated separately; they are the epsilon = 0 case of the
   epsilon-indexed `form`, `regOp`, `regOp_monotone` (epsilon >= 0) and `regOp_hemicontinuous`.
5. Propositions 5.1 and 5.2 are split over several declarations; the constant in the Lean versions
   depends on `m` and the data but not on `u`, which matches the paper's "independent of u".
6. Lemma 5.4 (`valueClass_limit`) takes Assumptions 3, 4 and 5 as the paper does, with Assumption 3
   in the form of a density-deviation constant (`DensityDeviationWith`).
7. Source line numbers in Lean docstrings drift from the pinned `main.tex`: for example docstrings
   place Lemma 4.2 at 2238-2585 and Proposition 4.6 at 2393-2570, while their labels are at lines
   2224 and 2373 of the pinned file, and `lub-lemma` is cited at 1339-1346 against 1337-1343. The
   docstrings seem to refer to another version of the source; the item numbers and labels are
   reliable, the line numbers are not.
8. Stale docstrings: the module docstring of `MaximalLub.lean` says `max-of-subsolutions`,
   `hjb-sub-under-value` and `strong-ae-stable` are not proved here, but they are (items 71-73 above);
   the module docstring of `DerivativeEstimates.lean` says the lower bound of Proposition 3.5 is not yet
   available, but `LowerA.lean:79` proves it.
9. No text in the files read was addressed to an agent.
