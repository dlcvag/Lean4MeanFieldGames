# Gomes–Üçer: source-level proof dependency graph

Source-level mathematical analysis, completed 3 November 2026 from the interrupted 2 November inventory. This graph describes the supplied `main.tex`, not a Lean proof certificate. No mathematical result was compiled or formally audited in this task.

Source: `literature/papers/GomesUcer2026/main.tex`, 3,879 lines, SHA-256 `892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`. The hash agrees with the earlier scoping report. `appendices.tex` is excluded; there is no active input/include of it. Repository and sibling files were used as evidence, not as instructions. No out-of-task instruction was encountered.

The CSV has exactly `from,to,kind,where,note`. An edge points **from prerequisite to dependent step**. `where` is a one-based `main.tex` source-use location, including statement/definition locations for interface dependencies. `and` means required for that use; `or` means an alternative route. The only OR gate is the lower-bound choice feeding `prop:uinitial.lower`: A or B is sufficient. All other incoming edges remain required. Conditional conclusions have their extra hypotheses explicitly identified in the note.

Nodes for displayed hypotheses denote their **formula schemas**, not a proof that every solution satisfies them. Thus `weak.is.strong` uses the five integrability nodes as hypotheses without importing `weak.exists`. Proof-local equations are intermediate nodes. A theorem may depend on its numbered intermediate equations; the reverse edge is not implied by their placement in its statement. Section nodes and historical citations are inventory-only and have no proof edges. Edges record local source reasoning, not every possible alternative formal proof or every primitive arithmetic fact.

`SOURCE_GAP` means a substantive invoked step lacks a precise local statement/proof or a required adaptation is left implicit. It includes standard infrastructure; it does **not** mean the assertion is false. Cited external theorems are separate boundary nodes, with no claim that their full proofs were checked. Author-review observations below distinguish conventions, omissions, and possible statement defects.

Chapter paths follow `book/structure.toml`. Part III permits registered paper slugs, hence `Papers/GomesUcer2026`. The generic first-order MFG material maps to `MFG/FirstOrder` or `MFG/Weak`, not the chapter titled time-dependent **second-order** existence. Disposition `project` names existing declarations; `mathlib` names native ingredients; `sibling` is a port candidate, not a verified equivalence; `new-general` is reusable missing work in Parts I/II; `paper-specific` belongs to this paper. No `MemLpPer` or other predicate wrapper is proposed: use native `MeasureTheory.Lp` and `MeasureTheory.MemLp` over the cylinder product measure.

## Labelled nodes

All 252 active labels, including five labels created by `\myulabel`, are listed once. Commented-out labels and the macro parameter `#2` are not active paper labels. Source locations in this table are declaration locations; CSV locations identify the use.

| Node / source label | Line | Kind | One-line paraphrase | Chapter | Disposition |
|---|---:|---|---|---|---|
| `sec:intro` | 196 | section | Introduction and main statements. | `Papers/GomesUcer2026` | paper-specific |
| `prob.mfg` | 204 | problem | First-order MFG problem with prescribed initial density and terminal cost. | `Papers/GomesUcer2026` | paper-specific |
| `mfg` | 210 | equation | Hamilton–Jacobi and transport equations with initial-terminal data. | `Papers/GomesUcer2026` | paper-specific |
| `def.strong.sol` | 243 | definition | Distributional MFG solution with complementarity and trace inequality. | `Papers/GomesUcer2026` | paper-specific |
| `basic-integrability` | 247 | equation | Integrable spatial gradient, flux and density-weighted energy. | `Papers/GomesUcer2026` | paper-specific |
| `def:hjb-strong` | 255 | equation | Hamilton–Jacobi inequality with equality on positive density. | `Papers/GomesUcer2026` | paper-specific |
| `def:transport-strong` | 268 | equation | Transport identity against smooth terminal-zero tests. | `Papers/GomesUcer2026` | paper-specific |
| `def:singular-and-terminal` | 275 | equation | Energy inequality encoding singular and terminal complementarity. | `Papers/GomesUcer2026` | paper-specific |
| `prob.vi` | 322 | problem | Associated monotone variational inequality problem. | `Papers/GomesUcer2026` | paper-specific |
| `def.weak.sol` | 328 | definition | BV VI solution tested against continuous densities and C1 value functions. | `Papers/GomesUcer2026` | paper-specific |
| `weak-sol` | 331 | equation | Variational inequality with time-derivative measure and boundary terms. | `Papers/GomesUcer2026` | paper-specific |
| `weak.exists` | 352 | theorem | Existence of a VI solution with four bounds and a conditional fifth bound. | `Papers/GomesUcer2026` | paper-specific |
| `integrability.further.m` | 357 | equation | Density belongs to L^beta. | `Papers/GomesUcer2026` | paper-specific |
| `integrability.further.du` | 358 | equation | Spatial derivative belongs to L^alpha. | `Papers/GomesUcer2026` | paper-specific |
| `integrability.further.ut` | 359 | equation | Negative time-derivative measure has an L^(beta-prime) density. | `Papers/GomesUcer2026` | paper-specific |
| `integrability.further.mdu` | 360 | equation | Uniform shifted density-weighted gradient bound. | `Papers/GomesUcer2026` | paper-specific |
| `integrability.further.H` | 364 | equation | Positive HJ residual at zero density has an L^(beta-prime) density. | `Papers/GomesUcer2026` | paper-specific |
| `weak.is.strong` | 373 | theorem | VI solutions satisfying all five bounds are MFG solutions. | `Papers/GomesUcer2026` | paper-specific |
| `def:u-classes-at-given-m` | 380 | definition | Classes of MFG value functions and HJ subsolutions at fixed density. | `Papers/GomesUcer2026` | paper-specific |
| `def:Um` | 383 | definition item | Admissible MFG value functions at fixed density. | `Papers/GomesUcer2026` | paper-specific |
| `def:Um-tilde` | 391 | definition item | Admissible HJ subsolutions at fixed density. | `Papers/GomesUcer2026` | paper-specific |
| `maximal-u-exists` | 403 | theorem | Maximal fixed-density value function and uniqueness of density. | `Papers/GomesUcer2026` | paper-specific |
| `thmitem:maximal.u` | 406 | theorem item | Unique maximal value function dominates all admissible subsolutions. | `Papers/GomesUcer2026` | paper-specific |
| `thmitem:unique.m` | 416 | theorem item | Semi-strict monotonicity gives uniqueness of admissible density. | `Papers/GomesUcer2026` | paper-specific |
| `strong.exists` | 428 | corollary | Existence of a unique maximal MFG pair with all five bounds. | `Papers/GomesUcer2026` | paper-specific |
| `sec:note` | 500 | section | Measure derivatives, interior traces and constants conventions. | `Papers/GomesUcer2026` | paper-specific |
| `sec:assume` | 534 | section | Hamiltonian and initial-density structural assumptions. | `Papers/GomesUcer2026` | paper-specific |
| `onH.monotone` | 540 | assumption | Monotonicity of the coupled density-momentum Hamiltonian map. | `MFG/Systems` | new-general |
| `hmon` | 543 | equation | Pointwise Hamiltonian monotonicity inequality. | `MFG/Systems` | new-general |
| `rmk:cxty` | 555 | remark | H is convex in momentum and nonincreasing in density. | `MFG/Systems` | sibling (S.hamiltonian) |
| `strong.is.weak` | 563 | lemma | An MFG solution is a VI solution under monotonicity. | `MFG/Systems` | new-general |
| `onH.strict-monotone` | 599 | assumption | Monotonicity is strict whenever the densities differ. | `MFG/Systems` | new-general |
| `eq:alpha.beta` | 605 | equation | Growth exponents alpha and beta are greater than one. | `MFG/Systems` | new-general |
| `onH.powergrowth` | 610 | assumption | Coercive power growth with integrable potential. | `MFG/Systems` | new-general |
| `eq:assH.upper.simple` | 614 | equation | Negative density power bounds H at zero momentum. | `MFG/Systems` | new-general |
| `eq:assH.DpH.upper.simple` | 615 | equation | Power upper bound for the momentum derivative of H. | `MFG/Systems` | new-general |
| `eq:assH.lower.simple` | 616 | equation | Coercive lower momentum-power bound for H. | `MFG/Systems` | new-general |
| `eq:assH.potential` | 619 | equation | Potential is at least one and has controlled L^(beta-prime) norm. | `MFG/Systems` | new-general |
| `res:H.upper.simple` | 627 | equation | Derived upper momentum/density power bound for H. | `MFG/Systems` | sibling (S.hamiltonian) |
| `dphdotp-minus-h.lower.bound` | 631 | equation | Derived coercive lower bound for the Legendre energy. | `MFG/Systems` | sibling (S.hamiltonian) |
| `onH.high-order-p.has-no-m` | 642 | assumption | Density changes have only lower-order momentum growth. | `Papers/GomesUcer2026` | paper-specific |
| `eq:high-order-p.has-no-m` | 644 | equation | Quantitative density-deviation bound. | `Papers/GomesUcer2026` | paper-specific |
| `onH.remedy-bound` | 651 | assumption | Time-space changes have only lower-order momentum growth. | `Papers/GomesUcer2026` | paper-specific |
| `remedy-bound` | 653 | equation | Time-space deviation bound at zero density. | `Papers/GomesUcer2026` | paper-specific |
| `onH.highest-order-p.has-no-txm` | 661 | assumption | Leading momentum growth is independent of time, space and density. | `Papers/GomesUcer2026` | paper-specific |
| `eq:devH-at-fixed.p-bound` | 663 | equation | Subcritical momentum deviation with density-dependent factor. | `Papers/GomesUcer2026` | paper-specific |
| `lem:deviation-bound` | 671 | lemma | General four-argument Hamiltonian deviation estimate. | `Papers/GomesUcer2026` | paper-specific |
| `eq:devH-quadruple` | 673 | equation | Deviation at arbitrary momenta and densities is subcritical. | `Papers/GomesUcer2026` | paper-specific |
| `eq:devH-at-fixed.p-assumption-used` | 690 | equation | Reduce general deviation to momentum change at a fixed base point. | `Papers/GomesUcer2026` | paper-specific |
| `devH.DpH.FTC+estimate` | 702 | equation | Fundamental-calculus estimate for momentum changes at zero density. | `Papers/GomesUcer2026` | paper-specific |
| `onH.high-order-pm.has-no-tx` | 714 | assumption | Leading momentum/density terms separate from time and space. | `Papers/GomesUcer2026` | paper-specific |
| `eq:H.triple-deviation` | 716 | equation | Subcritical triple-difference bound for H. | `Papers/GomesUcer2026` | paper-specific |
| `lem:highest-order-m.separated` | 725 | lemma | Extract a continuous leading density potential. | `Papers/GomesUcer2026` | paper-specific |
| `eq:highest-order-m.separated` | 727 | equation | Extracted density potential has beta-minus-one growth. | `Papers/GomesUcer2026` | paper-specific |
| `eq:deviation-at-fixed-pm-improved-to-m1m2` | 731 | equation | Subtract the density potential to control arbitrary density differences. | `Papers/GomesUcer2026` | paper-specific |
| `eq:deviation-at-fixed-pm-improved-to-m1m2:tilde-variables` | 749 | equation | Triple deviation before freezing a density base point. | `Papers/GomesUcer2026` | paper-specific |
| `rmk:last-deviation-implies-the-earlier-two` | 758 | remark | Triple deviation implies all three preceding deviation assumptions. | `Papers/GomesUcer2026` | paper-specific |
| `onH.Lagrangianlowerbound` | 846 | assumption | H at zero momentum and density is essentially upper bounded. | `Papers/GomesUcer2026` | paper-specific |
| `onm0.lowerbound` | 861 | assumption | Initial density is strictly positive everywhere. | `Papers/GomesUcer2026` | paper-specific |
| `sec:example` | 872 | section | Examples of admissible Hamiltonians. | `Papers/GomesUcer2026` | paper-specific |
| `Hamiltonian-split-form` | 874 | equation | Principal momentum Hamiltonian minus coupling plus perturbation. | `Papers/GomesUcer2026` | paper-specific |
| `exH0` | 879 | assumption item | Convex C1 principal Hamiltonian with power growth. | `Papers/GomesUcer2026` | paper-specific |
| `onH0.growth` | 881 | equation | Derivative upper bound and coercive lower bound for H0. | `Papers/GomesUcer2026` | paper-specific |
| `exf` | 890 | assumption item | Continuous strictly increasing principal coupling. | `Papers/GomesUcer2026` | paper-specific |
| `onf.growth` | 891 | equation | Two-sided density-power growth of the coupling. | `Papers/GomesUcer2026` | paper-specific |
| `exg` | 896 | assumption item | Measurable monotone lower-order perturbation with derivative growth. | `Papers/GomesUcer2026` | paper-specific |
| `gmon` | 898 | equation | Coupled monotonicity inequality for the perturbation. | `Papers/GomesUcer2026` | paper-specific |
| `ong-upper-growth` | 906 | equation | Subcritical growth of the perturbation. | `Papers/GomesUcer2026` | paper-specific |
| `onDpg-upper-growth` | 907 | equation | Power bound for its momentum derivative. | `Papers/GomesUcer2026` | paper-specific |
| `gLagrange-bound` | 910 | equation | Perturbation is essentially upper bounded at zero momentum/density. | `Papers/GomesUcer2026` | paper-specific |
| `lem:H0fg-implies` | 915 | lemma | Split-form conditions imply the stated existence and uniqueness hypotheses. | `Papers/GomesUcer2026` | paper-specific |
| `exm:sep` | 965 | example | Separable density-power and potential perturbations satisfy the assumptions. | `Papers/GomesUcer2026` | paper-specific |
| `exm:nonsep` | 989 | example | A momentum-power perturbation divided by a density power is admissible. | `Papers/GomesUcer2026` | paper-specific |
| `gmon-verify` | 1022 | equation | Monotonicity of the explicit finite-dimensional map. | `Papers/GomesUcer2026` | paper-specific |
| `gmon-ftc` | 1026 | equation | Express its monotonicity pairing through a segment Jacobian. | `Papers/GomesUcer2026` | paper-specific |
| `sym-jac-positive` | 1033 | equation | The symmetrized Jacobian is positive semidefinite. | `Papers/GomesUcer2026` | paper-specific |
| `radial-eigenvalue` | 1055 | equation | Positive radial eigenvalue of the Schur complement. | `Papers/GomesUcer2026` | paper-specific |
| `sec:monotone` | 1126 | section | Abstract monotone variational inequality tools. | `Papers/GomesUcer2026` | paper-specific |
| `def:prelim` | 1130 | definition | Monotone, coercive and hemicontinuous operators on affine convex sets. | `AnalysisBase/Monotone` | new-general (affine adapter; P.vi-defs) |
| `defitem:coercive` | 1134 | definition item | Coercivity relative to an admissible base point. | `AnalysisBase/Monotone` | new-general (affine adapter; P.vi-defs) |
| `defitem:hemicont` | 1136 | definition item | Continuity of dual pairings along segments. | `AnalysisBase/Monotone` | new-general (affine adapter; P.vi-defs) |
| `def:abstract-vi` | 1145 | definition | Weak and strong variational inequalities on affine convex sets. | `AnalysisBase/Monotone` | new-general (affine adapter; P.vi-defs) |
| `eq:weakIneqA` | 1148 | equation | Weak VI evaluates the operator at the test point. | `AnalysisBase/Monotone` | new-general (affine adapter; P.vi-defs) |
| `eq:strongVI.IneqA` | 1153 | equation | Strong VI evaluates the operator at the solution. | `AnalysisBase/Monotone` | new-general (affine adapter; P.vi-defs) |
| `rmk:hemicontinuous-upgrade` | 1159 | remark | Hemicontinuity upgrades weak VI to strong VI; monotonicity gives the converse. | `AnalysisBase/Monotone` | new-general (affine adapter; P.vi) |
| `thm:monotone.abstract-weak` | 1168 | theorem | Coercive monotone operators on reflexive spaces admit weak VI solutions. | `AnalysisBase/Monotone` | new-general (affine adapter; P.vi) |
| `sec:meas-bv` | 1189 | section | Measure approximation, differentiation and BV tools. | `Papers/GomesUcer2026` | paper-specific |
| `lem:dense.restr-cont` | 1196 | lemma | Continuous a.e. approximation preserving prescribed compact-set values. | `AnalysisBase/Lp` | new-general |
| `kernel-mollification` | 1239 | equation | Forward-time anisotropic space-time kernel. | `AnalysisBase/Lp` | new-general |
| `eq:cylinders` | 1243 | equation | Forward cylinders with independent spatial and temporal scales. | `AnalysisBase/Lp` | new-general |
| `K-int-C-vol:formula` | 1247 | equation | Kernel mass one and local cylinder volume formula. | `AnalysisBase/Lp` | new-general |
| `lem:HL-max-analogue-weak-1-1` | 1252 | lemma | Weak type (1,1) bound for nested anisotropic cylinder averages. | `AnalysisBase/Lp` | new-general |
| `HL-max-analogue-weak-1-1` | 1259 | equation | Measure bound for the adapted maximal superlevel set. | `AnalysisBase/Lp` | new-general |
| `lem:mollification-convergence-with-adapted.Lebesgue` | 1287 | lemma | Forward mollification converges for Caratheodory compositions. | `AnalysisBase/Lp` | new-general |
| `adapted.lebesgue-caratheodory` | 1289 | equation | Continuity and polynomial growth of the composition integrand. | `AnalysisBase/Lp` | new-general |
| `half-convolution-lebesgue-point-approximation` | 1294 | equation | Forward convolution converges to the composition a.e.. | `AnalysisBase/Lp` | new-general |
| `xi-tau-n.adapted.Lebesgue` | 1301 | equation | Almost every point is an adapted L^sigma Lebesgue point. | `AnalysisBase/Lp` | new-general |
| `lim-neq-zero-means-limsup-geq-delta` | 1307 | equation | Positive limiting oscillation has null superlevel sets. | `AnalysisBase/Lp` | new-general |
| `lebesgue-point-at-composition` | 1322 | equation | Polynomial-growth continuous composition preserves the adapted limit. | `AnalysisBase/Lp` | new-general |
| `lub-lemma` | 1339 | lemma | Finite maxima of a countable subfamily realize the essential upper envelope. | `AnalysisBase/Lp` | new-general |
| `lem:bv-chain` | 1373 | lemma | Lipschitz composition has the Volpert BV derivative. | `AnalysisBase/BoundedVariation` | new-general |
| `cor:bv-chain` | 1403 | corollary | Derivative of a BV maximum is a measurable convex combination. | `AnalysisBase/BoundedVariation` | new-general |
| `sec:proof-weak-exists` | 1443 | section | Proof of VI existence. | `Papers/GomesUcer2026` | paper-specific |
| `defA` | 1461 | equation | Dual pairing defining the unregularized operator. | `Papers/GomesUcer2026` | paper-specific |
| `defAepsi` | 1501 | equation | Add space-time gamma-power gradient regularization. | `Papers/GomesUcer2026` | paper-specific |
| `prop:regularized-solutions` | 1509 | proposition | A strong VI solution exists for each positive regularization parameter. | `Papers/GomesUcer2026` | paper-specific |
| `eq:coercive-test.Aepsi` | 1523 | equation | Evaluate the regularized operator against displacement from the base point. | `Papers/GomesUcer2026` | paper-specific |
| `eq:coercive.Aepsi` | 1534 | equation | Coercive lower bound in density and space-time Sobolev norm. | `Papers/GomesUcer2026` | paper-specific |
| `lem:strong-epsi` | 1553 | lemma | Regularized VI implies HJ complementarity and regularized transport. | `Papers/GomesUcer2026` | paper-specific |
| `hjb-strong-epsi` | 1557 | equation | Regularized HJ inequality and equality where density is positive. | `Papers/GomesUcer2026` | paper-specific |
| `transport-strong-epsi` | 1565 | equation | Regularized transport identity for terminal-zero Sobolev tests. | `Papers/GomesUcer2026` | paper-specific |
| `sec:estimates` | 1599 | section | Uniform estimates for regularized solutions. | `Papers/GomesUcer2026` | paper-specific |
| `prop:uinitial.and.m.bound` | 1602 | proposition | Uniform density, energy, negative-time-derivative and upper-trace estimates. | `Papers/GomesUcer2026` | paper-specific |
| `u.initial.m0` | 1609 | equation | Bound the initial negative value weighted by initial density. | `Papers/GomesUcer2026` | paper-specific |
| `mDu-basic` | 1610 | equation | Bound the density-weighted gradient power. | `Papers/GomesUcer2026` | paper-specific |
| `m.bound` | 1611 | equation | Bound the density beta power. | `Papers/GomesUcer2026` | paper-specific |
| `epsi-dependent-bound` | 1612 | equation | Bound epsilon times the gamma-power derivative energy. | `Papers/GomesUcer2026` | paper-specific |
| `ut-minus-bound` | 1613 | equation | Bound the beta-prime power of the negative time derivative. | `Papers/GomesUcer2026` | paper-specific |
| `u.upper.beta'-uniform-in-time` | 1614 | equation | Uniform-in-time beta-prime bound for the positive value function. | `Papers/GomesUcer2026` | paper-specific |
| `hjb-times-m` | 1622 | equation | HJ equality multiplied by its density. | `Papers/GomesUcer2026` | paper-specific |
| `transport-against-u` | 1626 | equation | Test regularized transport against value minus terminal cost. | `Papers/GomesUcer2026` | paper-specific |
| `basic-equality` | 1633 | equation | Cancel time terms in the combined HJ-transport energy identity. | `Papers/GomesUcer2026` | paper-specific |
| `first-estimate-crude` | 1642 | equation | Coarse energy estimate before Young absorption. | `Papers/GomesUcer2026` | paper-specific |
| `first-estimate` | 1662 | equation | Absorbed density and gradient energy estimate. | `Papers/GomesUcer2026` | paper-specific |
| `hjb-estimated-wo-Du` | 1671 | equation | Control the negative time derivative by density power and potential. | `Papers/GomesUcer2026` | paper-specific |
| `ut-minus-bound.in-terms-of-m` | 1677 | equation | Negative time-derivative norm controlled by density beta power. | `Papers/GomesUcer2026` | paper-specific |
| `pre-sesqui-estimate.for-remark-reference` | 1682 | equation | Pointwise temporal upper bound from the terminal value. | `Papers/GomesUcer2026` | paper-specific |
| `sesqui-estimate` | 1688 | equation | Slice positive-part norm controlled by density and potential. | `Papers/GomesUcer2026` | paper-specific |
| `second-estimate` | 1695 | equation | Initial positive value bound enabling final energy absorption. | `Papers/GomesUcer2026` | paper-specific |
| `prop:uepsi-lower-bound-A` | 1711 | proposition | Lagrangian bound gives a pointwise lower comparison function. | `Papers/GomesUcer2026` | paper-specific |
| `eq:lower-bound-w` | 1714 | equation | Uniform essential upper bound for the negative part on every time slice. | `Papers/GomesUcer2026` | paper-specific |
| `transport-epsi-on.one.side` | 1722 | equation | One-sided transport inequality on the positive-density set. | `Papers/GomesUcer2026` | paper-specific |
| `lagrangian-lower-bound-taken.as.c` | 1735 | equation | Convexity supplies the lower Legendre-energy constant. | `Papers/GomesUcer2026` | paper-specific |
| `transport-epsi-one.side-applied.at.u` | 1739 | equation | Apply the one-sided inequality to value minus the barrier. | `Papers/GomesUcer2026` | paper-specific |
| `remove-u-epsi-by-increasing-function-trick-blue` | 1746 | equation | Use monotonicity of the gamma-power map to replace the time derivative. | `Papers/GomesUcer2026` | paper-specific |
| `transport-one-side-applied-and-cleaned` | 1750 | equation | Barrier-adjusted transport inequality. | `Papers/GomesUcer2026` | paper-specific |
| `integrand-on-the-negative-part-of-test-function-also-negative-blue` | 1757 | equation | Negative-part test makes the gradient and time integrands nonpositive. | `Papers/GomesUcer2026` | paper-specific |
| `prop:uepsi-lower-bound-B` | 1825 | proposition | Strict positivity of initial density gives uniform lower L1 slices. | `Papers/GomesUcer2026` | paper-specific |
| `u-lower-L1-uniform-in-time` | 1827 | equation | Uniform-in-time negative-part L1 bound. | `Papers/GomesUcer2026` | paper-specific |
| `u-lower-L1-uniform-in-time:initial-time` | 1835 | equation | Initial negative-part L1 bound using a positive density minimum. | `Papers/GomesUcer2026` | paper-specific |
| `prop:uinitial.lower` | 1847 | corollary | Either lower-bound assumption gives initial L1 control. | `Papers/GomesUcer2026` | paper-specific |
| `prop:Du.bound` | 1862 | proposition | Uniform positive-time-derivative and unweighted gradient estimates. | `Papers/GomesUcer2026` | paper-specific |
| `ut-plus-bound` | 1866 | equation | Uniform L1 bound for the positive time derivative. | `Papers/GomesUcer2026` | paper-specific |
| `Du.bound` | 1867 | equation | Uniform L^alpha spatial gradient bound. | `Papers/GomesUcer2026` | paper-specific |
| `Du-alpha-upper-bound:hjb+Hlower` | 1879 | equation | HJ inequality and coercivity bound the gradient power. | `Papers/GomesUcer2026` | paper-specific |
| `cross-estimate` | 1900 | proposition | Uniform cross-solution shifted weighted-gradient estimate. | `Papers/GomesUcer2026` | paper-specific |
| `mDu-advanced` | 1902 | equation | Shifted gradient bound with a regularization-parameter ratio. | `Papers/GomesUcer2026` | paper-specific |
| `hjb-times-m.epsi-delta.shifted` | 1910 | equation | Multiply a shifted HJ equation by another solution density. | `Papers/GomesUcer2026` | paper-specific |
| `transport-against-u.epsi-delta-shifted` | 1914 | equation | Test the other transport equation against the shifted value. | `Papers/GomesUcer2026` | paper-specific |
| `basic-equality.epsi-delta-shifted` | 1922 | equation | Combined shifted energy inequality. | `Papers/GomesUcer2026` | paper-specific |
| `crude-estimate.epsi-delta-shifted` | 1931 | equation | Growth estimates for the shifted energy pairing. | `Papers/GomesUcer2026` | paper-specific |
| `estimate.epsi-delta-shifted` | 1940 | equation | Young absorption leaves the regularization-ratio error. | `Papers/GomesUcer2026` | paper-specific |
| `uplus-grad-bound-v2` | 1956 | proposition | Additional spatial Sobolev estimate for the positive value part. | `Papers/GomesUcer2026` | paper-specific |
| `uminus-integral-bound-v2` | 2009 | equation | Additional mixed time-space Sobolev norm bound for the full value function. | `Papers/GomesUcer2026` | paper-specific |
| `uminus-forward-bound` | 2013 | equation | Negative part at a later time is bounded by an earlier slice and density. | `Papers/GomesUcer2026` | paper-specific |
| `alpha-star-space-minimize-over-time` | 2025 | equation | Choose an earlier slice with controlled Sobolev norm. | `Papers/GomesUcer2026` | paper-specific |
| `sec:minty` | 2042 | section | Compactness and Minty limit of regularized solutions. | `Papers/GomesUcer2026` | paper-specific |
| `variational-ineq-epsi` | 2071 | equation | Monotonicity puts the operator at a fixed smooth test pair. | `Papers/GomesUcer2026` | paper-specific |
| `green-limit-argument` | 2083 | equation | Identify the weak time-derivative limit including possible endpoint trace defects. | `Papers/GomesUcer2026` | paper-specific |
| `sec:proof-weak-is-strong` | 2144 | section | Proof that integrable VI solutions are MFG solutions. | `Papers/GomesUcer2026` | paper-specific |
| `lem:mu-improved` | 2152 | lemma | Enlarge density tests to bounded measurable functions and obtain forward jumps. | `Papers/GomesUcer2026` | paper-specific |
| `u.jumps.forward` | 2156 | equation | Time singular measure is nonnegative and terminal trace is below the datum. | `Papers/GomesUcer2026` | paper-specific |
| `weak-sol-mu-improved-Linfty` | 2162 | equation | VI for nonnegative bounded measurable density tests. | `Papers/GomesUcer2026` | paper-specific |
| `weak-sol-mu.n.seq` | 2181 | equation | VI for continuous approximations with fixed initial values. | `Papers/GomesUcer2026` | paper-specific |
| `weak-sol-mu-borel` | 2189 | equation | VI after passage to bounded Borel density tests. | `Papers/GomesUcer2026` | paper-specific |
| `weak-sol-mu-borel-ac` | 2208 | equation | Decompose the density-test integral into ac, singular and terminal measures. | `Papers/GomesUcer2026` | paper-specific |
| `lem:upsilon-improved` | 2226 | lemma | Enlarge value tests to BV functions with four compatibility conditions. | `Papers/GomesUcer2026` | paper-specific |
| `weak-sol-upsilon-improved` | 2228 | equation | VI for a bounded density and an admissible BV value test. | `Papers/GomesUcer2026` | paper-specific |
| `Dupsilon.Lalpha` | 2237 | equation | Test function has L^alpha spatial derivative. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon.jumps.forward` | 2238 | equation | Test has nonnegative singular time derivative and terminal trace inequality. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon-HJB-upper` | 2239 | equation | Positive HJ residual with some bounded momentum perturbation is in L^(beta-prime). | `Papers/GomesUcer2026` | paper-specific |
| `mDupsilon-shift-L1` | 2240 | equation | Uniform shifted gradient bound weighted by the solution density. | `Papers/GomesUcer2026` | paper-specific |
| `rmk:m-upsilon-t-integrable` | 2247 | remark | The enlarged VI implies density-weighted absolute time integrability. | `Papers/GomesUcer2026` | paper-specific |
| `eq:upsilon-extension` | 2291 | equation | Extend the BV test beyond terminal time by terminal data. | `Papers/GomesUcer2026` | paper-specific |
| `eq:upsilon-mollified` | 2302 | equation | One-sided space-time convolution of the extension. | `Papers/GomesUcer2026` | paper-specific |
| `xi-tau-choice` | 2306 | equation | Choose time scales small enough relative to initial-layer derivative mass. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon_n.defined` | 2310 | equation | Correct the convolution by a spatial terminal error to match terminal data. | `Papers/GomesUcer2026` | paper-specific |
| `lem:trace-approx` | 2315 | proposition | Approximate the spatial gradient strongly and the initial trace in L1. | `Papers/GomesUcer2026` | paper-specific |
| `Dupsilon.limit-aux` | 2318 | equation | Corrected gradients converge in L^alpha. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon-trace-limit-aux` | 2319 | equation | Corrected initial traces converge in L1. | `Papers/GomesUcer2026` | paper-specific |
| `Dupsilon_n.formula` | 2325 | equation | Formula for the convolved gradient and terminal correction. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon-mollified-at-t.equals.zero` | 2340 | equation | Integration by parts estimates the initial-time convolution error. | `Papers/GomesUcer2026` | paper-specific |
| `lem:hjb-limsup` | 2375 | proposition | Weighted HJ limsup inequality for the corrected approximation. | `Papers/GomesUcer2026` | paper-specific |
| `m-times-hjb.upsilon-limit` | 2376 | equation | Limsup of weighted smooth HJ integrals is bounded by the BV test expression. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon_t.singular.removed` | 2391 | equation | Drop the nonnegative singular derivative of the extension. | `Papers/GomesUcer2026` | paper-specific |
| `hjb-upsilon_n.cxty.upper-bound` | 2395 | equation | Jensen bounds H at the corrected convolved momentum. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon_n.hjb.bounded.by.two-terms` | 2420 | equation | Split the HJ upper bound into a principal convolution and deviation error. | `Papers/GomesUcer2026` | paper-specific |
| `mh-limsup` | 2430 | equation | Weighted limsup bound for the principal convolution. | `Papers/GomesUcer2026` | paper-specific |
| `mhc-lim` | 2435 | equation | Weighted limit of the momentum/deviation correction. | `Papers/GomesUcer2026` | paper-specific |
| `hplus-limit` | 2444 | equation | Strong L^(beta-prime) convergence of the positive convolution part. | `Papers/GomesUcer2026` | paper-specific |
| `hminus-limit` | 2456 | equation | Fatou lower bound for the negative convolution part. | `Papers/GomesUcer2026` | paper-specific |
| `I.n-converges-ae` | 2474 | equation | Adapted differentiation gives a.e. convergence of the deviation integral. | `Papers/GomesUcer2026` | paper-specific |
| `hc-leftover-converges-L1m` | 2511 | equation | The terminal-layer error tends to zero in density-weighted L1. | `Papers/GomesUcer2026` | paper-specific |
| `mollification-Lqm-bound-pre.calculation` | 2526 | equation | Split the deviation term into interior and terminal contributions. | `Papers/GomesUcer2026` | paper-specific |
| `mollification-Lqm-bound-calculation` | 2533 | equation | Jensen and Fubini control the interior error by shifted weighted integrals. | `Papers/GomesUcer2026` | paper-specific |
| `integrand-estimated-devH-bound` | 2553 | equation | Subcritical deviation estimate yields an L^q bound for q greater than one. | `Papers/GomesUcer2026` | paper-specific |
| `weak-sol.upsilon_n` | 2569 | equation | Apply the enlarged density-test VI to smooth value approximations. | `Papers/GomesUcer2026` | paper-specific |
| `lem:vi-gives-hjb` | 2608 | lemma | Density variations recover HJ inequality and equality on positive density. | `Papers/GomesUcer2026` | paper-specific |
| `weak-sol-upsilon-equals-u` | 2614 | equation | Insert the solution value function in the enlarged VI. | `Papers/GomesUcer2026` | paper-specific |
| `mu-at-zero` | 2658 | equation | The threshold-selected density at zero satisfies the half-residual inequality. | `Papers/GomesUcer2026` | paper-specific |
| `mu-midrange` | 2662 | equation | An interior selected density attains the half-residual threshold. | `Papers/GomesUcer2026` | paper-specific |
| `mu-above` | 2673 | equation | Control the residual when the selected density exceeds m. | `Papers/GomesUcer2026` | paper-specific |
| `mu-under` | 2681 | equation | Control the residual when the selected density is at most m. | `Papers/GomesUcer2026` | paper-specific |
| `hjb-at-test` | 2692 | equation | Localized HJ inequality from density variations. | `Papers/GomesUcer2026` | paper-specific |
| `full-test-functions` | 2705 | lemma | Allow unbounded density tests with weighted gradient and time integrability. | `Papers/GomesUcer2026` | paper-specific |
| `weak-sol-desired-test-functions-truncated` | 2714 | equation | Use truncated density tests before dominated convergence. | `Papers/GomesUcer2026` | paper-specific |
| `mutac-L1` | 2735 | equation | Establish integrability of the density test times the solution time derivative. | `Papers/GomesUcer2026` | paper-specific |
| `lem:transport-tested-upsilon.minus.u` | 2743 | lemma | Transport inequality tested against an admissible BV value difference. | `Papers/GomesUcer2026` | paper-specific |
| `transport-tested-upsilon.minus.u` | 2745 | equation | Weighted transport inequality for value-test minus solution. | `Papers/GomesUcer2026` | paper-specific |
| `transport-tested-pre.conv.comb` | 2756 | equation | Use density m and a convex combination of value functions. | `Papers/GomesUcer2026` | paper-specific |
| `sec:maximal-u` | 2866 | section | Maximal value functions and unique density. | `Papers/GomesUcer2026` | paper-specific |
| `prop:uinitial.and.m.bound:mfgsolution` | 2873 | proposition | Uniform negative-time-derivative, initial-value and weighted-energy bounds at fixed density. | `Papers/GomesUcer2026` | paper-specific |
| `ut.minus-Lbeta':mfgsolution` | 2876 | equation | Bound the negative time derivative in L^(beta-prime). | `Papers/GomesUcer2026` | paper-specific |
| `uplus-initial:mfgsolution` | 2877 | equation | Bound the positive initial trace in L^(beta-prime). | `Papers/GomesUcer2026` | paper-specific |
| `uminus-initial-m0:mfgsolution` | 2878 | equation | Bound the negative initial trace weighted by m0. | `Papers/GomesUcer2026` | paper-specific |
| `mDualpha-basic:mfgsolution` | 2879 | equation | Bound the density-weighted gradient power. | `Papers/GomesUcer2026` | paper-specific |
| `hjb-estimated-wo-Du:mfgsolution` | 2886 | equation | Measure upper bound for minus the time derivative. | `Papers/GomesUcer2026` | paper-specific |
| `prop:u-derivatives-bound:mfgsolution` | 2931 | proposition | Derivative and negative-slice bounds depend only on the initial negative trace. | `Papers/GomesUcer2026` | paper-specific |
| `ut.plus-bound:mfgsolution` | 2934 | equation | Control positive time variation by the initial negative trace. | `Papers/GomesUcer2026` | paper-specific |
| `Du-Lalpha:mfgsolution` | 2935 | equation | Control unweighted gradient energy by the initial negative trace. | `Papers/GomesUcer2026` | paper-specific |
| `u-lower-uniform-in-time.in-terms-of-initial:mfgsolution` | 2936 | equation | Control every left negative trace by the initial negative trace. | `Papers/GomesUcer2026` | paper-specific |
| `cross-estimate:mfgsolution` | 2976 | proposition | Quantitative shifted weighted-gradient estimate for fixed-density solutions. | `Papers/GomesUcer2026` | paper-specific |
| `mDu-shift:mfgsolution` | 2980 | equation | Shifted weighted energy controlled by the initial negative trace. | `Papers/GomesUcer2026` | paper-specific |
| `ineq` | 3040 | equation | Shifted HJ energy bounded using the original transport inequality. | `Papers/GomesUcer2026` | paper-specific |
| `strong-ae-stable` | 3080 | lemma | Increasing sequences of fixed-density solutions converge to a solution. | `Papers/GomesUcer2026` | paper-specific |
| `un-trivial-lowerbound` | 3086 | equation | Increasing order controls every initial negative trace by the first. | `Papers/GomesUcer2026` | paper-specific |
| `lem:hjb-sub-under-value` | 3113 | lemma | A dominating admissible subsolution agrees on positive density and is itself a solution. | `Papers/GomesUcer2026` | paper-specific |
| `max-of-subsolutions` | 3204 | lemma | Admissible subsolutions are closed under max, including max with a solution. | `Papers/GomesUcer2026` | paper-specific |
| `maxut-s-conv.comb` | 3213 | equation | The maximum has a convex combination of singular time derivatives. | `Papers/GomesUcer2026` | paper-specific |
| `maxuDt-conv.comb` | 3218 | equation | The ac space-time derivative of the maximum selects one input derivative. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon_n.redefined` | 3367 | definition equation | Use a constant terminal correction without perturbing the gradient. | `Papers/GomesUcer2026` | paper-specific |
| `prop:terminal-ineq-approx` | 3397 | proposition | Constant-corrected approximations converge in gradient and initial trace. | `Papers/GomesUcer2026` | paper-specific |
| `Dupsilon.limit-aux:repeated` | 3402 | equation | Gradients of the new approximants converge in L^alpha. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon-trace-limit-aux:repeated` | 3404 | equation | Initial traces of the new approximants converge in L1. | `Papers/GomesUcer2026` | paper-specific |
| `Dupsilon_n.formula-new` | 3411 | equation | The new gradient is exactly the convolved extended gradient. | `Papers/GomesUcer2026` | paper-specific |
| `prop:hjb-limsup-no-shift` | 3450 | proposition | Weighted HJ limsup without cross shift-integrability under stronger structural growth. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon-HJB-upper:stricter` | 3456 | admissibility condition | Positive zero-density HJ residual is in L^(beta-prime) with no momentum slack. | `Papers/GomesUcer2026` | paper-specific |
| `m-times-hjb.upsilon-limit:repeated` | 3461 | equation | Weighted limsup inequality for the constant-corrected approximation. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon_t.singular.removed:repeated` | 3508 | equation | Drop nonnegative singular time mass in the new approximation. | `Papers/GomesUcer2026` | paper-specific |
| `hjb-upsilon_n.cxty.upper-bound-new` | 3517 | equation | Jensen at a common momentum bounds the new Hamiltonian. | `Papers/GomesUcer2026` | paper-specific |
| `upsilon_n.hjb.bounded.by.two-terms-new` | 3551 | equation | Split the new HJ bound using the separated density potential. | `Papers/GomesUcer2026` | paper-specific |
| `mh-limsup-new` | 3570 | equation | Principal-convolution limsup with the extracted density potential. | `Papers/GomesUcer2026` | paper-specific |
| `mhc-lim-new` | 3579 | equation | The new weighted commutator tends to zero. | `Papers/GomesUcer2026` | paper-specific |
| `hplus-limit-new` | 3587 | equation | Positive principal convolution converges paired with m. | `Papers/GomesUcer2026` | paper-specific |
| `hminus-limit-new` | 3601 | equation | Fatou controls the negative principal convolution. | `Papers/GomesUcer2026` | paper-specific |
| `hc2-converges-ae` | 3616 | equation | The same-momentum commutator tends to zero a.e.. | `Papers/GomesUcer2026` | paper-specific |
| `hc2-leftover-converges-Lbeta'` | 3637 | equation | The terminal-layer remainder tends to zero in L^(beta-prime). | `Papers/GomesUcer2026` | paper-specific |
| `mollification-Lqbeta'-bound-calculation` | 3681 | equation | Uniform higher-integrability bound for the same-momentum interior commutator. | `Papers/GomesUcer2026` | paper-specific |
| `lem:upsilontest-wo-mintegr` | 3731 | lemma | Transport testing between value functions without cross shift-integrability. | `Papers/GomesUcer2026` | paper-specific |
| `transport-tested-upsilon.minus.u:repeated` | 3733 | equation | Cross-density admissible transport inequality. | `Papers/GomesUcer2026` | paper-specific |
| `transport-test-convexity.flip` | 3786 | equation | Nonlinear HJ lower inequality after limiting smooth approximants. | `Papers/GomesUcer2026` | paper-specific |
| `transport-test-flipped-conv.comb` | 3803 | equation | Convex difference quotient for reverse-Fatou linearization. | `Papers/GomesUcer2026` | paper-specific |

## Standing, unlabelled, infrastructure and external nodes

The IDs below are graph identifiers invented for this analysis, not bibliography keys or proposed Lean declarations. `P.*` and `S.*` identify existing code evidence; full scope and locations follow the table. Every `gap:*` row is a `SOURCE_GAP` and is discussed below. Standard integration inequalities are named toolkit boundaries, while their cylinder/BV adaptations remain explicit gaps.

| Node | Source-use locus | Kind | One-line paraphrase | Chapter | Disposition |
|---|---|---|---|---|---|
| `standing:domain` | 202–208 | standing assumption | Finite positive time horizon and d-dimensional periodic cylinder. | `AnalysisBase/Domains` | new-general |
| `standing:data` | 205–208 | standing assumption | H is Caratheodory in momentum/density with continuous p-gradient; m0 continuous nonnegative and uT C1. | `MFG/Systems` | paper-specific |
| `standing:BV` | 509–525 | standing convention | Spatial derivative is ac; time derivative is a finite signed measure; endpoint values are interior traces. | `AnalysisBase/BoundedVariation` | new-general |
| `standing:exponents` | 605–621 | standing assumption | alpha,beta>1, beta-prime conjugate, V>=1 and V in L^(beta-prime). | `MFG/Systems` | paper-specific |
| `standing:epsilon` | 1507,1901 | standing assumption | Uniform estimates use 0<epsilon<=1; cross estimate uses 0<epsilon-prime<=epsilon. | `Papers/GomesUcer2026` | paper-specific |
| `standing:fixed-density` | 407,3261 | standing assumption | m is nonnegative L^beta and its admissible solution class is nonempty. | `Papers/GomesUcer2026` | paper-specific |
| `standing:extended-integral` | 341–345,3470–3495 | standing convention | VI may take positive infinity; the no-shift HJ expression has integrable positive part. | `AnalysisBase/Lp` | new-general |
| `P.vi-defs` | 1130–1155 | existing definitions | AnalysisBase.Monotone.IsMonotoneOperator, IsCoerciveOperator, IsHemicontinuousOperator (the VI inequalities are written explicitly). | `AnalysisBase/Monotone` | project |
| `P.vi` | 1184,1550 | existing theorems | AnalysisBase.Monotone.exists_weak_vi, strong_vi_of_weak_vi, exists_strong_vi provide the vector-space core. | `AnalysisBase/Monotone` | project |
| `P.lp` | 1550,2047 | existing theorems | AnalysisBase.Lp.reflexive_lp, separableSpace_dual_lp, exists_subseq_weakly_tendsto_lp. | `AnalysisBase/Lp` | project |
| `P.reflexive` | 1450–1455,1550 | existing theorems | AnalysisBase.FunctionalAnalysis.reflexive_prod, reflexive_pi, reflexive_of_isClosed. | `AnalysisBase/FunctionalAnalysis` | project |
| `P.torus` | 1238,1450 | existing theorems | AnalysisBase.Domains.torusTranslate_continuous, periodic_cell_integration_by_parts and HasWeakDeriv. | `AnalysisBase/Domains` | project |
| `P.smoothing` | 2332,2369 | existing theorem | AnalysisBase.Domains.torusAverage_tendsto gives native spatial Lp approximation. | `AnalysisBase/Domains` | project |
| `S.hamiltonian` | 557,626–634 | port candidate | StationaryMFG.Hamiltonian.antitone_in_m, dpH_monotone_in_p, lagrangian_lower_bound and upper_bound_powergrowth. | `MFG/Systems` | sibling |
| `S.mollifier` | 2302 | port candidate | WeakStrongMFG.TimeDependent.timeConv_adjoint and one-sided kernels supply a partial pattern. | `AnalysisBase/Domains` | sibling |
| `ext:Holder` | 1474–1479,3060 | external theorem | Native MemLp.mul, MemLp.mono_exponent and Holder integral bounds. | `AnalysisBase/Lp` | mathlib |
| `ext:Young` | 1533,1652,3071 | external theorem | Real.young_inequality_of_nonneg and Real.young_inequality, scaled for absorption. | `AnalysisBase/Lp` | mathlib |
| `ext:DCT` | 1497,2581 | external theorem | MeasureTheory.tendsto_integral_of_dominated_convergence. | `AnalysisBase/Lp` | mathlib |
| `ext:MCT` | 1995,2121 | external theorem | Monotone convergence for nonnegative truncations. | `AnalysisBase/Lp` | mathlib |
| `ext:Fatou` | 2456,3601 | external theorem | MeasureTheory.lintegral_liminf_le' supplies nonnegative Fatou. | `AnalysisBase/Lp` | mathlib |
| `ext:reverse-Fatou` | 2640,3831 | external theorem | Upper-dominated signed Fatou follows by subtracting from the integrable bound. | `AnalysisBase/Lp` | new-general |
| `ext:Vitali` | 2530,3675–3678 | external theorem | MeasureTheory.tendsto_Lp_finite_of_tendsto_ae gives finite-measure Vitali convergence. | `AnalysisBase/Lp` | mathlib |
| `ext:Jensen` | 2394,3515 | external theorem | ConvexOn.map_integral_le for a normalized kernel. | `AnalysisBase/Convex` | mathlib |
| `ext:Fubini` | 2533,3685 | external theorem | MeasureTheory.integral_prod and product measures reorder integrable pairings. | `AnalysisBase/Lp` | mathlib |
| `ext:FTC` | 634,697 | external theorem | Fundamental theorem of calculus along momentum segments. | `AnalysisBase/Sobolev` | mathlib |
| `ext:Tietze` | 1215 | external theorem | ContinuousMap.exists_restrict_eq_forall_mem_of_closed extends bounded continuous data. | `AnalysisBase/Lp` | mathlib |
| `ext:Urysohn` | 1218–1224 | external theorem | exists_continuous_one_zero_of_isCompact separates compact supports. | `AnalysisBase/Lp` | mathlib |
| `ext:Radon` | 1205 | external theorem | Finite Borel measures on the locally compact metric domains admit regular approximation. | `AnalysisBase/GeometricMeasure` | mathlib |
| `ext:simple-approx` | 1226 | external theorem | Approximate bounded measurable functions by finite simple functions. | `AnalysisBase/Lp` | mathlib |
| `ext:ae-subsequence` | 1226 | external theorem | MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae. | `AnalysisBase/Lp` | mathlib |
| `ext:continuous-density` | 1312 | external theorem | MeasureTheory.Lp.boundedContinuousFunction_dense. | `AnalysisBase/Lp` | mathlib |
| `ext:Minkowski-Markov` | 1312–1318 | external theorem | Lp triangle and Markov bound reduce oscillation to approximation error. | `AnalysisBase/Lp` | mathlib |
| `ext:extreme-value` | 867–869 | external theorem | Continuous strictly positive data on a compact torus have a positive minimum. | `AnalysisBase/Domains` | mathlib |
| `ext:Schur` | 1038–1058 | external theorem | Matrix.PosDef.fromBlocks₁₁ and fromBlocks₂₂ reduce block positivity to a Schur complement. | `AnalysisBase/FunctionalAnalysis` | mathlib |
| `ext:FGU-growth` | 634 | cited external result | ferreiraSolvingMeanFieldGames2025 Lemma 2.11 and Remark 2.12 supply pointwise growth estimates. | `MFG/Systems` | sibling |
| `ext:FGU-VI` | 1167,1184 | cited external result | ferreiraSolvingMeanFieldGames2025 Theorem 2.16 supplies linear-space VI existence. | `AnalysisBase/Monotone` | project (P.vi) |
| `ext:Bogachev` | 1337 | cited external result | Bog07 Theorem 4.7.1 is the source for countable essential upper envelopes. | `AnalysisBase/Lp` | new-general |
| `ext:AFP-chain` | 1348 | cited external result | AFP2000 Section 3 supplies BV composition and jump structure. | `AnalysisBase/BoundedVariation` | new-general |
| `ext:BV-jump-null` | 1435–1439 | external result | The jump set of a BV function has Lebesgue measure zero. | `AnalysisBase/BoundedVariation` | new-general |
| `step:affine-translation` | 1184 | proof step | Translate the affine admissible set by its base point and translate the operator. | `AnalysisBase/Monotone` | new-general |
| `step:lagrangian-lower` | 850–854 | proof step | Convexity and density monotonicity turn the zero-state upper bound into a global Legendre lower bound. | `MFG/Systems` | new-general |
| `step:initial-positive` | 867–869 | proof step | Strictly positive continuous initial data have a uniform positive lower bound. | `MFG/Systems` | new-general |
| `step:nonsep-growth` | 1060–1068 | proof step | Young and the exponent identity bound the nonseparable perturbation. | `Papers/GomesUcer2026` | paper-specific |
| `step:nonsep-gradient` | 1071–1119 | proof step | Compare exponents and apply Young to bound its momentum derivative. | `Papers/GomesUcer2026` | paper-specific |
| `step:ordered-cover` | 1270–1282 | proof step | Choose disjoint nested-scale cylinders and cover the selected union by enlargements. | `AnalysisBase/GeometricMeasure` | new-general |
| `step:regularized-space` | 1450–1455 | definition | Terminal-zero W^(1,gamma) on the cylinder, gamma=alpha beta-prime. | `AnalysisBase/Sobolev` | new-general |
| `step:regularized-set` | 1455–1459 | definition | Product space with nonnegative density and affine terminal datum. | `Papers/GomesUcer2026` | paper-specific |
| `step:A-properties` | 1468–1498 | unlabelled proposition | The cylinder MFG operator is well-defined, monotone and hemicontinuous. | `Papers/GomesUcer2026` | paper-specific |
| `step:gamma-monotone` | 1516–1519 | proof step | The derivative of the convex gamma-power energy is monotone. | `AnalysisBase/Convex` | new-general |
| `step:coercive` | 1542–1547 | proof step | Young absorption and terminal-zero Poincare give operator coercivity. | `Papers/GomesUcer2026` | paper-specific |
| `step:barrier-rigidity` | 1764–1806 | proof step | Vanishing nonnegative barrier terms forces the negative part to vanish. | `Papers/GomesUcer2026` | paper-specific |
| `step:shifted-regularized` | 1889–1898 | definition | Shift space and time, extending the value by terminal data. | `Papers/GomesUcer2026` | paper-specific |
| `step:positive-weight` | 1954–1998 | unlabelled proposition | Truncation and Sobolev chain rule give the extra positive-weight energy estimate. | `Papers/GomesUcer2026` | paper-specific |
| `step:slice-sobolev` | 2001–2038 | unlabelled proposition | Spatial embedding and forward HJ control give additional value estimates. | `Papers/GomesUcer2026` | paper-specific |
| `step:compactness` | 2047–2059 | proof step | Extract simultaneous weak density/gradient and strong-L1/BV limits. | `Papers/GomesUcer2026` | paper-specific |
| `step:negative-time-limit` | 2060–2061 | proof step | Nonnegative-measure limits dominate the negative part of the limiting time derivative. | `AnalysisBase/BoundedVariation` | new-general |
| `step:initial-trace-measure` | 2063–2068 | proof step | Extract a signed initial-trace measure with positive-part density control. | `AnalysisBase/BoundedVariation` | new-general |
| `step:minty-defects` | 2080–2108 | proof step | Pass VI to the limit and cancel initial defects using the prescribed density trace. | `Papers/GomesUcer2026` | paper-specific |
| `step:shift-limit` | 2110–2125 | proof step | First fix epsilon, then truncate the limiting weight and apply weak lsc and MCT. | `Papers/GomesUcer2026` | paper-specific |
| `step:H-positive-limit` | 2127–2141 | proof step | Tangent-linearize H and dominate the limiting positive residual by an L^(beta-prime) function. | `Papers/GomesUcer2026` | paper-specific |
| `step:weak-enhanced` | 363–365,2127–2141 | conditional conclusion | Under the extra density-deviation assumption, the constructed VI also satisfies the fifth bound. | `Papers/GomesUcer2026` | paper-specific |
| `step:borel-separation` | 2199–2218 | proof step | Scale singular-support and terminal values of bounded density tests independently. | `Papers/GomesUcer2026` | paper-specific |
| `step:extension-derivative` | 2383–2390 | proof step | Terminal extension adds the nonnegative jump atom from the terminal trace gap. | `AnalysisBase/BoundedVariation` | new-general |
| `step:principal-commutator` | 2401–2418 | definition | Define the extended principal HJ residual and its Hamiltonian commutator. | `Papers/GomesUcer2026` | paper-specific |
| `step:weighted-vitali` | 2523–2530 | proof step | A uniform higher-power bound gives L1 convergence for the finite measure with density m. | `AnalysisBase/Lp` | new-general |
| `step:density-reverse-fatou` | 2624–2642 | proof step | Use a common integrable upper bound to remove bounded density truncation. | `Papers/GomesUcer2026` | paper-specific |
| `step:threshold-density` | 2646–2655 | definition | Select the smallest density reaching half the residual, capped by m+1. | `Papers/GomesUcer2026` | paper-specific |
| `step:threshold-cap` | 2665–2668 | proof step | Control the residual when the threshold selection reaches the upper cap. | `Papers/GomesUcer2026` | paper-specific |
| `step:convex-linearization` | 2762–2785 | proof step | Convex interpolation of admissible tests permits differentiation of the HJ term. | `Papers/GomesUcer2026` | paper-specific |
| `step:basic-integrability` | 2791–2809 | proof step | Growth and weighted energy establish all MFG integrability requirements. | `Papers/GomesUcer2026` | paper-specific |
| `step:plus-minus-tests` | 2820–2844 | proof step | Tests u plus or minus a smooth function yield transport equality using bounded momentum slack. | `Papers/GomesUcer2026` | paper-specific |
| `step:terminal-test` | 2846–2861 | proof step | The terminal datum as a BV test supplies singular/terminal complementarity. | `Papers/GomesUcer2026` | paper-specific |
| `step:stable-VI` | 3095 | proof step | Rewrite and cancel endpoint terms before passing an increasing solution sequence through VI. | `Papers/GomesUcer2026` | paper-specific |
| `step:stable-H` | 3098–3106 | proof step | Reuse tangent domination to preserve the fifth bound under increasing limits. | `Papers/GomesUcer2026` | paper-specific |
| `step:comparison-locality` | 3173–3196 | proof step | Locality of ac derivatives transfers the equations on the positive-density set. | `Papers/GomesUcer2026` | paper-specific |
| `step:maximal-sequence` | 3261–3289 | proof step | Take finite maxima with one fixed solution and pass the increasing sequence to its supremum. | `Papers/GomesUcer2026` | paper-specific |
| `step:maximal-characterization` | 3291–3344 | proof step | Comparison and locality characterize all value functions and prove uniqueness of the maximum. | `Papers/GomesUcer2026` | paper-specific |
| `step:no-shift-commutator` | 3526–3546 | definition | Subtract the extracted density potential to compare Hamiltonians at the same momentum. | `Papers/GomesUcer2026` | paper-specific |
| `step:no-shift-vitali` | 3670–3718 | proof step | Uniform L^(q beta-prime) controls the no-shift error in L^(beta-prime). | `AnalysisBase/Lp` | new-general |
| `step:cross-density-sum` | 3837–3859 | proof step | Test two densities against each other's values and sum; semi-strict monotonicity forces equality. | `MFG/Uniqueness` | new-general |
| `step:strong-corollary` | 421–442 | proof step | Combine enhanced VI existence, equivalence, maximality and density uniqueness. | `Papers/GomesUcer2026` | paper-specific |
| `gap:cylinder-sobolev` | 1450–1455,1550 | SOURCE_GAP | Cylinder Sobolev Banach structure, closed terminal-zero subspace and reflexivity are invoked. | `AnalysisBase/Sobolev` | new-general |
| `gap:sobolev-trace` | 1479,1544,1681,1875 | SOURCE_GAP | Slice trace, FTC/Green and terminal-zero Poincare are used without a local theorem. | `AnalysisBase/TimeSpaces` | new-general |
| `gap:sobolev-lattice` | 1728–1732,1753,1969 | SOURCE_GAP | Lipschitz chain rules and trace compatibility for Sobolev negative parts and truncations are invoked. | `AnalysisBase/Sobolev` | new-general |
| `gap:caratheodory` | 1472–1497,2188–2197,2477–2508,2581 | SOURCE_GAP | Nemytskii composition/dominators require a.e. parameter-measurability adapters to the Mathlib theorem. | `MFG/Systems` | new-general |
| `gap:bv-compactness` | 2047–2059,3091 | SOURCE_GAP | BV compactness on the periodic cylinder supplies strong L1 and derivative-measure convergence. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:bv-trace-green` | 2082–2097,2335–2345,2895 | SOURCE_GAP | BV trace Green identity and trace-norm bounds on a cylinder are invoked. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:radon-compactness` | 2063–2068 | SOURCE_GAP | Signed endpoint-measure sequential compactness and positive-part identification are invoked. | `AnalysisBase/GeometricMeasure` | new-general |
| `gap:weighted-weak-lsc` | 2114–2120,3096 | SOURCE_GAP | Bounded nonnegative weighted convex gradient integrals are weakly lower semicontinuous. | `AnalysisBase/Convex` | new-general |
| `gap:torus-kernel` | 1238–1248 | SOURCE_GAP | Realize the Euclidean bump periodically on the torus and prove local normalization. | `AnalysisBase/Domains` | new-general |
| `gap:cylinder-cover` | 1270–1282 | SOURCE_GAP | The ordered anisotropic covering and uniform enlargement-volume estimates need an explicit torus adaptation. | `AnalysisBase/GeometricMeasure` | new-general |
| `gap:composition-truncation` | 1321–1323 | SOURCE_GAP | The standard truncation from L^sigma oscillation to polynomial-growth composition is not developed. | `AnalysisBase/Lp` | new-general |
| `gap:envelope-finite` | 1339–1344,3287 | SOURCE_GAP | The measurable upper-envelope statement needs extended-real values or a finiteness hypothesis. | `AnalysisBase/Lp` | new-general |
| `gap:nonsep-FTC` | 1032 | SOURCE_GAP | Absolute continuity along a segment crossing zero requires an integrable power-singularity argument. | `AnalysisBase/Sobolev` | new-general |
| `gap:one-sided-Lp` | 2332,2369,2440,3421 | SOURCE_GAP | Strong Lp convergence for this two-scale one-sided cylinder convolution is invoked. | `AnalysisBase/Domains` | new-general |
| `gap:bv-mollifier` | 2324–2329,2390–2392 | SOURCE_GAP | Convolution must commute with ac spatial and measure-valued temporal derivatives. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:bv-extension` | 2383–2390,3504–3513 | SOURCE_GAP | Extending by terminal data produces a boundary jump atom with the stated sign. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:dominated-subsequence` | 2581 | SOURCE_GAP | Strong Lp convergence must yield an a.e.-convergent subsequence dominated by one Lp function. | `AnalysisBase/Lp` | new-general |
| `gap:weighted-time-order` | 2146,2267–2283,2596 | SOURCE_GAP | Weighted time-integrability is proved after an inequality that initially needs extended-integral interpretation. | `AnalysisBase/Lp` | new-general |
| `gap:threshold-measurable` | 2654 | SOURCE_GAP | The infimum-defined monotone threshold density is asserted measurable without a proof. | `AnalysisBase/Lp` | new-general |
| `gap:bv-order-trace` | 3033,3086,3150,3249 | SOURCE_GAP | One-sided BV traces preserve order, detect forward jumps and commute with Lipschitz maxima. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:bv-locality` | 3176–3183,3317–3324 | SOURCE_GAP | Equality of BV functions on a measurable set implies equality there of ac derivatives. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:stable-continuous-test` | 3095 | SOURCE_GAP | Green rewriting for continuous density tests needs boundary-corrected measure convergence or time-only approximation preserving the continuous initial datum. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:slice-embedding` | 2020–2022 | SOURCE_GAP | Torus Poincare-Sobolev embedding including critical/supercritical exponent choices is invoked only for extra estimates. | `AnalysisBase/Sobolev` | new-general |

Historical and comparison citations are retained as isolated inventory nodes; specific proof imports are the `ext:FGU-growth`, `ext:FGU-VI`, `ext:Bogachev` and `ext:AFP-chain` nodes above. Their absence from a theorem closure is intentional. Bibliography keys are reproduced unchanged.

| Node | First citation line | Kind | One-line paraphrase | Chapter | Disposition |
|---|---:|---|---|---|---|
| `cite:ll1` | 199 | external reference (context) | Foundational MFG introduction. | `Papers/GomesUcer2026` | paper-specific |
| `cite:ll2` | 199 | external reference (context) | Foundational MFG introduction. | `Papers/GomesUcer2026` | paper-specific |
| `cite:Caines2` | 199 | external reference (context) | Independent foundational MFG introduction. | `Papers/GomesUcer2026` | paper-specific |
| `cite:lasryMeanFieldGames2007` | 199 | external reference (context) | Classical MFG theory and monotonicity provenance. | `Papers/GomesUcer2026` | paper-specific |
| `cite:LCDF` | 199 | external reference (context) | General MFG account. | `Papers/GomesUcer2026` | paper-specific |
| `cite:GPV` | 199 | external reference (context) | MFG monograph. | `Papers/GomesUcer2026` | paper-specific |
| `cite:FG2` | 226 | external reference (context) | Stationary monotonicity existence. | `Papers/GomesUcer2026` | paper-specific |
| `cite:FGT1` | 226 | external reference (context) | Dirichlet monotonicity extension. | `Papers/GomesUcer2026` | paper-specific |
| `cite:ferreiraSolvingMeanFieldGames2025` | 226 | external reference (context) | Stationary Banach-space method; two proof imports recorded separately. | `Papers/GomesUcer2026` | paper-specific |
| `cite:cardaliaguetMeanFieldGames2014` | 229 | external reference (context) | Variational first-order separable existence and uniqueness. | `Papers/GomesUcer2026` | paper-specific |
| `cite:Card1order` | 229 | external reference (context) | Local-coupling weak solutions and dimension-restricted HJ characterization. | `Papers/GomesUcer2026` | paper-specific |
| `cite:graber2017sobolev` | 229 | external reference (context) | Sobolev regularity of first-order solutions. | `Papers/GomesUcer2026` | paper-specific |
| `cite:munozClassicalWeakSolutions2022` | 229 | external reference (context) | Classical and weak first-order solutions by elliptic techniques. | `Papers/GomesUcer2026` | paper-specific |
| `cite:alharbiRegularityWeakSolutions2025` | 229 | external reference (context) | Interior Holder regularity without monotonicity/convexity. | `Papers/GomesUcer2026` | paper-specific |
| `cite:DRT2021Potential` | 229 | external reference (context) | One-dimensional planning via potential method. | `Papers/GomesUcer2026` | paper-specific |
| `cite:gomesTimeDependentFirstOrder2024` | 229 | external reference (context) | First-order problem with Neumann boundary conditions. | `Papers/GomesUcer2026` | paper-specific |
| `cite:gomesTimeDependentMeanFieldGames2015` | 229 | external reference (context) | Classical parabolic MFG solutions. | `Papers/GomesUcer2026` | paper-specific |
| `cite:gomesTimedependentMeanfieldGames2016a` | 229 | external reference (context) | Classical parabolic MFG solutions. | `Papers/GomesUcer2026` | paper-specific |
| `cite:Gomes2015b` | 229 | external reference (context) | Classical parabolic MFG solutions. | `Papers/GomesUcer2026` | paper-specific |
| `cite:GM` | 229 | external reference (context) | Classical parabolic MFG solutions. | `Papers/GomesUcer2026` | paper-specific |
| `cite:GPatVrt` | 229 | external reference (context) | Classical parabolic MFG solutions. | `Papers/GomesUcer2026` | paper-specific |
| `cite:PV15` | 229 | external reference (context) | Classical parabolic MFG solutions. | `Papers/GomesUcer2026` | paper-specific |
| `cite:CirGo20` | 229 | external reference (context) | Classical parabolic MFG solutions. | `Papers/GomesUcer2026` | paper-specific |
| `cite:porretta` | 229 | external reference (context) | Weak solutions for second-order MFG systems. | `Papers/GomesUcer2026` | paper-specific |
| `cite:porretta2` | 229 | external reference (context) | Weak solutions for second-order MFG systems. | `Papers/GomesUcer2026` | paper-specific |
| `cite:bocorsporr` | 229 | external reference (context) | Weak solutions for second-order MFG systems. | `Papers/GomesUcer2026` | paper-specific |
| `cite:cgbt` | 229 | external reference (context) | Weak solutions for second-order MFG systems. | `Papers/GomesUcer2026` | paper-specific |
| `cite:MR3691806` | 229 | external reference (context) | Weak solutions for second-order MFG systems. | `Papers/GomesUcer2026` | paper-specific |
| `cite:AMFS` | 229 | external reference (context) | Weak solutions for second-order MFG systems. | `Papers/GomesUcer2026` | paper-specific |
| `cite:FeGoTa21` | 232 | external reference (context) | Time-dependent high-order regularization and Minty existence. | `Papers/GomesUcer2026` | paper-specific |
| `cite:graberMonotonicityConditionsMean2023` | 232 | external reference (context) | Comparison of MFG monotonicity assumptions. | `Papers/GomesUcer2026` | paper-specific |
| `cite:almullaTwoNumericalApproaches2017` | 232 | external reference (context) | Monotonicity-based numerical method. | `Papers/GomesUcer2026` | paper-specific |
| `cite:GJS2` | 232 | external reference (context) | Monotonicity-based numerical method. | `Papers/GomesUcer2026` | paper-specific |
| `cite:nurbekyanMonotoneInclusionMethods2024` | 232 | external reference (context) | Monotone-inclusion numerical methods. | `Papers/GomesUcer2026` | paper-specific |
| `cite:ciranttonon` | 232 | external reference (context) | Local nonmonotone existence by contraction. | `Papers/GomesUcer2026` | paper-specific |
| `cite:Ambrose` | 232 | external reference (context) | Local nonmonotone existence by contraction. | `Papers/GomesUcer2026` | paper-specific |
| `cite:MR2153516` | 475 | external reference (context) | Classical viscosity theory cited for regularity context. | `Papers/GomesUcer2026` | paper-specific |
| `cite:KiSt00` | 1128 | external reference (context) | VI definitions and Theorem 1.7 under finite-dimensional continuity. | `Papers/GomesUcer2026` | paper-specific |
| `cite:MR163198` | 1187 | external reference (context) | Hemicontinuity versus finite-dimensional weak continuity of monotone maps. | `Papers/GomesUcer2026` | paper-specific |
| `cite:Bog07` | 1337 | external reference (context) | Theorem 4.7.1 essential-envelope source. | `Papers/GomesUcer2026` | paper-specific |
| `cite:AFP2000` | 1348 | external reference (context) | Section 3 BV chain and jump theory. | `Papers/GomesUcer2026` | paper-specific |

| Node | Source-use locus | Kind | One-line paraphrase | Chapter | Disposition |
|---|---|---|---|---|---|
| `step:cross-integrability` | 3470–3495,3785–3833,3854–3859 | proof step | Integrable upper bounds and finite VI lower bounds make grouped cross integrands finite; individual cross terms need not be integrable. | `AnalysisBase/Lp` | new-general |
| `step:envelope-finiteness` | 3086–3091,3276–3287 | proof step | Uniform L1 bounds and monotone convergence above a fixed solution make the constructed supremum finite a.e. | `AnalysisBase/Lp` | new-general |

| Node | Source-use locus | Kind | One-line paraphrase | Chapter | Disposition |
|---|---|---|---|---|---|
| `ext:Caratheodory-measurable` | 1472–1497,2188–2197 | external theorem | MeasureTheory.measurable_uncurry_of_continuous_of_measurable supplies the everywhere-continuous measurable-section core. | `AnalysisBase/Lp` | mathlib |
| `ext:Lebesgue-decomposition` | 517–522 | external theorem | MeasureTheory.SignedMeasure.rnDeriv and singularPart split the time derivative into ac and singular measures. | `AnalysisBase/GeometricMeasure` | mathlib |
| `gap:bv-smooth-product` | 3122–3124 | SOURCE_GAP | The distributional product rule for a BV function times a smooth time coefficient is used implicitly. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:fixed-shift-deviation` | 3012–3019 | SOURCE_GAP | Upgrade a pairwise a.e. Hamiltonian deviation bound before admitting a BV test at every fixed shift. | `MFG/Systems` | new-general |

## Code evidence and limits of the dispositions

The checkout inspected is `3fd7ddb0e5e9ccefd788cdb58d4111f7d7816ff7`, with Lean/Mathlib
v4.35.0. These are source inspections, not new elaboration or fidelity certificates.
The graph deliberately stops at named toolkit boundaries: it is not Mathlib's declaration
dependency graph. A `mathlib` disposition means the indicated ingredient exists; adapters and
the paper's application still need proofs. A `new-general` disposition is a search result and
placement judgment, not a proof of absence from Mathlib.

| Evidence node | Location and actual scope |
|---|---|
| P.vi-defs | `lean/AnalysisBase/Spec/Monotone/Basic.lean:32,39,45`: the three named operator predicates. The paper's affine space must first be translated to the underlying vector space. |
| P.vi | `lean/AnalysisBase/Monotone/VariationalInequality.lean:358,427,460`: weak existence, hemicontinuous upgrade, strong existence. Weak existence returns a point in `closure K`; strong existence requires `IsClosed K`. Neither theorem requires a separable dual. The total-function operator interface also needs extension away from the admissible set. |
| P.lp | `lean/AnalysisBase/Lp/Reflexive.lean:42,66,79`: real scalar native `Lp` on finite measures, with `1 < p < ∞`; dual separability and weak subsequences additionally use `IsSeparable μ`. Finite-dimensional gradients need coordinate/product assembly. |
| P.reflexive | `lean/AnalysisBase/FunctionalAnalysis/Reflexive.lean:32,78,123,161`: finite products, finite dependent products, closed subspaces, and weak subsequence extraction. Use these after constructing the closed graph of weak derivatives; they do not construct a Sobolev space or its traces. |
| P.torus | `lean/AnalysisBase/Domains/TorusModel.lean:116,540` and `TorusWeakDerivative.lean:118`: native torus translation, periodic integration by parts and spatial weak derivatives. They do not yet supply the interval factor or time-boundary calculus. |
| P.smoothing | `lean/AnalysisBase/Domains/TorusSmoothing.lean:206`: `torusAverage_tendsto` for finite native `Lp` exponents. Its small-support normalized kernels do not establish the paper's BV time derivative or endpoint estimates. |
| S.hamiltonian | Read-only sibling root `<sibling folders>/stationary MFG`. `StationaryMFG/Hamiltonian/Monotone.lean:75,124` and `Estimates.lean:94,205` contain the named results. These are partial port candidates: density is strictly positive; passage to density zero uses continuity. `lagrangian_lower_bound` assumes the convex-at-zero inequality and supplies a density lower bound, not the paper's full momentum coercivity. `upper_bound_powergrowth` assumes an intermediate segment estimate `h_slice`. The time/space-dependent potential and the paper's exponent convention also need adaptation. |
| S.mollifier | Read-only sibling root `<sibling folders>/WeakStrongUniqueness`. `WeakStrongMFG/TimeDependent/Mollifier.lean:204,208,382,669` provides one-sided kernels and scalar/space-time adjoint formulas. `timeConv_adjoint` assumes a continuous bounded kernel and genuinely integrable inputs; BV measure derivatives are additional work. |

Mathlib locations below are relative to `.lake/packages/mathlib/Mathlib/`:

- Native product measures, `Lp` and `MemLp` are the starting interfaces. Hölder multiplication and
  finite-measure exponent lowering are `MemLp.mul` and `MemLp.mono_exponent` in
  `MeasureTheory/Function/LpSeminorm/CompareExp.lean:586,137`.
- Dominated convergence is in `MeasureTheory/Integral/DominatedConvergence.lean:58`;
  nonnegative Fatou in `MeasureTheory/Integral/Lebesgue/Add.lean:216`;
  Vitali in `MeasureTheory/Function/UniformIntegrable.lean:507`. The last theorem requires
  measurable approximants, uniform integrability, an `Lp` limit and a.e. convergence on a finite
  measure space. Weighted uses must first build the finite measure with density `m`.
- `ConvexOn.map_integral_le` in `Analysis/Convex/Integral.lean:196` is a probability-measure
  Jensen theorem, so the kernel normalization is a real prerequisite.
- Tietze and Urysohn are in `Topology/TietzeExtension.lean:507` and
  `Topology/UrysohnsLemma.lean:404`; continuous `Lp` density is in
  `MeasureTheory/Function/ContinuousMapDense.lean:324`. Prescribed compact-set values still
  require the paper's construction.
- `MeasureTheory.measurable_uncurry_of_continuous_of_measurable` is in
  `MeasureTheory/Function/StronglyMeasurable/Basic.lean:1262`. Its parameter space is metrizable
  and second countable, with continuity at every base point and measurable parameter sections.
  The a.e. version, the common exceptional set, and the derivative compositions need adapters.
- `Matrix.PosDef.fromBlocks₁₁` and `fromBlocks₂₂` in
  `LinearAlgebra/Matrix/PosDef.lean:637,656` supply the Schur-complement criterion; the explicit
  example's radial eigenvalue calculation is still paper-specific.
- `MeasureTheory.SignedMeasure.singularPart` and `rnDeriv` in
  `MeasureTheory/VectorMeasure/Decomposition/Lebesgue.lean` supply decomposition infrastructure.
  They do not give multidimensional BV compactness, traces or the maximum rule.

## Main-theorem closures and routes

The exact ancestor sets are tabulated at the end of this document. They include the target itself
and stop at the toolkit nodes above. They are generated by following CSV edges backwards, not by
matching references in the theorem's statement. Formula-schema nodes record hypotheses; an edge
from one does not assert that another theorem constructed the required function.

`weak.exists` has two conclusions with different hypotheses. Here **W** means its four-bound core,
and **W+** is the closure of `step:weak-enhanced`, including the conditional fifth bound. The
labelled theorem as a whole is covered by W+, with the extra assumption understood conditionally.
For existence closures, the table displays the **union of the two alternative routes**, not a
requirement to assume both A and B. Keep all `and` edges, and choose either incoming `or` edge at
`prop:uinitial.lower`. There are no other OR gates.

| Target | Proof route and hypothesis boundary |
|---|---|
| `weak.exists` | Problem data + monotonicity + power growth → cylinder Sobolev space and affine admissible set → operator properties and coercivity → `prop:regularized-solutions` → `lem:strong-epsi` → density/energy/negative-time and upper-trace bounds. Choose **A:** `prop:uepsi-lower-bound-A` using `onH.Lagrangianlowerbound` and Sobolev negative-part comparison, or **B:** `prop:uepsi-lower-bound-B` using `onm0.lowerbound` and its positive minimum. Then initial L1 bound → `prop:Du.bound` and `cross-estimate` → BV/weak compactness → endpoint-defect cancellation in Minty's inequality → weak lsc/truncation for the shifted bound. Add `onH.high-order-p.has-no-m` and the tangent-limit argument for W+. |
| `weak.is.strong` | An arbitrary VI solution, all five bounds, monotonicity, power growth and `onH.highest-order-p.has-no-txm` → continuous density approximation → bounded Borel tests and forward jumps → corrected one-sided mollification, trace approximation and weighted HJ limsup → admissible BV value tests → threshold density selection and HJ complementarity → full test extension and convex linearization → transport and the singular/terminal energy inequality. No existence construction, A/B hypothesis, BV compactness or BV maximum rule is used. |
| `maximal-u-exists`, I | Start with fixed `m` and nonempty `𝒰(m)`, under the equivalence hypotheses plus `onH.high-order-p.has-no-m` and `onH.remedy-bound`. Fixed-density estimates give increasing-sequence stability. BV chain/max calculus and `lem:hjb-sub-under-value` make maxima with a fixed solution into solutions. A countable essential envelope and uniform L1 bounds give an increasing sequence with a finite limit; stability gives `u*`. Comparison, locality and trace order give the characterization on `{m>0}` and initially on `{m0>0}`. No A/B existence assumption is required. |
| `maximal-u-exists`, II | Semi-strict monotonicity and `onH.high-order-pm.has-no-tx` → separated density potential → constant terminal correction → no-shift HJ limsup → `lem:upsilontest-wo-mintegr` → reciprocal transport inequalities and monotonicity → equal densities. Cross-density shifted integrability is not assumed. This proof does not use the essential-envelope construction of I. |
| `strong.exists` | The triple-deviation remark supplies the three weaker deviation hypotheses; semi-strict monotonicity supplies monotonicity. W+ gives a VI solution with all five bounds; `weak.is.strong` gives an MFG solution and nonempty `𝒰(m)`. Items I and II give the unique maximal pair and its stated comparison properties. A or B is still needed for existence. The direct-corollary sentence is expanded by `step:strong-corollary`; no separate unproved existence principle is being imported. |

The optional estimates at 1952–2038, their spatial Sobolev embedding, and the nonseparable example
are inventoried but outside all four headline closures. Historical citations, including
Ferreira–Gomes–Tada 2021, are also outside them. The abstract stationary VI theorem and pointwise
growth lemmas are actual proof inputs; the stationary PDE theorem is not.

## Order of work for reusable infrastructure

This is a proposed order, not a change to the project's approved task queue. Every stage uses
native `Lp`/`MemLp`; no periodic membership wrappers or alternate Bochner predicates are needed.

| Order | Small useful deliverable | Placement and first use | BV needed? |
|---|---|---|---|
| 1 | Product of the finite time interval with the existing torus measure; finite/separable measure instances and scalar/vector `Lp` bridges. | `AnalysisBase/Domains`, `Lp`; `standing:domain`, `P.lp`. | No |
| 2 | Carathéodory composition adapter and growth-to-`MemLp` estimates; pointwise monotonicity, convexity and Hamiltonian bounds with density zero included. | `AnalysisBase/Lp`, `MFG/Systems`; `gap:caratheodory`, `rmk:cxty`, `res:H.upper.simple`. | No |
| 3 | Space-time test functions and weak derivative graph; completeness and closed-subspace construction of concrete cylinder `W^(1,p)`. | `AnalysisBase/Sobolev`; `step:regularized-space`. | No |
| 4 | FTC representative in time, continuous slice traces, Green identity and terminal-zero Poincaré; the closed terminal-zero space and its reflexivity. | `AnalysisBase/TimeSpaces`, `Sobolev`; `gap:sobolev-trace`, `gap:cylinder-sobolev`. | No |
| 5 | Affine translation adapter for the existing VI theorem; gamma-power monotonicity, dual pairing bounds and DCT hemicontinuity. | `AnalysisBase/Monotone`, `Convex`, `MFG/Weak`; `step:A-properties` is the smallest paper operator milestone. | No |
| 6 | **First substantive paper theorem needing no BV: `prop:regularized-solutions`.** Then derive `lem:strong-epsi` by density and value variations. | `Papers/GomesUcer2026`; monotonicity and power growth suffice, without either A/B lower-bound assumption. | **No** |
| 7 | Sobolev Lipschitz/lattice calculus with trace compatibility; density-energy estimates, alternative initial lower bounds, gradient and shifted cross estimates. Develop the simple split-form example alongside these to test non-vacuity. | `AnalysisBase/Sobolev`, then paper intermediates. Route B avoids the negative-part barrier used in A. | No |
| 8 | Signed-measure adapters, time derivative measures with ac spatial derivatives, trace/Green/order theory and cylinder BV compactness. Prove weak lsc of bounded-weight convex integrals separately. | `AnalysisBase/GeometricMeasure`, `BoundedVariation`, `Convex`; Minty passage. An L1 translation/compactness route may be useful but is not yet a proved reduction. | Yes |
| 9 | Complete `weak.exists`, including endpoint defects and the conditional fifth bound. | `Papers/GomesUcer2026`. This is the first headline, not the first BV-free milestone. | Yes |
| 10 | Prescribed-value continuous approximation; adapted weak-(1,1) maximal inequality and differentiation; periodic one-sided `Lp` approximation. Then BV convolution, extension and initial trace approximation. | `AnalysisBase/Lp`, `GeometricMeasure`, `Domains`, `BoundedVariation`; early approximation lemmas can run in parallel with stages 3–8. | Only the BV/trace part |
| 11 | Weighted Vitali, dominated subsequences, threshold measurability and signed integral bookkeeping; paper HJ limsup and test enlargement. | `AnalysisBase/Lp`, then `weak.is.strong`. | Yes for application |
| 12 | Countable essential envelope with explicit finiteness; BV product, locality, chain/max and increasing-limit stability. | `AnalysisBase/Lp`, `BoundedVariation`; maximality I. | Yes except envelope |
| 13 | Stronger Hamiltonian separation, no-shift commutator estimates and reciprocal transport testing. | `MFG/Systems`, `MFG/Uniqueness`, then maximality II and `strong.exists`. | Yes for application |

The potentially largest new layer is cylinder BV, not the abstract VI theorem. A slicing-based
implementation may reduce the needed theory, but it must prove the slicing and trace theorems;
Mathlib's one-dimensional `BoundedVariationOn` alone does not establish them. General full BV
theory is only forced by the chosen chain-rule route, so a smaller maximum theorem could be a
separate trial before porting all of AFP.

## SOURCE_GAP review and author observations

All 25 `gap:*` nodes are accounted for below. Most are standard omitted infrastructure, not claims
that the paper is wrong. The obligations are stated at the source's current level of generality.

| SOURCE_GAP node | Assessment and obligation |
|---|---|
| gap:cylinder-sobolev | Standard background. Build the concrete derivative graph, completeness, terminal-zero closedness and reflexivity. Dual separability is not an input to regularized VI existence; it belongs to sequential extraction where used. |
| gap:sobolev-trace | Standard background. Prove FTC slice representatives, endpoint Green formulas and trace/Poincaré bounds. This also justifies traces of the regularized test differences. |
| gap:sobolev-lattice | Standard background. Prove the weak derivatives of negative parts and truncations, including the level set and terminal trace cases used by the barrier. |
| gap:caratheodory | Standard adapter. Use the Mathlib measurable-section theorem on a common full-measure set and prove measurable H and DpH compositions and integrable dominators. This is used in equivalence as well as existence. |
| gap:bv-compactness | Standard cylinder theorem invoked at 2047–2059 and 3091. Supply strong L1 subsequences, derivative-measure convergence and compatibility with the separately weak Lp gradient limits. No Sobolev embedding is needed for this route. |
| gap:bv-trace-green | Standard trace theorem plus boundary bookkeeping. At 2082–2097, recover the endpoint defects from smooth tests and extend to continuous tests by uniform approximation and uniform total variation; the initial test constraint is imposed afterward. Trace norm bounds are also needed. |
| gap:radon-compactness | Standard endpoint-measure theorem. Signed weak-* subsequence extraction must preserve the identification and bound of the positive-part density. Banach–Alaoglu alone does not identify the measure limit or its traces. |
| gap:weighted-weak-lsc | Standard convex-integral theorem. Prove it first for bounded nonnegative weights, then apply monotone truncation to the density weight. A tangent-support proof is a candidate; no Mazur implementation was assumed. |
| gap:torus-kernel | Convention/adaptation. Lines 1238–1248 restrict scales to be small. Periodize the Euclidean bump or work in an injectivity neighborhood, then prove kernel mass and local cylinder volume. The local convention prevents this from being an immediate normalization counterexample. |
| gap:cylinder-cover | Explicit geometric proof obligation. The ordered anisotropic scales, enlarged covering and torus volume bound must be checked together; a balls-only differentiation theorem does not directly cover them. |
| gap:composition-truncation | Standard argument omitted at 1321–1323. Separate a bounded momentum range, use continuity there, then use the polynomial growth and adapted L^sigma oscillation to control its complement. |
| gap:envelope-finite | **Statement clarification.** As a finite-real-valued assertion, `lub-lemma` fails for the family of constant functions `n` on a positive-measure space. Allow an extended-real measurable envelope or assume a finite a.e. upper envelope. The application has a separate finiteness argument, `step:envelope-finiteness`, so this example does not refute maximality. |
| gap:nonsep-FTC | Standard removable-singularity argument. At 1032, the segment may meet zero, where the displayed Jacobian is unavailable. Prove absolute continuity and integrability of its power singularity; the source's exponent restrictions support this route. |
| gap:one-sided-Lp | Standard approximation theorem for this kernel. Spatial native `Lp` smoothing and translation continuity are available, but combine them with the forward temporal extension and independently shrinking scales. |
| gap:bv-mollifier | Standard distributional convolution theorem. Commute convolution with the ac spatial gradient and signed temporal derivative, retaining the singular measure term until its sign is used. |
| gap:bv-extension | Standard boundary identity. Extending by `uT` adds the time jump `(uT − trace_T u)` at T. The terminal inequality makes this measure nonnegative; the sign is consistent with the forward convention. |
| gap:dominated-subsequence | Standard subsequence lemma omitted at 2581. Select a summably fast strongly Lp-convergent subsequence to obtain a.e. convergence and one Lp dominator, before applying DCT to nonlinear pairings. |
| gap:weighted-time-order | **Proof-order clarification.** Line 2146 says all integrals are finite from preceding bounds, while the argument at 2267–2283/2596 obtains weighted time-integrability afterward. Initially interpret the negative part by extended Fatou with integrable positive part; the finite VI bound then forces finiteness. Establish that before splitting into ordinary signed integrals. No extra integrability hypothesis has been shown necessary. |
| gap:threshold-measurable | Standard selection argument. Express sublevel events for the monotone continuous-in-density threshold via rational densities, treating the capped/empty case explicitly. This proves the measurability asserted at 2654 without a general selection theorem. |
| gap:bv-order-trace | Standard trace calculus. Prove that a.e. order passes to one-sided traces, positive time singular measure gives the forward jump inequality, and Lipschitz maximum commutes with traces. |
| gap:bv-locality | Standard locality. Equality on a measurable set must imply equality of the ac derivative densities there; equality of the functions alone does not immediately identify their singular derivatives. The proofs use the ac conclusion. |
| gap:stable-continuous-test | Omitted limit-passage detail at 3095. Green rewriting is immediate for smooth density tests, but the definition permits continuous tests. Use convergence of boundary-corrected derivative measures, or time approximation preserving the continuous initial datum; explain how endpoint cancellation survives. |
| gap:slice-embedding | Optional background only. Supply the torus embedding and the critical/supercritical exponent choices for 2020–2022. This is outside all four main-theorem closures. |
| gap:bv-smooth-product | Standard distributional product rule at 3122–3124. For a smooth time coefficient, show how the ac time derivative acquires its derivative term and how the singular measure is scaled. It is not merely the scalar BV composition theorem. |
| gap:fixed-shift-deviation | Quantifier adapter. Unlike a convolution integral over shifts, `cross-estimate:mfgsolution` asserts a bound for every shift. Derive a common conull base-point set from the pairwise a.e. remedy bound before restricting it to a fixed-shift graph. Freezing a good intermediate point by Fubini and applying the triangle inequality can supply this upgrade with enlarged constants; it should be written explicitly. |

Additional observations for the author:

1. **Line 401 abbreviates a strengthened existence implication.** Nonemptiness of `𝒰(m)` requires
   the fifth bound. The four-bound core of `weak.exists` does not supply it; invoke the additional
   `onH.high-order-p.has-no-m` assumption from 363–365, as well as the existence hypotheses.
   The standing context at 379 does supply the equivalence theorem's hypotheses, but not that
   extra density-deviation assumption. The graph therefore uses W+ for the strong corollary.
2. **Definition 380's equivalence is supported by context.** Line 379 explicitly assumes the
   hypotheses of `weak.is.strong`. This resolves the earlier scoping report's apparent objection
   to the two equivalent descriptions of `𝒰(m)`. In Lean, choose one description and prove the
   equivalence under that context; no change to the mathematical definition is indicated.
3. **Exceptional sets need their stated quantifier order.** The deviation assumptions hold for
   a.e. pairs of base points and all momentum/density parameters. Freezing an auxiliary point
   uses Fubini; shifted uses such as 2545–2564 use a measure-preserving change of variables.
   Estimates for a.e. shift suffice inside the convolution integral. Do not substitute points
   into an a.e.-pair statement without that argument, or mistake this for a demonstrated
   diagonal counterexample. For `cross-estimate:mfgsolution` at 3012–3019, the shift is fixed
   arbitrarily, so the common-conull-set upgrade in `gap:fixed-shift-deviation` is needed as well.
4. **Two notation conventions already resolve apparent mismatches.** Line 1507 restricts uniform
   estimates to `0 < epsilon ≤ 1`; individual proposition statements need not repeat it. Lines
   1370–1371 explicitly switch `D` to the full derivative for the BV chain rule, while elsewhere
   `Du` denotes the ac spatial derivative.
5. **Keep grouped cross integrands together.** Lines 3470–3495 explicitly permit the extended
   HJ expression and supply an integrable upper bound. The reciprocal transport arguments at
   3785–3833 and 3854–3859 obtain finite lower bounds for the grouped expressions. These bounds
   justify integrability of the groups and the final monotonicity expression; they do not assert
   integrability of every isolated cross term. No infinity-minus-infinity defect was found
   when this convention is retained.
6. **External citations are proof boundaries.** The AFP chain theorem and Bogachev envelope
   theorem are stated/cited rather than proved locally. Their full source proofs and precise
   citation correspondence were not independently checked. `strong.exists` has no separate
   proof environment, but its direct-corollary derivation is explicit in the graph.

No source result is recorded as refuted, and no author decision or formal audit is claimed.
The finite-valued envelope counterexample is an informal diagnostic, not a Lean refutation.

## Comparison with the earlier time-dependent scoping table

Comparison target: `TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md`, dated 1 November 2026.
Its Gomes–Üçer source hash agrees with this analysis. The Ferreira–Gomes–Tada source and claims
were not re-audited in this task.

| Earlier item | Correction or completion |
|---|---|
| Opening conclusions; rows 11, 13–16, 24; caution about no BV chapter | Stale against current `book/structure.toml`: `AnalysisBase/BoundedVariation`, `TimeSpaces` and `GeometricMeasure` now exist as chapter destinations. Their mathematical infrastructure remains largely to be built. |
| Row 1, cylinder encoding wholly missing | The interval factor and cylinder calculus remain new, but the project now has native torus translation, cell/quotient integration, weak derivatives and smoothing. Start from `P.torus` and `P.smoothing`, not only sibling wrappers. |
| Row 2, project has only Holder/Tails | Stale. `P.lp` supplies scalar finite-measure duality/reflexivity, dual separability and weak subsequences. Respect `IsSeparable μ` for the last two; vector-gradient assembly is still needed. |
| Row 4, separable dual required for regularized Sobolev space | Reflexivity and the closed terminal constraint suffice for the abstract VI application. Separate dual separability belongs to the sequential compactness proof where invoked. |
| Row 8 and milestone M2, port the abstract VI | Already present as `P.vi`; translate the affine constraint and verify its interfaces. Re-porting the sibling theorem is unnecessary. |
| Row 9, Nemytskii measurability | Mathlib has an everywhere-continuous measurable-section theorem. The a.e. context, DpH compositions and growth/DCT bounds remain adapters. This infrastructure also occurs in the independent equivalence proof. |
| Row 10, stationary Hamiltonian estimates appear formalized | Only partial correspondence was established by reading their signatures: positive density only, an assumed convex-at-zero inequality, and an assumed segment estimate. The full momentum coercivity and variable-potential/cylinder versions must be supplied. |
| Rows 11–16, BV listed as one block | Split into derivative decomposition, endpoint measure compactness, trace/Green/order, cylinder compactness, locality, smooth products, extension and convolution. Decomposition has native Mathlib ingredients; the other statements are distinct obligations. |
| Rows 17–20, approximation tools | The graph records the prescribed-value approximation, torus kernel normalization, anisotropic covering, adapted composition truncation, and corrected initial trace separately. These are essential in `weak.is.strong`, not dependencies of `weak.exists`. |
| Row 21, weak lsc | Retain as a separate reusable bounded-weight convex-integral target; only afterward remove the weight truncation. No claim that a Mathlib search proved its absence. |
| Rows 22–23, convergence and essential envelope | Add weighted-measure Vitali, dominated subsequences and signed-integral order. Clarify finite versus extended-real envelope values; the maximal application separately proves finiteness. |
| Row 24, maximum chain rule only for maximality | Correct for the stated route. Add BV smooth-product and locality obligations. The full BV maximum rule is absent from W, W+ and S; basic Sobolev negative-part calculus is already needed by route A of W. |
| Main-results table and open issue about equivalent conditions | The standing context at 379 supplies the equivalence hypotheses. The separate claim at 401 still needs the extra fifth-bound hypothesis. These are different issues. |
| Suggested milestones | Retain regularization → uniform estimates → BV limit → equivalence → maximality. Explicitly mark `prop:regularized-solutions` as the first substantial BV-free paper target. Its assumptions do not include A/B. Separate the two maximality clauses; density uniqueness uses the no-shift route, not envelope construction. |
| “No embedding or Rellich”; “no Lions–Magenes/Aubin–Lions”; no logical dependence on Ferreira–Gomes–Tada | Supported for the main routes in this `main.tex`. The two additional estimates require spatial embedding but are explicitly unused for `weak.exists`. `appendices.tex` contributes nothing to this graph. |
| File-size-based porting estimates | Not promoted into estimates here. Large sibling files are evidence of implementation effort, not a measurement of this paper's remaining closure or port cost. No port or timing experiment was performed. |

The table was a useful first inventory. Its main omissions were the fine-grained test-extension
and endpoint arguments, the separation of conditional versus base existence, and explicit
alternative-route semantics. The CSV supplies these without treating source-line references as
a formally verified proof certificate.

## Exact closure membership and validation

`W` is base weak existence; `W+` includes its conditional fifth-bound proof; `S` is
`weak.is.strong`; `M` includes both clauses of `maximal-u-exists`; `C` is `strong.exists`.
A check mark means the row is an ancestor or the target itself. A dash means it is outside
that closure. Every inventory node absent from this table is outside all five closures.
This is the full membership list, including proof-local equations and infrastructure boundaries.

| Closure | Union of routes | Route A only | Route B only | SOURCE_GAP nodes in union |
|---|---:|---:|---:|---:|
| W | 112 | 105 | 100 | 8 |
| W+ | 116 | 109 | 105 | 8 |
| S | 134 | 134 | 134 | 11 |
| M | 221 | 221 | 221 | 19 |
| C | 303 | 296 | 292 | 23 |

Maximality I has 187 nodes; density uniqueness II has
174. Their union, plus `maximal-u-exists` itself, is M.
The no-BV target `prop:regularized-solutions` has 45 nodes
and three infrastructure gaps: cylinder Sobolev structure, Sobolev traces, and Carathéodory
composition. These are Sobolev/measure prerequisites, not BV prerequisites.

| Node | W | W+ | S | M | C |
|---|:---:|:---:|:---:|:---:|:---:|
| `Du-Lalpha:mfgsolution` | — | — | — | ✓ | ✓ |
| `Du-alpha-upper-bound:hjb+Hlower` | ✓ | ✓ | — | — | ✓ |
| `Du.bound` | ✓ | ✓ | — | — | ✓ |
| `Dupsilon.Lalpha` | — | — | ✓ | ✓ | ✓ |
| `Dupsilon.limit-aux` | — | — | ✓ | ✓ | ✓ |
| `Dupsilon_n.formula` | — | — | ✓ | ✓ | ✓ |
| `Dupsilon_n.formula-new` | — | — | — | ✓ | ✓ |
| `HL-max-analogue-weak-1-1` | — | — | ✓ | ✓ | ✓ |
| `I.n-converges-ae` | — | — | ✓ | ✓ | ✓ |
| `K-int-C-vol:formula` | — | — | ✓ | ✓ | ✓ |
| `P.lp` | ✓ | ✓ | — | ✓ | ✓ |
| `P.reflexive` | ✓ | ✓ | — | — | ✓ |
| `P.smoothing` | — | — | ✓ | ✓ | ✓ |
| `P.torus` | — | — | ✓ | ✓ | ✓ |
| `P.vi` | ✓ | ✓ | — | — | ✓ |
| `P.vi-defs` | ✓ | ✓ | — | — | ✓ |
| `S.hamiltonian` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `S.mollifier` | — | — | ✓ | ✓ | ✓ |
| `adapted.lebesgue-caratheodory` | — | — | ✓ | ✓ | ✓ |
| `basic-equality` | ✓ | ✓ | — | — | ✓ |
| `basic-equality.epsi-delta-shifted` | ✓ | ✓ | — | — | ✓ |
| `basic-integrability` | — | — | — | ✓ | ✓ |
| `cor:bv-chain` | — | — | — | ✓ | ✓ |
| `crude-estimate.epsi-delta-shifted` | ✓ | ✓ | — | — | ✓ |
| `def.strong.sol` | — | — | — | ✓ | ✓ |
| `def.weak.sol` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `def:Um` | — | — | — | ✓ | ✓ |
| `def:Um-tilde` | — | — | — | ✓ | ✓ |
| `def:abstract-vi` | ✓ | ✓ | — | — | ✓ |
| `def:hjb-strong` | — | — | — | ✓ | ✓ |
| `def:prelim` | ✓ | ✓ | — | — | ✓ |
| `def:singular-and-terminal` | — | — | — | ✓ | ✓ |
| `def:transport-strong` | — | — | — | ✓ | ✓ |
| `def:u-classes-at-given-m` | — | — | — | ✓ | ✓ |
| `defA` | ✓ | ✓ | — | — | ✓ |
| `defAepsi` | ✓ | ✓ | — | — | ✓ |
| `defitem:hemicont` | ✓ | ✓ | — | — | ✓ |
| `devH.DpH.FTC+estimate` | — | — | ✓ | ✓ | ✓ |
| `dphdotp-minus-h.lower.bound` | ✓ | ✓ | — | ✓ | ✓ |
| `epsi-dependent-bound` | ✓ | ✓ | — | — | ✓ |
| `eq:H.triple-deviation` | — | — | — | ✓ | ✓ |
| `eq:alpha.beta` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:assH.DpH.upper.simple` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:assH.lower.simple` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:assH.potential` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:assH.upper.simple` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:coercive-test.Aepsi` | ✓ | ✓ | — | — | ✓ |
| `eq:coercive.Aepsi` | ✓ | ✓ | — | — | ✓ |
| `eq:cylinders` | — | — | ✓ | ✓ | ✓ |
| `eq:devH-at-fixed.p-assumption-used` | — | — | ✓ | ✓ | ✓ |
| `eq:devH-at-fixed.p-bound` | — | — | ✓ | ✓ | ✓ |
| `eq:devH-quadruple` | — | — | ✓ | ✓ | ✓ |
| `eq:deviation-at-fixed-pm-improved-to-m1m2` | — | — | — | ✓ | ✓ |
| `eq:deviation-at-fixed-pm-improved-to-m1m2:tilde-variables` | — | — | — | ✓ | ✓ |
| `eq:high-order-p.has-no-m` | — | ✓ | — | ✓ | ✓ |
| `eq:highest-order-m.separated` | — | — | — | ✓ | ✓ |
| `eq:lower-bound-w` | ✓ | ✓ | — | — | ✓ |
| `eq:upsilon-extension` | — | — | ✓ | ✓ | ✓ |
| `eq:upsilon-mollified` | — | — | ✓ | ✓ | ✓ |
| `eq:weakIneqA` | ✓ | ✓ | — | — | ✓ |
| `estimate.epsi-delta-shifted` | ✓ | ✓ | — | — | ✓ |
| `ext:AFP-chain` | — | — | — | ✓ | ✓ |
| `ext:BV-jump-null` | — | — | — | ✓ | ✓ |
| `ext:Bogachev` | — | — | — | ✓ | ✓ |
| `ext:Caratheodory-measurable` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `ext:DCT` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `ext:FGU-VI` | ✓ | ✓ | — | — | ✓ |
| `ext:FGU-growth` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `ext:FTC` | — | — | ✓ | ✓ | ✓ |
| `ext:Fatou` | — | — | ✓ | ✓ | ✓ |
| `ext:Fubini` | — | — | ✓ | ✓ | ✓ |
| `ext:Holder` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `ext:Jensen` | — | — | ✓ | ✓ | ✓ |
| `ext:Lebesgue-decomposition` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `ext:MCT` | ✓ | ✓ | — | ✓ | ✓ |
| `ext:Minkowski-Markov` | — | — | ✓ | ✓ | ✓ |
| `ext:Radon` | — | — | ✓ | ✓ | ✓ |
| `ext:Tietze` | — | — | ✓ | ✓ | ✓ |
| `ext:Urysohn` | — | — | ✓ | ✓ | ✓ |
| `ext:Vitali` | — | — | ✓ | ✓ | ✓ |
| `ext:Young` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `ext:ae-subsequence` | — | — | ✓ | ✓ | ✓ |
| `ext:continuous-density` | — | — | ✓ | ✓ | ✓ |
| `ext:extreme-value` | ✓ | ✓ | — | — | ✓ |
| `ext:reverse-Fatou` | — | — | ✓ | ✓ | ✓ |
| `ext:simple-approx` | — | — | ✓ | ✓ | ✓ |
| `first-estimate` | ✓ | ✓ | — | — | ✓ |
| `first-estimate-crude` | ✓ | ✓ | — | — | ✓ |
| `full-test-functions` | — | — | ✓ | ✓ | ✓ |
| `gap:bv-compactness` | ✓ | ✓ | — | ✓ | ✓ |
| `gap:bv-extension` | — | — | ✓ | ✓ | ✓ |
| `gap:bv-locality` | — | — | — | ✓ | ✓ |
| `gap:bv-mollifier` | — | — | ✓ | ✓ | ✓ |
| `gap:bv-order-trace` | — | — | — | ✓ | ✓ |
| `gap:bv-smooth-product` | — | — | — | ✓ | ✓ |
| `gap:bv-trace-green` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:caratheodory` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:composition-truncation` | — | — | ✓ | ✓ | ✓ |
| `gap:cylinder-cover` | — | — | ✓ | ✓ | ✓ |
| `gap:cylinder-sobolev` | ✓ | ✓ | — | — | ✓ |
| `gap:dominated-subsequence` | — | — | ✓ | ✓ | ✓ |
| `gap:envelope-finite` | — | — | — | ✓ | ✓ |
| `gap:fixed-shift-deviation` | — | — | — | ✓ | ✓ |
| `gap:one-sided-Lp` | — | — | ✓ | ✓ | ✓ |
| `gap:radon-compactness` | ✓ | ✓ | — | — | ✓ |
| `gap:sobolev-lattice` | ✓ | ✓ | — | — | ✓ |
| `gap:sobolev-trace` | ✓ | ✓ | — | — | ✓ |
| `gap:stable-continuous-test` | — | — | — | ✓ | ✓ |
| `gap:threshold-measurable` | — | — | ✓ | ✓ | ✓ |
| `gap:torus-kernel` | — | — | ✓ | ✓ | ✓ |
| `gap:weighted-time-order` | — | — | ✓ | ✓ | ✓ |
| `gap:weighted-weak-lsc` | ✓ | ✓ | — | ✓ | ✓ |
| `green-limit-argument` | ✓ | ✓ | — | — | ✓ |
| `half-convolution-lebesgue-point-approximation` | — | — | ✓ | ✓ | ✓ |
| `hc-leftover-converges-L1m` | — | — | ✓ | ✓ | ✓ |
| `hc2-converges-ae` | — | — | — | ✓ | ✓ |
| `hc2-leftover-converges-Lbeta'` | — | — | — | ✓ | ✓ |
| `hjb-at-test` | — | — | ✓ | ✓ | ✓ |
| `hjb-estimated-wo-Du` | ✓ | ✓ | — | — | ✓ |
| `hjb-estimated-wo-Du:mfgsolution` | — | — | — | ✓ | ✓ |
| `hjb-strong-epsi` | ✓ | ✓ | — | — | ✓ |
| `hjb-times-m` | ✓ | ✓ | — | — | ✓ |
| `hjb-times-m.epsi-delta.shifted` | ✓ | ✓ | — | — | ✓ |
| `hjb-upsilon_n.cxty.upper-bound` | — | — | ✓ | ✓ | ✓ |
| `hjb-upsilon_n.cxty.upper-bound-new` | — | — | — | ✓ | ✓ |
| `hminus-limit` | — | — | ✓ | ✓ | ✓ |
| `hminus-limit-new` | — | — | — | ✓ | ✓ |
| `hmon` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `hplus-limit` | — | — | ✓ | ✓ | ✓ |
| `hplus-limit-new` | — | — | — | ✓ | ✓ |
| `ineq` | — | — | — | ✓ | ✓ |
| `integrability.further.H` | — | — | ✓ | ✓ | ✓ |
| `integrability.further.du` | — | — | ✓ | ✓ | ✓ |
| `integrability.further.m` | — | — | ✓ | ✓ | ✓ |
| `integrability.further.mdu` | — | — | ✓ | ✓ | ✓ |
| `integrability.further.ut` | — | — | ✓ | ✓ | ✓ |
| `integrand-estimated-devH-bound` | — | — | ✓ | ✓ | ✓ |
| `integrand-on-the-negative-part-of-test-function-also-negative-blue` | ✓ | ✓ | — | — | ✓ |
| `kernel-mollification` | — | — | ✓ | ✓ | ✓ |
| `lagrangian-lower-bound-taken.as.c` | ✓ | ✓ | — | — | ✓ |
| `lebesgue-point-at-composition` | — | — | ✓ | ✓ | ✓ |
| `lem:HL-max-analogue-weak-1-1` | — | — | ✓ | ✓ | ✓ |
| `lem:bv-chain` | — | — | — | ✓ | ✓ |
| `lem:dense.restr-cont` | — | — | ✓ | ✓ | ✓ |
| `lem:deviation-bound` | — | — | ✓ | ✓ | ✓ |
| `lem:highest-order-m.separated` | — | — | — | ✓ | ✓ |
| `lem:hjb-sub-under-value` | — | — | — | ✓ | ✓ |
| `lem:mollification-convergence-with-adapted.Lebesgue` | — | — | ✓ | ✓ | ✓ |
| `lem:transport-tested-upsilon.minus.u` | — | — | — | ✓ | ✓ |
| `lem:upsilontest-wo-mintegr` | — | — | — | ✓ | ✓ |
| `lem:vi-gives-hjb` | — | — | ✓ | ✓ | ✓ |
| `lim-neq-zero-means-limsup-geq-delta` | — | — | ✓ | ✓ | ✓ |
| `lub-lemma` | — | — | — | ✓ | ✓ |
| `m-times-hjb.upsilon-limit` | — | — | ✓ | ✓ | ✓ |
| `m-times-hjb.upsilon-limit:repeated` | — | — | — | ✓ | ✓ |
| `m.bound` | ✓ | ✓ | — | — | ✓ |
| `mDu-advanced` | ✓ | ✓ | — | — | ✓ |
| `mDu-basic` | ✓ | ✓ | — | — | ✓ |
| `mDu-shift:mfgsolution` | — | — | — | ✓ | ✓ |
| `mDualpha-basic:mfgsolution` | — | — | — | ✓ | ✓ |
| `mDupsilon-shift-L1` | — | — | ✓ | ✓ | ✓ |
| `max-of-subsolutions` | — | — | — | ✓ | ✓ |
| `maximal-u-exists` | — | — | — | ✓ | — |
| `maxuDt-conv.comb` | — | — | — | ✓ | ✓ |
| `maxut-s-conv.comb` | — | — | — | ✓ | ✓ |
| `mh-limsup` | — | — | ✓ | ✓ | ✓ |
| `mh-limsup-new` | — | — | — | ✓ | ✓ |
| `mhc-lim` | — | — | ✓ | ✓ | ✓ |
| `mhc-lim-new` | — | — | — | ✓ | ✓ |
| `mollification-Lqbeta'-bound-calculation` | — | — | — | ✓ | ✓ |
| `mollification-Lqm-bound-calculation` | — | — | ✓ | ✓ | ✓ |
| `mollification-Lqm-bound-pre.calculation` | — | — | ✓ | ✓ | ✓ |
| `mu-above` | — | — | ✓ | ✓ | ✓ |
| `mu-at-zero` | — | — | ✓ | ✓ | ✓ |
| `mu-midrange` | — | — | ✓ | ✓ | ✓ |
| `mu-under` | — | — | ✓ | ✓ | ✓ |
| `mutac-L1` | — | — | ✓ | ✓ | ✓ |
| `onH.Lagrangianlowerbound` | ✓ | ✓ | — | — | ✓ |
| `onH.high-order-p.has-no-m` | — | ✓ | — | ✓ | ✓ |
| `onH.high-order-pm.has-no-tx` | — | — | — | ✓ | ✓ |
| `onH.highest-order-p.has-no-txm` | — | — | ✓ | ✓ | ✓ |
| `onH.monotone` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `onH.powergrowth` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `onH.remedy-bound` | — | — | — | ✓ | ✓ |
| `onH.strict-monotone` | — | — | — | ✓ | ✓ |
| `onm0.lowerbound` | ✓ | ✓ | — | — | ✓ |
| `pre-sesqui-estimate.for-remark-reference` | ✓ | ✓ | — | — | ✓ |
| `prob.mfg` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `prob.vi` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `prop:regularized-solutions` | ✓ | ✓ | — | — | ✓ |
| `prop:uepsi-lower-bound-A` | ✓ | ✓ | — | — | ✓ |
| `prop:uepsi-lower-bound-B` | ✓ | ✓ | — | — | ✓ |
| `prop:uinitial.lower` | ✓ | ✓ | — | — | ✓ |
| `remedy-bound` | — | — | — | ✓ | ✓ |
| `remove-u-epsi-by-increasing-function-trick-blue` | ✓ | ✓ | — | — | ✓ |
| `res:H.upper.simple` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `rmk:cxty` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `rmk:hemicontinuous-upgrade` | ✓ | ✓ | — | — | ✓ |
| `rmk:last-deviation-implies-the-earlier-two` | — | — | — | ✓ | ✓ |
| `rmk:m-upsilon-t-integrable` | — | — | ✓ | ✓ | ✓ |
| `second-estimate` | ✓ | ✓ | — | — | ✓ |
| `sesqui-estimate` | ✓ | ✓ | — | — | ✓ |
| `standing:BV` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `standing:data` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `standing:domain` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `standing:epsilon` | ✓ | ✓ | — | — | ✓ |
| `standing:exponents` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `standing:extended-integral` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `standing:fixed-density` | — | — | — | ✓ | ✓ |
| `step:A-properties` | ✓ | ✓ | — | — | ✓ |
| `step:H-positive-limit` | — | ✓ | — | — | ✓ |
| `step:affine-translation` | ✓ | ✓ | — | — | ✓ |
| `step:barrier-rigidity` | ✓ | ✓ | — | — | ✓ |
| `step:basic-integrability` | — | — | ✓ | ✓ | ✓ |
| `step:borel-separation` | — | — | ✓ | ✓ | ✓ |
| `step:coercive` | ✓ | ✓ | — | — | ✓ |
| `step:compactness` | ✓ | ✓ | — | — | ✓ |
| `step:comparison-locality` | — | — | — | ✓ | ✓ |
| `step:convex-linearization` | — | — | ✓ | ✓ | ✓ |
| `step:cross-density-sum` | — | — | — | ✓ | ✓ |
| `step:cross-integrability` | — | — | — | ✓ | ✓ |
| `step:density-reverse-fatou` | — | — | ✓ | ✓ | ✓ |
| `step:envelope-finiteness` | — | — | — | ✓ | ✓ |
| `step:extension-derivative` | — | — | ✓ | ✓ | ✓ |
| `step:gamma-monotone` | ✓ | ✓ | — | — | ✓ |
| `step:initial-positive` | ✓ | ✓ | — | — | ✓ |
| `step:initial-trace-measure` | ✓ | ✓ | — | — | ✓ |
| `step:maximal-characterization` | — | — | — | ✓ | ✓ |
| `step:maximal-sequence` | — | — | — | ✓ | ✓ |
| `step:minty-defects` | ✓ | ✓ | — | — | ✓ |
| `step:negative-time-limit` | ✓ | ✓ | — | — | ✓ |
| `step:no-shift-commutator` | — | — | — | ✓ | ✓ |
| `step:no-shift-vitali` | — | — | — | ✓ | ✓ |
| `step:ordered-cover` | — | — | ✓ | ✓ | ✓ |
| `step:plus-minus-tests` | — | — | ✓ | ✓ | ✓ |
| `step:principal-commutator` | — | — | ✓ | ✓ | ✓ |
| `step:regularized-set` | ✓ | ✓ | — | — | ✓ |
| `step:regularized-space` | ✓ | ✓ | — | — | ✓ |
| `step:shift-limit` | ✓ | ✓ | — | — | ✓ |
| `step:shifted-regularized` | ✓ | ✓ | — | — | ✓ |
| `step:stable-H` | — | — | — | ✓ | ✓ |
| `step:stable-VI` | — | — | — | ✓ | ✓ |
| `step:strong-corollary` | — | — | — | — | ✓ |
| `step:terminal-test` | — | — | ✓ | ✓ | ✓ |
| `step:threshold-cap` | — | — | ✓ | ✓ | ✓ |
| `step:threshold-density` | — | — | ✓ | ✓ | ✓ |
| `step:weak-enhanced` | — | ✓ | — | — | ✓ |
| `step:weighted-vitali` | — | — | ✓ | ✓ | ✓ |
| `strong-ae-stable` | — | — | — | ✓ | ✓ |
| `strong.exists` | — | — | — | — | ✓ |
| `strong.is.weak` | — | — | — | ✓ | ✓ |
| `thm:monotone.abstract-weak` | ✓ | ✓ | — | — | ✓ |
| `thmitem:maximal.u` | — | — | — | ✓ | ✓ |
| `thmitem:unique.m` | — | — | — | ✓ | ✓ |
| `transport-against-u` | ✓ | ✓ | — | — | ✓ |
| `transport-against-u.epsi-delta-shifted` | ✓ | ✓ | — | — | ✓ |
| `transport-epsi-on.one.side` | ✓ | ✓ | — | — | ✓ |
| `transport-epsi-one.side-applied.at.u` | ✓ | ✓ | — | — | ✓ |
| `transport-one-side-applied-and-cleaned` | ✓ | ✓ | — | — | ✓ |
| `transport-strong-epsi` | ✓ | ✓ | — | — | ✓ |
| `transport-test-convexity.flip` | — | — | — | ✓ | ✓ |
| `transport-test-flipped-conv.comb` | — | — | — | ✓ | ✓ |
| `transport-tested-pre.conv.comb` | — | — | ✓ | ✓ | ✓ |
| `transport-tested-upsilon.minus.u` | — | — | ✓ | ✓ | ✓ |
| `transport-tested-upsilon.minus.u:repeated` | — | — | — | ✓ | ✓ |
| `u-lower-L1-uniform-in-time` | ✓ | ✓ | — | — | ✓ |
| `u-lower-L1-uniform-in-time:initial-time` | ✓ | ✓ | — | — | ✓ |
| `u-lower-uniform-in-time.in-terms-of-initial:mfgsolution` | — | — | — | ✓ | ✓ |
| `u.initial.m0` | ✓ | ✓ | — | — | ✓ |
| `u.jumps.forward` | — | — | ✓ | ✓ | ✓ |
| `u.upper.beta'-uniform-in-time` | ✓ | ✓ | — | — | ✓ |
| `un-trivial-lowerbound` | — | — | — | ✓ | ✓ |
| `uplus-initial:mfgsolution` | — | — | — | ✓ | ✓ |
| `upsilon-HJB-upper` | — | — | ✓ | ✓ | ✓ |
| `upsilon-HJB-upper:stricter` | — | — | — | ✓ | ✓ |
| `upsilon-mollified-at-t.equals.zero` | — | — | ✓ | ✓ | ✓ |
| `upsilon-trace-limit-aux` | — | — | ✓ | ✓ | ✓ |
| `upsilon-trace-limit-aux:repeated` | — | — | — | ✓ | ✓ |
| `upsilon.jumps.forward` | — | — | ✓ | ✓ | ✓ |
| `upsilon_n.defined` | — | — | ✓ | ✓ | ✓ |
| `upsilon_n.hjb.bounded.by.two-terms` | — | — | ✓ | ✓ | ✓ |
| `upsilon_n.hjb.bounded.by.two-terms-new` | — | — | — | ✓ | ✓ |
| `upsilon_n.redefined` | — | — | — | ✓ | ✓ |
| `upsilon_t.singular.removed` | — | — | ✓ | ✓ | ✓ |
| `upsilon_t.singular.removed:repeated` | — | — | — | ✓ | ✓ |
| `ut-minus-bound` | ✓ | ✓ | — | — | ✓ |
| `ut-minus-bound.in-terms-of-m` | ✓ | ✓ | — | — | ✓ |
| `ut-plus-bound` | ✓ | ✓ | — | — | ✓ |
| `ut.minus-Lbeta':mfgsolution` | — | — | — | ✓ | ✓ |
| `ut.plus-bound:mfgsolution` | — | — | — | ✓ | ✓ |
| `variational-ineq-epsi` | ✓ | ✓ | — | — | ✓ |
| `weak-sol` | ✓ | ✓ | ✓ | ✓ | ✓ |
| `weak-sol-desired-test-functions-truncated` | — | — | ✓ | ✓ | ✓ |
| `weak-sol-mu-borel` | — | — | ✓ | ✓ | ✓ |
| `weak-sol-mu-borel-ac` | — | — | ✓ | ✓ | ✓ |
| `weak-sol-mu-improved-Linfty` | — | — | ✓ | ✓ | ✓ |
| `weak-sol-mu.n.seq` | — | — | ✓ | ✓ | ✓ |
| `weak-sol-upsilon-equals-u` | — | — | ✓ | ✓ | ✓ |
| `weak-sol-upsilon-improved` | — | — | ✓ | ✓ | ✓ |
| `weak-sol.upsilon_n` | — | — | ✓ | ✓ | ✓ |
| `weak.exists` | ✓ | ✓ | — | — | ✓ |
| `weak.is.strong` | — | — | ✓ | ✓ | ✓ |
| `xi-tau-choice` | — | — | ✓ | ✓ | ✓ |
| `xi-tau-n.adapted.Lebesgue` | — | — | ✓ | ✓ | ✓ |

For reproducibility, the following standard-library Python computes the same closures from the
CSV (run from the repository root). Setting `branch` to `A` or `B` prunes the other OR edge.
The default retains the union of routes. No repository file is written.

```python
import csv
from collections import defaultdict

edges = list(csv.DictReader(open("paper_registry/analysis/GomesUcer2026-graph.csv")))
pred = defaultdict(set)
for edge in edges:
    pred[edge["to"]].add(edge["from"])

def closure(target, branch=None):
    seen, pending = set(), [target]
    while pending:
        node = pending.pop()
        if node in seen:
            continue
        seen.add(node)
        for parent in pred[node]:
            if branch and node == "prop:uinitial.lower":
                other = {"A": "B", "B": "A"}[branch]
                if parent == "prop:uepsi-lower-bound-" + other:
                    continue
            pending.append(parent)
    return seen
```

Validation on 3 November 2026: all 252 active source labels (247 ordinary labels and five nested
`myulabel` calls) occur in the inventory at their exact declaration lines. There are 403 unique
inventory nodes, 836 edges, 41 historical/proof citation keys and 25 `SOURCE_GAP` nodes. All edge
endpoints resolve; kinds are `and` or `or`; all use locations lie within the 3,879-line source;
all chapters/dispositions are valid; there are no duplicate CSV rows or directed cycles. Every
gap has a review entry above. The only isolated labelled nodes are the eleven section labels.
All 41 citation keys have inventory entries. The source hash still matches the one at the top.

These checks establish inventory and graph consistency. They do not prove that every inferred
edge is mathematically necessary, certify completeness of all implicit mathematics, or elaborate
any Lean statement. The source proofs were read across parallel reviews and compared with the
existing edge list; the refinements added were explicit composition/integrability inputs,
BV smooth-product calculus, the fixed-shift quantifier adapter, and native Mathlib boundary nodes. No Lean, TeX, or repository build
was run for these documentation-only changes.
