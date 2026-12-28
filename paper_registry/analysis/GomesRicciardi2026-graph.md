# Gomes–Ricciardi: source-level proof dependency graph

Source-level mathematical analysis, 3 November 2026. This describes the supplied TeX source,
not a Lean proof certificate. No theorem was compiled, formally refuted or audited here.

Source: `literature/papers/GomesRicciardi2026/final_version.tex`,
2,442 lines, SHA-256 `5d1479733b76680bd2354ad31c2a21e0c0503564368cdde5d8942eb0ce7fdba3`.
The file is self-contained with included-file comments; no active input/include was found.
Its bibliography `mfgv6_nn.bib` was not supplied: all citations below retain the source keys,
without inventing titles or bibliography entries. Checkout inspected:
`c4e5c912131d869d74ffd1540d5d39a4dbb823df`, Lean/Mathlib v4.35.0.

The CSV has exactly `from,to,kind,where,note`, following the Gomes–Üçer graph. Edges point
**from prerequisite to dependent step**. Locations are one-based source-use lines in
`final_version.tex`; node-table locations identify definitions or statements. Every edge here
is `and`: no alternative mathematical proof was asserted. Section and historical-citation
nodes are inventory-only unless an explicit use is recorded. Labelled formulas used as
hypotheses/definitions are schemas, not claims that all admissible objects satisfy them.
In particular, `dual_eq` is a requirement of the weak-solution definition; its proof for
minimizers is separately represented by `u:fenchel-cost`.

`SOURCE_GAP` denotes a substantive invoked step without a full precise local statement/proof,
including standard theorems and unstated boundary adaptations. It does **not** mean false.
The graph records the source's proposed reasoning, with unresolved proof obligations and
possible defects attached, rather than silently certifying or repairing it. Incoming edges to
bundled remarks specify the component used; the erroneous global strictness claim for F*
is never used as a premise of the core proof. External citations are stopping boundaries:
their exact external statements/proofs were not retrieved or checked.

Chapter paths follow `book/structure.toml`. `project` identifies code actually present;
`mathlib` identifies native ingredients, with remaining adapters stated; `sibling` would mean
a candidate port, not verified coverage; `new-general` means reusable work still needed;
`paper-specific` means paper assembly or source inventory. No sibling declaration is claimed
as coverage here. Parts I/II should own general results; paper modules must not import another
paper. First-order variational MFG belongs to `MFG/Potential`, `MFG/FirstOrder` and `MFG/Weak`,
not the chapter for time-dependent second-order existence.

The smooth and rectangular settings are separate instantiations. Nodes `R.<node>` mean the
source's explicitly proposed rectangular reuse of that step (2354, 2405, 2419–2420), not a new
paper label or a formal proof. Their CSV edges preserve the original step/use and substitute
only the geometric inputs; the exact closure table below includes these nodes. This avoids
an edge from the smooth-domain main theorem to the rectangular theorem that would retain
an incompatible C2-boundary hypothesis.

Repository/source text was treated as data. The `CONVEX-PLAN` packet contains different-branch
and output instructions outside this task; these were not followed. Only its mathematical
scope was used to identify overlap. No instruction in the paper requested an out-of-task action.

## Labelled nodes

All 137 active labels appear exactly once below. Comments and macro-parameter references are excluded. Line references and
proof-local equations are included even when they are not main results.

| Node / source label | Line | Kind | One-line paraphrase | Chapter | Disposition |
|---|---:|---|---|---|---|
| `problem_mfg` | 376 | problem | First-order MFG on a bounded Lipschitz domain with prescribed inflow. | `Papers/GomesRicciardi2026` | paper-specific |
| `mfg` | 382 | equation | HJ and transport system with initial density, terminal cost and inward flux. | `Papers/GomesRicciardi2026` | paper-specific |
| `thm:main` | 420 | theorem | Existence, unique density and value-function uniqueness on positive density. | `Papers/GomesRicciardi2026` | paper-specific |
| `def:F` | 444 | definition | Extended-valued primitive of the coupling, infinite at negative density. | `AnalysisBase/Convex` | new-general |
| `legtransF` | 452 | definition | Convex conjugate of the nonnegative-density primitive. | `AnalysisBase/Convex` | new-general |
| `legtransH` | 457 | definition | Hamiltonian conjugate and signed Lagrangian L(x,v)=H*(x,−v). | `AnalysisBase/Convex` | new-general |
| `var1` | 463 | problem | Minimize the smooth primal action with initial and lateral costs. | `MFG/Potential` | new-general |
| `eq:Iset` | 466 | definition | C1 value functions with prescribed terminal trace. | `MFG/Potential` | new-general |
| `var2` | 478 | problem | Minimize the density-flux action subject to the inflow continuity equation. | `MFG/Potential` | new-general |
| `eq:fp` | 481 | equation | Continuity equation, initial condition and inward boundary flux. | `PDEBase/FokkerPlanck` | new-general |
| `either` | 490 | equation | Weak transport identity against terminal-zero W1∞ tests. | `PDEBase/FokkerPlanck` | new-general |
| `def:M` | 497 | definition | Density-flux action with perspective convention at vacuum. | `MFG/Potential` | new-general |
| `sec2` | 528 | section | Convex preliminaries, hypotheses and solution definition. | `Papers/GomesRicciardi2026` | paper-specific |
| `hp:CC` | 564 | equation | Claimed conjugate-gradient identities; domain qualifications need review. | `AnalysisBase/Convex` | new-general |
| `lem:strictHstar` | 588 | lemma | Strict convexity of the conjugate; intended full-domain version needs precise scope. | `AnalysisBase/Convex` | new-general |
| `hp` | 604 | assumption | Basic data, Hamiltonian and coupling hypotheses. | `Papers/GomesRicciardi2026` | paper-specific |
| `item1` | 607 | assumption item | Nonnegative initial density and inflow; C1 terminal cost. | `Papers/GomesRicciardi2026` | paper-specific |
| `item2` | 610 | assumption item | Continuous strictly convex differentiable H with r-power growth. | `Papers/GomesRicciardi2026` | paper-specific |
| `item3` | 616 | assumption item | Continuous strictly increasing coupling with (q−1)-power growth. | `Papers/GomesRicciardi2026` | paper-specific |
| `rem21` | 631 | remark | Conjugate growth and convexity claims; global strictness of F* needs correction. | `AnalysisBase/Convex` | new-general |
| `hp:FFstar` | 639 | equation | q-growth of F and q-prime growth of F* on nonnegative arguments. | `AnalysisBase/Convex` | new-general |
| `rem23` | 648 | remark | F* is nondecreasing, nonnegative and flat below the vacuum threshold. | `AnalysisBase/Convex` | new-general |
| `vanish_Fstar` | 653 | equation | F*(s)=0 for s≤f(t,x,0). | `AnalysisBase/Convex` | new-general |
| `def:tubular` | 674 | definition | Inner and outer parallel domains from signed distance. | `AnalysisBase/Domains` | new-general |
| `tubular` | 679 | definition | Two-sided boundary band. | `AnalysisBase/Domains` | new-general |
| `projection` | 689 | equation | Nearest-boundary projection from signed distance. | `AnalysisBase/Domains` | new-general |
| `hp2` | 695 | assumption | Smooth convex geometry, near-boundary radial H and exponent controls. | `Papers/GomesRicciardi2026` | paper-specific |
| `item5` | 698 | assumption item | Bounded convex C2 domain. | `Papers/GomesRicciardi2026` | paper-specific |
| `item6` | 699 | assumption item | Radial Hamiltonian near the boundary at large momentum. | `Papers/GomesRicciardi2026` | paper-specific |
| `Hh` | 700 | equation | Radial formula H(x,p)=h(x,norm(p)) above a threshold. | `Papers/GomesRicciardi2026` | paper-specific |
| `item6.5` | 703 | assumption item | Spatial Hölder variation of H with subcritical momentum growth. | `Papers/GomesRicciardi2026` | paper-specific |
| `item7` | 708 | assumption item | r>N(q−1), needed for a one-sided temporal estimate. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:daconvex` | 727 | equation | Convex tangent inequality for H. | `AnalysisBase/Convex` | new-general (Mathlib segment adapter) |
| `Hhp` | 731 | equation | Derivative of a radial Hamiltonian at large momentum. | `AnalysisBase/Convex` | new-general |
| `hp3` | 742 | assumption | Strictly positive bounded initial density and inflow. | `Papers/GomesRicciardi2026` | paper-specific |
| `item8` | 745 | assumption item | Uniform upper and positive lower bounds for m0 and j. | `Papers/GomesRicciardi2026` | paper-specific |
| `hp4` | 757 | assumption | Additional exponent condition for localized energy and uniqueness. | `Papers/GomesRicciardi2026` | paper-specific |
| `item9` | 760 | assumption item | r>Nq/(Nq+q−N), interpreted through Sobolev embedding. | `Papers/GomesRicciardi2026` | paper-specific |
| `defmfg` | 779 | definition | BV weak MFG solution with HJ complementarity, transport and energy equality. | `MFG/Weak` | new-general |
| `solitem1` | 782 | definition item | Distributional HJ subsolution and exact terminal trace. | `MFG/Weak` | new-general |
| `solitem2` | 796 | definition item | Absolutely continuous HJ equality on positive density. | `MFG/Weak` | new-general |
| `solitem3` | 801 | definition item | Weak transport equation with inflow. | `MFG/Weak` | new-general |
| `solitem4` | 810 | definition item | Integrability of (1+m) times the r-power spatial gradient. | `MFG/Weak` | new-general |
| `solitem5` | 811 | definition item | Energy equality involving time and lateral traces. | `MFG/Weak` | new-general |
| `dual_eq` | 813 | equation | Global energy equality as a solution requirement. | `MFG/Weak` | new-general |
| `sec3` | 838 | section | Classical optimality, integrability and terminal pairing. | `Papers/GomesRicciardi2026` | paper-specific |
| `pro_1promfg` | 851 | proposition | Smooth primal optimizer gives an MFG pair; vacuum equality needs review. | `Papers/GomesRicciardi2026` | paper-specific |
| `weakexp` | 868 | equation | First variation of the smooth primal action. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:m` | 873 | equation | Density from the derivative of F*. | `Papers/GomesRicciardi2026` | paper-specific |
| `efp3` | 904 | subsection | Finite-action estimates and distributional time slices. | `Papers/GomesRicciardi2026` | paper-specific |
| `stimamL1` | 908 | equation | Space-time mass bound from initial mass and boundary influx. | `PDEBase/FokkerPlanck` | new-general |
| `prop_regM` | 913 | proposition | Finite action gives density in Lq and flux in Lβ, β=qr/(qr−q+1). | `PDEBase/Control` | new-general |
| `eq:M` | 921 | equation | Finite-action bound used for coercive estimates. | `Papers/GomesRicciardi2026` | paper-specific |
| `bold` | 965 | notation | Space-time divergence and derivative. | `PDEBase/FokkerPlanck` | new-general |
| `pro33` | 974 | proposition | Define all-time distributional density traces via normal traces. | `PDEBase/FokkerPlanck` | new-general |
| `defmt` | 993 | equation | Definition of m(t) by normal trace and prescribed boundary data. | `PDEBase/FokkerPlanck` | new-general |
| `generalformula` | 1004 | equation | Green identities on both subcylinders, including terminal slices. | `PDEBase/FokkerPlanck` | new-general |
| `eq:RHS` | 1036 | equation | Localized transport identity before identifying its time-slice pairing. | `PDEBase/FokkerPlanck` | new-general |
| `remark35` | 1071 | remark | Equivalent terminal-pairing representation of the flux action. | `MFG/Potential` | new-general |
| `eq:seconda` | 1073 | equation | Flux action as terminal pairing plus running energy. | `MFG/Potential` | new-general |
| `sec4` | 1098 | section | Fenchel–Rockafellar duality and flux-minimizer uniqueness. | `Papers/GomesRicciardi2026` | paper-specific |
| `duality` | 1108 | theorem | Primal-dual equality and unique finite-action dual optimizer. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:duality` | 1112 | equation | Smooth-primal infimum equals negative attained dual minimum. | `Papers/GomesRicciardi2026` | paper-specific |
| `dualityA` | 1124 | proposition | Fenchel–Rockafellar proof of dual equality and attainment. | `Papers/GomesRicciardi2026` | paper-specific |
| `P` | 1155 | equation | Primal functional as Fcal(v)+Gcal(Dv). | `Papers/GomesRicciardi2026` | paper-specific |
| `Pstar` | 1168 | equation | Abstract dual maximization over the continuous-space dual. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:rock` | 1204 | equation | Dual objective decomposed using the derivative adjoint. | `Papers/GomesRicciardi2026` | paper-specific |
| `dualityB` | 1270 | proposition | Strictness of the combined density-flux action gives uniqueness. | `Papers/GomesRicciardi2026` | paper-specific |
| `sec5` | 1295 | section | BV relaxation, boundary regularization and dual inequality. | `Papers/GomesRicciardi2026` | paper-specific |
| `var3` | 1300 | problem | Relaxed BV/HJ action with an Lq-prime source and terminal inequality. | `MFG/Potential` | new-general |
| `eq:fpgen` | 1302 | equation | Relaxed HJ subsolution with terminal upper bound. | `PDEBase/HamiltonJacobi` | new-general |
| `eq:distribution` | 1310 | equation | Distributional subsolution including the terminal boundary term. | `PDEBase/HamiltonJacobi` | new-general |
| `eq:local` | 1325 | equation | Spatial localization of the distributional HJ inequality. | `PDEBase/HamiltonJacobi` | new-general |
| `thm:duality` | 1334 | theorem | Relaxation preserves the smooth primal infimum and dual value. | `Papers/GomesRicciardi2026` | paper-specific |
| `FinalDuality` | 1337 | equation | Equality of relaxed infimum, smooth infimum and negative dual minimum. | `Papers/GomesRicciardi2026` | paper-specific |
| `lem:regularization` | 1345 | lemma | Smooth-domain HJ recovery with bulk, source and gradient convergence. | `Papers/GomesRicciardi2026` | paper-specific |
| `extH` | 1398 | equation | Reflected Hamiltonian and terminal cost outside the domain. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:vbar` | 1412 | equation | Extended pair remains an HJ subsolution. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:distrib` | 1417 | equation | Distributional form of the extended subsolution inequality. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:L1234` | 1422 | equation | Split the reflected inequality into four space-time pieces. | `Papers/GomesRicciardi2026` | paper-specific |
| `est_L1` | 1434 | equation | Interior shifted-subsolution estimate. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:last` | 1465 | equation | Exterior estimate after reflection and change of variables. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:zero` | 1478 | equation | Split reflected-Hamiltonian error into large and bounded momentum. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:uno` | 1500 | equation | Convex radial estimate for the reflection error. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:due` | 1508 | equation | Hessian quadratic-form expression for that error. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:tre` | 1514 | equation | Signed-distance curvature controls the radial error. | `Papers/GomesRicciardi2026` | paper-specific |
| `est_L2` | 1534 | equation | Exterior shifted-subsolution estimate with bounded error. | `Papers/GomesRicciardi2026` | paper-specific |
| `est_L3` | 1542 | equation | Terminal interior extension estimate. | `Papers/GomesRicciardi2026` | paper-specific |
| `lambdachoice` | 1551 | equation | Choose a sufficiently negative terminal-extension slope. | `Papers/GomesRicciardi2026` | paper-specific |
| `est_L4` | 1557 | equation | Terminal exterior extension estimate. | `Papers/GomesRicciardi2026` | paper-specific |
| `lambdachoice2` | 1561 | equation | Choose slope controlling the reflected terminal gradient. | `Papers/GomesRicciardi2026` | paper-specific |
| `mollifier` | 1578 | definition | Normalized compactly supported space-time mollifier. | `AnalysisBase/Lp` | mathlib (M.mollifier ingredients) |
| `eq:tildeveps` | 1584 | equation | Convolved extended pair satisfies a classical HJ inequality. | `Papers/GomesRicciardi2026` | paper-specific |
| `newestimate` | 1590 | equation | Jensen separates the spatial-Hamiltonian convolution error. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:stima` | 1650 | equation | O(ε) error in the convolved terminal profile. | `Papers/GomesRicciardi2026` | paper-specific |
| `C1def` | 1663 | equation | Bounded terminal-layer source correction. | `Papers/GomesRicciardi2026` | paper-specific |
| `lem:holder` | 1676 | lemma | One-sided temporal Hölder bound for interior traces. | `PDEBase/HamiltonJacobi` | new-general |
| `eq:holder` | 1679 | equation | v(s,x)≤v(t,x)+C(t−s)^κ times the source bound. | `PDEBase/HamiltonJacobi` | new-general |
| `eq:reverse` | 1754 | equation | Compare the smooth infimum with a recovered relaxed pair. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:primaF` | 1758 | equation | Upper limit of recovered convex-integral costs. | `Papers/GomesRicciardi2026` | paper-specific |
| `liminf` | 1773 | equation | One-sided recovery inequality for the initial weighted trace. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:convJ` | 1782 | equation | Strong lateral trace convergence in the recovery sequence. | `Papers/GomesRicciardi2026` | paper-specific |
| `cor:dual` | 1799 | corollary | HJ/transport dual energy inequality; stated finite-energy scope needs review. | `MFG/Potential` | new-general |
| `dual_leq` | 1802 | equation | Boundary pairing bounded by terminal cost and transport/source energy. | `MFG/Potential` | new-general |
| `eqL` | 1825 | equation | Lower limit of the Fenchel pairing and initial trace. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq532` | 1833 | equation | Limiting dual energy inequality before rearrangement. | `Papers/GomesRicciardi2026` | paper-specific |
| `sec6` | 1841 | section | Compactness and existence for the relaxed action. | `Papers/GomesRicciardi2026` | paper-specific |
| `pro:ex_relax` | 1846 | proposition | Existence of a relaxed minimizer. | `Papers/GomesRicciardi2026` | paper-specific |
| `upper_bound` | 1868 | equation | Uniform action bound on the smooth minimizing sequence. | `Papers/GomesRicciardi2026` | paper-specific |
| `camundongo` | 1872 | equation | Lower bound on weighted initial and lateral values. | `Papers/GomesRicciardi2026` | paper-specific |
| `pos_est` | 1887 | equation | Positive-part trace bounds from the one-sided HJ estimate. | `Papers/GomesRicciardi2026` | paper-specific |
| `boundary` | 1898 | equation | L1 boundary control using positive m0 and j. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:infconv` | 1957 | equation | Minimizing-sequence action convergence. | `Papers/GomesRicciardi2026` | paper-specific |
| `limsup` | 1974 | equation | Lower semicontinuity of the negative initial weighted trace. | `Papers/GomesRicciardi2026` | paper-specific |
| `cor:strong_grad` | 2008 | corollary | Strong recovery, weak initial traces and claimed exact terminal trace. | `Papers/GomesRicciardi2026` | paper-specific |
| `sec7` | 2042 | section | Equivalence between optimizers and weak MFG solutions. | `Papers/GomesRicciardi2026` | paper-specific |
| `teo:ex_mfg` | 2047 | theorem | Given primal and dual minimizers, obtain a weak MFG solution. | `Papers/GomesRicciardi2026` | paper-specific |
| `cost_true` | 2092 | equation | Normalized relaxed source equals the coupling, including vacuum. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:lim_int` | 2104 | equation | Limit equality for the weighted Fenchel pairing. | `Papers/GomesRicciardi2026` | paper-specific |
| `eq:lim_zero` | 2108 | equation | Nonnegative weighted Fenchel defects have vanishing integral. | `Papers/GomesRicciardi2026` | paper-specific |
| `drift_true` | 2133 | equation | Optimal flux equals −m Hp(x,∇u), including vacuum. | `Papers/GomesRicciardi2026` | paper-specific |
| `reverse` | 2164 | proposition | A weak MFG solution yields both variational minimizers. | `Papers/GomesRicciardi2026` | paper-specific |
| `sec8` | 2227 | section | Localized energy and partial uniqueness. | `Papers/GomesRicciardi2026` | paper-specific |
| `lem81` | 2232 | lemma | Time-localized energy equality for almost every slice. | `MFG/Potential` | new-general |
| `gen_dual_eq` | 2234 | equation | Energy equality on [0,t] with the density-value pairing. | `MFG/Potential` | new-general |
| `leq` | 2261 | equation | First half of the localized energy equality. | `Papers/GomesRicciardi2026` | paper-specific |
| `uniq_var3` | 2276 | theorem | Relaxed source uniqueness and value uniqueness off vacuum; source scope needs review. | `Papers/GomesRicciardi2026` | paper-specific |
| `equality` | 2285 | equation | Equal initial-plus-lateral value for common-source minimizers. | `Papers/GomesRicciardi2026` | paper-specific |
| `prima` | 2289 | equation | Localized energy identity for the first ordered minimizer. | `Papers/GomesRicciardi2026` | paper-specific |
| `seconda` | 2293 | equation | Localized energy identity for the second ordered minimizer. | `Papers/GomesRicciardi2026` | paper-specific |
| `sec9` | 2336 | section | Rectangular-domain alternative. | `Papers/GomesRicciardi2026` | paper-specific |
| `hprect` | 2339 | assumption | Rectangular geometry and coordinatewise even Hamiltonian. | `Papers/GomesRicciardi2026` | paper-specific |
| `item10` | 2342 | assumption item | Product of nondegenerate bounded open intervals. | `Papers/GomesRicciardi2026` | paper-specific |
| `item11` | 2343 | assumption item | Hamiltonian invariant under each momentum-coordinate sign flip. | `Papers/GomesRicciardi2026` | paper-specific |
| `ultimoremark` | 2353 | remark | Replace only smooth/radial geometry, retaining the other exponent assumptions. | `Papers/GomesRicciardi2026` | paper-specific |
| `lem:regularization2` | 2357 | lemma | Rectangular HJ recovery using coordinate reflections. | `Papers/GomesRicciardi2026` | paper-specific |
| `thm:mainalt` | 2410 | theorem | Rectangular-domain existence and partial uniqueness under replacement hypotheses. | `Papers/GomesRicciardi2026` | paper-specific |

## Standing, unlabelled, infrastructure and external nodes

The citation rows inventory all active citation keys. Only `Ekeland`, `Card1order`, `Sohr`,
`delfour` and `Simon` are proof-boundary inputs in this graph. `Graber` is credited as an
inspiration for uniqueness at 2275; the actual maximum/energy proof is expanded locally.

| Node | Source location / evidence | Kind | Statement or role | Chapter | Disposition |
|---|---|---|---|---|---|
| `standing:domain` | 376–379,535–543 | standing | Bounded Lipschitz Ω, T>0, cylinder volume and surface-time measure. | `AnalysisBase/Domains` | new-general |
| `standing:data` | 379,607–619 | standing | Finite boundary/initial integrals and boundary values of coefficients; clarify closure conventions. | `MFG/Potential` | new-general |
| `standing:exponents` | 539–540,605 | standing | q,r>1, conjugate exponents and β>1. | `AnalysisBase/Lp` | mathlib (M.lp) |
| `standing:normalization` | 645–660 | standing | Common additive shift of H and f makes both nonnegative. | `MFG/Potential` | new-general |
| `u:signed-distance` | 666–691 | definition/result | Signed distance, tubular projection and regularity in the C2 case. | `AnalysisBase/Domains` | new-general |
| `u:perspective` | 499–506 | definition | Extended perspective at m=0 excludes nonzero vacuum flux. | `AnalysisBase/Convex` | new-general |
| `u:conjugacy` | 546–566 | result | Fenchel–Young, biconjugation and equality with appropriate domains. | `AnalysisBase/Convex` | new-general |
| `u:Hstar` | 631–638 | result | Full-space coercive H has finite differentiable strictly convex conjugate. | `AnalysisBase/Convex` | new-general |
| `u:Fstar` | 631–660 | result | Coupling conjugate is continuous, monotone, flat below threshold and strictly increasing above it. | `AnalysisBase/Convex` | new-general |
| `u:radial-monotonicity` | 734–738 | result | Positive radial derivative beyond an enlarged threshold. | `AnalysisBase/Convex` | new-general |
| `u:classical-weak` | 819–832 | result | Classical solutions satisfy the five weak-solution requirements. | `MFG/Weak` | new-general |
| `u:mass-balance` | 906–909,1000–1064 | result | Total mass at time t equals initial mass plus cumulative inflow. | `PDEBase/FokkerPlanck` | new-general |
| `u:FR-setup` | 1132–1184 | proof step | Banach spaces, closed terminal constraint, bounded derivative map and continuous qualification witness. | `AnalysisBase/Convex` | new-general |
| `u:affine-conjugate` | 1211–1254 | proof step | Conjugate of boundary functional plus affine terminal indicator encodes the weak equation. | `AnalysisBase/Convex` | new-general |
| `u:integral-conjugate` | 1255–1260 | proof step | Conjugate of Gcal is the perspective integral on absolutely continuous measures only. | `AnalysisBase/Convex` | new-general |
| `u:finite-action` | 1119–1120,1183–1186 | proof step | Dual optimizer has finite action; properness and a lower bound must justify attainment. | `MFG/Potential` | new-general |
| `u:combined-strictness` | 1275–1286 | result | F plus convex perspective is strictly convex on finite-action pairs. | `AnalysisBase/Convex` | new-general |
| `u:smooth-extension` | 1352–1414 | proof step | C2 reflection, time shift and terminal gluing preserve BV and gradient integrability. | `AnalysisBase/Domains` | new-general |
| `u:curvature` | 1511–1526 | proof step | Reflection contracts tangential gradients in a sufficiently small convex collar. | `AnalysisBase/Domains` | new-general |
| `u:convolution-error` | 1601–1617 | proof step | Spatial-Hamiltonian error tends to zero by θ(N+1)<rϛ. | `PDEBase/HamiltonJacobi` | new-general |
| `u:terminal-patch` | 1624–1667 | proof step | Restore exact terminal values with an O(1) source correction on a shrinking strip. | `PDEBase/HamiltonJacobi` | new-general |
| `u:path-estimate` | 1692–1726 | proof step | Average admissible tent paths to obtain the stated one-sided Hölder exponent. | `PDEBase/HamiltonJacobi` | new-general |
| `u:recovery-action` | 1737–1793 | proof step | Recovery controls the action using source, initial and lateral convergence. | `MFG/Potential` | new-general |
| `u:uniform-bounds` | 1902–1934 | proof step | Uniform Lq-prime source, Lr gradient and W1,1 value bounds. | `MFG/Potential` | new-general |
| `u:compact-limit` | 1935–1953 | proof step | Strong L1 BV limit, weak Lp limits and distributional HJ stability. | `AnalysisBase/BoundedVariation` | new-general |
| `u:lateral-weak` | 1979–1993 | proof step | Weak Bochner-Sobolev convergence controls the lateral cost. | `AnalysisBase/Sobolev` | new-general |
| `u:initial-lsc-estimate` | 1965–1977,2021–2026 | result | Initial-cost lower semicontinuity for an L1-convergent HJ sequence with uniformly bounded sources. | `AnalysisBase/BoundedVariation` | new-general |
| `u:initial-weak` | 2021–2026 | proof step | Apply the two weighted initial-trace estimates to the explicit recovery sequence. | `AnalysisBase/BoundedVariation` | new-general |
| `u:terminal-trace` | 2028–2036 | proof step | Claimed recovery of exact terminal trace; boundary concentration unresolved. | `AnalysisBase/BoundedVariation` | new-general |
| `u:fenchel-cost` | 2053–2089 | proof step | Zero duality gap forces the coupling Fenchel equality; normalize source on vacuum. | `MFG/Potential` | new-general |
| `u:HJ-contact` | 2141–2159 | proof step | Measure decomposition and minimality give HJ equality where m>0. | `MFG/Weak` | new-general |
| `u:weighted-gradient` | 2132–2136 | proof step | Flux identity and conjugate coercivity imply weighted gradient integrability. | `MFG/Weak` | new-general |
| `u:localized-compactness` | 2250–2260 | proof step | Simon/Rellich compactness gives a.e.-time Lq-prime convergence. | `AnalysisBase/TimeSpaces` | new-general |
| `u:ordered-uniqueness` | 2284–2307 | proof step | Ordered minimizers coincide on positive density using boundary positivity and localized energy. | `MFG/Uniqueness` | new-general |
| `u:max-subsolution` | 2310–2325 | proof step | Maximum is an admissible minimizing subsolution with a common source. | `PDEBase/HamiltonJacobi` | new-general |
| `u:rect-extension` | 2366–2405 | proof step | 3^N reflection cells, absolute Jacobian determinant one and momentum sign invariance. | `AnalysisBase/Domains` | new-general |
| `u:rect-hypotheses` | 2354,2359,2412 | standing | hp2 with only item5/item6 replaced by item10/item11. | `AnalysisBase/Domains` | new-general |
| `u:rect-transfer` | 2002,2354,2419–2420 | proof step | Instantiate the remaining proof on the rectangle with retained exponent hypotheses. | `MFG/Potential` | new-general |
| `u:bounded-perturbation` | 2349–2351 | remark | Claimed bounded non-even perturbation extension, omitted from the paper. | `Papers/GomesRicciardi2026` | paper-specific |
| `P.lp` | project source | code | Native scalar Lp duality/reflexivity and finite-measure weak subsequences. | `AnalysisBase/Lp` | project |
| `P.reflexive` | project source | code | Finite products, closed subspaces and abstract weak subsequences. | `AnalysisBase/FunctionalAnalysis` | project |
| `P.subgradient` | project source | code | Continuous selected subgradient implies differentiability and C1 regularity. | `AnalysisBase/Convex` | project |
| `P.torus` | project source | code | Periodic weak derivatives, smoothing and Sobolev results; comparison only. | `AnalysisBase/Domains` | project |
| `M.lp` | Mathlib source | code | Native Lp, Hölder, finite-measure inclusions, Fatou and Vitali ingredients. | `AnalysisBase/Lp` | mathlib |
| `M.convex` | Mathlib source | code | Convex tangent inequalities, Jensen, separation and real affine envelopes. | `AnalysisBase/Convex` | mathlib |
| `M.measure` | Mathlib source | code | Signed/vector measures and Lebesgue decomposition ingredients. | `AnalysisBase/GeometricMeasure` | mathlib |
| `M.RMK` | Mathlib source | code | Positive Riesz representation ingredients, not the complete signed-vector dual identification. | `AnalysisBase/FunctionalAnalysis` | mathlib |
| `M.weakdual` | Mathlib source | code | Weak-dual compact closed balls and Banach–Alaoglu ingredients. | `AnalysisBase/FunctionalAnalysis` | mathlib |
| `M.mollifier` | Mathlib source | code | Bump kernels, convolution and compactly supported smooth Lp approximation. | `AnalysisBase/Lp` | mathlib |
| `M.geometry` | Mathlib source | code | Hausdorff measure, change of variables and box divergence ingredients. | `AnalysisBase/GeometricMeasure` | mathlib |
| `gap:data-spaces` | 379,607,1142–1197 | SOURCE_GAP | Specify C(Qbar), C1(Qbar), norms, finite m0 and surface measures; continuity on open Ω alone is insufficient. | `AnalysisBase/Domains` | new-general |
| `gap:conjugate-domains` | 546–595,631–660 | SOURCE_GAP | Precise extended-real conjugacy, attainment, inverse gradients and boundary subgradients. | `AnalysisBase/Convex` | new-general |
| `gap:first-variation` | 866–889 | SOURCE_GAP | Differentiate the integral, obtain continuous density and extend test identities. | `MFG/Potential` | new-general |
| `gap:normal-trace` | 980–995 | SOURCE_GAP | Normal traces for divergence-free Lθ fields on Lipschitz cylinders. | `PDEBase/FokkerPlanck` | new-general |
| `gap:slice-tests` | 986–1005,1045–1064 | SOURCE_GAP | Extend time-slice pairings from C1 to W1∞ and identify a.e. slices. | `PDEBase/FokkerPlanck` | new-general |
| `gap:FR` | 1183–1188 | SOURCE_GAP | Fenchel–Rockafellar dual equality and attainment under the stated qualification. | `AnalysisBase/Convex` | new-general |
| `gap:RMK` | 1196–1211 | SOURCE_GAP | Identify the full dual of continuous scalar/vector functions with signed Radon measures. | `AnalysisBase/FunctionalAnalysis` | new-general |
| `gap:affine-tests` | 1219–1254 | SOURCE_GAP | Affine conjugate calculation across smooth tests and L1 distributional solutions. | `PDEBase/FokkerPlanck` | new-general |
| `gap:integral-conjugate` | 1255–1262 | SOURCE_GAP | Interchange conjugation and integration and rule out singular dual measures. | `AnalysisBase/Convex` | new-general |
| `gap:properness` | 1119–1120,1183–1186,1262 | SOURCE_GAP | Finite primal lower bound or finite-action dual feasibility for the attained minimum. | `MFG/Potential` | new-general |
| `gap:perspective` | 499–506,1275–1286 | SOURCE_GAP | Convex perspective, vacuum convention and strictness of its sum with F. | `AnalysisBase/Convex` | new-general |
| `gap:BV` | 780–818,1301–1313 | SOURCE_GAP | Multidimensional BV with vector distributional derivative, ac gradient and traces. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:BV-trace` | 1313,1773–1779,1974–1977 | SOURCE_GAP | BV time traces, one-sided averaged traces and Green formula. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:localization` | 1324–1328,1443–1458 | SOURCE_GAP | Localize time-distribution inequalities to closed spatial sets. | `PDEBase/HamiltonJacobi` | new-general |
| `gap:tubular` | 681–691,1363–1367,1517 | SOURCE_GAP | Uniform C2 collar, signed-distance concavity and reflection geometry. | `AnalysisBase/Domains` | new-general |
| `gap:BV-reflection` | 1393–1395,1443–1458,2387–2388 | SOURCE_GAP | BV/Sobolev pullback, trace-compatible gluing and change of variables. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:radial-threshold` | 1475–1505 | SOURCE_GAP | Control both original and reflected momenta before invoking radial formulas. | `AnalysisBase/Domains` | new-general |
| `gap:extension-modulus` | 1601–1614,2384,2405 | SOURCE_GAP | Preserve the spatial Hamiltonian modulus across reflected interfaces. | `PDEBase/HamiltonJacobi` | new-general |
| `gap:mollification` | 1576–1622,1640 | SOURCE_GAP | Convolution of measure inequalities and convergence for ε-dependent extensions. | `AnalysisBase/Lp` | new-general |
| `gap:terminal-patch` | 1624–1667 | SOURCE_GAP | Smooth source majorant for the terminal correction and shrinking-strip convergence. | `PDEBase/HamiltonJacobi` | new-general |
| `gap:holder` | 1689–1726 | SOURCE_GAP | Tent-path estimate extends from smooth subsolutions to BV traces. | `PDEBase/HamiltonJacobi` | new-general |
| `gap:boundary-holder` | 1765–1774,1886–1890,1965–1977 | SOURCE_GAP | Apply the interior one-sided estimate uniformly up to the lateral boundary. | `PDEBase/HamiltonJacobi` | new-general |
| `gap:integral-continuity` | 1758–1763,2320–2323 | SOURCE_GAP | Strong Lp convergence yields convergence of polynomial-growth nonlinear integrals. | `AnalysisBase/Lp` | new-general |
| `gap:sobolev-trace` | 1776–1783,1986–1993 | SOURCE_GAP | Bounded trace operator on Lipschitz Ω and its Bochner-in-time extension. | `AnalysisBase/Sobolev` | new-general |
| `gap:dual-inequality-scope` | 1801–1817,1831–1834 | SOURCE_GAP | Justify finite-energy hypotheses for the general dual inequality. | `MFG/Potential` | new-general |
| `gap:BV-compactness` | 1935–1942 | SOURCE_GAP | BV compactness plus identification of separately extracted weak Lp gradients. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:convex-lsc` | 1948–1962 | SOURCE_GAP | Weighted convex integral weak lower semicontinuity. | `AnalysisBase/Convex` | new-general |
| `gap:bochner-sobolev` | 1980–1993 | SOURCE_GAP | Cylinder Sobolev embedding and reflexivity of Ls(time;W1,s(Ω)). | `AnalysisBase/Sobolev` | new-general |
| `gap:terminal-trace` | 2028–2036 | SOURCE_GAP | Rule out derivative mass escaping to the terminal face. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:fenchel-defect` | 2103–2126 | SOURCE_GAP | Zero duality gap forces vanishing weighted Fenchel defects. | `MFG/Potential` | new-general |
| `gap:gradient-growth` | 819–825,2136,2169 | SOURCE_GAP | Derivative and Legendre growth estimates from convex r-growth. | `AnalysisBase/Convex` | new-general |
| `gap:measure-order` | 2141–2159 | SOURCE_GAP | Lebesgue decomposition respects the HJ measure inequality. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:Simon` | 2250–2258 | SOURCE_GAP | Time-space compactness with L1 time derivative and Rellich spatial embedding. | `AnalysisBase/TimeSpaces` | new-general |
| `gap:slice-product` | 2254–2260 | SOURCE_GAP | A.e.-time strong Lq-prime subsequence and identification of m(t) with Lq slices. | `AnalysisBase/TimeSpaces` | new-general |
| `gap:common-source` | 2277–2285 | SOURCE_GAP | Clarify normalization and the scope of equality of relaxed sources on vacuum. | `MFG/Potential` | new-general |
| `gap:maximum` | 2314–2325 | SOURCE_GAP | BV/Sobolev maximum, trace order and common-source regularization. | `AnalysisBase/BoundedVariation` | new-general |
| `gap:rectangular` | 2366–2405 | SOURCE_GAP | Reflection-cell extension across faces/corners with compatible traces. | `AnalysisBase/Domains` | new-general |
| `gap:rect-transfer` | 2002,2354,2419–2420 | SOURCE_GAP | Reinstantiate every geometry-dependent proof using rectangular extension. | `MFG/Potential` | new-general |
| `gap:bounded-perturbation` | 2349–2351 | SOURCE_GAP | Bounded non-even perturbation extension is asserted without details. | `PDEBase/HamiltonJacobi` | new-general |
| `C.BCR` | 754 | citation | External reference by source key BCR; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.CAPUANI2022180` | 356 | citation | External reference by source key CAPUANI2022180; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.CCR` | 754 | citation | External reference by source key CCR; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.CDF` | 754 | citation | External reference by source key CDF; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.CaCaCa2018` | 356 | citation | External reference by source key CaCaCa2018; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.CampiFischer` | 356 | citation | External reference by source key CampiFischer; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.Card1order` | 366, 395, 508, 723, 723, 750, 829, 1103, 1129, 1255, 1361, 1690, 1705 | citation | External reference by source key Card1order; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.EGom3` | 508 | citation | External reference by source key EGom3; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.Ekeland` | 531, 1158, 1167, 1184 | citation | External reference by source key Ekeland; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.Graber` | 508, 2275 | citation | External reference by source key Graber; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.MR2354987` | 508 | citation | External reference by source key MR2354987; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.MR2883292` | 508 | citation | External reference by source key MR2883292; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.MR3691806` | 626 | citation | External reference by source key MR3691806; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.MR4045803` | 362, 754 | citation | External reference by source key MR4045803; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.Simon` | 2252 | citation | External reference by source key Simon; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.Sohr` | 980 | citation | External reference by source key Sohr; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.Tono2019` | 508, 829 | citation | External reference by source key Tono2019; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.alharbi2023first` | 366 | citation | External reference by source key alharbi2023first; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.bakaryanEstimatesPlanningProblem2021` | 371 | citation | External reference by source key bakaryanEstimatesPlanningProblem2021; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.cannarsa2020weak` | 356 | citation | External reference by source key cannarsa2020weak; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.capuaniRandomLiftSet2023` | 356 | citation | External reference by source key capuaniRandomLiftSet2023; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.cardaliaguetFreeBoundaryRegularity2024` | 371 | citation | External reference by source key cardaliaguetFreeBoundaryRegularity2024; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.cardaliaguetIntroductionMeanField2020` | 371 | citation | External reference by source key cardaliaguetIntroductionMeanField2020; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.cardaliaguetMeanFieldGames2014` | 366, 508, 723, 723, 750, 829 | citation | External reference by source key cardaliaguetMeanFieldGames2014; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.cgbt` | 829 | citation | External reference by source key cgbt; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.cirant` | 359 | citation | External reference by source key cirant; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.delfour` | 662, 719, 1517 | citation | External reference by source key delfour; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.dipersioMasterEquationBounded2023` | 362 | citation | External reference by source key dipersioMasterEquationBounded2023; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.festaForwardForwardMeanField2024` | 359 | citation | External reference by source key festaForwardForwardMeanField2024; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.gomes2018displacement` | 371 | citation | External reference by source key gomes2018displacement; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.gomes2020large` | 508 | citation | External reference by source key gomes2020large; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.gomesTimeDependentMeanFieldGames2015` | 359, 624 | citation | External reference by source key gomesTimeDependentMeanFieldGames2015; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.gomesTimedependentMeanfieldGames2016a` | 359, 624 | citation | External reference by source key gomesTimedependentMeanfieldGames2016a; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.huangLargePopulationStochastic2006` | 350 | citation | External reference by source key huangLargePopulationStochastic2006; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.lasryMeanFieldGames2007` | 350 | citation | External reference by source key lasryMeanFieldGames2007; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.ll1` | 350 | citation | External reference by source key ll1; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.ll2` | 350 | citation | External reference by source key ll2; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.moll` | 356 | citation | External reference by source key moll; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.munozClassicalWeakSolutions2022` | 371, 371 | citation | External reference by source key munozClassicalWeakSolutions2022; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.porretta2` | 359 | citation | External reference by source key porretta2; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.porrettaErgodicProblemsSecondorder2024` | 356 | citation | External reference by source key porrettaErgodicProblemsSecondorder2024; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.porrettaRegularizingEffectsEntropy2023` | 369 | citation | External reference by source key porrettaRegularizingEffectsEntropy2023; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.ricciardi2022master` | 362 | citation | External reference by source key ricciardi2022master; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `C.ricciardiConvergenceProblemMean2023` | 362 | citation | External reference by source key ricciardiConvergenceProblemMean2023; no bibliography supplied. | `Papers/GomesRicciardi2026` | paper-specific (external reference) |
| `gap:conjugate-growth` | 629–640 | SOURCE_GAP | Power-growth conjugate bounds, parameter continuity and optimizer regularity. | `AnalysisBase/Convex` | new-general |

## Code evidence and limits of the dispositions

Use native `MeasureTheory.Lp`/`MemLp` on the cylinder product measure, spatial restricted
volume, and the separately defined surface-time measure. No `MemLpOn`/`MemLpPer` wrapper is
needed. These are source inspections, not new elaboration or fidelity certificates.

| Evidence | Confirmed location and scope |
|---|---|
| `P.lp` | `lean/AnalysisBase/Lp/Duality.lean:100`, `DualityL1.lean:82`, `DualitySigmaFinite.lean:331`: `exists_representer_of_finiteMeasure`, `exists_representer_l1_of_finiteMeasure`, `exists_representer_of_sigmaFinite`. `Reflexive.lean:42,66,79`: `reflexive_lp`, `separableSpace_dual_lp`, `exists_subseq_weakly_tendsto_lp`. These are scalar native Lp results; finite-measure weak subsequences need measure separability, and vector fluxes need finite-coordinate assembly. |
| `P.reflexive` | `lean/AnalysisBase/FunctionalAnalysis/Reflexive.lean:32,78,123,161`: `reflexive_prod`, `reflexive_pi`, `reflexive_of_isClosed`, `exists_subseq_weakly_tendsto`. They support a closed weak-gradient graph but do not construct bounded-domain Sobolev spaces or prove arbitrary Banach-valued Bochner reflexivity. |
| `P.subgradient` | `lean/AnalysisBase/Convex/Subgradient.lean:32,64`: `AnalysisBase.Convex.hasFDerivAt_of_continuous_subgradient`, `contDiff_of_continuous_subgradient`. They assume a continuous supporting-functional field; they do not construct conjugates, optimizers, Fenchel equality or FR duality. Comparison-only in the graph. |
| Further Lp reuse | `Holder.lean:25` has `eLpNorm_smul_le_mul_eLpNorm_on`; `MinkowskiIntegral.lean:73` has `lintegral_Lp_lintegral_le`; `Lyapunov.lean:29` has `eLpNorm_lyapunov`; `Young.lean:261,353` has `young_convolution`, `young_convolution_euclidean`; `KolmogorovRiesz.lean:555` has `totallyBounded_iff_kolmogorov_riesz`. Domain extension and translation estimates are still needed to deduce BV/domain compactness. |
| `P.torus` | `lean/AnalysisBase/Domains/TorusModel.lean`, `TorusWeakDerivative.lean`, `TorusSmoothing.lean`; `lean/AnalysisBase/Sobolev/Torus.lean` contains `Torus.W1p`, `weakGradientGraph_closed`, reflexivity and weak-limit machinery. `TorusDensity.lean`, `TorusPoincare.lean`, `TorusLattice.lean` add density, Poincaré and lattice calculus. These are periodic, with cancelling faces; they supply architecture to adapt, not nonperiodic trace or flux theorems. Comparison-only in the graph. |
| `M.lp` | Mathlib `MeasureTheory/Function/LpSeminorm/CompareExp.lean`: `MemLp.mul`, `MemLp.mono_exponent`; `MeasureTheory/Function/UniformIntegrable.lean` supplies Vitali ingredients; `MeasureTheory/Integral/DominatedConvergence.lean` and `Integral/Lebesgue/Add.lean` supply dominated convergence/Fatou. Common a.e. subsequences and weighted integrability still need the stated hypotheses. |
| `M.convex` | Mathlib `Analysis/Normed/Module/HahnBanach.lean:43`: `exists_extension_norm_eq`; `Analysis/LocallyConvex/Separation.lean`: `geometric_hahn_banach_closed_point`, `geometric_hahn_banach_of_nonempty_interior`; `Analysis/Convex/Approximation.lean:109,176,237,259`: `ConvexOn.sSup_affine_eq`, `univ_sSup_affine_eq` and real variants. These real-valued affine-envelope theorems are ingredients, not full extended-real biconjugation. `Analysis/Convex/Integral.lean:196` has `ConvexOn.map_integral_le`, requiring a normalized probability measure and integrability. The support inequality uses the one-dimensional `ConvexOn.le_slope_of_hasDerivAt` / `slope_le_of_hasDerivAt` (`Analysis/Convex/Deriv.lean:596,656`) plus a multivariate segment/chain-rule adapter. |
| `M.RMK` | Mathlib `MeasureTheory/Integral/RieszMarkovKakutani/Real.lean:66,346`: `RealRMK.rieszMeasure`, `RealRMK.integral_rieszMeasure`, for positive functionals on compactly supported continuous functions. Signed/vector dual representation is additional work. |
| `M.weakdual` | Mathlib `Analysis/Normed/Module/WeakDual.lean:270,370`: `WeakDual.isCompact_closedBall`, `WeakDual.isSeqCompact_closedBall`; sequential compactness needs a separable predual. `MeasureTheory/Measure/Prokhorov.lean:70` supplies `isCompact_setOfPred_finiteMeasure_le_of_compactSpace` for positive finite measures. Signed derivative identification is not automatic. |
| `M.measure` | Mathlib `MeasureTheory/VectorMeasure/Decomposition/Lebesgue.lean:119,156,187`: `SignedMeasure.singularPart`, `rnDeriv`, `singularPart_add_withDensity_rnDeriv_eq`. Needed for ac/singular HJ derivatives, after proving that the distributional derivative is a measure. |
| `M.mollifier` | Mathlib bump functions, convolution and `MeasureTheory.Lp.dense_hasCompactSupport_contDiff` (`Analysis/Normed/Lp/SmoothApprox.lean:102`) provide Euclidean kernels and smooth density. They do not enforce Neumann-compatible extensions or terminal trace recovery. |
| `M.geometry` | Mathlib Hausdorff-measure and change-of-variables infrastructure; `MeasureTheory/Integral/DivergenceTheorem.lean:267`: `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`, a classical box theorem, not a rough normal-trace theorem. |
| Smooth Sobolev ingredients | Mathlib `Analysis/FunctionalSpaces/SobolevInequality.lean:440,715`: `eLpNorm_le_eLpNorm_fderiv_one`, `eLpNorm_le_eLpNorm_fderiv` for smooth compactly supported Euclidean functions. Extension, density and bounded-domain/nonzero-boundary versions remain missing. |

Local full-tree searches found no Fenchel, convexConjugate, Rockafellar or Moreau package
implementing the required extended-real chain. This is search evidence, not a proof of absence.
Mathlib's `Analysis/BoundedVariation.lean` and `Topology/EMetricSpace/BoundedVariation.lean`
concern ordered-domain variation; `MeasureTheory/VectorMeasure/BoundedVariation.lean` concerns
variation of vector measures. None supplies multidimensional distributional BV on this cylinder.
`Analysis/Distribution/Sobolev.lean` supplies whole-space Fourier/Bessel Sobolev spaces, which
are not bounded-domain weak-gradient spaces with traces.

`docs/LP_INVENTORY.md`, `docs/TORUS_MODEL.md`, `docs/TORUS_SOBOLEV.md` and the current Lean files
supply reusable analysis architecture. The Gomes–Üçer graph already identifies BV compactness,
measure decomposition, convex-integral lsc, cylinder traces and maximum rules as missing general
work. Its torus-specific convolution and covering machinery does not solve the present boundary
problem. The earlier `TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md` has stale coverage
remarks: `BoundedVariation` is now a chapter, and periodic Sobolev code now exists. No PDE/MFG
existence theorem or bounded-domain trace package was found in this checkout.

## Main-theorem closures and routes

The exact transitive memberships are listed below; this section explains their mathematical
meaning. Each closure includes its target and stops at the named code/external-toolkit boundaries.
It describes requirements of the source proof, not a certificate that every requirement is true.

| Code / target | Closure and route |
|---|---|
| D — `duality` | Basic data and conjugates → qualified FR on the closed-cylinder continuous spaces → signed/vector measure duality → affine constraint conjugate and integral perspective conjugate excluding singular measures → attained finite dual value. Add Young/Hölder finite-action estimates and strictness of the combined action for uniqueness. No multidimensional BV recovery is needed. Rough transport time slices are not needed for the original action `def:M`; they become necessary for its terminal-pairing representation. |
| R — `thm:duality` | D's equality/attainment portion, plus BV/HJ admissibility → smooth convex-domain reflection and terminal gluing → measure convolution/Jensen and spatial error control → exact-terminal recovery → source-integral convergence, initial one-sided trace recovery and lateral Sobolev trace convergence. The flux uniqueness branch of D is not needed to prove equality of values. |
| E — `pro:ex_relax` | R supplies smooth minimizing sequences. Positive m0 and j plus the one-sided HJ estimate yield boundary bounds, then source/gradient/time-variation bounds. BV/Lp compactness and convex integral lsc give admissibility. One-sided initial trace lsc and weak lateral trace continuity make the limit minimizing. |
| S — `teo:ex_mfg` | Conditional on two given minimizers. R, the terminal action representation and the finite-energy dual inequality squeeze the coupling Fenchel defect to zero. Strong recovery makes the Hamiltonian Fenchel defect vanish. Conjugacy identifies the flux; measure decomposition and source lowering give HJ contact on positive density. Exact terminal trace uses the unresolved `gap:terminal-trace`. The stated hp4 is retained although its use is not apparent in this proof. |
| V — `reverse` | Conditional on a given weak solution. Growth gives finite action and an admissible source/flux; subgradient support, transport Green identities, the energy requirement and the dual inequality prove the two minimizing properties. Does not assume that some MFG solution has already been constructed. |
| U — `uniq_var3` | D supplies the common optimal density/flux; S gives common active-region source. Localized energy uses V, strong recovery, Rellich/Simon compactness and hp4 to pair time slices. Ordered minimizers agree by positivity of boundary data. A BV/Sobolev maximum with a common recovery source removes the ordering. Vacuum source normalization remains an author-review issue. |
| M — `thm:main` | D + E supply both optimizers; S converts them to a solution. V converts arbitrary solutions back to optimizers, D gives density uniqueness, and U gives value uniqueness on positive density. The existence closure must include D and E: S alone only assumes minimizers. |
| B — `thm:mainalt` | Same proof after replacing only item5/item6 by item10/item11, via `lem:regularization2`. Keep hp, hp3, hp4, item6.5 and item7. The rectangle uses coordinate reflections with absolute Jacobian determinant one and evenness in each momentum coordinate, while retaining the Lipschitz trace/compactness toolkit. No C2 collar, radiality, signed-distance Hessian or smooth-domain main theorem is in this closure. |

`cor:strong_grad` is conditional on a minimizer. Its use of estimates from the existence proof
is represented by those estimates, without an edge from `pro:ex_relax` that would introduce
an unnecessary existence premise. Similarly, equations in the solution definition are not
proved by circularly feeding the existence theorem into its own contract.

## Order of work for reusable infrastructure

1. **Coordinate with CONVEX-PLAN.** The task packet calls for Hahn–Banach/separation, interior
   subgradients, extended-real conjugates, Fenchel–Young, Fenchel–Moreau, Fenchel equality and
   Fenchel–Rockafellar with qualification, then sum rule/distance formula. No completed
   `docs/CONVEX_DUALITY_PLAN.md` is present in this checkout. Reuse that generic chain; agree on
   proper extended-value and vacuum conventions before drafting paper contracts.
2. **Complete the variational toolkit beyond abstract FR.** Power-growth conjugates,
   affine-indicator conjugates, perspectives and their equality cases; signed/vector C(K) duality;
   conjugation of integral functionals with singular-measure exclusion; weak convex-integral
   lsc. These belong to Convex, FunctionalAnalysis and GeometricMeasure. Section 4 is the first
   useful deliverable and can be developed before BV relaxation. A generic FR theorem alone
   does not discharge the integral conjugate calculation at 1255–1260.
3. **Establish the nonperiodic domain interface.** Restricted volume, surface measure, normal
   orientation, Lipschitz cylinders and rectangles, finite boundary measure and classical Green
   identities. Develop rectangular folding separately from smooth convex tubular geometry.
   Boxes are a simpler first extension target; they do not eliminate boundary traces.
4. **Build bounded-domain Sobolev analysis.** Native Lp weak-gradient graph, completeness,
   reflexivity, density/extension, bounded traces, Sobolev/Rellich embeddings, and Bochner-in-time
   trace continuity. Reuse the project's closed-subspace and finite-product proofs. Maintain
   the spatial vs time derivative distinction used in the compactness estimates.
5. **Build distributional BV.** Derivative measures and ac/singular decomposition; cylinder
   compactness; endpoint/lateral traces and Green formula; one-sided averaged traces; weak
   pullback, gluing and lattice calculus. Share these results with the Gomes–Üçer work. Resolve
   the terminal-concentration question before freezing an exact-terminal recovery contract.
6. **Add transport and HJ boundary adapters.** Normal traces for Lθ divergence-free fluxes,
   time-slice identities and mass balance; reflected HJ extension, convolution with derivative
   measures, terminal repair, averaged-path estimates and a fixed-width collar estimate.
7. **Prove variational relaxation and attainment.** Strong source/gradient recovery and boundary
   cost limits, then direct-method compactness/lsc. Package the finite-action dual inequality
   with precise hypotheses before using it to turn zero duality gap into MFG contact/flux identities.
8. **Add localized-energy uniqueness.** Rellich plus Simon time compactness, common time slices,
   maximum subsolutions with a common source, and order-preserving traces. Assemble the smooth
   and rectangular main results only after the author-review points affecting their contracts
   have been resolved. The global source-uniqueness statement can be separated from the value
   uniqueness actually needed by the main theorem.

## What the Neumann boundary adds

The density is not normalized or conserved: its mass increases by the prescribed inflow.
The sign convention is `w=−m Hp` and `w·ν=−j`, so the weak equation has **plus** the initial
and lateral input integrals. A spatially constant test yields initial mass plus cumulative
influx, rather than the torus's constant-mass identity.

The action contains a real lateral boundary cost. Strong bulk L1 convergence does not control
this cost. Recovery uses strong spatial W1,1 traces; the existence limit uses weak continuity
of a trace functional on an Ls-in-time Sobolev space. The initial boundary uses a different,
one-sided temporal estimate. Positive lower bounds for m0 and j convert the weighted costs
into unweighted boundary bounds. There is no justification for dropping these hypotheses
merely because the periodic problem has no corresponding boundary term.

Rough fluxes do not have classical pointwise normals. Their inflow condition is encoded in
the weak identity and recovered by a normal-trace theorem. Density time slices are initially
distributions; notation as an integral against m(t,dx) does not establish that every desired
BV or Lipschitz test can be paired with them. The localized uniqueness proof additionally
needs a.e.-time Lq slices compatible with this representative.

Spatial periodic smoothing cannot be applied unchanged. Smooth convex domains use a signed-distance
reflection and large-momentum radial H; rectangles use coordinate sign changes and even H.
Both routes need weak chain rules, interface gluing and preservation of the spatial-Hamiltonian
modulus. Corners are compatible with Lipschitz analysis but not a global C2 normal projection.
The prescribed condition is a flux condition for the population; it is not a separate classical
Neumann derivative condition imposed on u. The source explicitly leaves viscosity characterization
to future work (394–398), so that is not a missing proof of a claimed main theorem.

## SOURCE_GAP review and author observations

The following is the substantive omitted-step register, including standard infrastructure and
cited adaptations. It does not attempt to expand primitive arithmetic or every library lemma.
All entries remain open; no repository approval, refutation or audit record was written.

| SOURCE_GAP | Required clarification or theorem |
|---|---|
| `gap:data-spaces` (379,607,1142–1197) | The FR application needs genuine Banach spaces and bounded boundary functionals. hp3 later supplies bounded m0, but Section 4 only assumes hp. The introductory smooth-data convention may be intended to supply closure regularity; make it explicit. |
| `gap:conjugate-domains` (546–595,631–660) | Separate full-space coercive H from the nonnegative-density primitive. Relative lower semicontinuity need not survive extension by infinity; at m=0 the correct equality is a subgradient condition. |
| `gap:first-variation` (866–889) | Supply parameter-integral differentiation, regularity of the conjugate derivative and the smooth-to-W1∞ test passage. Do not infer HJ equality on vacuum from a flat F*. |
| `gap:normal-trace` (980–995) | The Sohr citation supplies a boundary theorem to verify at the required dimension, exponent and cylinder regularity. Construct fractional boundary spaces W^(1/θ,θ-prime), justify the C1/W1∞ embeddings into them, and build a consistent time-slice representative. |
| `gap:slice-tests` (986–1005,1045–1064) | The displayed distribution is initially defined only on C1, while the corollary pairs W1∞ traces. Specify C1 on the closure, the pairing topology, representative and density argument; a notation m(t,dx) alone does not prove a measure representation. |
| `gap:FR` (1183–1188) | Import/prove the Ekeland III.4.1 version with signs, extended values, properness, finite infimum and continuous linear operator. CONVEX-PLAN owns the generic theorem. |
| `gap:RMK` (1196–1211) | Assemble signed and finite-coordinate representation from positive RMK; specify the compact closure and pairing. Positive representation alone is not the required equivalence. |
| `gap:affine-tests` (1219–1254) | A W1∞ witness is not C1, and a.e. derivatives cannot be paired indiscriminately with singular measures. First compute on smooth tests; after the integral conjugate excludes singular measures, prove the test-space equivalence. |
| `gap:integral-conjugate` (1255–1262) | Prove the pointwise perspective conjugate, measurable selection/localization or an equivalent integral theorem, and the recession/superlinear argument excluding singular mass, including boundary-supported measures. Card1order is cited, but the bounded-domain adaptation is absent. |
| `gap:properness` (1119–1120,1183–1186,1262) | The witness uT proves a finite upper bound, not by itself that the infimum is greater than minus infinity. Supply the exact theorem hypotheses or a finite-action inflow competitor. Membership in M alone does not imply finite action. |
| `gap:perspective` (499–506,1275–1286) | The perspective is homogeneous along rays, not itself strictly convex. Prove strictness of the combined integrand using F when densities differ and L when equal positive densities have different flux. |
| `gap:BV` (780–818,1301–1313) | Use a.e. classes, finite derivative measures, distribution-to-measure order and cylinder traces. One-dimensional variation and vector-measure variation are ingredients, not BV(Q_T). |
| `gap:BV-trace` (1313,1773–1779,1974–1977) | State which endpoint/interior representative is used and prove compatibility with Sobolev spatial traces. BV weak-star convergence alone does not preserve exact terminal values. |
| `gap:localization` (1324–1328,1443–1458) | Construct extensions preserving C1 time regularity and nonnegativity and smooth spatial cutoffs converging weak-star to the indicator, with legitimate integral passage. |
| `gap:tubular` (681–691,1363–1367,1517) | Verify the delfour results, projection, involution, bounded Jacobians and Hessian facts. The preliminary claim for every Ck with k≥1 is broader than the C2 application. |
| `gap:BV-reflection` (1393–1395,1443–1458,2387–2388) | Prove composition on reflection cells, cancellation of spatial interface jumps, sign of the terminal jump and uniform Lp bounds. C1 diffeomorphism change of variables alone does not provide this. |
| `gap:radial-threshold` (1475–1505) | An original momentum above η⁻¹ can be contracted below that threshold. Split using a larger uniform threshold and treat the intermediate bounded annulus separately. |
| `gap:extension-modulus` (1601–1614,2384,2405) | Prove the reflected folding map is Lipschitz and its cross-interface extension obeys the required modulus with uniform constants. For rectangles include faces and corners. |
| `gap:mollification` (1576–1622,1640) | Prove normalized Jensen, derivative-convolution compatibility and strong L1/Lp recovery using uniform extension bounds and shrinking collars; ordinary interior smoothing is not the whole assertion. |
| `gap:terminal-patch` (1624–1667) | The written αε has a step at T−ε despite the C∞ claim. Supply a smooth majorant with the same estimate and vanishing Lq-prime correction. On this strip the convolved source is ω≥0, so the sign estimate is justified by the extension. |
| `gap:holder` (1689–1726) | Card1order Lemma 3.3 is a boundary citation. Prove path integral bounds, a.e. trace representatives and the limiting argument; pointwise statements for BV classes require a specified representative. |
| `gap:boundary-holder` (1765–1774,1886–1890,1965–1977) | Use a fixed-width reflected extension with controlled source norm; applying an interior estimate with a shrinking distance to the boundary would make its constant uncontrolled. This is needed for both recovery and boundary coercivity. |
| `gap:integral-continuity` (1758–1763,2320–2323) | Use uniform integrability/Vitali or a dominating subsequence. Fatou applied to a negative sequence requires an integrable lower bound; a norm bound alone is not a domination argument. |
| `gap:sobolev-trace` (1776–1783,1986–1993) | Needed both for strong L1 lateral convergence and weak continuity of the j-weighted lateral functional. Periodic integration by parts supplies no boundary trace. |
| `gap:dual-inequality-scope` (1801–1817,1831–1834) | Finite kinetic/source expression does not supply the missing F(m) coercivity used to obtain m∈Lq. The application to finite-action optimizers is narrower and supplies Lq; prove that version or justify the broader statement and terminal pairing. |
| `gap:BV-compactness` (1935–1942) | Obtain a common subsequence, strong L1 convergence, derivative-measure convergence and spatial absolute continuity; use compactness on a bounded Lipschitz cylinder. |
| `gap:convex-lsc` (1948–1962) | This is a theorem about integral functionals in weak Lp topology, not merely pointwise continuity of H or F*. State measurability, growth, weights and common lower bounds. |
| `gap:bochner-sobolev` (1980–1993) | Build the bounded-domain weak-derivative space and Banach/closed-graph structure; identify its weak limit with the BV limit. Existing scalar Lp reflexivity is a reusable ingredient. |
| `gap:terminal-trace` (2028–2036) | The displayed weak-star passage tests a function nonzero at the time boundary. Interior measure convergence does not justify it; provide an extra optimality/no-concentration argument or a boundary-aware convergence theorem. |
| `gap:fenchel-defect` (2103–2126) | Write the squeezing argument with weak initial and strong lateral pairings, Hölder for mαn, then a common a.e. subsequence. Equality at the limiting gradient is enough; no quantitative convexity estimate is needed. |
| `gap:gradient-growth` (819–825,2136,2169) | Prove norm(Hp)≲1+norm(p)^(r−1), a lower bound for norm(Hp) at large norm(p), and the weighted Lr/flux integrability implications rather than dividing on vacuum. |
| `gap:measure-order` (2141–2159) | Separate ac and singular parts, obtain a nonpositive negative singular derivative and show the clipped source is in Lq-prime; then use strict increase only above the flat threshold. |
| `gap:Simon` (2250–2258) | Verify Simon Corollary 4/Theorem 5 and the bounded-domain embeddings into Lq-prime; treat r<N, r=N and r>N separately. A formula rN/(N−r) is not a finite upper exponent when r≥N. |
| `gap:slice-product` (2254–2260) | Fubini and Bochner convergence must use the same slice representatives as the normal-trace identity before pairing u(t)m(t). |
| `gap:common-source` (2277–2285) | The proof identifies sources on positive density and may replace them on vacuum. If global α=β is intended, add a normalization or prove it separately; flat F* does not supply strictness there. |
| `gap:maximum` (2314–2325) | Prove max preserves weak spatial derivatives and the distributional subsolution. Two independent regularizations need a common source majorant (e.g. their maximum), and strong Lr control for nonlinear H passage. |
| `gap:rectangular` (2366–2405) | The 3^N open cells miss their interfaces; choose values a.e. and prove gluing. Establish signed-coordinate gradient transforms, change of variables with absolute Jacobian determinant one and the reflected modulus. |
| `gap:rect-transfer` (2002,2354,2419–2420) | The generic Lipschitz trace/Sobolev/compactness steps still require proof on rectangles. Retain item6.5 and item7; do not import the smooth-domain theorem with its C2 assumption unchanged. |
| `gap:bounded-perturbation` (2349–2351) | Preserve the hypotheses on the full H needed elsewhere (convexity, differentiability and modulus) and estimate reflection errors. This optional remark is not a prerequisite of either main theorem. |
| `gap:conjugate-growth` (629–640) | Derive uniform conjugate-exponent bounds and continuity from the coercive growth assumptions, including extension of f to m=0. Pointwise convexity alone does not establish all assertions of rem21. |

The following observations distinguish potential statement defects from standard omitted
infrastructure and local transcription issues. They are questions for the author, not formal
refutations. The convention checks use the supplied version, including its normalization,
weak-solution definition and the rectangular replacement notice.

| ID | Source locus | Observation, convention check and effect |
|---|---|---|
| GR-CONJ-DOMAIN | 546–565, 588–599 | Relative lsc on a convex A does not imply the extension by infinity is lsc. For A=(0,∞), Φ(x)=x², the extension is infinite at zero while Φ**(0)=0; for p≤0 its conjugate supremum is not attained in A. The text places no closed-domain/attainment qualification here. Use proper closed convex functions and subgradients, then specialize inverse-gradient formulas to the full-domain superlinear H. |
| GR-FSTAR-STRICT | 633, 637, 653–655 | Global strict convexity of F* conflicts with its explicitly stated zero half-line. For F(m)=m² on m≥0 and infinity otherwise, F*(s)=(max(s,0))²/4. The source's nonnegative shift preserves such a flat region. Convexity globally and strict increase above f(0) are the properties used later. |
| GR-DATA-CLOSURE | 379, 607, 1148, 1197 | Continuity on open Ω need not give bounded or integrable m0, and C(Q_T) on a spatially open cylinder has no specified sup-norm Banach structure. The introduction's smooth-data wording may intend smoothness up to the closure; Section 4 only explicitly assumes hp. Make these conventions and finite initial mass explicit before the FR statement. H's near-boundary formula at 700 also uses points outside Ω before extH is defined. |
| GR-DISTANCE | 681–687 | The signed-distance/tubular projection statement is made for every Ck with k≥1. A C1 boundary alone need not have positive reach or a uniform unique-projection collar. The actual application assumes C2, which is the scope to formalize first. |
| GR-EXAMPLE | 770–774 | f=tilde f(1+m^q) grows like m^q, whereas item3 requires m^(q−1). The Hamiltonian c(1+norm(p)^(r/2))²+φ is not differentiable at zero for 1<r≤2 and is not convex near zero for 1<r<2. The stated exponent assumptions do not universally force r>2. The H issue disappears for r>2; the coupling exponent still needs correction. |
| GR-CLASSICAL-VACUUM | 889–895 | From m=F*_s(a), a=f(m) follows at m>0; at m=0 one gets a≤f(0). The explicit flat conjugate convention at 653 is relevant. The smooth optimizer argument proves a complementarity-type HJ statement without a further positive-density hypothesis, rather than the displayed full equality on vacuum. |
| GR-MASS-FACTOR | 928–931 | The estimate ∫uT m0≥−‖uT‖∞ omits ‖m0‖1. Line 379 explicitly permits unnormalized initial mass. Including that factor preserves a data-dependent bound when m0 is integrable. |
| GR-EXTENDED-CODOMAIN | 1160 | Φ contains an indicator taking infinity, so the displayed codomain ℝ must allow extended values. This matters when stating FR and its conjugate without undefined infinity arithmetic. |
| GR-SMOOTH-WITNESS | 1224–1229 | A W1∞ witness need not give v_k=uT+kξ in the C1 admissible class. The source explicitly defines I using C1 at 466. Compute the affine annihilator on smooth tests, then prove the test-space extension after excluding singular measures. |
| GR-FINITE-ACTION | 1262 | “Both finite iff (m,w)∈M” is stronger than the L1 admissibility definition of M; finite kinetic and coupling energy are extra. Preserve the extended-valued objective when identifying the dual, and justify its finite minimum separately. |
| GR-PERSPECTIVE | 1276–1285 | The perspective is homogeneous along rays, hence not strictly convex by itself. The final strictness argument can instead use strict F for different densities and strict L for different fluxes at the same positive density, with w=0 on vacuum. This appears to be a clarification of the proof, not a counterexample to uniqueness. |
| GR-REFLECTION-THRESHOLD | 1479–1505 | The radial formula is applied at p DR(R(y)) from only a lower bound on norm(p). Tangential contraction can take the transformed momentum below the radial threshold. Uniform invertibility permits a larger threshold plus a bounded intermediate region; spell out that split. |
| GR-REFLECTION-RANGE | 1464–1465 | The reflected integral of bar α−C is extended through T+2ε, although the change of variables covers only through T−2ε and bar α=0 in the terminal strip. The later est_L2 at 1536 uses the appropriate shorter interval. |
| GR-SMOOTH-SOURCE | 1347, 1633–1638 | The displayed αε adds a step of height C1 at T−ε and therefore is not C∞ as promised. A smooth nonnegative majorant over a comparable shrinking strip is a plausible repair requiring proof. At 1659 the source sign is explainable: in that terminal strip convolution samples bar α=0, hence tilde α=ω≥0. |
| GR-INITIAL-RECOVERY | 1769–1774 | The displayed reflection R(y) is used for interior points where R was only defined in a collar; it should be the folded extension (identity inside, reflection outside). The lower bound must consistently use that extended initial trace. The exponent ν at 1770, also 1971/1975, is undeclared and appears intended as κ. The fixed-collar issue remains substantive. |
| GR-DUAL-SCOPE | 1801–1817 | Finite RHS in dual_leq lacks the F(m) term that controlled the Lq density norm in prop_regM. The stated proof therefore has no justification for m∈Lq, w∈Lβ, or the Hölder limit of mαε. The optimizer applications have finite M and supply these bounds; a finite-action version is the immediate formalization target, subject to an explicit statement change rather than silent weakening. |
| GR-TERMINAL-TRACE | 2028–2036 | Interior weak-star convergence of v_t^n does not allow the boundary-touching test constant in time used in 2034. For example, a scalar time profile rising from zero to one in a shrinking final strip converges in L1 to zero while its derivative mass escapes to T and its terminal value stays one. This example illustrates the inference problem, not a counterexample satisfying all minimizing hypotheses. An optimality/no-concentration argument is needed for the exact trace required by solitem1. |
| GR-SOURCE-NORMALIZATION | 2055, 2092, 2277–2282 | cost_true is for the source after clipping upward to f(0). The uniqueness wording may intend α=β only on the stated active set; if it intends global equality, the proof does not establish it for the original unnormalized minimizers on vacuum. Make the scope explicit or restrict to normalized sources. The main theorem only needs equality of u on positive density and uniqueness of m. |
| GR-SOBOLEV-EXPONENT | 2253–2258 | rN/(N−r) is only the finite critical exponent for r<N. The hypotheses permit r≥N. Treat r=N and r>N by the appropriate embeddings; the reciprocal criterion 1/q′>1/r−1/N is the robust condition. |
| GR-LOCAL-ENDPOINT | 2266 | The [t,T] comparison prints ∫uT m(t,x) rather than the expected terminal pairing with m(T,dx). The subsequent use of dual_eq needs the terminal value. |
| GR-COMMON-RECOVERY | 2318–2323 | Separate applications of regularization give errors depending on the two gradient norms, so a common αε is additional work. Taking a common dominating source can be justified with strong Lq-prime convergence. The nonlinear H passage needs strong Lr gradient convergence, not W1,1 convergence alone. |
| GR-AE-TIME | 2307 | The localized energy theorem is for a.e. t, while the prose says δ(t)=0 for all t. The a.e.-time conclusion suffices for the asserted space-time uniqueness. |
| GR-BOX-INTERFACES | 2366–2368 | The reflected open cells do not contain their shared faces, so “unique” cell membership is an a.e. description. Give consistent trace values or work modulo null sets and prove gluing; this is an interface issue, not a contradiction of the rectangular result. |
| GR-BOX-GEOMETRY | 2420 | Only the special C2/radial structure is confined to the reflection step. Trace theorems, BV compactness and Rellich elsewhere still need Lipschitz geometry, which boxes satisfy. Retain item6.5/item7 exactly as the theorem does. |
| GR-EDITORIAL | 1880, 2166 | The displayed parabolic-boundary norm omits the terminal face, although that face was included in the definition; its fixed uT contribution can be absorbed. In reverse, the pairs and functionals are listed in opposite order: the proof gives (u,α) minimizing K and (m,w) minimizing M. Neither point changes the intended proof route. |

No viscosity characterization, exit/absorbing boundary theorem, full value uniqueness on vacuum,
or extension to arbitrary Lipschitz/nonconvex domains is claimed as proved in this graph.
The bounded-perturbation remark at 2349–2351 is separately inventoried as an optional SOURCE_GAP.

## Rectangular adaptation nodes

These nodes spell out the proof reuse required for the second main theorem. Their incoming
CSV edges retain the original source-use locus inside the note; the use locus itself is the
transfer assertion at 2419–2420. Unchanged nodes are shared rather than copied.

| Node | Source step reused | Chapter | Disposition |
|---|---|---|---|
| `R.u:terminal-patch` | `u:terminal-patch` | `PDEBase/HamiltonJacobi` | new-general |
| `R.eq:tildeveps` | `eq:tildeveps` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.newestimate` | `newestimate` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.C1def` | `C1def` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.eq:stima` | `eq:stima` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.thm:main` | `thm:main` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.pro:ex_relax` | `pro:ex_relax` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.u:compact-limit` | `u:compact-limit` | `AnalysisBase/BoundedVariation` | new-general |
| `R.u:uniform-bounds` | `u:uniform-bounds` | `MFG/Potential` | new-general |
| `R.upper_bound` | `upper_bound` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.thm:duality` | `thm:duality` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.FinalDuality` | `FinalDuality` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.u:recovery-action` | `u:recovery-action` | `MFG/Potential` | new-general |
| `R.eq:reverse` | `eq:reverse` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.eq:primaF` | `eq:primaF` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.liminf` | `liminf` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.gap:boundary-holder` | `gap:boundary-holder` | `PDEBase/HamiltonJacobi` | new-general |
| `R.eq:convJ` | `eq:convJ` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.boundary` | `boundary` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.camundongo` | `camundongo` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.pos_est` | `pos_est` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.eq:infconv` | `eq:infconv` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.limsup` | `limsup` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.u:initial-lsc-estimate` | `u:initial-lsc-estimate` | `AnalysisBase/BoundedVariation` | new-general |
| `R.u:lateral-weak` | `u:lateral-weak` | `AnalysisBase/Sobolev` | new-general |
| `R.teo:ex_mfg` | `teo:ex_mfg` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.cost_true` | `cost_true` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.u:fenchel-cost` | `u:fenchel-cost` | `MFG/Potential` | new-general |
| `R.dual_leq` | `dual_leq` | `MFG/Potential` | new-general |
| `R.eq532` | `eq532` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.eqL` | `eqL` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.drift_true` | `drift_true` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.eq:lim_zero` | `eq:lim_zero` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.eq:lim_int` | `eq:lim_int` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.cor:strong_grad` | `cor:strong_grad` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.u:initial-weak` | `u:initial-weak` | `AnalysisBase/BoundedVariation` | new-general |
| `R.u:terminal-trace` | `u:terminal-trace` | `AnalysisBase/BoundedVariation` | new-general |
| `R.u:weighted-gradient` | `u:weighted-gradient` | `MFG/Weak` | new-general |
| `R.u:HJ-contact` | `u:HJ-contact` | `MFG/Weak` | new-general |
| `R.reverse` | `reverse` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.uniq_var3` | `uniq_var3` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.u:ordered-uniqueness` | `u:ordered-uniqueness` | `MFG/Uniqueness` | new-general |
| `R.equality` | `equality` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.prima` | `prima` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.lem81` | `lem81` | `MFG/Potential` | new-general |
| `R.gen_dual_eq` | `gen_dual_eq` | `MFG/Potential` | new-general |
| `R.leq` | `leq` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.cor:dual` | `cor:dual` | `MFG/Potential` | new-general |
| `R.u:localized-compactness` | `u:localized-compactness` | `AnalysisBase/TimeSpaces` | new-general |
| `R.seconda` | `seconda` | `Papers/GomesRicciardi2026` | paper-specific |
| `R.u:max-subsolution` | `u:max-subsolution` | `PDEBase/HamiltonJacobi` | new-general |

## Exact closure membership and validation

D, R, E, S, V, U, M and B are the targets defined above. A check mark means the row is an
ancestor or the target itself. Every inventory node absent from this table is outside all
eight closures. Counts include code/toolkit boundaries and explicitly instantiated rectangular
steps; they are planning counts, not counts of theorems needing independent proofs.

| Closure | Target | Nodes including target | SOURCE_GAP nodes |
|---|---|---:|---:|
| D | `duality` | 53 | 9 |
| R | `thm:duality` | 114 | 22 |
| E | `pro:ex_relax` | 133 | 25 |
| S | `teo:ex_mfg` | 161 | 29 |
| V | `reverse` | 145 | 26 |
| U | `uniq_var3` | 184 | 34 |
| M | `thm:main` | 199 | 36 |
| B | `thm:mainalt` | 178 | 35 |

| Node | D | R | E | S | V | U | M | B |
|---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|:---:|
| `C.Card1order` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `C.Ekeland` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `C.Simon` | — | — | — | — | — | ✓ | ✓ | ✓ |
| `C.Sohr` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `C.delfour` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `C1def` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `FinalDuality` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `Hh` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `Hhp` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `M.RMK` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `M.convex` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `M.geometry` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `M.lp` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `M.measure` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `M.mollifier` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `M.weakdual` | — | — | ✓ | — | — | — | ✓ | ✓ |
| `P` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `P.lp` | — | — | ✓ | — | — | ✓ | ✓ | ✓ |
| `P.reflexive` | — | — | ✓ | — | — | ✓ | ✓ | ✓ |
| `Pstar` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `R.C1def` | — | — | — | — | — | — | — | ✓ |
| `R.FinalDuality` | — | — | — | — | — | — | — | ✓ |
| `R.boundary` | — | — | — | — | — | — | — | ✓ |
| `R.camundongo` | — | — | — | — | — | — | — | ✓ |
| `R.cor:dual` | — | — | — | — | — | — | — | ✓ |
| `R.cor:strong_grad` | — | — | — | — | — | — | — | ✓ |
| `R.cost_true` | — | — | — | — | — | — | — | ✓ |
| `R.drift_true` | — | — | — | — | — | — | — | ✓ |
| `R.dual_leq` | — | — | — | — | — | — | — | ✓ |
| `R.eq532` | — | — | — | — | — | — | — | ✓ |
| `R.eq:convJ` | — | — | — | — | — | — | — | ✓ |
| `R.eq:infconv` | — | — | — | — | — | — | — | ✓ |
| `R.eq:lim_int` | — | — | — | — | — | — | — | ✓ |
| `R.eq:lim_zero` | — | — | — | — | — | — | — | ✓ |
| `R.eq:primaF` | — | — | — | — | — | — | — | ✓ |
| `R.eq:reverse` | — | — | — | — | — | — | — | ✓ |
| `R.eq:stima` | — | — | — | — | — | — | — | ✓ |
| `R.eq:tildeveps` | — | — | — | — | — | — | — | ✓ |
| `R.eqL` | — | — | — | — | — | — | — | ✓ |
| `R.equality` | — | — | — | — | — | — | — | ✓ |
| `R.gap:boundary-holder` | — | — | — | — | — | — | — | ✓ |
| `R.gen_dual_eq` | — | — | — | — | — | — | — | ✓ |
| `R.lem81` | — | — | — | — | — | — | — | ✓ |
| `R.leq` | — | — | — | — | — | — | — | ✓ |
| `R.liminf` | — | — | — | — | — | — | — | ✓ |
| `R.limsup` | — | — | — | — | — | — | — | ✓ |
| `R.newestimate` | — | — | — | — | — | — | — | ✓ |
| `R.pos_est` | — | — | — | — | — | — | — | ✓ |
| `R.prima` | — | — | — | — | — | — | — | ✓ |
| `R.pro:ex_relax` | — | — | — | — | — | — | — | ✓ |
| `R.reverse` | — | — | — | — | — | — | — | ✓ |
| `R.seconda` | — | — | — | — | — | — | — | ✓ |
| `R.teo:ex_mfg` | — | — | — | — | — | — | — | ✓ |
| `R.thm:duality` | — | — | — | — | — | — | — | ✓ |
| `R.thm:main` | — | — | — | — | — | — | — | ✓ |
| `R.u:HJ-contact` | — | — | — | — | — | — | — | ✓ |
| `R.u:compact-limit` | — | — | — | — | — | — | — | ✓ |
| `R.u:fenchel-cost` | — | — | — | — | — | — | — | ✓ |
| `R.u:initial-lsc-estimate` | — | — | — | — | — | — | — | ✓ |
| `R.u:initial-weak` | — | — | — | — | — | — | — | ✓ |
| `R.u:lateral-weak` | — | — | — | — | — | — | — | ✓ |
| `R.u:localized-compactness` | — | — | — | — | — | — | — | ✓ |
| `R.u:max-subsolution` | — | — | — | — | — | — | — | ✓ |
| `R.u:ordered-uniqueness` | — | — | — | — | — | — | — | ✓ |
| `R.u:recovery-action` | — | — | — | — | — | — | — | ✓ |
| `R.u:terminal-patch` | — | — | — | — | — | — | — | ✓ |
| `R.u:terminal-trace` | — | — | — | — | — | — | — | ✓ |
| `R.u:uniform-bounds` | — | — | — | — | — | — | — | ✓ |
| `R.u:weighted-gradient` | — | — | — | — | — | — | — | ✓ |
| `R.uniq_var3` | — | — | — | — | — | — | — | ✓ |
| `R.upper_bound` | — | — | — | — | — | — | — | ✓ |
| `bold` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `boundary` | — | — | ✓ | — | — | — | ✓ | — |
| `camundongo` | — | — | ✓ | — | — | — | ✓ | — |
| `cor:dual` | — | — | — | — | — | ✓ | ✓ | — |
| `cor:strong_grad` | — | — | — | ✓ | — | ✓ | ✓ | — |
| `cost_true` | — | — | — | ✓ | — | ✓ | ✓ | — |
| `def:F` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `def:M` | ✓ | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `def:tubular` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `defmfg` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `defmt` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `drift_true` | — | — | — | ✓ | — | ✓ | ✓ | — |
| `dual_eq` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `dual_leq` | — | — | — | ✓ | ✓ | ✓ | ✓ | — |
| `duality` | ✓ | — | — | — | — | ✓ | ✓ | ✓ |
| `dualityA` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `dualityB` | ✓ | — | — | — | — | ✓ | ✓ | ✓ |
| `either` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq532` | — | — | — | ✓ | ✓ | ✓ | ✓ | — |
| `eq:Iset` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:L1234` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:M` | ✓ | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:RHS` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:convJ` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:daconvex` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:distrib` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:distribution` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:duality` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:due` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:fp` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:fpgen` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:holder` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:infconv` | — | — | ✓ | — | — | — | ✓ | — |
| `eq:last` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:lim_int` | — | — | — | ✓ | — | ✓ | ✓ | — |
| `eq:lim_zero` | — | — | — | ✓ | — | ✓ | ✓ | — |
| `eq:local` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:primaF` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:reverse` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:rock` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:seconda` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `eq:stima` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:tildeveps` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:tre` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:uno` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:vbar` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eq:zero` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `eqL` | — | — | — | ✓ | ✓ | ✓ | ✓ | — |
| `equality` | — | — | — | — | — | ✓ | ✓ | — |
| `est_L1` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `est_L2` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `est_L3` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `est_L4` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `extH` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `gap:BV` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:BV-compactness` | — | — | ✓ | — | — | — | ✓ | ✓ |
| `gap:BV-reflection` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:BV-trace` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:FR` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:RMK` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:Simon` | — | — | — | — | — | ✓ | ✓ | ✓ |
| `gap:affine-tests` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:bochner-sobolev` | — | — | ✓ | — | — | ✓ | ✓ | ✓ |
| `gap:boundary-holder` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `gap:common-source` | — | — | — | — | — | ✓ | ✓ | ✓ |
| `gap:conjugate-domains` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:conjugate-growth` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:convex-lsc` | — | — | ✓ | — | — | — | ✓ | ✓ |
| `gap:data-spaces` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:dual-inequality-scope` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:extension-modulus` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:fenchel-defect` | — | — | — | ✓ | — | ✓ | ✓ | ✓ |
| `gap:gradient-growth` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:holder` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:integral-conjugate` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:integral-continuity` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:localization` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `gap:maximum` | — | — | — | — | — | ✓ | ✓ | ✓ |
| `gap:measure-order` | — | — | — | ✓ | — | ✓ | ✓ | ✓ |
| `gap:mollification` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:normal-trace` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:perspective` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:properness` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:radial-threshold` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `gap:rect-transfer` | — | — | — | — | — | — | — | ✓ |
| `gap:rectangular` | — | — | — | — | — | — | — | ✓ |
| `gap:slice-product` | — | — | — | — | — | ✓ | ✓ | ✓ |
| `gap:slice-tests` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:sobolev-trace` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:terminal-patch` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `gap:terminal-trace` | — | — | — | ✓ | — | ✓ | ✓ | ✓ |
| `gap:tubular` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `gen_dual_eq` | — | — | — | — | — | ✓ | ✓ | — |
| `generalformula` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `hp` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `hp2` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `hp3` | — | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `hp4` | — | — | — | ✓ | — | ✓ | ✓ | ✓ |
| `hp:FFstar` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `hprect` | — | — | — | — | — | — | — | ✓ |
| `item1` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `item10` | — | — | — | — | — | — | — | ✓ |
| `item11` | — | — | — | — | — | — | — | ✓ |
| `item2` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `item3` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `item5` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `item6` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `item6.5` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `item7` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `item8` | — | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `item9` | — | — | — | ✓ | — | ✓ | ✓ | ✓ |
| `lambdachoice` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `lambdachoice2` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `legtransF` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `legtransH` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `lem81` | — | — | — | — | — | ✓ | ✓ | — |
| `lem:holder` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `lem:regularization` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `lem:regularization2` | — | — | — | — | — | — | — | ✓ |
| `lem:strictHstar` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `leq` | — | — | — | — | — | ✓ | ✓ | — |
| `liminf` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `limsup` | — | — | ✓ | — | — | — | ✓ | — |
| `mfg` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `mollifier` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `newestimate` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `pos_est` | — | — | ✓ | — | — | — | ✓ | — |
| `prima` | — | — | — | — | — | ✓ | ✓ | — |
| `pro33` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `pro:ex_relax` | — | — | ✓ | — | — | — | ✓ | — |
| `problem_mfg` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `projection` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `prop_regM` | ✓ | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `remark35` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `reverse` | — | — | — | — | ✓ | ✓ | ✓ | — |
| `seconda` | — | — | — | — | — | ✓ | ✓ | — |
| `solitem1` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `solitem2` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `solitem3` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `solitem4` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `solitem5` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `standing:data` | — | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `standing:domain` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `standing:exponents` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `standing:normalization` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `stimamL1` | ✓ | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `teo:ex_mfg` | — | — | — | ✓ | — | ✓ | ✓ | — |
| `thm:duality` | — | ✓ | ✓ | — | — | — | ✓ | — |
| `thm:main` | — | — | — | — | — | — | ✓ | — |
| `thm:mainalt` | — | — | — | — | — | — | — | ✓ |
| `tubular` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `u:FR-setup` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `u:Fstar` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `u:HJ-contact` | — | — | — | ✓ | — | ✓ | ✓ | — |
| `u:Hstar` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `u:affine-conjugate` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `u:combined-strictness` | ✓ | — | — | — | — | ✓ | ✓ | ✓ |
| `u:compact-limit` | — | — | ✓ | — | — | — | ✓ | — |
| `u:conjugacy` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `u:convolution-error` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `u:curvature` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `u:fenchel-cost` | — | — | — | ✓ | — | ✓ | ✓ | — |
| `u:finite-action` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `u:initial-lsc-estimate` | — | — | ✓ | ✓ | — | ✓ | ✓ | — |
| `u:initial-weak` | — | — | — | ✓ | — | ✓ | ✓ | — |
| `u:integral-conjugate` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `u:lateral-weak` | — | — | ✓ | — | — | — | ✓ | — |
| `u:localized-compactness` | — | — | — | — | — | ✓ | ✓ | — |
| `u:max-subsolution` | — | — | — | — | — | ✓ | ✓ | — |
| `u:ordered-uniqueness` | — | — | — | — | — | ✓ | ✓ | — |
| `u:path-estimate` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `u:perspective` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `u:radial-monotonicity` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `u:recovery-action` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `u:rect-extension` | — | — | — | — | — | — | — | ✓ |
| `u:rect-hypotheses` | — | — | — | — | — | — | — | ✓ |
| `u:rect-transfer` | — | — | — | — | — | — | — | ✓ |
| `u:signed-distance` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `u:smooth-extension` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `u:terminal-patch` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | — |
| `u:terminal-trace` | — | — | — | ✓ | — | ✓ | ✓ | — |
| `u:uniform-bounds` | — | — | ✓ | — | — | — | ✓ | — |
| `u:weighted-gradient` | — | — | — | ✓ | — | ✓ | ✓ | — |
| `uniq_var3` | — | — | — | — | — | ✓ | ✓ | — |
| `upper_bound` | — | — | ✓ | — | — | — | ✓ | — |
| `vanish_Fstar` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `var1` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `var2` | ✓ | — | — | ✓ | ✓ | ✓ | ✓ | ✓ |
| `var3` | — | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |

Validation performed with Python's standard library against the source, Markdown tables and CSV:
137/137 active labels inventoried; 322 nodes; 703 edges; 40 SOURCE_GAP nodes
plus their explicitly marked rectangular adaptations; 51 rectangular adaptation nodes.
Every edge endpoint is a declared node, edge rows are unique, and the directed graph is acyclic.
The eight closures were recomputed by reverse reachability. The rectangular main closure contains
item10/item11/item6.5/item7 and excludes hp2/item5/item6/Hh/projection/tubular-reflection gaps.
No active source reference points to an unlisted label. Historical citations and comparison-only
project nodes are deliberately outside proof closures. No Lean build or mathematical audit was
run for this source-analysis-only change.
