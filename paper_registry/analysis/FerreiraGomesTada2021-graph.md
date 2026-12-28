# Ferreira–Gomes–Tada: source-level proof dependency graph

Source: `literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`,
3,571 lines, SHA-256 `efde4e289f2892bc7c20d59b406a3417d85cd44a6aa2e378d046f17e75266d12`.

The CSV (`paper_registry/analysis/FerreiraGomesTada2021-graph.csv`) has columns `from,to,kind,where,note`.
Edges point **from prerequisite to dependent step** (`from` is used to establish or state `to`).
`kind` is `and` when all incoming `and` prerequisites at that target are jointly used.
Locations in the node tables are definition/statement lines in `FGT_Jan2020.tex`; locations in the CSV are
the source lines where the dependency is used.

`SOURCE_GAP` means a substantive mathematical step invoked in `FGT_Jan2020.tex` without a local proof
(either an unproved PDE/Sobolev/fixed-point theorem on the cylinder or an unproved adaptation step).
Chapter assignments follow `book/structure.toml`: `AnalysisBase/*` (Part IA), `PDEBase/*` (Part IB),
`MFG/*` (Part II), and `Papers/FerreiraGomesTada2021` (Part III). Dispositions are `project` (present in
`lean/`), `mathlib` (available in Mathlib v4.35.0), `sibling` (candidate in the `StationaryMFG` sibling
for `FerreiraGomesUcer2025`), `new-general` (reusable Part IA/IB/II theory still to be built), and
`paper-specific` (Part III paper assembly).

## Labelled nodes

All 122 active `\label{...}` declarations in `FGT_Jan2020.tex` appear below in exact source-line order.
The six commented-out labels in the TeX file (`ApriWS2` at line 1037, `ELEI` at line 1288, `eq1-6-1bis`
at line 1550, `B-mgm` at line 1932, `eq:limHJ4` at line 2648, and `Hexa` at line 2787) are excluded from
the active label table; the two that reside inside active proofs (`ELEI` and `eq:limHJ4`) are represented
below as `step:ELEI-regularized` and `step:wlsc-HJ-subsolution`.

| Node / source label | Line | Kind | One-line paraphrase | Chapter | Disposition |
|---|---:|---|---|---|---|
| `intro` | 253 | section | Introduction, model overview, regularized problem and main theorems. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `OP` | 262 | problem | Original time-dependent degenerate second-order MFG problem on (0,T) x T^d. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Highd1o` | 272 | equation | Classical Hamilton-Jacobi and Fokker-Planck PDE system with initial-terminal data. | `MFG/Systems` | new-general |
| `DAa` | 362 | definition | Admissible density test space A in H^{2k}(Omega_T) with m(0,x)=m_0(x) and m>=0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `DAawh` | 366 | definition | Mass-preserving density test space A-hat in A with unit spatial integral for all t. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `DAa0` | 367 | definition | Zero-initial-trace shifted density space A_0 in H^{2k}(Omega_T) with m+m_0>=0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `DBb` | 368 | definition | Admissible value test space B in H^{2k}(Omega_T) with w(T,x)=u_T(x). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `DBb0` | 370 | definition | Zero-terminal-trace value test space B_0 in H^{2k}(Omega_T) with w(T,x)=0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `DOPWS1` | 374 | definition | Monotone variational inequality weak solution (m, u-tilde) in L^1 x L^gamma(0,T;W^{1,gamma}) to Problem OP. | `MFG/Weak` | new-general |
| `DRF2` | 402 | equation | Unregularized MFG Minty operator F[eta,v] evaluated on smooth test pairs. | `MFG/Weak` | new-general |
| `TOP` | 428 | theorem | Existence of a weak solution (m, u-tilde) to Problem OP in the sense of Definition DOPWS1. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `MP` | 490 | problem | Elliptic-in-spacetime 4k-th order regularized MFG problem with shifts sigma and xi. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `HighdRP` | 498 | equation | Regularized PDE system with epsilon(I + sum_{|beta|=2k} partial_{t,x}^{2beta}) terms. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `BCum` | 517 | equation | Motivating higher-order natural boundary conditions at t=0 and t=T for Problem MP. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `DMPWS1` | 540 | definition | Weak solution (m,u) in A x B to the regularized Problem MP via (E1)-(E3). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `rmk:intparts` | 562 | remark | Formal integration-by-parts derivation of Definition DMPWS1 from HighdRP and BCum. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `rmkmEL` | 600 | remark | Complementarity and Radon-measure interpretation of the regularized variational inequality (E2). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `ELineq1` | 627 | equation | Distributional nonnegativity of the regularized Hamilton-Jacobi residual. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Eqdist1` | 634 | equation | Radon-measure representation of the regularized Hamilton-Jacobi obstacle inequality. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `MT` | 642 | theorem | Existence and uniqueness of a weak solution (m,u) in A x B to the regularized Problem MP. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Ass` | 654 | section | Structural assumptions on H, nonlocal operator h, coupling g, and operator monotonicity. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Hconv` | 663 | assumption | Convexity of p -> H(x,p) on R^d for each x in T^d. | `MFG/Systems` | new-general |
| `Hconv2` | 666 | remark | First-order convex tangent inequality H(x,p)-H(x,q) >= D_pH(x,q).(p-q) and monotonicity of D_pH. | `AnalysisBase/Convex` | project (adapter) |
| `Hcoer` | 675 | assumption | Coercivity of Legendre action: D_pH(x,p).p - H(x,p) >= |p|^gamma / C - C. | `MFG/Systems` | new-general |
| `Hbdd` | 689 | assumption | Coercive lower bound on the Hamiltonian: H(x,p) >= |p|^gamma / C - C. | `MFG/Systems` | new-general |
| `Bderi` | 703 | assumption | Polynomial growth bound on the drift: |D_pH(x,p)| <= C |p|^{gamma-1} + C. | `MFG/Systems` | new-general |
| `exah` | 714 | equation | Model nonlocal smoothing coupling h(m) = c * zeta * (zeta * m)^tau. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `hhyp` | 729 | assumption | Frechet differentiability and H^kappa/L^infinity Lipschitz-growth bounds on h. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `hFD` | 745 | equation | Gateaux/Frechet derivative representation for the nonlocal operator h. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `hbounds` | 762 | equation | Uniform L^infinity and H^kappa difference bounds for h(m). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `gint` | 780 | assumption | L^2 monotonicity of m -> g(m,h(m)) and absorption of ||g||_{L^1}, ||m||_{L^1} by int m g. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `AWC1` | 806 | assumption | Uniform lower bound int_{Omega_T} m g(m,h(m)) dx dt >= -C for nonnegative m in L^1. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `gwc` | 820 | assumption | Weak L^1 sequential compactness of nonnegative sequences with bounded int m_j g(m_j,h(m_j)). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `esth1` | 831 | remark | Verification of Assumptions gint, AWC1, and gwc for power-plus-convolution couplings. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Hmono` | 880 | assumption | Monotonicity of the unregularized MFG operator F on A x B in L^2 x L^2. | `MFG/Weak` | new-general |
| `Prows` | 913 | section | A priori estimates for classical and weak solutions of the regularized Problem MP. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `apriori1` | 921 | proposition | A priori energy estimate for classical solutions of the regularized Problem MP. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `aprimu` | 925 | equation | Main regularized energy inequality controlling int m g, weighted |Du|^gamma, and epsilon ||(m,u)||_{H^{2k}}^2. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `E3.2` | 946 | equation | Exact cross-testing energy identity before applying Hamiltonian and coupling bounds. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `apriWS1` | 1026 | proposition | Extension of the energy estimate aprimu to weak solutions of Problem MP (Definition DMPWS1). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `apriDu1` | 1054 | corollary | Uniform epsilon-independent bound ||Du||_{L^gamma(Omega_T)} <= C from positivity of m_0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `aprisqrt` | 1075 | corollary | Uniform bound ||sqrt(epsilon) m||_{H^{2k}(Omega_T)} + ||sqrt(epsilon) u||_{H^{2k}(Omega_T)} <= C. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `VP` | 1108 | section | Auxiliary quadratic variational problem in A_0 for the regularized density step. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `defImu` | 1112 | equation | Quadratic regularized functional I_{(m,u)}[w] on H^{2k}(Omega_T) for frozen (m,u). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `VP1` | 1125 | equation | Minimization problem inf_{w in A_0} I_1[w] over the shifted positive-density cone A_0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `EMVP1` | 1133 | proposition | Existence and uniqueness of a minimizer m in A_0 for the variational problem VP1. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Bvp1` | 1149 | equation | Upper bound I_1[w_n] <= I_1[0] + 1 on a minimizing sequence in A_0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:MorreyET` | 1161 | equation | Morrey embedding inequality ||theta||_{C^{0,l}(bar Omega_T)} <= C ||theta||_{H^{2k-3}(Omega_T)}. | `AnalysisBase/Sobolev` | new-general |
| `eqvp-3` | 1172 | equation | Coercivity bound on ||w_n||_{L^2}^2 + sum_{|beta|=2k} ||partial_{t,x}^beta w_n||_{L^2}^2 for minimizing sequence. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eqvp-4` | 1185 | equation | Gagliardo-Nirenberg interpolation bounding intermediate derivatives by L^2 and 2k-th order derivatives. | `AnalysisBase/Sobolev` | new-general |
| `eqvp-5` | 1202 | equation | Strict midpoint convexity calculation for I_1 proving uniqueness of the minimizer. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `aprimvp1` | 1231 | corollary | A priori H^{2k}(Omega_T) norm bound on the unique minimizer m of VP1 in terms of C_0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `PVI` | 1244 | proposition | First-variation Euler-Lagrange variational inequality in A_0 for the minimizer of VP1. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `VI1` | 1248 | equation | Variational inequality satisfied by the minimizer m in A_0 against all w in A_0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `BF` | 1315 | section | Auxiliary linear bilinear-form problem in B_0 for the regularized value step. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `defBfmu` | 1323 | equation | Definitions of the 2k-th order inner-product bilinear form B and linear functional f_{(m,u)}. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `BL1` | 1339 | equation | Variational equation B[u,v] = <f_1, v> for all v in B_0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `ESBP1` | 1346 | proposition | Existence, uniqueness, and H^{2k}(Omega_T) bound for the solution u in B_0 of BL1 via Lax-Milgram. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `PfMT1` | 1395 | section | Proof of Theorem MT via Schaefer's fixed-point theorem and terminal-data shift. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `OpeA` | 1408 | equation | Definition of the decoupled solution map A(m_1,u_1) = (m_1*, u_1*) on A-tilde_0 x B-tilde_0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `ACC` | 1430 | proposition | Continuity and compactness of the fixed-point map A on A-tilde_0 x B-tilde_0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:bymin` | 1498 | equation | Quadratic stability bound for m_1* - m_{1n}* from midpoint optimality of I_1 and I_n. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq1-6-1` | 1512 | equation | Young inequality estimate controlling ||m_1* - m_{1n}*|| by PDE residual differences. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:bounds` | 1529 | equation | Uniform L^infinity and W^{1,infinity} bounds on converging sequence (m_{1n}, u_{1n}) via Morrey. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:eq2-6-1` | 1573 | equation | Bilinear stability estimate controlling ||u_1* - u_{1n}*||_{H^{2k}} by ||m_1 - m_{1n}||_{H^2} and ||Du_1 - Du_{1n}||_{L^2}. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `thm:SFPT` | 1607 | theorem | Schaefer fixed-point theorem on a closed convex subset X of a Banach space with 0 in X. | `AnalysisBase/FixedPoints` | new-general |
| `ExiUniS1` | 1620 | proposition | Existence and uniqueness of a weak solution to Problem MP in the homogeneous case u_T = 0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `OLA1` | 1632 | equation | Homotopy fixed-point equation (m_lambda, u_lambda) = lambda A(m_lambda, u_lambda) for lambda in [0,1]. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `E3.1` | 1688 | equation | Uniform lambda-independent energy estimate for solutions (m_lambda, u_lambda) of OLA1. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `ineqUni-1` | 1809 | equation | Summed variational inequality for two weak solutions (m_1,u_1) and (m_2,u_2) of Problem MP. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `ineqUni-2` | 1819 | equation | Subtracted Fokker-Planck variational equality for two weak solutions of Problem MP. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `PfMT2` | 1898 | section | Proof of Theorem TOP via vanishing regularization (epsilon -> 0), Minty's method, and consistency. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Defutild` | 1905 | equation | Spatial-mean-centered value function u-tilde_epsilon(t,x) := u_epsilon(t,x) - <u_epsilon>(t). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `WCWS1` | 1910 | lemma | Weak compactness of (m_epsilon, u-tilde_epsilon) in L^1(Omega_T) x L^gamma((0,T);W^{1,gamma}(T^d)). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `DRF1` | 1946 | equation | Regularized Minty operator F_epsilon[eta,v] adding epsilon H^{2k} inner-product terms to F. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `PAm` | 1981 | lemma | Conservation of spatial mass d/dt int_{T^d} m(t,x) dx = 0 in D'(0,T) for the weak limit m. | `PDEBase/FokkerPlanck` | new-general |
| `Dst1` | 1987 | equation | Distributional time-derivative identity int_0^T v'(t) (int_{T^d} m(t,x) dx) dt = 0. | `PDEBase/FokkerPlanck` | new-general |
| `MORF` | 2008 | lemma | Monotonicity of the regularized operator F_epsilon on A x B. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `rmmono1` | 2075 | remark | Restriction of the monotonicity of F_epsilon (Lemma MORF) to A-hat x B. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Equtu` | 2081 | lemma | Invariance of the Minty pairing <F[eta,v], (eta,v)-(m_epsilon,u_epsilon)> when replacing u_epsilon by u-tilde_epsilon for eta in A-hat. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:pfe` | 2181 | equation | Minty inequality chain bounding 0 <= <F[eta,v], (eta,v)-(m_epsilon,u_epsilon)> + c_epsilon. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `vanish1` | 2239 | equation | Definition of the O(epsilon) higher-order regularization remainder c_epsilon. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:lim1` | 2252 | equation | Vanishing limit lim_{epsilon -> 0} c_epsilon = 0 from Holder's inequality and Corollary aprisqrt. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:lim2` | 2285 | equation | Weak limit passage in the linear Minty pairing <F[eta,v], (eta,v)-(m_epsilon, u-tilde_epsilon)>. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Elam1` | 2352 | lemma | Existence of a time-dependent spatial integration constant mu(t) in C(0,T) for smooth positive weak solutions. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Meq2` | 2356 | equation | Pointwise Hamilton-Jacobi equation for u-tilde up to a time-dependent function mu(t). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Meq1` | 2369 | equation | First-variation inequality in A-hat under spatial derivative perturbations m + delta varphi_{x_i}. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `ECS1` | 2388 | proposition | Consistency and uniqueness: a regular positive weak solution of OP yields the unique classical solution after gauge shift. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `stmono1` | 2394 | equation | Strict L^2 monotonicity condition on m -> g(m,h(m)) for classical uniqueness. | `MFG/Uniqueness` | new-general |
| `prowsOP` | 2432 | section | Weak transport and Hamilton-Jacobi subsolution properties for quadratic H and power coupling. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `exaHg` | 2436 | equation | Quadratic Hamiltonian H=|p|^2/2, power coupling g=m^r+theta, and double convolution h. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `wlmJ` | 2444 | lemma | Weak compactness of m_epsilon in L^{1+r}(Omega_T) and flux m_epsilon Du_epsilon in L^q(Omega_T;R^d), q=2(1+r)/(2+r). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `lem81a` | 2456 | equation | Uniform L^{1+r}(Omega_T) bound on m_epsilon from apriWS1 and apriDu1. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `lem81b` | 2468 | equation | Uniform L^q(Omega_T) bound on m_epsilon |Du_epsilon| via Young's inequality. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Pwsm1` | 2488 | proposition | Distributional Fokker-Planck equation for the weak limit (m,J) against tests v in B_0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:weakFP` | 2491 | equation | Weak continuity/Fokker-Planck identity satisfied by (m,J) against v in B_0. | `PDEBase/FokkerPlanck` | new-general |
| `Pwsu1` | 2533 | proposition | Distributional Hamilton-Jacobi subsolution inequality for sublimits (m,u) when r in (0,1]. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:subsHJ` | 2556 | equation | Regularized Hamilton-Jacobi subsolution inequality obtained by testing (E2) with w = m_epsilon + varphi. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:limHJ1` | 2576 | equation | Vanishing limit of the epsilon H^{2k} regularization term in eq:subsHJ. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:limHJ2` | 2595 | equation | Weak limit passage in the linear time-derivative and diffusion terms of eq:subsHJ. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `eq:limHJ3` | 2617 | equation | Weak limit passage in the symmetric double-convolution term zeta * (zeta * m_epsilon). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Secfr` | 2695 | section | Extensions of the variational-inequality method to MFGs with congestion and density constraints. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `fr1` | 2714 | problem | Time-dependent MFG problem with congestion singularity at m=0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `dwsfr1` | 2736 | definition | Weak solution (m, u-tilde) to the congestion Problem fr1 tested against A-hat_{delta_0} x B. | `MFG/Weak` | new-general |
| `DFfr1` | 2762 | equation | Minty functional F-hat[eta,v] for the m-dependent congestion Hamiltonian H(x,Dv,eta). | `MFG/Weak` | new-general |
| `Hconvc` | 2793 | assumption | Convexity of p -> H(x,p,m) on R^d for all (x,m) in T^d x R^+. | `MFG/Systems` | new-general |
| `Hcoer2` | 2798 | assumption | Congestion Legendre coercivity: D_pH(x,p,m).p - H(x,p,m) >= |p|^gamma / (C m^tau) - C, tau in (0,1). | `MFG/Systems` | new-general |
| `Hbdd2` | 2808 | assumption | Congestion Hamiltonian lower bound: H(x,p,m) >= |p|^gamma / (C m^tau) - C. | `MFG/Systems` | new-general |
| `Bderi2` | 2822 | assumption | Congestion drift growth bound: |D_pH(x,p,m)| <= C |p|^{gamma-1} / m^tau + C. | `MFG/Systems` | new-general |
| `Hmono2` | 2836 | assumption | Monotonicity of the congestion Minty functional F-hat on positive densities in A x B. | `MFG/Weak` | new-general |
| `frtm1` | 2876 | theorem | Existence of a weak solution (m, u-tilde) to the congestion MFG Problem fr1 (proof sketch). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `rpMFGfr1` | 2884 | equation | Regularized PDE system for the congestion MFG Problem fr1 with m >= epsilon. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Eq9.1` | 2917 | equation | A priori energy inequality for the regularized congestion problem. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `Eq9.2` | 2936 | equation | Splitting estimate on {m>=1} and {m<1} bounding ||Du||_{L^gamma}^gamma by weighted congestion energies. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `fr1vp` | 2971 | equation | Variational minimization problem over A_{epsilon,0} = {m in H^{2k} | m(0)=0, m+m_0>=epsilon}. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `fr1eq1` | 2984 | equation | Definition of the regularized congestion Minty operator F-hat_epsilon. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `fr1eq2` | 3025 | equation | Regularized variational inequality <F-hat_epsilon[m_epsilon,u_epsilon], (eta,v)-(m_epsilon,u_epsilon)> >= 0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `fr1eq3` | 3046 | equation | Monotonicity inequality for F-hat between (eta,v) in A-hat_{delta_0} x B and (m_epsilon,u_epsilon). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `fr2` | 3251 | problem | Time-dependent MFG problem with upper density constraint 0 <= m <= M. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `dwsfr2` | 3275 | definition | Weak solution (m, u-tilde) to the density-constrained Problem fr2 tested against A-hat_1 x B. | `MFG/Weak` | new-general |
| `frtm2` | 3305 | theorem | Existence of a weak solution (m, u-tilde) to the density-constrained MFG Problem fr2 (proof sketch). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `fr2vp1` | 3323 | equation | Variational minimization problem over A_{1,0} = {m in A_0 | 0 <= m+m_0 <= M}. | `Papers/FerreiraGomesTada2021` | paper-specific |

## Standing, unlabelled, infrastructure and external nodes

| Node | Line | Kind | One-line paraphrase | Chapter | Disposition |
|---|---:|---|---|---|---|
| `standing:domain` | 262, 440-480 | standing | Space-time cylinder Omega_T = (0,T) x T^d, periodic torus T^d, and product Lebesgue measure. | `AnalysisBase/Domains` | project |
| `standing:data` | 262-280, 490-515 | standing | Problem data: symmetric PSD a_{ij} in C^2(T^d), V in L^infinity cap C, g in C^1, h, m_0, u_T in C^{4k}(T^d) with m_0>0 and int m_0=1, H in C^2. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `standing:H2k` | 355-372, 440-480, 1400-1405 | standing | Higher-order space-time Sobolev spaces H^j(Omega_T) (j<=2k, 2k>(d+1)/2+3) and closed convex subsets A-tilde_0, B-tilde_0. | `AnalysisBase/Sobolev` | new-general |
| `standing:bochner-sobolev` | 374-415, 1907-1925 | standing | Anisotropic Bochner-Sobolev space L^gamma((0,T);W^{1,gamma}(T^d)) and its duality pairing. | `AnalysisBase/TimeSpaces` | new-general |
| `P.lp` | 831-867, 970-1020, 1916-1937, 2450-2485 | code | Lean4MFG AnalysisBase/Lp/{Holder,Young,Reflexive,Duality*,Tails}.lean: Holder, Young, Lp reflexivity and weak compactness. | `AnalysisBase/Lp` | project |
| `P.functional-analysis` | 1191-1196, 1924-1925, 2483-2485 | code | Lean4MFG AnalysisBase/FunctionalAnalysis/{Reflexive,ReflexiveGeneral}.lean: reflexive weak sequential compactness and norm w.l.s.c. | `AnalysisBase/FunctionalAnalysis` | project |
| `P.torus` | 714-725, 839-865, 1916-1923, 2612-2633 | code | Lean4MFG AnalysisBase/Domains/{TorusModel,PeriodicConvolution,TorusWeakDerivative}.lean and AnalysisBase/Sobolev/TorusPoincare.lean. | `AnalysisBase/Sobolev` | project |
| `P.cylinder-order1` | 562-598, 943-967, 1994-2003, 2498-2510 | code | Lean4MFG AnalysisBase/Sobolev/{Cylinder,CylinderGreen,CylinderTrace,CylinderTraceTheorem}.lean: order-1 cylinder traces and Green identities. | `AnalysisBase/Sobolev` | project |
| `P.convex-wlsc` | 666-672, 2635-2663 | code | Lean4MFG AnalysisBase/Convex/{Subgradient,WeakLowerSemicontinuity}.lean: convex subgradients and integral weak lower semicontinuity. | `AnalysisBase/Convex` | project |
| `P.monotone` | 1367, 2158-2346 | code | Lean4MFG AnalysisBase/Monotone/{VariationalInequality,Stampacchia}.lean: Minty variational inequality lemma and Stampacchia/Lax-Milgram. | `AnalysisBase/Monotone` | project |
| `S.monotone` | 2008-2077, 2158-2346 | sibling | Sibling StationaryMFG/Monotone/ (FerreiraGomesUcer2025): monotone operator pairing and Minty passage. | `AnalysisBase/Monotone` | sibling |
| `S.periodic-sobolev` | 1916-1926 | sibling | Sibling StationaryMFG/Periodic/{Sobolev,SobolevPoincare}.lean (FerreiraGomesUcer2025): torus W^{1,gamma} and Poincare-Wirtinger. | `AnalysisBase/Sobolev` | sibling |
| `ext:Young` | 838, 970, 1005, 1060, 1142, 1171, 1370, 1510, 2466, 2958 | external | Scalar and integral Young's inequality with delta. | `AnalysisBase/Lp` | project |
| `ext:Holder` | 1362, 1364, 2249, 2511, 2573, 3175 | external | Holder and Cauchy-Schwarz inequalities on Omega_T. | `AnalysisBase/Lp` | project |
| `ext:DCT` | 2380 | external | Lebesgue dominated convergence theorem. | `AnalysisBase/Lp` | mathlib |
| `ext:LaxMilgram` | 1367 | external | Lax-Milgram theorem for coercive continuous bilinear forms on a Hilbert space. | `AnalysisBase/FunctionalAnalysis` | project |
| `ext:Hilbert-weak-compact` | 1192-1195, 3326 | external | Weak sequential compactness in Hilbert spaces and weak lower semicontinuity of the Hilbert norm. | `AnalysisBase/FunctionalAnalysis` | project |
| `ext:Lp-weak-compact` | 831-867, 2483-2485 | external | Weak sequential compactness of bounded sets in reflexive L^p(Omega_T) (1 < p < infinity). | `AnalysisBase/Lp` | project |
| `ext:PoincareWirtinger` | 1916-1923, 2981 | external | Poincare-Wirtinger inequality on T^d integrated in time over (0,T) for zero-spatial-mean functions. | `AnalysisBase/Sobolev` | project (slice) / new-general (cylinder) |
| `ext:RieszMarkov` | 632-638, 1306-1308 | external | Riesz-Markov representation theorem for nonnegative distributions as Radon measures. | `AnalysisBase/Lp` | mathlib (adapter) |
| `step:ELEI-regularized` | 1288-1308 | unlabelled proposition | Pointwise Euler-Lagrange equation on {m+m_0>0} and distributional inequality on Omega_T for the minimizer of VP1 (%\label{ELEI}). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `step:schaefer-homotopy-bound` | 1703-1744 | unlabelled step | Uniform lambda-independent H^{2k}(Omega_T) bound on homotopy solutions (m_lambda, u_lambda) of OLA1. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `step:fixed-point-to-DMPWS1` | 1748-1800 | unlabelled step | Verification that a fixed point (m-tilde, u) of A shifted by m_0 satisfies (E1)-(E3) of Definition DMPWS1 with u_T=0. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `step:uniqueness-MP-uT0` | 1804-1869 | unlabelled step | Uniqueness of weak solutions to Problem MP with u_T=0 via cross-testing (ineqUni-1, ineqUni-2) and monotonicity. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `step:classical-uniqueness-OP` | 2421-2423 | unlabelled step | Uniqueness of classical solutions to Problem OP under strict coupling monotonicity stmono1. | `MFG/Uniqueness` | new-general |
| `step:wlsc-HJ-subsolution` | 2635-2663 | unlabelled step | Weak lower semicontinuity of int (|Du_epsilon|^2/2 - m_epsilon^r) varphi dx dt for varphi>=0 and r in (0,1] (%\label{eq:limHJ4}). | `AnalysisBase/Convex` | project (convex) / new-general |
| `gap:Morrey-cylinder` | 357, 1152-1169, 1193, 1360, 1523, 2362, 2873, 3326 | source_gap | SOURCE_GAP: Morrey embedding and compact embedding H^{2k-3}(Omega_T) -> C^{0,l}(bar Omega_T) on the periodic cylinder (0,T) x T^d. | `AnalysisBase/Sobolev` | new-general |
| `gap:GagliardoNirenberg-cylinder` | 1185-1191, 1238, 1365, 1372, 1565, 1686, 1740 | source_gap | SOURCE_GAP: Higher-order Gagliardo-Nirenberg interpolation inequality eqvp-4 on (0,T) x T^d bounding intermediate derivatives by L^2 and D_{t,x}^{2k}. | `AnalysisBase/Sobolev` | new-general |
| `gap:Rellich-cylinder` | 1602 | source_gap | SOURCE_GAP: Rellich-Kondrachov compact embedding H^{2k}(Omega_T) x H^{2k}(Omega_T) -> H^{2k-2}(Omega_T) x H^{2k-1}(Omega_T) on (0,T) x T^d. | `AnalysisBase/Sobolev` | new-general |
| `gap:Schaefer-FPT` | 1605-1616, 1744 | source_gap | SOURCE_GAP: Schaefer's fixed-point theorem on a closed convex subset X of a Banach space containing 0 (cited from [FGT1, Theorem 6.2]). | `AnalysisBase/FixedPoints` | new-general |
| `gap:ibp-cylinder-H2k` | 562-598, 943-966, 1032, 1686, 1830, 1994, 2042, 2144, 2368, 2498, 2555 | source_gap | SOURCE_GAP: Space-time and periodic spatial integration by parts for H^{2k}(Omega_T) functions on (0,T) x T^d. | `AnalysisBase/Sobolev` | new-general |
| `gap:local-lipschitz-composition` | 1542-1560, 1580-1595 | source_gap | SOURCE_GAP: Local Lipschitz composition bounds in L^2(Omega_T) for H, D_pH, and g on W^{1,infinity} x L^infinity balls (with C^1 vs m^tau caveat at m=0). | `AnalysisBase/Sobolev` | new-general |
| `gap:terminal-shift-invariance` | 1875-1890 | source_gap | SOURCE_GAP: Invariance of Assumptions Hconv-AWC1 and Hmono and equivalence of DMPWS1 under the terminal shift u - u_T. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `gap:bochner-sobolev-reflexive` | 1924-1925 | source_gap | SOURCE_GAP: Reflexivity and weak sequential compactness of the anisotropic Bochner-Sobolev space L^gamma((0,T);W^{1,gamma}(T^d)). | `AnalysisBase/TimeSpaces` | new-general |
| `gap:spatial-constancy-distribution` | 2381-2382 | source_gap | SOURCE_GAP: Distributional spatial gradient vanishing on (0,T) x T^d implies spatial constancy Phi(t,x) = mu(t) with mu in C(0,T). | `AnalysisBase/Sobolev` | new-general |
| `gap:pwsu1-uncentered-limit` | 2585-2609 | source_gap | SOURCE_GAP: Passage to the limit in int u_epsilon varphi_t in Pwsu1 cites WCWS1, which controls centered u-tilde_epsilon rather than uncentered u_epsilon. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `gap:congestion-adaptation` | 2976-2981, 3024, 3176 | source_gap | SOURCE_GAP: Sketch adaptation of Sections 4-7 to the congestion constraint m+m_0 >= epsilon and singular H(x,p,m). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `gap:density-constraint-adaptation` | 3327, 3343, 3348 | source_gap | SOURCE_GAP: Sketch adaptation of Sections 4-7 to the two-sided density constraint 0 <= m+m_0 <= M. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:CaCaCa2018` | 345 | citation | Canners, Capuani, Cardaliaguet (2018): state-constrained MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:Caines1` | 256 | citation | Huang, Malhame, Caines (2006): NCE principle. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:Caines2` | 256 | citation | Huang, Caines, Malhame (2007): LQG mean-field games. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:Cd1` | 336 | citation | Cardaliaguet (2013): long-time average of first-order MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:Cd2` | 336, 338 | citation | Cardaliaguet (2015): weak solutions for first-order MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:FG2` | 350, 875, 2935 | citation | Ferreira, Gomes (2018): stationary MFG via variational inequalities (Proposition 4.2 used at Eq9.2). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:FGT1` | 350, 1605 | citation | Ferreira, Gomes, Tada (2018): stationary Dirichlet MFG via VI (Theorem 6.2 cited for thm:SFPT). | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:FoLe07` | 2642 | citation | Fonseca, Leoni (2007): Theorem 6.54 cited for convex/concave integral lower semicontinuity in Pwsu1. | `AnalysisBase/Convex` | project (convex) |
| `cite:GP2` | 324 | citation | Gomes, Pimentel (2015): subquadratic MFG regularity. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:GPM2` | 324 | citation | Gomes, Pimentel, Sanchez-Morgado (2015): time-dependent subquadratic MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:GPM3` | 324 | citation | Gomes, Pimentel, Sanchez-Morgado (2016): time-dependent superquadratic MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:GVrt2` | 342 | citation | Gomes, Voskanyan (2015): short-time MFG with congestion. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:Gomes2015b` | 324 | citation | Gomes, Pimentel (2015): logarithmic MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:Gomes2016c` | 324 | citation | Gomes, Pimentel (2016): local regularity for MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:GraCard` | 336, 338 | citation | Cardaliaguet, Graber (2015): first-order MFG systems. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:Mayorga2018` | 346 | citation | Mayorga (2018): short-time master equation. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:OrPoSa2018` | 346 | citation | Orrieri, Porretta, Savare (2018): variational MFG planning. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:PrSa2016` | 342 | citation | Prosinski, Santambrogio (2017): congestion-penalized MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:San16` | 345 | citation | Cardaliaguet, Meszaros, Santambrogio (2016): density-constrained MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:cgbt` | 333, 338 | citation | Cardaliaguet, Garber, Porretta, Tonon (2015): degenerate second-order MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:ciranttonon` | 327 | citation | Cirant, Tonon (2017): focusing time-dependent MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:cllp13` | 313 | citation | Cardaliaguet, Lasry, Lions, Porretta (2013): long-time average with nonlocal coupling. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:graber2017sobolev` | 336 | citation | Graber, Meszaros (2017): Sobolev regularity for first-order MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:ll1` | 255, 323 | citation | Lasry, Lions (2006): stationary MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:ll2` | 255, 323 | citation | Lasry, Lions (2006): finite-horizon MFG. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:ll3` | 255, 323 | citation | Lasry, Lions (2007): mean field games. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:porretta` | 329 | citation | Porretta (2014): MFG planning problem. | `Papers/FerreiraGomesTada2021` | paper-specific |
| `cite:porretta2` | 331 | citation | Porretta (2015): weak Fokker-Planck and MFG solutions. | `Papers/FerreiraGomesTada2021` | paper-specific |

## Code evidence and limits of the dispositions

Checked against the current Lean4MFG workspace (Lean/Mathlib v4.35.0) and the `FerreiraGomesUcer2025`
analysis (`paper_registry/analysis/FerreiraGomesUcer2025.md`):

- `P.lp`: `lean/AnalysisBase/Lp/{Holder,Young,Reflexive,Duality*,Tails,TailsExamples}.lean` provides
  Hölder's and Young's inequalities (`ext:Holder`, `ext:Young`), $L^p$ reflexivity (`reflexive_lp`),
  and weak sequential compactness (`exists_subseq_weakly_tendsto_lp`) for $1 < p < \infty$ (`ext:Lp-weak-compact`).
  It does **not** include the Dunford–Pettis theorem for weak $L^1$ sequential compactness (which the paper
  encapsulates as Assumption `gwc`, verified in Remark `esth1` via $L^{\tau+1}$ reflexivity).
- `P.functional-analysis`: `lean/AnalysisBase/FunctionalAnalysis/{Reflexive,ReflexiveGeneral}.lean`
  provides weak sequential compactness of bounded sequences in reflexive Banach and Hilbert spaces and weak
  lower semicontinuity of the norm (`ext:Hilbert-weak-compact`), directly supporting the direct-method step
  in Proposition `EMVP1`.
- `P.torus`: `lean/AnalysisBase/Domains/{TorusModel,PeriodicConvolution,TorusSmoothing,TorusWeakDerivative}.lean`
  and `lean/AnalysisBase/Sobolev/{Torus,TorusPoincare,TorusDensity,TorusLattice}.lean` provide the periodic
  torus model, symmetric periodic convolution (`exah`, `esth1`, `eq:limHJ3`), spatial weak derivatives, and
  the slice Poincaré–Wirtinger inequality (`eLpNorm_sub_mean_le_deriv`, `poincare_eLpNorm`). A thin Bochner
  time-integration wrapper is still needed to lift slice Poincaré–Wirtinger to $\Omega_T = (0,T) \times \mathbb{T}^d$
  (`ext:PoincareWirtinger`).
- `P.cylinder-order1`: `lean/AnalysisBase/Sobolev/{Cylinder,CylinderGreen,CylinderTrace,CylinderTraceTheorem}.lean`
  provides the space-time cylinder measure $\Omega_T$, Fubini (`cylinder_fubini`), **first-order** weak
  time and space derivatives (`HasWeakTimeDeriv`, `HasWeakSpaceDeriv`), continuous-in-time slice traces
  (`initialTrace`, `terminalTrace`), and first-order cylinder Green identities (`green_c1`, `sobolev_time_green`,
  `sobolev_space_green_c1`). It does **not** define higher-order space-time Sobolev spaces $H^{2k}(\Omega_T)$
  for $2k > \frac{d+1}{2} + 3$, higher-order traces, Morrey's embedding (`eq:MorreyET`), Rellich–Kondrachov
  on the cylinder, or Gagliardo–Nirenberg interpolation (`eqvp-4`).
- `P.convex-wlsc`: `lean/AnalysisBase/Convex/{Subgradient,WeakLowerSemicontinuity}.lean` provides convex
  subgradient inequalities (`Hconv2`) and integral weak lower semicontinuity (`lintegral_le_liminf_of_weakly_tendsto`),
  which supports the convex gradient term in `step:wlsc-HJ-subsolution` (`Pwsu1`).
- `P.monotone`: `lean/AnalysisBase/Monotone/{VariationalInequality,Stampacchia}.lean` provides the abstract
  Minty variational inequality lemma (`strong_vi_of_weak_vi`) and Stampacchia / Lax–Milgram theorem
  (`existsUnique_stampacchia`, `ext:LaxMilgram`).
- `S.monotone` and `S.periodic-sobolev`: in the `StationaryMFG` sibling (`FerreiraGomesUcer2025`),
  `Monotone/` and `Periodic/{Sobolev,SobolevPoincare}.lean` provide stationary torus counterparts of the
  monotone Minty passage and $W^{1,\gamma}(\mathbb{T}^d)$ reflexivity/Poincaré–Wirtinger, but no time-dependent
  cylinder spaces or higher-order Sobolev theory.

## Main-theorem closures, foundational requirements, and shared nodes

### 1. Summary of target closures

| Target | Kind | Nodes in closure | `SOURCE_GAP` nodes in closure | Role in paper |
|---|---|---:|---:|---|
| `MT` | Theorem 1.7 | 75 | 7 | Existence and uniqueness of a regularized weak solution $(m_\epsilon, u_\epsilon) \in \mathcal{A} \times \mathcal{B}$ to Problem `MP`. |
| `TOP` | Theorem 1.2 | 97 | 8 | Existence of a weak solution $(m, \tilde{u}) \in L^1(\Omega_T) \times L^\gamma((0,T); W^{1,\gamma}(\mathbb{T}^d))$ to Problem `OP` via $\epsilon \to 0$ and Minty's method. |
| `ECS1` | Proposition 7.6 | 98 | 9 | Classical consistency and uniqueness for regular positive weak solutions of Problem `OP` after time-dependent gauge shift $\int_t^T \mu(s)\,ds$. |
| `Pwsm1` | Proposition 8.2 | 87 | 7 | Distributional Fokker–Planck identity for the weak limit $(m, J)$ when $H = \frac{1}{2}|p|^2$ and $g = m^r + \theta$. |
| `Pwsu1` | Proposition 8.4 | 95 | 9 | Distributional Hamilton–Jacobi subsolution inequality for sublimits when $r \in (0,1]$. |
| `frtm1` | Theorem 9.8 | 104 | 9 | Existence of a weak solution to the congestion MFG Problem `fr1` ($H(x,p,m)$ singular at $m=0$, proof sketch). |
| `frtm2` | Theorem 9.11 | 102 | 9 | Existence of a weak solution to the density-constrained MFG Problem `fr2` ($0 \le m \le M$, proof sketch). |

### 2. Closure of `MT` (Theorem 1.7 — regularized problem `MP`)

`Closure(MT)` has **75 nodes** (all of Sections 3–6 except the unreferenced remark chain `rmk:intparts`,
`rmkmEL`, `ELineq1`, `Eqdist1`, `step:ELEI-regularized`, and the Section 2 example `exah`/`esth1`).
Its proof route has four stages:

1. **A priori estimates for `MP` (`apriori1`, `apriWS1`, `apriDu1`, `aprisqrt`)**: cross-testing (E2) with
   $w = m_0 \in \mathcal{A}$ and (E3) with $v = u_T - u \in \mathcal{B}_0$, integrating by parts on
   $\Omega_T = (0,T) \times \mathbb{T}^d$ (`gap:ibp-cylinder-H2k`), and applying `Hcoer`, `Hbdd`, `Bderi`,
   `gint`, `AWC1`, and Young's inequality (`ext:Young`).
2. **Frozen-input density minimization (`VP1`, `EMVP1`, `aprimvp1`, `PVI`)**: for frozen $(m_1, u_1) \in
   \widetilde{\mathcal{A}}_0 \times \widetilde{\mathcal{B}}_0 \subset H^{2k-2}(\Omega_T) \times H^{2k-1}(\Omega_T)$,
   Morrey's embedding (`eq:MorreyET`, `gap:Morrey-cylinder`) puts the PDE drift in $L^\infty(\Omega_T)$;
   Gagliardo–Nirenberg (`eqvp-4`, `gap:GagliardoNirenberg-cylinder`) makes the unmixed $(L^2 + \dot{H}^{2k})$
   functional coercive on $H^{2k}(\Omega_T)$; Hilbert weak compactness (`ext:Hilbert-weak-compact`) and
   compact Morrey embedding into $C^{2,l}(\overline{\Omega}_T)$ give existence in $\mathcal{A}_0$;
   midpoint strict convexity (`eqvp-5`) gives uniqueness; first variation gives the variational inequality
   `VI1` (`PVI`).
3. **Frozen-input value equation (`BL1`, `ESBP1`)**: for frozen $(m_1, u_1)$, Morrey's embedding puts the
   linearized Fokker–Planck source in $L^2(\Omega_T)$, Gagliardo–Nirenberg (`eqvp-4`) gives $H^{2k}(\Omega_T)$
   coercivity of the bilinear form $B$, and the Lax–Milgram theorem (`ext:LaxMilgram`) yields a unique
   $u_1^* \in \mathcal{B}_0$.
4. **Schaefer fixed point and uniqueness (`ACC`, `thm:SFPT`, `ExiUniS1`, `MT`)**: stability of the variational
   inequality (`eq:bymin`, `eq1-6-1`) and bilinear equation (`eq:eq2-6-1`) under local Lipschitz composition
   (`gap:local-lipschitz-composition`) and `hhyp` gives continuity of $A : \widetilde{\mathcal{A}}_0 \times
   \widetilde{\mathcal{B}}_0 \to \widetilde{\mathcal{A}}_0 \times \widetilde{\mathcal{B}}_0$; uniform $H^{2k}$
   bounds (`aprimvp1`, `ESBP1`) and Rellich–Kondrachov (`gap:Rellich-cylinder`) give compactness of $A$;
   the homotopy bound (`OLA1`, `E3.1`, `step:schaefer-homotopy-bound`) and Schaefer's fixed-point theorem
   (`thm:SFPT`, `gap:Schaefer-FPT`) give existence for $u_T = 0$; cross-testing (`ineqUni-1`, `ineqUni-2`,
   `step:uniqueness-MP-uT0`) with `Hconv2` and `Hmono` gives uniqueness; finally, shifting $u$ by $u_T$
   (`gap:terminal-shift-invariance`) yields `MT`.

### 3. Closure of `TOP` (Theorem 1.2 — original problem `OP`)

`Closure(TOP)` has **97 nodes**: it contains all 75 nodes of `Closure(MT)` plus 22 additional nodes from
Sections 1, 2, and 7 (`OP`, `Highd1o`, `DAawh`, `DOPWS1`, `standing:bochner-sobolev`, `gwc`, `Defutild`,
`WCWS1`, `ext:PoincareWirtinger`, `gap:bochner-sobolev-reflexive`, `S.periodic-sobolev`, `DRF1`, `MORF`,
`Equtu`, `eq:pfe`, `P.monotone`, `S.monotone`, `vanish1`, `eq:lim1`, `eq:lim2`, `TOP`).
Its proof route adds three steps on top of `MT` (with $\sigma = 0, \xi = 0$):

1. **Spatial-mean centering and weak compactness (`Defutild`, `WCWS1`)**: defines $\tilde{u}_\epsilon(t,x) :=
   u_\epsilon(t,x) - \int_{\mathbb{T}^d} u_\epsilon(t,y)\,dy$, bounds $\|\tilde{u}_\epsilon\|_{L^\gamma(\Omega_T)}
   \le C \|Du_\epsilon\|_{L^\gamma(\Omega_T)} \le C$ via Poincaré–Wirtinger (`ext:PoincareWirtinger`) and
   `apriDu1`, extracts a weakly convergent subsequence in $L^\gamma((0,T); W^{1,\gamma}(\mathbb{T}^d))$
   (`gap:bochner-sobolev-reflexive`), and extracts $m_\epsilon \rightharpoonup m$ in $L^1(\Omega_T)$ via
   `apriWS1` and Assumption `gwc`.
2. **Spatial-mean gauge invariance (`Equtu`)**: for any test pair $(\eta, v) \in \widehat{\mathcal{A}} \times \mathcal{B}$,
   $\frac{d}{dt} \int_{\mathbb{T}^d} \eta(t,x)\,dx = 0$ and spatial periodicity imply that replacing
   $u_\epsilon$ by $\tilde{u}_\epsilon$ does not change $\langle F[\eta, v], (\eta, v) - (m_\epsilon, u_\epsilon) \rangle$.
3. **Minty passage as $\epsilon \to 0$ (`MORF`, `eq:pfe`, `vanish1`, `eq:lim1`, `eq:lim2`, `TOP`)**:
   monotonicity of $F_\epsilon$ (`MORF`) switches the evaluation point from $(m_\epsilon, u_\epsilon)$ to the
   smooth test pair $(\eta, v)$ (`eq:pfe`), `aprisqrt` and Hölder's inequality send the $O(\epsilon)$
   higher-order remainder $c_\epsilon \to 0$ (`eq:lim1`), and weak convergence (`WCWS1`) together with
   `Equtu` passes to the limit in the linear pairing $\langle F[\eta, v], (\eta, v) - (m_\epsilon, \tilde{u}_\epsilon) \rangle$
   (`eq:lim2`).

### 4. Foundational results needed, what exists, and what is shared across the three papers

| Foundational ingredient | Nodes in FGT | Needed by | Status in Lean4MFG / Mathlib | Shared with `FerreiraGomesUcer2025` (stationary) | Shared with `GomesUcer2026` (time-dependent BV) |
|---|---|---|---|---|---|
| Space-time cylinder $\Omega_T = (0,T) \times \mathbb{T}^d$, Fubini, periodic torus $\mathbb{T}^d$ | `standing:domain`, `P.torus`, `P.cylinder-order1` | `MT`, `TOP` | **Exists** (`Domains/TorusModel.lean`, `Sobolev/Cylinder.lean`) | Torus $\mathbb{T}^d$ and periodic convolution shared | Cylinder $\Omega_T$ and torus $\mathbb{T}^d$ shared |
| Higher-order cylinder Sobolev spaces $H^{2k}(\Omega_T)$, $2k > \frac{d+1}{2}+3$ | `standing:H2k`, `gap:ibp-cylinder-H2k` | `MT`, `TOP` | **Missing** (only order-1 cylinder Sobolev exists in `Sobolev/Cylinder*.lean`) | Not used (FGU regularizes in $W^{1,\gamma}(\mathbb{T}^d)$, no $H^{2k}$) | **Shared** if Gomes–Üçer `weak.exists` is proved via FGT; bypassed if `weak.exists` uses a 1st-order monotone VI |
| Morrey embedding & compact embedding $H^{2k-3}(\Omega_T) \hookrightarrow C^{0,l}(\overline{\Omega}_T)$ | `eq:MorreyET`, `gap:Morrey-cylinder` | `MT`, `TOP` | **Missing** (`new-general` in `AnalysisBase/Sobolev`) | Not used in FGU | Only via FGT regularization route |
| Gagliardo–Nirenberg interpolation on $\Omega_T$ | `eqvp-4`, `gap:GagliardoNirenberg-cylinder` | `MT`, `TOP` | **Missing** (`new-general` in `AnalysisBase/Sobolev`) | Not used in FGU | Only via FGT regularization route |
| Rellich–Kondrachov compact embedding $H^{2k}(\Omega_T)^2 \hookrightarrow H^{2k-2} \times H^{2k-1}$ | `gap:Rellich-cylinder` | `MT`, `TOP` | **Missing** (`new-general` in `AnalysisBase/Sobolev`) | Not used in FGU (Minty replaces compact embedding) | Only via FGT regularization route |
| Schaefer's fixed-point theorem on a closed convex cone | `thm:SFPT`, `gap:Schaefer-FPT` | `MT`, `TOP` | **Missing** (`new-general` in `AnalysisBase/FixedPoints`; requires Brouwer/Schauder) | Not used in FGU (uses Debrunner–Flor / Sion minimax on polytopes) | Only via FGT regularization route |
| Lax–Milgram theorem on a Hilbert subspace | `ext:LaxMilgram`, `P.monotone` | `MT`, `TOP` | **Exists** (`AnalysisBase/Monotone/Stampacchia.lean`) | Related to finite-dim / monotone VI (`Monotone/VariationalInequality.lean`) | Not directly used in GU post-existence |
| $L^p$ Hölder, Young, reflexivity, weak sequential compactness | `P.lp`, `P.functional-analysis`, `ext:Holder`, `ext:Young`, `ext:Lp-weak-compact`, `ext:Hilbert-weak-compact` | `MT`, `TOP`, `wlmJ`, `Pwsm1` | **Exists** (`AnalysisBase/Lp/*.lean`, `FunctionalAnalysis/*.lean`) | **Shared** across all sections | **Shared** across all sections |
| Slice Poincaré–Wirtinger on $\mathbb{T}^d$ & Bochner $L^\gamma((0,T); W^{1,\gamma}(\mathbb{T}^d))$ reflexivity | `ext:PoincareWirtinger`, `gap:bochner-sobolev-reflexive`, `P.torus`, `S.periodic-sobolev` | `TOP`, `Pwsu1`, `frtm1`, `frtm2` | Slice Poincaré **exists** (`Sobolev/TorusPoincare.lean`); Bochner lift `new-general` | **Shared** on $\mathbb{T}^d$ (`SobolevPoincare.lean`) | **Shared** on $\Omega_T$ (`poincare-wirtinger`, `weak.exists`) |
| Convex subgradient & integral weak lower semicontinuity | `Hconv2`, `step:wlsc-HJ-subsolution`, `P.convex-wlsc` | `MT`, `TOP`, `ECS1`, `Pwsu1` | **Exists** (`AnalysisBase/Convex/{Subgradient,WeakLowerSemicontinuity}.lean`) | **Shared** (`Hamiltonian/Monotone.lean`) | **Shared** (`rmk:cxty`, tangent / w.l.s.c. steps) |
| Minty variational-inequality passage | `MORF`, `eq:pfe`, `P.monotone`, `S.monotone` | `TOP`, `frtm1`, `frtm2` | **Exists** (`AnalysisBase/Monotone/VariationalInequality.lean`) | **Shared** (`Monotone/AbstractWeak.lean`) | **Shared** (def. of VI weak solution `def.weak.sol`) |

## `SOURCE_GAP` review and author observations

### 1. Summary of all 12 `SOURCE_GAP` nodes

| Gap node | Target(s) affected | Mathematical content invoked without local proof |
|---|---|---|
| `gap:Morrey-cylinder` | `MT`, `TOP`, `ECS1`, `Pwsm1`, `Pwsu1`, `frtm1`, `frtm2` | Morrey's embedding and compact embedding $H^{2k-3}(\Omega_T) \hookrightarrow C^{0,l}(\overline{\Omega}_T)$ ($2k > \frac{d+1}{2}+3$) on the periodic cylinder $\Omega_T = (0,T) \times \mathbb{T}^d$, giving $C^{3,l}(\overline{\Omega}_T)$ representatives for $H^{2k}(\Omega_T)$ and continuous initial/terminal traces. |
| `gap:GagliardoNirenberg-cylinder` | `MT`, `TOP`, `ECS1`, `Pwsm1`, `Pwsu1`, `frtm1`, `frtm2` | Higher-order Gagliardo–Nirenberg interpolation inequality `eqvp-4` on $\Omega_T$: $\|\partial_{t,x}^\beta w\|_{L^2(\Omega_T)}^2 \le C(\|w\|_{L^2(\Omega_T)}^2 + \|D_{t,x}^{2k} w\|_{L^2(\Omega_T)}^2)$ for all $|\beta| \le 2k$. |
| `gap:Rellich-cylinder` | `MT`, `TOP`, `ECS1`, `Pwsm1`, `Pwsu1`, `frtm1`, `frtm2` | Rellich–Kondrachov compact embedding $H^{2k}(\Omega_T) \times H^{2k}(\Omega_T) \hookrightarrow H^{2k-2}(\Omega_T) \times H^{2k-1}(\Omega_T)$ on $\Omega_T = (0,T) \times \mathbb{T}^d$, used for compactness of $A$ in `ACC`. |
| `gap:Schaefer-FPT` | `MT`, `TOP`, `ECS1`, `Pwsm1`, `Pwsu1`, `frtm1`, `frtm2` | Schaefer's fixed-point theorem (`thm:SFPT`) on a closed convex subset $X$ of a Banach space with $0 \in X$, cited from `[FGT1, Theorem 6.2]`. |
| `gap:ibp-cylinder-H2k` | `MT`, `TOP`, `ECS1`, `Pwsm1`, `Pwsu1`, `frtm1`, `frtm2` | Space-time and periodic spatial integration by parts on $\Omega_T = (0,T) \times \mathbb{T}^d$ for $H^{2k}(\Omega_T)$ functions, including endpoint cancellation $\int_{\Omega_T} ((m-m_0)u_t + m_t(u-u_T)) = 0$ and self-adjointness of $\sum_{i,j} a_{ij}(x) \partial_{x_i x_j}$ against periodic spatial tests. |
| `gap:local-lipschitz-composition` | `MT`, `TOP`, `ECS1`, `Pwsm1`, `Pwsu1`, `frtm1`, `frtm2` | Local Lipschitz Nemytskii bounds in $L^2(\Omega_T)$ for $H(x, Du)$, $D_p H(x, Du)$, and $\widehat{g}(m, \widehat{h}(\boldsymbol{m}))$ on bounded $W^{1,\infty} \times L^\infty$ balls in `ACC` (lines 1542–1595). |
| `gap:terminal-shift-invariance` | `MT`, `TOP`, `ECS1`, `Pwsm1`, `Pwsu1`, `frtm1`, `frtm2` | Verification in the proof of `MT` (lines 1875–1890) that shifting $u$ by $u_T(x)$ and replacing $(H, V, \xi)$ by $(\widehat{H}, \widehat{V}, \widehat{\xi})$ preserves Assumptions `Hconv`–`AWC1` and `Hmono` and maps `DMPWS1` bijectively to the $u_T = 0$ case. |
| `gap:bochner-sobolev-reflexive` | `TOP`, `ECS1`, `Pwsu1`, `frtm1`, `frtm2` | Reflexivity and weak sequential compactness of the anisotropic Bochner–Sobolev space $L^\gamma((0,T); W^{1,\gamma}(\mathbb{T}^d))$ for $\gamma > 1$ in `WCWS1` (lines 1924–1925). |
| `gap:spatial-constancy-distribution` | `Elam1`, `ECS1` | In `Elam1` (lines 2381–2382), deducing from $\int_{\Omega_T} \partial_{x_i} \Phi(t,x)\, \varphi(t,x)\,dx\,dt = 0$ for all $\varphi \in C_c^\infty(\Omega_T)$ and $i=1,\dots,d$ (with $\Phi \in C(\Omega_T)$) that $\Phi(t,x) = \mu(t)$ with $\mu \in C(0,T)$. |
| `gap:pwsu1-uncentered-limit` | `Pwsu1` | In Proposition `Pwsu1` (`eq:limHJ2`, lines 2585–2609), passing to the limit in $\int_{\Omega_T} u_\epsilon \varphi_t\,dx\,dt$ for $\varphi \ge 0$ with $\varphi(0,\cdot)=0$ by citing `WCWS1` for $u_\epsilon \rightharpoonup u$ in $L^2(\Omega_T)$, whereas `WCWS1` only bounds the spatial-mean-centered $\tilde{u}_\epsilon = u_\epsilon - \langle u_\epsilon \rangle(t)$. |
| `gap:congestion-adaptation` | `frtm1` | Proof-sketch adaptations in Section 9.1 (lines 2976–2981, 3024, 3176) extending Sections 4–7 to the lower-bounded cone $\mathcal{A}_{\epsilon,0} = \{m \in H^{2k} \mid m(0)=0, m+m_0 \ge \epsilon\}$ and singular Hamiltonian $H(x,p,m)$. |
| `gap:density-constraint-adaptation` | `frtm2` | Proof-sketch adaptations in Section 9.2 (lines 3327, 3343, 3348) extending Sections 4–7 to the two-sided constraint $0 \le m + m_0 \le M$ and preserving $0 \le m \le M$ a.e. under weak $L^1(\Omega_T)$ convergence. |

### 2. Neutral mathematical observations for the author

1. **Coupling regularity $g \in C^1(\mathbb{R}_0^+ \times \mathbb{R})$ vs. model examples $g(m,\theta) = m^\tau + \theta$ (`FGT-COUPLING-REGULARITY`)**:
   - Problem `OP` (line 267), Problem `MP` (line 495), Problem `fr1` (line 2716), and Problem `fr2` (line 3253) state $g \in C^1(\mathbb{R}_0^+ \times \mathbb{R})$, while the motivating examples at lines 777, 833 (`esth1`), 2437 (`exaHg`), and 2534 (`Pwsu1`) use $g(m,\theta) = m^\tau + \theta$ or $m^r + \theta$ with $\tau, r \in (0,1]$, which is not $C^1$ (or locally Lipschitz) at $m = 0$ when the exponent is in $(0,1)$.
   - In the proof of `MT`, the only place that uses smoothness of $g$ is Proposition `ACC` (lines 1518, 1542–1558), which bounds $\int_{\Omega_T} |\widehat{g}(m_1, \widehat{h}(\boldsymbol{m}_1)) - \widehat{g}(m_{1n}, \widehat{h}(\boldsymbol{m}_{1n}))|^2\,dx\,dt \le C \|m_{1n} - m_1\|_{H^{2k-2}(\Omega_T)}^2$ by invoking that $g$ is locally Lipschitz on bounded sets (where $m_1 + m_0 \ge 0$ may vanish). Note that mere continuity (or $\tau$-Hölder continuity) of $g$ on $\mathbb{R}_0^+ \times \mathbb{R}$ already suffices to prove continuity of the operator $A$ in `ACC` via dominated convergence or uniform continuity on compact ranges, without requiring $g$ to be $C^1$ or Lipschitz at $m = 0$. (In Lemma `Elam1` at line 2380, $g$ is differentiated only under the explicit hypothesis $m > 0$ in $\Omega_T$.)
2. **Uncentered $u_\epsilon$ vs. centered $\tilde{u}_\epsilon$ in Proposition `Pwsu1` (`gap:pwsu1-uncentered-limit`, lines 2533–2610)**:
   - Proposition `Pwsu1` states that if $(m,u)$ is obtained as a sublimit of $\{(m_\epsilon, u_\epsilon)\}_\epsilon$, then for every $\varphi \in H^{2k}(\Omega_T)$ with $\varphi \ge 0$ and $\varphi(0,\cdot) = 0$, $u$ satisfies the weak Hamilton–Jacobi subsolution inequality (lines 2538–2547).
   - In the proof (lines 2585–2609, `eq:limHJ2`), the text passes to the limit in $\int_0^T \int_{\mathbb{T}^d} u_\epsilon \varphi_t\,dx\,dt$ by asserting "$u_\epsilon \rightharpoonup u$ and $(u_\epsilon)_{x_i} \rightharpoonup u_{x_i}$ weakly in $L^2(\Omega_T)$ (see Lemma `WCWS1`)".
   - However, Lemma `WCWS1` (lines 1910–1925) proves boundedness and weak convergence in $L^\gamma((0,T); W^{1,\gamma}(\mathbb{T}^d))$ only for the spatial-mean-centered function $\tilde{u}_\epsilon(t,x) = u_\epsilon(t,x) - \langle u_\epsilon \rangle(t)$, via the spatial Poincaré–Wirtinger inequality. For a nonnegative test function $\varphi \ge 0$ with $\varphi(0,\cdot) = 0$ and $\varphi \not\equiv 0$, $\int_0^T \langle u_\epsilon \rangle(t) \left(\int_{\mathbb{T}^d} \varphi_t(t,x)\,dx\right) dt$ does not vanish identically unless $\int_{\mathbb{T}^d} \varphi(t,x)\,dx$ is constant in $t$ (or unless an additional uniform bound on $\langle u_\epsilon \rangle(t)$ is established).
3. **Omission of the terminal condition in Definition `DOPWS1` and role of $\widehat{\mathcal{A}}$ (`DOPWS1`, `Equtu`, `ECS1`)**:
   - In Definition `DOPWS1` (line 379) and Lemma `WCWS1` (line 1912), the terminal trace condition $u(T,x) = u_T(x)$ is commented out in the TeX source. Because test densities $\eta \in \widehat{\mathcal{A}}$ have constant spatial mass $\int_{\mathbb{T}^d} \eta(t,x)\,dx = 1$ for all $t \in [0,T]$, the Minty pairing $\langle F[\eta, v], (\eta, v) - (m, \tilde{u}) \rangle$ in (D2) is invariant under adding any function of time $\mu(t)$ to $\tilde{u}$ (Lemma `Equtu`). Consequently, `DOPWS1` determines $\tilde{u}$ only up to a function of $t$, and recovering a classical solution in Proposition `ECS1` (line 2391) requires assuming $\tilde{u}(T,\cdot) = u_T(\cdot)$ and shifting by $\int_t^T \mu(s)\,ds$ via Lemma `Elam1`.
4. **Motivating PDE `HighdRP`, boundary conditions `BCum`, and Remark `rmk:intparts` (lines 498–598)**:
   - Line 446 defines $\partial_{t,x}^{2\beta} u := \partial_{t,x}^\beta(\partial_{t,x}^\beta u)$ without an alternating sign $(-1)^{|\beta|}$. Integrating $(\partial_{t,x}^{2\beta} m) w$ by parts $|\beta| = 2k$ times in `rmk:intparts` (line 562) would introduce a factor $(-1)^{2k} = +1$ (since $|\beta| = 2k$ is even), but for multi-indices $\beta = (\beta_0, \beta_1, \dots, \beta_d)$ with $\beta_0 \ge 2$, repeated integration by parts in $t$ produces boundary terms at $t=0$ and $t=T$ involving $\partial_t^j (w - m)(0,x)$ and $\partial_t^j (w - m)(T,x)$ for $1 \le j \le \beta_0 - 1$, whereas $\mathcal{A}$ and $\mathcal{B}_0$ only constrain the $0$-th order traces $w(0,x) = m_0(x)$ and $v(T,x) = 0$.
   - Because Definition `DMPWS1`, Theorem `MT`, and Theorem `TOP` are formulated directly in terms of the symmetric bilinear form $\int (\eta w + \sum_{|\beta|=2k} \partial_{t,x}^\beta \eta \, \partial_{t,x}^\beta w)$, this affects only the informal motivation in `HighdRP`, `BCum`, and `rmk:intparts`, not any theorem or proof in Sections 3–9.
5. **Hypothesis range in `apriori1` (line 922) and `apriWS1` (line 1027)**:
   - Both propositions state "suppose that Assumptions `Hcoer`–`gint` hold", which includes Assumption `hhyp` (even though `hhyp` is not used in Section 3, as noted in the author's commented margin note at line 923). Conversely, Assumption `AWC1` ($\int m g(m,h(\boldsymbol{m})) \ge -C$) is used in `apriDu1` (line 1060), `aprisqrt` (line 1085), and `ExiUniS1` (line 1704).
6. **Minor typographical slips in `FGT_Jan2020.tex` (harmless to the mathematical arguments)**:
   - Line 783 (`gint`): `\int_{0^T}` instead of `\int_0^T`.
   - Lines 1361 and 1369 (`ESBP1` proof): writes $m+\widehat{\sigma}$ and $m$ instead of $m_1+\widehat{\sigma}$ and $m_1$.
   - Lines 1584 and 1587 (`ACC` proof, `eq:eq2-6-1`): line 1584 writes $\sigma$ instead of $\widehat{\sigma} = \sigma + m_0$; line 1587 omits the exponent `$^2$` on $\|u_1^* - u_n^*\|_{H^{2k}(\Omega_T)}^2$ and writes $u_n^*$ for ${u_1}_n^*$.
   - Line 1721 (`ExiUniS1` proof): writes $\ge \frac{C}{2} - C_\delta \|m_0\|_\infty$ instead of $\ge -\frac{C}{2} - C_\delta \|m_0\|_\infty$.
   - Lines 1836 and 1868 (`ExiUniS1` uniqueness proof): line 1836 writes $(m_2 - m_2)^2$ and $\partial_{t,x}^\beta m_2 - \partial_{t,x}^\beta m_2$ instead of $m_1 - m_2$; line 1868 writes $(m_1, u_2) = (m_2, u_2)$ instead of $(m_1, u_1) = (m_2, u_2)$.
   - Line 2372 (`Elam1` proof, `Meq1`): writes $g(m+\delta\varphi, h(\boldsymbol{m}+\delta\boldsymbol{\varphi}))$ instead of $g(m+\delta\varphi_{x_i}, h(\boldsymbol{m}+\delta\boldsymbol{\varphi}_{x_i}))$ when perturbing by $\eta = m + \delta \varphi_{x_i}$.
   - Line 2440 (`prowsOP`): writes $\|\zeta\|_{L^2(\mathbb{T}^d)} = 1$ whereas Section 2 (line 722 and `esth1` line 840) uses $\|\zeta\|_{L^1(\mathbb{T}^d)} = 1$.
   - Line 3231 (`frtm1` proof): writes $u$ instead of $\tilde{u}$ in the final Minty limit display.
   - Line 3346 (`frtm2` proof): writes $(m_\epsilon, u_\epsilon)$ instead of $(m_\epsilon, \tilde{u}_\epsilon)$ and $W^{1\gamma}$ instead of $W^{1,\gamma}$.

## Comparison with the earlier time-dependent scoping table

Checking `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md` against the
complete line-by-line dependency graph of `FGT_Jan2020.tex`:

1. **Confirmed**: FGT's proof of `TOP` (Sections 1–7, ~2,100 lines of TeX) has a much shorter paper-specific
   combinatorial core than Gomes–Üçer's post-existence regularity/equivalence/uniqueness chain, but its
   regularized existence theorem `MT` shifts the foundational burden onto **higher-order space-time Sobolev
   theory on the cylinder $\Omega_T = (0,T) \times \mathbb{T}^d$** ($H^{2k}(\Omega_T)$ with $2k > \frac{d+1}{2}+3$,
   Morrey `eq:MorreyET`, Gagliardo–Nirenberg `eqvp-4`, Rellich–Kondrachov `gap:Rellich-cylinder`, and
   Schaefer's fixed-point theorem `thm:SFPT`).
2. **Refined**:
   - In Lean4MFG today, **first-order** cylinder Sobolev spaces, traces, and Green identities (`P.cylinder-order1`),
     torus Poincaré–Wirtinger (`P.torus`), $L^p$ reflexivity (`P.lp`), and Stampacchia/Lax–Milgram (`P.monotone`)
     are already proved on `main`. Thus the remaining foundational gap for FGT's `MT` is specifically the
     **higher-order** cylinder layer ($H^{2k}(\Omega_T)$ for $k \ge 3$, Morrey, Gagliardo–Nirenberg, Rellich)
     plus Schaefer's fixed-point theorem (`AnalysisBase/FixedPoints`) and the Bochner lift
     $L^\gamma((0,T); W^{1,\gamma}(\mathbb{T}^d))$ (`AnalysisBase/TimeSpaces`).
   - Conversely, `TOP` depends on `MT` only through the existence of $(m_\epsilon, u_\epsilon) \in \mathcal{A} \times \mathcal{B}$
     satisfying `DMPWS1` (or, even more simply, through the regularized variational inequality `eq:pfe` and
     the a priori bounds `apriWS1`, `apriDu1`, `aprisqrt`). If `MT` is taken as an interface boundary, the
     entire $\epsilon \to 0$ passage in Section 7 (`WCWS1`, `MORF`, `Equtu`, `TOP`) uses only 22 additional
     nodes and requires no Morrey, Rellich, Gagliardo–Nirenberg, or Schaefer fixed-point theorem beyond
     those already inside `MT`.

## Exact closure membership and validation

`MT` has 75 nodes in its closure, `TOP` has 97, `ECS1` has 98, `Pwsm1` has 87, `Pwsu1` has 95, `frtm1` has
104, and `frtm2` has 102.

| Node | Kind | Chapter | Disposition | `MT` | `TOP` | `ECS1` | `Pwsm1` | `Pwsu1` | `frtm1` | `frtm2` |
|---|---|---|---|---|---|---|---|---|---|---|
| `intro` | section | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `OP` | problem | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | yes | no | no | no | yes |
| `Highd1o` | equation | `MFG/Systems` | new-general | no | yes | yes | no | no | no | yes |
| `DAa` | definition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `DAawh` | definition | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | yes | no | no | yes | yes |
| `DAa0` | definition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `DBb` | definition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `DBb0` | definition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `DOPWS1` | definition | `MFG/Weak` | new-general | no | yes | yes | no | no | no | yes |
| `DRF2` | equation | `MFG/Weak` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `TOP` | theorem | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | no | no | no | no | yes |
| `MP` | problem | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `HighdRP` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `BCum` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `DMPWS1` | definition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `rmk:intparts` | remark | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `rmkmEL` | remark | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `ELineq1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `Eqdist1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `MT` | theorem | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `Ass` | section | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `Hconv` | assumption | `MFG/Systems` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `Hconv2` | remark | `AnalysisBase/Convex` | project (adapter) | yes | yes | yes | yes | yes | yes | yes |
| `Hcoer` | assumption | `MFG/Systems` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `Hbdd` | assumption | `MFG/Systems` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `Bderi` | assumption | `MFG/Systems` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `exah` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | yes | yes | no | no |
| `hhyp` | assumption | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `hFD` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `hbounds` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `gint` | assumption | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `AWC1` | assumption | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `gwc` | assumption | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | yes | yes | yes | yes | yes |
| `esth1` | remark | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | yes | yes | no | no |
| `Hmono` | assumption | `MFG/Weak` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `Prows` | section | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `apriori1` | proposition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `aprimu` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `E3.2` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `apriWS1` | proposition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `apriDu1` | corollary | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | yes | yes | yes | yes | yes |
| `aprisqrt` | corollary | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | yes | yes | yes | no | yes |
| `VP` | section | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `defImu` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `VP1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `EMVP1` | proposition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `Bvp1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `eq:MorreyET` | equation | `AnalysisBase/Sobolev` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `eqvp-3` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `eqvp-4` | equation | `AnalysisBase/Sobolev` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `eqvp-5` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `aprimvp1` | corollary | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `PVI` | proposition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `VI1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `BF` | section | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `defBfmu` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `BL1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `ESBP1` | proposition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `PfMT1` | section | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `OpeA` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `ACC` | proposition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `eq:bymin` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `eq1-6-1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `eq:bounds` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `eq:eq2-6-1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `thm:SFPT` | theorem | `AnalysisBase/FixedPoints` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `ExiUniS1` | proposition | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `OLA1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `E3.1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `ineqUni-1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `ineqUni-2` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `PfMT2` | section | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `Defutild` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | yes | no | yes | yes | yes |
| `WCWS1` | lemma | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | yes | no | yes | yes | yes |
| `DRF1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | no | no | no | yes | yes |
| `PAm` | lemma | `PDEBase/FokkerPlanck` | new-general | no | no | yes | no | no | no | no |
| `Dst1` | equation | `PDEBase/FokkerPlanck` | new-general | no | no | yes | no | no | no | no |
| `MORF` | lemma | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | no | no | no | no | yes |
| `rmmono1` | remark | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `Equtu` | lemma | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | no | no | no | yes | yes |
| `eq:pfe` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | no | no | no | no | yes |
| `vanish1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | no | no | no | yes | yes |
| `eq:lim1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | no | no | no | no | yes |
| `eq:lim2` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | yes | no | no | no | no | yes |
| `Elam1` | lemma | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | yes | no | no | no | no |
| `Meq2` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | yes | no | no | no | no |
| `Meq1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | yes | no | no | no | no |
| `ECS1` | proposition | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | yes | no | no | no | no |
| `stmono1` | equation | `MFG/Uniqueness` | new-general | no | no | yes | no | no | no | no |
| `prowsOP` | section | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `exaHg` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | yes | yes | no | no |
| `wlmJ` | lemma | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | yes | no | no | no |
| `lem81a` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | yes | no | no | no |
| `lem81b` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | yes | no | no | no |
| `Pwsm1` | proposition | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | yes | no | no | no |
| `eq:weakFP` | equation | `PDEBase/FokkerPlanck` | new-general | no | no | no | yes | no | no | no |
| `Pwsu1` | proposition | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | yes | no | no |
| `eq:subsHJ` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | yes | no | no |
| `eq:limHJ1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | yes | no | no |
| `eq:limHJ2` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | yes | no | no |
| `eq:limHJ3` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | yes | no | no |
| `Secfr` | section | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `fr1` | problem | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | yes | no |
| `dwsfr1` | definition | `MFG/Weak` | new-general | no | no | no | no | no | yes | no |
| `DFfr1` | equation | `MFG/Weak` | new-general | no | no | no | no | no | yes | no |
| `Hconvc` | assumption | `MFG/Systems` | new-general | no | no | no | no | no | yes | no |
| `Hcoer2` | assumption | `MFG/Systems` | new-general | no | no | no | no | no | yes | no |
| `Hbdd2` | assumption | `MFG/Systems` | new-general | no | no | no | no | no | yes | no |
| `Bderi2` | assumption | `MFG/Systems` | new-general | no | no | no | no | no | yes | no |
| `Hmono2` | assumption | `MFG/Weak` | new-general | no | no | no | no | no | yes | no |
| `frtm1` | theorem | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | yes | no |
| `rpMFGfr1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | yes | no |
| `Eq9.1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | yes | no |
| `Eq9.2` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | yes | no |
| `fr1vp` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | yes | no |
| `fr1eq1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | yes | no |
| `fr1eq2` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | yes | no |
| `fr1eq3` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | yes | no |
| `fr2` | problem | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | yes |
| `dwsfr2` | definition | `MFG/Weak` | new-general | no | no | no | no | no | no | yes |
| `frtm2` | theorem | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | yes |
| `fr2vp1` | equation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | yes |
| `standing:domain` | standing | `AnalysisBase/Domains` | project | yes | yes | yes | yes | yes | yes | yes |
| `standing:data` | standing | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `standing:H2k` | standing | `AnalysisBase/Sobolev` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `standing:bochner-sobolev` | standing | `AnalysisBase/TimeSpaces` | new-general | no | yes | yes | no | no | no | yes |
| `P.lp` | code | `AnalysisBase/Lp` | project | yes | yes | yes | yes | yes | yes | yes |
| `P.functional-analysis` | code | `AnalysisBase/FunctionalAnalysis` | project | yes | yes | yes | yes | yes | yes | yes |
| `P.torus` | code | `AnalysisBase/Sobolev` | project | yes | yes | yes | yes | yes | yes | yes |
| `P.cylinder-order1` | code | `AnalysisBase/Sobolev` | project | yes | yes | yes | yes | yes | yes | yes |
| `P.convex-wlsc` | code | `AnalysisBase/Convex` | project | yes | yes | yes | yes | yes | yes | yes |
| `P.monotone` | code | `AnalysisBase/Monotone` | project | yes | yes | yes | yes | yes | yes | yes |
| `S.monotone` | sibling | `AnalysisBase/Monotone` | sibling | no | yes | no | no | no | no | yes |
| `S.periodic-sobolev` | sibling | `AnalysisBase/Sobolev` | sibling | no | yes | yes | no | yes | yes | yes |
| `ext:Young` | external | `AnalysisBase/Lp` | project | yes | yes | yes | yes | yes | yes | yes |
| `ext:Holder` | external | `AnalysisBase/Lp` | project | yes | yes | yes | yes | yes | yes | yes |
| `ext:DCT` | external | `AnalysisBase/Lp` | mathlib | no | no | yes | no | no | no | no |
| `ext:LaxMilgram` | external | `AnalysisBase/FunctionalAnalysis` | project | yes | yes | yes | yes | yes | yes | yes |
| `ext:Hilbert-weak-compact` | external | `AnalysisBase/FunctionalAnalysis` | project | yes | yes | yes | yes | yes | yes | yes |
| `ext:Lp-weak-compact` | external | `AnalysisBase/Lp` | project | no | no | no | yes | yes | no | no |
| `ext:PoincareWirtinger` | external | `AnalysisBase/Sobolev` | project (slice) / new-general (cylinder) | no | yes | yes | no | yes | yes | yes |
| `ext:RieszMarkov` | external | `AnalysisBase/Lp` | mathlib (adapter) | no | no | no | no | no | no | no |
| `step:ELEI-regularized` | unlabelled proposition | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `step:schaefer-homotopy-bound` | unlabelled step | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `step:fixed-point-to-DMPWS1` | unlabelled step | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `step:uniqueness-MP-uT0` | unlabelled step | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `step:classical-uniqueness-OP` | unlabelled step | `MFG/Uniqueness` | new-general | no | no | yes | no | no | no | no |
| `step:wlsc-HJ-subsolution` | unlabelled step | `AnalysisBase/Convex` | project (convex) / new-general | no | no | no | no | yes | no | no |
| `gap:Morrey-cylinder` | source_gap | `AnalysisBase/Sobolev` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `gap:GagliardoNirenberg-cylinder` | source_gap | `AnalysisBase/Sobolev` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `gap:Rellich-cylinder` | source_gap | `AnalysisBase/Sobolev` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `gap:Schaefer-FPT` | source_gap | `AnalysisBase/FixedPoints` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `gap:ibp-cylinder-H2k` | source_gap | `AnalysisBase/Sobolev` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `gap:local-lipschitz-composition` | source_gap | `AnalysisBase/Sobolev` | new-general | yes | yes | yes | yes | yes | yes | yes |
| `gap:terminal-shift-invariance` | source_gap | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `gap:bochner-sobolev-reflexive` | source_gap | `AnalysisBase/TimeSpaces` | new-general | no | yes | yes | no | yes | yes | yes |
| `gap:spatial-constancy-distribution` | source_gap | `AnalysisBase/Sobolev` | new-general | no | no | yes | no | no | no | no |
| `gap:pwsu1-uncentered-limit` | source_gap | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | yes | no | no |
| `gap:congestion-adaptation` | source_gap | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | yes | no |
| `gap:density-constraint-adaptation` | source_gap | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | yes |
| `cite:CaCaCa2018` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:Caines1` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:Caines2` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:Cd1` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:Cd2` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:FG2` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | yes | no |
| `cite:FGT1` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | yes | yes | yes | yes | yes | yes | yes |
| `cite:FoLe07` | citation | `AnalysisBase/Convex` | project (convex) | no | no | no | no | yes | no | no |
| `cite:GP2` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:GPM2` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:GPM3` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:GVrt2` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:Gomes2015b` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:Gomes2016c` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:GraCard` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:Mayorga2018` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:OrPoSa2018` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:PrSa2016` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:San16` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:cgbt` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:ciranttonon` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:cllp13` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:graber2017sobolev` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:ll1` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:ll2` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:ll3` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:porretta` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |
| `cite:porretta2` | citation | `Papers/FerreiraGomesTada2021` | paper-specific | no | no | no | no | no | no | no |

The following self-contained check reproduces the counts above and verifies that all 122 active labels in
`FGT_Jan2020.tex` are present at their exact source lines, every CSV endpoint is a declared node, there are
no duplicate `(from,to,kind)` rows, and the graph is a strict DAG:

```python
import csv, hashlib, re
from collections import defaultdict, deque

tex_path = "literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex"
md_path = "paper_registry/analysis/FerreiraGomesTada2021-graph.md"
csv_path = "paper_registry/analysis/FerreiraGomesTada2021-graph.csv"

raw = open(tex_path, "rb").read()
assert hashlib.sha256(raw).hexdigest() == "efde4e289f2892bc7c20d59b406a3417d85cd44a6aa2e378d046f17e75266d12"
tex_lines = raw.decode("utf-8").splitlines()
assert len(tex_lines) == 3571

active_labels = []
for idx, line in enumerate(tex_lines, 1):
    m_c = re.search(r"(?<!\\)%", line)
    act = line[:m_c.start()] if m_c else line
    for m in re.finditer(r"\\label\{([^}]+)\}", act):
        active_labels.append((m.group(1), idx))
assert len(active_labels) == 122

md_text = open(md_path, encoding="utf-8").read()
declared_nodes = set()
labelled_in_md = []
in_labelled = False
for line in md_text.splitlines():
    if line.startswith("## Labelled nodes"):
        in_labelled = True
    elif line.startswith("## ") and not line.startswith("## Labelled nodes"):
        in_labelled = False
    m = re.match(r"^\|\s*`([^`]+)`\s*\|\s*([0-9]+|[0-9,\s\-]+)\s*\|", line)
    if m:
        declared_nodes.add(m.group(1))
        if in_labelled:
            labelled_in_md.append((m.group(1), int(m.group(2))))

assert labelled_in_md == active_labels

rows = list(csv.DictReader(open(csv_path, encoding="utf-8")))
seen = set()
rev = defaultdict(set)
adj = defaultdict(set)
indeg = defaultdict(int)
edge_nodes = set()
for r in rows:
    u, v, k = r["from"], r["to"], r["kind"]
    assert u in declared_nodes and v in declared_nodes, (u, v)
    assert (u, v, k) not in seen, (u, v, k)
    seen.add((u, v, k))
    rev[v].add(u)
    if v not in adj[u]:
        adj[u].add(v)
        indeg[v] += 1
    edge_nodes.update([u, v])

q = deque([n for n in edge_nodes if indeg[n] == 0])
vis = 0
while q:
    x = q.popleft()
    vis += 1
    for y in adj[x]:
        indeg[y] -= 1
        if indeg[y] == 0:
            q.append(y)
assert vis == len(edge_nodes)

def anc(t):
    s, dq = {t}, deque([t])
    while dq:
        cur = dq.popleft()
        for p in rev[cur]:
            if p not in s:
                s.add(p)
                dq.append(p)
    return s

assert {t: len(anc(t)) for t in ["MT", "TOP", "ECS1", "Pwsm1", "Pwsu1", "frtm1", "frtm2"]} == {
    "MT": 75, "TOP": 97, "ECS1": 98, "Pwsm1": 87, "Pwsu1": 95, "frtm1": 104, "frtm2": 102
}
print("OK:", len(declared_nodes), "nodes,", len(rows), "edges")
```
