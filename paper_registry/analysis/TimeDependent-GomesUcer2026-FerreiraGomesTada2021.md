# Time-dependent papers: scoping report for Lean4MFG
Read-only analysis, 1 November 2026. Theorem statements and definitions were read from the tex. Proofs were read selectively, as noted, and were not refereed. Nothing was elaborated in Lean. "Not found" means not found by my searches of Mathlib v4.35.0 (text and name greps only, not the shape scans used in `docs/LP_INVENTORY.md`). Sibling code is at Lean v4.30.0-rc2, and its porting cost at v4.35.0 is unmeasured.

**Conclusions first.**

- **Neither paper needs Lions–Magenes or Aubin–Lions, or real Bochner theory.** Those appear only in `appendices.tex` of (a), which `main.tex` does not include. The `TimeSpaces` row of `book.md` is therefore not what these papers need.
- **(a) needs** the isotropic Sobolev space W^{1,γ}((0,T)×T^d) with time traces, and BV((0,T)×T^d) with Du ∈ L^1. `book.md` has no BV chapter.
- **(b) needs** H^{2k}((0,T)×T^d) with Morrey, Rellich and Gagliardo–Nirenberg on a domain with boundary in t, and it uses a fixed-point theorem not found in Mathlib.
- **Recommendation:** (a) is the better first target, starting with `weak.exists`, pinned to a fixed tex hash. Details are in Assessment.

## (a) Gomes–Üçer, `literature/papers/GomesUcer2026/main.tex`

Version read: sha256 begins `892a464d8a4cdec8`, modified 1 Nov 2026 05:55.

Setting: Q=(0,T)×T^d. H: Q×R^d×R_0^+→R is Lebesgue measurable, with H and D_pH continuous in (p,m) for a.e. (t,x). m_0∈C(T^d;R_0^+), not assumed positive or of unit mass. u_T∈C^1(T^d). The system is −u_t+H(t,x,Du,m)=0, m_t−div(mD_pH)=0, m(0)=m_0, u(T)=u_T (`mfg`).

### 1. Main results
**Definitions.**

- `def.strong.sol` (MFG-solution): (m,u)∈L^1×BV(Q) with integrability `basic-integrability`; −u_t+H≤0 distributionally, with equality for u_t^ac a.e. on {m>0} (`def:hjb-strong`); weak transport `def:transport-strong` against φ∈C^1(Q̄) with φ(T)=0; u(T)≤u_T in trace; and inequality `def:singular-and-terminal`.
- `def.weak.sol` (VI-solution): (m,u)∈L^1×BV(Q), Du∈L^1, and `weak-sol` for all (μ,υ)∈C(Q̄;R_0^+)×C^1(Q̄) with μ(0)=m_0, υ(T)=u_T.
- `def:u-classes-at-given-m`: the classes 𝒰(m) and 𝒮(m).

**Theorems.**

| Label | Hypotheses | Conclusion |
|---|---|---|
| `weak.exists` | `onH.monotone`, `onH.powergrowth`, and one of `onH.Lagrangianlowerbound` / `onm0.lowerbound` | A VI-solution exists with m∈L^β, Du∈L^α, (u_t)^-∈L^{β'}, and the uniform shift bound `integrability.further.mdu`. With `onH.high-order-p.has-no-m` also, (−u_t+H(t,x,Du,0))^+∈L^{β'} (`integrability.further.H`) |
| `weak.is.strong` | `onH.monotone`, `onH.powergrowth`, `onH.highest-order-p.has-no-txm` | Any VI-solution with all five bounds, however constructed, is an MFG-solution |
| `maximal-u-exists` (I) | As above, plus `onH.high-order-p.has-no-m` and `onH.remedy-bound`; m with 𝒰(m)≠∅ | A unique u*∈𝒰(m) dominates 𝒮(m) a.e. 𝒰(m) is exactly the u∈𝒮(m) with u=u* a.e. on {m>0} and u(0,·)=u*(0,·) a.e. on {m_0>0} |
| `maximal-u-exists` (II) | As above, plus `onH.strict-monotone` and `onH.high-order-pm.has-no-tx` | At most one m∈L^β has 𝒰(m)≠∅ |
| `strong.exists` (corollary) | `onH.strict-monotone`, `onH.powergrowth`, `onH.high-order-pm.has-no-tx`, one of A/B | A unique pair (m,u) is an MFG-solution with the bounds and maximal among such solutions. Any other has m'=m, u'≤u, equality on {m>0} and at t=0 on {m_0>0} |

`strong.is.weak` is the easy converse, needing only `onH.monotone`. `lem:H0fg-implies` with the examples of Section `sec:example` gives non-vacuity.

**Assumptions, with α,β>1, β'=β/(β−1), V∈L^{β'}(Q), V≥1.**

| Label | Content |
|---|---|
| `onH.monotone` | Pointwise Lasry–Lions inequality `hmon` |
| `onH.strict-monotone` | `hmon` strict when m_1≠m_2 |
| `onH.powergrowth` | H(t,x,0,m)≤−m^{β−1}/C+CV; \|D_pH\|≤C(\|p\|^{α−1}+m^{(α−1)(β−1)/α}+V^{(α−1)/α}); H≥\|p\|^α/C−C(m^{β−1}+V) |
| `onH.high-order-p.has-no-m` | \|H(·,p,m)−H(·,p,0)\|≤C(\|p\|^{α(β−1)/β}+m^{β−1}+V) |
| `onH.remedy-bound` | Deviation between two points (t,x),(t',x') at m=0, same power |
| `onH.highest-order-p.has-no-txm` | \|H(t,x,p,m)−H(t',x',p,0)\|≤CR(m)(\|p\|^α+V+V')^{1−1/C} |
| `onH.high-order-pm.has-no-tx` | Triple deviation `eq:H.triple-deviation`. Implies the previous three (`rmk:last-deviation-implies-the-earlier-two`) |
| `onH.Lagrangianlowerbound` (1A) | esssup H(t,x,0,0)<∞ |
| `onm0.lowerbound` (1B) | m_0>0 everywhere |

### 2. Infrastructure needed
The time-dependent spaces actually used:
- **Regularized level.** X=L^β(Q)×W^{1,γ}_T(Q), γ=αβ', with W^{1,γ}_T={ν∈W^{1,γ}(Q): ν(T)=0} (Section `sec:proof-weak-exists`). This is isotropic Sobolev on the cylinder, equivalently W^{1,γ}(0,T;L^γ(T^d))∩L^γ(0,T;W^{1,γ}(T^d)), but the paper never uses the Bochner form. It needs the trace on every slice {s}×T^d (`u.upper.beta'-uniform-in-time`).
- **Limit level.** BV(Q) with Du∈L^α(Q) and u_t a finite measure with (u_t)^-∈L^{β'}, with one-sided traces at each s (`u(s^-,·)`, `u(s^+,·)`), and weak-* compactness.

**Mathlib results used throughout:** `MeasureTheory.Measure.prod`, `integrable_prod_iff`, and Fubini on product measure.

| # | Prerequisite | Book chapter | State |
|---|---|---|---|
| 1 | Encoding of Q: functions periodic in x on an interval in t, with L^p(Q) | `Domains`, `Lp` | **Missing.** Depends on the torus trial, which plans only for T^d. Sibling: `stVolumeOn` (`TimeDependent/Mollifier.lean:1516`), `eLpNorm_stVolumeOn_rpow` (1603), `spacetimeIntegral` and curried encoding (`TimeDependent/Defs.lean:83`) |
| 2 | Dual, reflexivity, weak sequential compactness of L^p(Q), 1<p<∞ | `Lp` | Finite-measure sources per `docs/LP_INVENTORY.md`, restated for abstract finite μ as that document recommends. Cube-only form is not enough. Not yet in Lean4MFG (it has `Lp/Holder`, `Lp/Tails` only) |
| 3 | Test class C^1(Q̄) periodic in x, with cases vanishing at t=T or t=0 | `Domains` | Sibling: `SmoothPeriodicST` (`TimeDependent/Defs.lean:199`), which is C^∞; C^1 is new |
| 4 | W^{1,γ}(Q), W^{1,γ}_T(Q): Banach, reflexive, separable dual | `Sobolev` | **Missing** on Q. Pattern: `SobolevPerLp` (`Periodic/Sobolev.lean:741`, a product of Lp's), `IsReflexiveNormedSpace.prod`/`.pi` (`Periodic/Reflexive.lean:116,170`), `strongDual_prod_separable` (`Periodic/Separability.lean:211`) |
| 5 | Slice traces of W^{1,γ}(Q) on every {s}×T^d, Green formula with C^1 and with W^{1,γ} | `Sobolev`/`TimeSpaces` | **Missing.** Tools: `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `.integral_mul_deriv_eq_deriv_mul` (real-valued). Sibling near-tool: `ae_eq_zero_of_spacetimeIntegral_moment_eq_zero` (`TimeDependent/Uniqueness.lean:7906`). See the note below the table |
| 6 | Sobolev lattice: (φ)^-∈W^{1,γ}, its derivatives; chain rule for Lipschitz functions (used in `prop:uepsi-lower-bound-A`) | `Sobolev` | **Missing.** No `HasWeakDerivPer` lemma for max, abs or positive part found in `StationaryMFG/Periodic`; not found in Mathlib |
| 7 | Poincaré on W^{1,γ}_T for coercivity | `Sobolev` | Missing on Q, but immediate from the FTC representative (note below). Spatial slice: `Periodic/Poincare.lean`, `Periodic/SobolevPoincare.lean` |
| 8 | Abstract monotone VI: `thm:monotone.abstract-weak`, affine form | `Monotone`, `FixedPoints` | Sibling: `monotone_abstract_weak` (`Monotone/AbstractWeak.lean:160`), `hemicont_upgrade` (`Monotone/HemicontUpgrade.lean:84`), definitions in `Operator.lean:64`, `Coercive.lean:80`, `Hemicontinuous.lean:60`. Instance at `FiniteConvexHullWeakVI.lean:533` via Mathlib's `Sion.exists_isSaddlePointOn` (`Topology/Sion.lean:545`), so no Brouwer. The affine shift is one line in the paper |
| 9 | Carathéodory (Nemytskii) measurability and growth for H(t,x,Dυ,μ), hemicontinuity by DCT | `Systems` | Sibling pattern: `Theorems/SimplePower/Hemicontinuity.lean` (5,524 lines). I did not check how much depends on the stationary H signature |
| 10 | Pointwise consequences of monotonicity and growth (`rmk:cxty`, `res:H.upper.simple`, `dphdotp-minus-h.lower.bound`) | `Systems` | Sibling: `Hamiltonian/Estimates.lean`, `Hamiltonian/Monotone.lean`, `PaperPowerGrowth.lean:19`, for H(x,p,m). (a) cites FGU Lemma 2.11 and Remark 2.12; I did not map these numbers to Lean labels |
| 11 | Finite signed Radon measures on Q and T^d; weak-* compactness | `Lp` or a BV chapter | Partial. `RealRMK.rieszMeasure` is positive functionals only; `WeakDual.isSeqCompact_closedBall`. Signed C(K)* = M(K) not found. It can likely be avoided, since ((u_ε)_t)^+ and the positive and negative parts of traces are positive, but the paper uses M(T^d) for u_0 |
| 12 | Lebesgue decomposition du_t=u_t^ac dxdt+du_t^s, signs | `Lp` | **In Mathlib:** `SignedMeasure.singularPart`, `SignedMeasure.rnDeriv` (`VectorMeasure/Decomposition/Lebesgue.lean:119,156`), `Measure.rnDeriv` |
| 13 | BV(Q) definition, with Du∈L^1 and u_t a measure | No chapter in `book.md` | **Missing.** Mathlib has 1D only: `BoundedVariationOn`, `BoundedVariationOn.vectorMeasure`. Multi-D BV not found |
| 14 | BV traces at t=0, T and one-sided at s; order preservation; Lipschitz compatibility; trace Green formula | No chapter | **Missing.** Paper uses them without statement. 1D tools in Mathlib: `vectorMeasure_bilinear_comp_eq`, `setIntegral_Icc_rightLim_vectorMeasure_eq_sub` and relatives (`VectorMeasure/IntegrationByParts.lean`) |
| 15 | BV compactness: bounded ⇒ L^1-convergent subsequence on Q | No chapter | **Missing.** Needs Kolmogorov–Riesz at **p=1** on the cylinder. Inventory: the source has 1<p, and p=1 is a "local change". The torus and subset forms have no existing statement |
| 16 | Poincaré–Wirtinger trace inequality for BV(Q): ‖u‖_{L^1}≲\|u_t\|(Q)+‖Du‖+‖u(T)‖ | No chapter | **Missing.** Used in the limit and in `strong-ae-stable`. Short by FTC on lines given 14 |
| 17 | `lem:dense.restr-cont`: continuous approximation with prescribed values on a compact set, a.e. for finite measures | `Lp` | Paper-proved, from Urysohn, Tietze and regularity. Mathlib has the tools (`Topology/TietzeExtension.lean`). Statement not found |
| 18 | `lem:HL-max-analogue-weak-1-1`: weak (1,1) for one-sided anisotropic cylinders | `Lp` | **Missing**, paper-proved. Tool: `Vitali.exists_disjoint_subfamily_covering_enlargement` (`Covering/Vitali.lean:59`), which takes general families. Hardy–Littlewood not found. `IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub` covers balls only, not these cylinders |
| 19 | `lem:mollification-convergence-with-adapted.Lebesgue` | `Lp` or paper | **Missing**, paper-proved |
| 20 | One-sided space-time mollification `eq:upsilon-mollified`, convergence in L^α and of initial trace (`lem:trace-approx`) | `Sobolev` or paper | Sibling, partly: `psiRho`, `phiRho`, `timeConvST`, `timeConv_adjoint` (`TimeDependent/Mollifier.lean:204,208,350,382`), `zeroExtend` (462), spatial `mollifiedApprox`. Different kernel; BV input is new |
| 21 | Weak lsc of ∫θ\|p\|^α (`proof of integrability.further.mdu`) | `Convex` | Not found (Mazur's lemma not found). Direct by the tangent inequality |
| 22 | Vitali convergence, Fatou, reverse Fatou | `Lp` | **In Mathlib:** `tendsto_Lp_finite_of_tendsto_ae`, `lintegral_liminf_le'`. Reverse Fatou follows by subtraction; I did not search for it by name |
| 23 | `lub-lemma`: countable sup realizing the a.e. supremum of a family | `Lp` | Statement not found. Paper states it without proof, adapting Bogachev. Short |
| 24 | `lem:bv-chain`, `cor:bv-chain`: D max(u_1,u_2)=hDu_1+(1−h)Du_2, {0<h<1} null | No chapter | **Missing.** Paper cites Ambrosio–Fusco–Pallara and gives no proof. Approximate limits and jump sets not found in Mathlib. Needed only for `max-of-subsolutions`, hence only for `maximal-u-exists` |

**Note on rows 5 and 7 (my suggestion, not in the paper).** W^{1,γ}_T can be defined by integration by parts against test functions vanishing only at t=0. That builds in ν(T)=0 without trace theory and makes closedness immediate. Then ν(s,x)=−∫_s^T ν_t(t,x)dt is a representative, which gives all slice traces and the Poincaré inequality together.

**Note on rows 13–16 and 24 (my suggestion, unverified).** Since Du∈L^1, BV(Q) here is {u∈L^1: u_t finite measure, Du∈L^1}, a much smaller theory than general BV. Slicing gives u(·,x)∈BV(0,T) for a.e. x, and t↦u(t,·) is BV into L^1(T^d), so Mathlib's 1D `BoundedVariationOn` with `rightLim`/`leftLim` could supply traces. The chain rule for max could be done by slicing in place of AFP. Slicing is itself a theorem to prove, so this needs a trial.

**Not needed, per the paper:** Sobolev embedding and Rellich. The α* embedding appears only in the two "Additional Estimates" propositions, which line 1952 says are not used for `weak.exists`. They can be skipped.

### 3. What the stationary formalization gives, and what is new
**Gives, subject to porting and refactoring:**
- The abstract VI theorem, with its Sion-based finite-dimensional step.
- The monotone, coercive and hemicontinuous definitions.
- Reflexivity and separability patterns for products.
- Spatial weak derivatives and Poincaré.
- The pointwise Hamiltonian lemmas.
- A template for the regularized-then-Minty route, including the γ-Laplacian regularization (`Theorems/SimplePower/Regularized.lean`, `Banach/*`).
- The scale of the job: `Theorems/SimplePower` is about 127,500 lines, of which `Apriori.lean` is 17,610, out of about 265,000 lines total. Periodic is about 17,400 and Monotone about 2,100.

**Genuinely new:**
- Time as a variable with boundary: traces, the terminal affine constraint, the term ∫m_0ν(0), and cancellation of υ_t(μ) terms in monotonicity.
- Estimates: `u.upper.beta'-uniform-in-time`, `ut-minus-bound`, the comparison lower bound `prop:uepsi-lower-bound-A`, and the cross-estimate `cross-estimate`. The paper states such estimates have no direct stationary counterpart.
- The loss of trace at endpoints (the u_0 measure in `green-limit-argument`).
- All BV material.
- The separation of `weak.is.strong` from the construction, which the paper says is absent from the stationary framework: three rounds of test-function enlargement, the asymmetric mollifier, and `lem:hjb-limsup`.
- All of `maximal-u-exists`.

From the WeakStrong sibling: one-sided mollifiers, product-measure bridges and test classes are useful. Its `MemLST` and `MemBochnerSobolevST` are by its own account ad hoc iterated predicates, not Bochner spaces. It is second-order and has no trace or BV content in those files, as far as my name searches show.

## (b) Ferreira–Gomes–Tada, `literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`

The source file is dated 12 Jan 2020. I have not compared it to the published version.

Setting: Ω_T=(0,T)×T^d; γ>1; k∈N with 2k>(d+1)/2+3; a_ij∈C^2(T^d), with A≥0 possibly degenerate; V∈L^∞∩C; g∈C^1(R_0^+×R); h:M_ac→X a possibly nonlinear operator; m_0,u_T∈C^{4k}(T^d); m_0>0 with unit mass; H∈C^2(T^d×R^d). System: u_t+a_ij u_{x_ix_j}−H(x,Du)+g(m,h(m))+V=0, m_t−(a_ij m)_{x_ix_j}−div(mD_pH)=0 (`Highd1o`).

### 1. Main results
| Label | Setting | Conclusion |
|---|---|---|
| `TOP` | Problem `OP`, Assumptions `Hconv`–`Hmono` | A weak solution (m,ũ)∈L^1×L^γ(0,T;W^{1,γ}(T^d)) in the sense of `DOPWS1`: m≥0 and ⟨F[η,v],(η,v)−(m,ũ)⟩≥0 for all (η,v)∈Â×B. Here Â⊂H^{2k} has unit mass in each slice, m(0)=m_0, and B⊂H^{2k} has v(T)=u_T |
| `MT` | Regularized Problem `MP`, Assumptions `Hconv`–`AWC1` and `Hmono` | Unique (m,u)∈H^{2k}×H^{2k} in the sense of `DMPWS1` (E1–E3) |
| `ECS1` (with `Elam1`) | Weak solution in H^{2k}, m>0, traces attained, g strictly monotone | After a time-dependent shift, the unique classical solution |
| `Pwsm1`, `Pwsu1` | H=\|p\|²/2, g=m^r+θ, h as in `exaHg` | For sublimits: weak Fokker–Planck with flux J, and an HJ inequality (r∈(0,1] for `Pwsu1`) |
| `frtm1` | Congestion, `fr1`, with `Hconvc`–`Hmono2` etc. | Weak solution, Definition `dwsfr1` |
| `frtm2` | Density constraint, `fr2` | Weak solution with 0≤m≤M, Definition `dwsfr2` |

**The conclusion of `TOP` is weak.** `DOPWS1` has no terminal condition on ũ (the trace remark is commented out at line 1912). ũ is the limit of u_ε minus its spatial mean, so it is determined only up to the time-dependent mean. There is no recovery of the PDE in general.

**Assumptions:** `Hconv` (convex in p), `Hcoer` (D_pH·p−H≥\|p\|^γ/C−C), `Hbdd` (H≥\|p\|^γ/C−C), `Bderi` (\|D_pH\|≤C\|p\|^{γ−1}+C), `hhyp` (h maps H^κ→H^κ, Fréchet differentiable, κ>(d+1)/2+1), `gint` (monotone in L², and an absorption bound), `AWC1` (∫mg≥−C), `gwc` (bounded ∫mg ⇒ weakly L^1-convergent subsequence), `Hmono` (F monotone on 𝒜×ℬ).

**Note `gwc` assumes Dunford–Pettis-type compactness**, so that theorem is not needed.

**Possible statement issue.** Problem `OP` requires g∈C^1(R_0^+×R), but `exaHg` and Remark `esth1` use g(m,θ)=m^r+θ, including r∈(0,1) in `Pwsu1`, which is not C^1 at m=0. Check this against the published version before writing a challenge or a non-vacuity example.

### 2. Infrastructure needed
The time-dependent spaces used:
- H^{2k}(Ω_T), all derivatives to order 2k in (t,x), with t-boundary traces.
- L^γ(0,T;W^{1,γ}(T^d)), but only through its reflexivity for a weak limit (`WCWS1`). As far as I read, it can be encoded as {(u,Du)} closed in L^γ(Ω_T)^{d+1} with a spatial weak gradient. No time derivative, no Lions–Magenes, no Aubin–Lions.

| # | Prerequisite | Book chapter | State |
|---|---|---|---|
| 1 | Encoding of Ω_T, L^p(Ω_T), weak L^1 convergence | `Domains`, `Lp` | As row 1 in (a). Weak L^1 is pairing with L^∞, which needs only a definition |
| 2 | H^{2k}(Ω_T): Hilbert space, weak derivatives of every multi-index in (t,x) | `Sobolev` | **Missing.** `SobolevPerLp` has an unused index `_k` and is first-order only. Mathlib's `Analysis/Distribution/Sobolev.lean` and `BesselPotentialSpace` are Fourier-defined on the whole normed space, not on a cylinder |
| 3 | Traces at t=0,T, closedness of 𝒜,ℬ; natural boundary conditions `BCum`; high-order integration by parts (`rmk:intparts`) | `Sobolev` | **Missing** |
| 4 | Morrey `eq:MorreyET`: H^{2k−3}(Ω_T)⊂⊂C^{0,l}(Ω̄_T), and so C^{2,l} bounds | `Sobolev`, `Holder` | **Missing.** Morrey embedding not found in Mathlib. Sibling: `Quadratic/SobolevEmbedding.lean` (`sobolev_embedding_per_*`, 617–974) targets L^q, not Hölder; `PeriodicHolder.lean` is Hölder inequalities, not spaces, as far as its header shows |
| 5 | Gagliardo–Nirenberg interpolation for intermediate derivatives (`eqvp-4`) on Ω_T | `Sobolev` | **Missing.** Mathlib's `eLpNorm_le_eLpNorm_fderiv` is the different GNS inequality, for compact support |
| 6 | Rellich H^{2k}⊂⊂H^{2k−2}×H^{2k−1} on Ω_T (`ACC`) | `Sobolev` | **Missing** on Ω_T. Sibling: `rellichKondrachovPer` (`Quadratic/Rellich.lean:1074`), periodic W^{1,2}→L² for smooth sequences. A t-boundary needs extension or a separate argument |
| 7 | Minimizer over a closed convex subset of Hilbert space (`EMVP1`) | `Convex` | **In Mathlib in essence**: quadratic, so a projection, `exists_norm_eq_iInf_of_complete_convex` |
| 8 | Lax–Milgram (`ESBP1`) | `Elliptic` | **In Mathlib:** `IsCoercive.continuousLinearEquivOfBilin` |
| 9 | Schaefer fixed point `thm:SFPT` (for `ExiUniS1`) | `FixedPoints` | Schauder, Schaefer and Brouwer **not found**. See note below |
| 10 | Continuity and compactness of the solution map A (`ACC`), using `hhyp` | Paper | **Missing**, paper-specific. I read the statement, not the 170-line proof, so I cannot rule out further tools |
| 11 | Poincaré–Wirtinger on a.e. slice, with measurability in t (`WCWS1`) | `Sobolev` | Sibling: `Periodic/Poincare.lean` for slices. The measurable-in-t bridge is small and new |
| 12 | Convexity, Fréchet-differentiable h, nonlocal example `exah` with convolutions on T^d | `Systems` | Example needs convolution on T^d: `Periodic/Mollifier.lean`, `BumpKernelPeriodization.lean` as sources |
| 13 | Minty passage with weak L^1 × weak L^γ | `Monotone` | Elementary. Sibling pattern: `limit_passage_weak_VI` (`Theorems/SimplePower/Main.lean:173`) |

**Note on row 9 (my suggestion).** E2 and E3 are a monotone VI on a Hilbert space, and Lemma `MORF` proves monotonicity. So `MT` probably follows from `monotone_abstract_weak` plus `hemicont_upgrade`, with coercivity as in `apriori1`, and no Schauder. This replaces `VP`, `BF` and `PfMT1`, and a formal proof need not follow the paper's route. Not attempted. Still needed: rows 2–6 for the operator to be defined and coercive, because the degenerate second-order terms and the bound on the operator rely on C^{2,l} control.

### 3. What the stationary formalization gives, and what is new
Gives: the abstract VI theorem if the route above works, slice Poincaré, and reflexivity patterns. It does not give anything for high-order Sobolev. (b) does not use the stationary p-Laplacian regularization, and (a) describes (b)'s high-order regularization as the older approach.

New: high-order Sobolev on a cylinder, the natural boundary conditions, the second-order term with degenerate coefficients, nonlocal `h`, and the mass-constrained test set Â with mean subtraction.

## Assessment

### Dependencies
- **(a) on (b): none logically.** (a) cites (b) only as prior work. Neither its statements nor the proofs I read use (b).
- **(a) on the stationary paper:** it cites `thm:monotone.abstract-weak` (FGU Theorem 2.16) and FGU Lemma 2.11 and Remark 2.12. All three are sibling-formalized, or appear to be for the latter two (Hamiltonian module `Estimates`, labels `lem:A1+anyother`, `lem:ADFGU`; numbers unmapped). No other stationary theorem is used as an input that I saw.
- **(b) on the stationary paper:** none. It predates FGU and uses FG2 and FGT1 for ideas.

### Better first target: (a), specifically `weak.exists`
Reasons:
1. It reuses the stationary route directly: same abstract theorem, same regularization shape.
2. Its Sobolev level is first-order and needs no embedding or Rellich.
3. Everything through `lem:strong-epsi` and the a priori estimates needs only row 1–10 tools. Those tools also serve the representative time-dependent target in `plan.md` section 14.
4. It gives a substantive result: a first-order MFG in all dimensions with no regularity on the (t,x)-dependence.
5. (b)'s Morrey, Rellich and interpolation on a cylinder are useful Part IA material, but they carry a larger cost for a weaker conclusion, and most of (b) would have to be stated around H^{2k} test classes.

Reasons for caution:
- (a) is a live draft, so pin the version.
- BV has no book chapter, and the cost of the BV layer is the biggest unknown. Treat it as a separate decision.
- (b)'s statements are stable if the published version matches this tex, which I have not checked.

### Suggested milestones for (a)
Each should be separately landable.

| M | Content | Depends on |
|---|---|---|
| 0 | Generic finite-measure L^p (planned `Lp` targets), torus trial extended by an interval factor. **Decide the space-time encoding** (`ℝ × (Fin d → ℝ)` with product measure vs curried; the sibling rejected a (d+1)-dimensional domain for reasons in its `PV-010` notes, which I did not read) | `plan.md` section 14 |
| 1 | Test classes, weak derivatives on Q, W^{1,γ}(Q), W^{1,γ}_T, FTC representative, slice traces, Green formula, Poincaré, lattice | M0 |
| 2 | Port abstract VI, Hamiltonian lemmas with (t,x); operator A_ε; `prop:regularized-solutions`, `lem:strong-epsi` | M1 |
| 3 | Uniform estimates: `prop:uinitial.and.m.bound`, `prop:uepsi-lower-bound-A`/`-B`, `prop:Du.bound`, `cross-estimate`. Skip "Additional Estimates" | M2 |
| 4 | BV layer (rows 11–16), with a trial of the slicing route first; Kolmogorov–Riesz at p=1 on the cylinder | M1, `Lp` |
| 5 | `weak.exists` (Section `sec:minty`). **First headline** | M3, M4 |
| 6 | Rows 17–20; `lem:mu-improved`, `lem:upsilon-improved`, `lem:trace-approx`, `lem:hjb-limsup`, `lem:vi-gives-hjb`, `full-test-functions`, `lem:transport-tested-upsilon.minus.u`; `weak.is.strong`, `strong.is.weak` | M4 |
| 7 | `lem:hjb-sub-under-value`, `strong-ae-stable`, rows 23–24, `max-of-subsolutions`, `maximal-u-exists` (I); `prop:hjb-limsup-no-shift`, `lem:upsilontest-wo-mintegr`, (II); `strong.exists` | M6 |
| 8 | Non-vacuity: `lem:H0fg-implies` and examples | M2 for early evidence |

Non-vacuity should run early, since the assumptions are intricate. An M2-level instance for the `|p|^α−m^{β−1}+w` example is cheap evidence.

If an earlier result with less BV is wanted, the intermediate target "VI solution with bounds, stated in a time-BV class" is still M5. M1–M3 alone yield a regularized existence theorem with uniform bounds, which has independent value as a Part III intermediate.

### Hardest parts (my judgement)
1. The BV layer on the cylinder, especially traces, the trace Green formula, compactness, and the AFP chain rule. Paper proofs are absent here, so the formalization must supply them.
2. `lem:hjb-limsup` and its no-shift variant, roughly 230 and 280 lines of paper. They combine the one-sided mollifier, adapted Lebesgue points, shift-integrability and uniform integrability with deviation bounds.
3. The three-step enlargement, with Borel test densities separating Q∖S, S and {T}×T^d (proof of `lem:mu-improved`).
4. `prop:uepsi-lower-bound-A`: the comparison argument by the negative part.

### Paper-specific vs reusable
- **Paper-specific (Part III):** Assumptions and deviation lemmas `lem:deviation-bound`, `lem:highest-order-m.separated`; Definitions `def.strong.sol`, `def.weak.sol`, 𝒰, 𝒮; all regularized and enlargement results; `maximal-u-exists`. Possibly `lem:HL-max-analogue-weak-1-1` and `lem:mollification-convergence-with-adapted.Lebesgue` too, unless generalized.
- **Reusable (Part IA/IB/II):** W^{1,p}(Q) calculus, slice traces, BV layer, Kolmogorov–Riesz at p=1, `lem:dense.restr-cont`, `lub-lemma`, abstract VI, Lasry–Lions form `hmon`.

### State of draft (a)
- **Tracked changes: none in the source.** `\usepackage[draft]{changes}` is commented out (line 27), and there are zero `\added`, `\deleted`, `\replaced`, no `\textcolor` or `\color{` markers, no `\marginpar`, no TODO markers in `main.tex`. Labels are consistent: no undefined refs or duplicates by script, after allowing for `\myulabel`.
- **`main.tex` has moved on from `main.pdf`.** The PDF, dated 20 Apr 2026, has "Corollary 1.6 (Existence of MFG-Solutions)" and "Theorem 1.7 (Uniqueness of Value Function in Presence of Agents)", while the tex has `maximal-u-exists` and `strong.exists`. The tex was edited today, so statements are evidently still changing. Formalize against a recorded hash, and do not use the PDF. I did not check whether arXiv 2606.28378 matches either.
- **`appendices.tex` is not part of the paper.** `main.tex` has no `\input`. It is marked "OLD", "to be removed", with red author notes, and contains a review note saying a no-duality-gap claim "is not proved". Its Aubin–Lions, Moser and Perron material must not be treated as paper content.
- **Open issues affecting statements or fidelity:**
  1. **Extended integral.** `def.weak.sol` uses an extended integral with value in (−∞,+∞], "required to be well-defined". With m∈L^β and Du∈L^α it is an ordinary integral, by my check using `onH.powergrowth`. All main theorems have these bounds, but `strong.is.weak` has only L^1, so the formal definition must choose, and the choice needs review.
  2. **"Equivalent conditions."** `def:u-classes-at-given-m` asserts two "equivalent conditions" for 𝒰(m). That equivalence holds only under the assumptions of `weak.is.strong`, so a Lean definition should pick one, with the equivalence as a theorem.
  3. **A.e. quantifiers.** Deviation assumptions quantify "a.e. (t,x), a.e. (t',x'), all p", and proofs fix auxiliary points. These need an explicit reading, as nested `∀ᵐ` or product-measure a.e. The essinf absorption steps in `lem:highest-order-m.separated` and `rmk:last-deviation-implies-the-earlier-two` need Fubini-type care.
  4. **Results without proofs.** `lem:bv-chain` and `lub-lemma` are unproved, by citation. `strong.exists` has no written proof ("direct corollary"). BV facts are claimed on "reference domains" including Q without proof.
  5. **Open by the authors' account.** Dropping both 1A and 1B is stated as open. This does not affect the statements.

### Uncertain or not checked
- Proofs of the a priori estimates in (a) and of `ACC`, `ExiUniS1` and the final-remarks theorems in (b) were read only in part or by statement. I could have missed a tool.
- All porting and size estimates are unmeasured; no code was elaborated at v4.35.0.
- All "my suggestion" routes (slicing for BV, trace-free W^{1,γ}_T, monotone route for `MT`) are unattempted.
- Mathlib absences here rest on text searches and could miss differently named results.
- (b) tex vs published version, and (a) tex vs arXiv, were not compared.
- How much of `Theorems/SimplePower` transfers mechanically to (t,x) is untested. Its size suggests (a) through M5 is a project of comparable order, but that is an inference, not a measurement.
