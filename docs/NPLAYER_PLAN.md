# Plan for $N$-Player Games, Propagation of Chaos, and the Mean-Field Limit (`MFG/NPlayer`)

This document plans the formalization of symmetric $N$-player games, empirical-measure propagation
of chaos, $\varepsilon$-Nash equilibria (Nash Certainty Equivalence), and convergence of $N$-player
Nash equilibria to mean-field game solutions for Part II, Chapter `NPlayer` (`MFG/NPlayer` in
`book/structure.toml` lines 131–133; `book.md` line 67). No Lean proofs are included here. All
bibliography keys cited below exist in `bibliography/mfgv10_nn.bib`.

---

## 1. What the Papers and Books Need

### 1.1 Registered Part III Papers (`paper_registry/` and `literature/papers/`)

None of the six currently registered Part III papers (`FerreiraGomesUcer2025`, `GomesUcer2026`,
`GomesRicciardi2026`, `FerreiraGomesTada2021`, `GomesPimentelSanchezMorgado2015`,
`GomesPimentelSanchezMorgado2016`; see `paper_registry/ROADMAP.md`
lines 22–38 and `paper_registry/analysis/*.md`) invokes an $N$-player theorem inside its formal
proof graph—each starts directly at the continuum PDE or variational inequality level. Two of the
papers explicitly invoke the $N$-player problem for motivation and downstream interpretation:

- **`GomesRicciardi2026`** (`literature/papers/GomesRicciardi2026/final_version.tex`,
  lines 350–369): introduces mean-field games as the $N \to \infty$ continuum limit of symmetric
  $N$-player differential games (`ll1`, `ll2`, `lasryMeanFieldGames2007`) and Nash Certainty
  Equivalence (`huangLargePopulationStochastic2006`), and cites the Master Equation / $N$-player
  convergence results on bounded domains with Neumann and Dirichlet boundary conditions
  (`ricciardi2022master`, `ricciardiConvergenceProblemMean2023`,
  `dipersioMasterEquationBounded2023`).
- **`GomesUcer2026`** (`literature/papers/GomesUcer2026/main.tex`, lines 475–484): explicitly
  identifies establishing $\varepsilon$-Nash equilibrium properties of the corresponding $N$-player
  games from weak and strong MFG solutions as a motivating downstream application.

Because no registered Part III paper blocks on `MFG/NPlayer`, this chapter is a standalone Part II
foundational pillar (`book.md` line 67: *"The $N$-player limit, propagation of chaos,
$\varepsilon$-Nash equilibria"*) that gives formal mathematical meaning to the continuum MFG
systems formalized across the rest of Part II (`FiniteState`, `LinearQuadratic`, `Uniqueness`,
`Potential`, `FirstOrder`, `StationaryExistence`, `TimeDependentExistence`).

### 1.2 Registered Book (`GomesPimentelVoskanyan2016`, citekey `GPV`) and Core Bibliography

- **`GomesPimentelVoskanyan2016`** (`paper_registry/GomesPimentelVoskanyan2016.toml`,
  `literature/books/GomesPimentelVoskanyan2016.pdf`):
  - **Preface, pp. 4–5:** frames MFG theory via the independent formulations of Lasry–Lions
    (`ll1`, `ll2`, `lasryMeanFieldGames2007`) and Huang–Caines–Malhamé
    (`huangLargePopulationStochastic2006`, `Caines2`), cites finite-state $N$-player convergence and
    $\varepsilon$-Nash equilibria (`gomesDiscreteTimeFinite2010`, `gomesContinuousTimeFinite2013`,
    `BHK`), probabilistic weak/compactness limits (`Carmona1`, `Carmona2`, `lacker4`), and the
    Master Equation (`carmona2014master`, `bensoussanmaster`).
  - **Chapter 2, §2.5, p. 17:** after deriving the explicit stationary isotropic LQG mean-field game
    (`MR2928378`), explicitly points to the $N$-player linear-quadratic counterpart solved in Bardi
    and Priuli (`BP`, `BP2`) and Priuli (`MR3377926`).
  - **Chapter 10, §10.1, pp. 91–93:** sets up deterministic nonlocal first-order MFGs with smoothing
    couplings Lipschitz in the $1$-Wasserstein metric $W_1$ on $\mathcal{P}_1(\mathbb{R}^d)$, citing
    Cardaliaguet's lecture notes (`cardaliaguet` / `Cardialaguet10`).
- **Canonical bibliography anchors in `bibliography/mfgv10_nn.bib` for the three target pillars:**
  1. **Symmetric $N$-player Nash and $\varepsilon$-Nash equilibria:** Nash (`nash1`),
     Huang–Caines–Malhamé (`HuangCainesMalhame03`, `huangLargePopulationStochastic2006`, `Caines2`,
     `CMH0`), Nourian–Caines (`MR3092738`), Cardaliaguet (`Cardialaguet10` Ch. 1–2,
     `cardaliaguet2018short`, `cardaliaguetIntroductionMeanField2020`), Carmona–Delarue
     (`carmona2018probabilistic`), Fischer (`Fischer`).
  2. **Propagation of chaos:** Sznitman (`Sz`), Cardaliaguet (`Cardialaguet10` §1.2),
     Gomes–Mohr–Souza (`gomesDiscreteTimeFinite2010`, `gomesContinuousTimeFinite2013`),
     Basna–Hilbert–Kolokoltsov (`BHK`).
  3. **Convergence of $N$-player Nash equilibria to MFG solutions (and converse $\varepsilon$-Nash
     rates):**
     - *Finite-state discrete- and continuous-time settings (elementary):*
       `gomesDiscreteTimeFinite2010`, `gomesContinuousTimeFinite2013`, `BHK`, `GS`,
       `CecchinPelino`, `bertucciMeanFieldGames2024`.
     - *Linear-quadratic ergodic, discounted, and finite-horizon settings (elementary closed-form /
       Riccati ODE):* `BP`, `BP2`, `MR3377926`, `Caines2`, `BSYY`, `MR2945936`, `MR3029461`.
     - *Continuous-space nonlocal, probabilistic, and Master-Equation settings (long-term):*
       `Cardialaguet10`, `carmonaProbabilisticWeakFormulation2015`, `lacker4`, `Fischer`,
       `2015arXiv150902505C`, `mclass`, `bensoussan`, `ricciardiConvergenceProblemMean2023`.

---

## 2. What Mathlib, `lean/`, `TauCeti`, and Siblings Already Have

### 2.1 Pinned Mathlib (`.lake/packages/mathlib`, `v4.35.0`)

- **Game theory (gap confirmed):** Searching `.lake/packages/mathlib/Mathlib` for `Nash`,
  `EpsilonNash`, `BestResponse`, and `PotentialGame` returns **zero** strategic-form or dynamic
  game-theoretic declarations (`Mathlib/Order/GameAdd.lean` is combinatorial game addition).
- **Minimax and fixed points:**
  - `Sion.exists_isSaddlePointOn`, `Sion.exists_isSaddlePoint`
    (`Mathlib/Topology/Sion.lean`): Sion's minimax theorem on compact convex sets (handles
    two-player zero-sum games directly, but not $N$-player general-sum Nash equilibria).
  - `ContractingWith`, `ContractingWith.fixedPoint_unique` (`Mathlib/Topology/MetricSpace/Contracting.lean`).
  - General compact-convex Brouwer/Kakutani fixed-point theorems are **not** in Mathlib `v4.35.0`
    (planned for `AnalysisBase/FixedPoints` via `TauCeti` sphere homology; see §2.3).
- **Probability, independence, variance, and laws of large numbers (strong coverage):**
  - `ProbabilityTheory.IndepFun`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.iIndepFun_pi`
    (`Mathlib/Probability/Independence/Basic.lean`): pairwise and mutual independence, including
    coordinate projections on finite product spaces `MeasureTheory.Measure.pi`.
  - `ProbabilityTheory.IdentDistrib`, `ProbabilityTheory.IdentDistrib.integral_eq`,
    `ProbabilityTheory.IdentDistrib.variance_eq` (`Mathlib/Probability/IdentDistrib.lean`).
  - `ProbabilityTheory.variance`, `ProbabilityTheory.evariance`,
    `ProbabilityTheory.variance_eq_sub`, `ProbabilityTheory.variance_const_mul`,
    `ProbabilityTheory.IndepFun.variance_sum`, `ProbabilityTheory.variance_sum_pi`,
    `ProbabilityTheory.variance_le_sub_mul_sub`, `ProbabilityTheory.meas_ge_le_variance_div_sq`
    (`Mathlib/Probability/Moments/Variance.lean`): exact variance of sums of pairwise independent
    random variables and Chebyshev's inequality—directly gives $O(1/N)$ $L^2$ empirical-measure
    chaos on finite state spaces without needing martingales or Itô calculus.
  - `ProbabilityTheory.strong_law_ae`, `ProbabilityTheory.strong_law_Lp`
    (`Mathlib/Probability/StrongLaw.lean`): Kolmogorov's a.s. and $L^p$ ($1 \le p < 2$) strong law
    of large numbers.
  - `PMF` (`Mathlib/Probability/ProbabilityMassFunction/Basic.lean`) and `stdSimplex ℝ ι`
    (`Mathlib/Analysis/Convex/StdSimplex.lean`, `compactSpace`).
  - `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.IsGaussian`
    (`Mathlib/Probability/Distributions/Gaussian/Multivariate.lean`, `Gaussian/Real.lean`):
    multivariate Gaussian laws on finite-dimensional Hilbert spaces (enables exact stationary
    $N$-particle Ornstein–Uhlenbeck laws in `BP` §3 without Itô SDEs).
- **ODEs and Gronwall:**
  - `IsPicardLindelof`, `ODE_solution_unique`, `dist_le_of_trajectories_ODE`,
    `gronwallBound` (`Mathlib/Analysis/ODE/PicardLindelof.lean`,
    `Mathlib/Analysis/ODE/Gronwall.lean`): deterministic particle trajectories and Gronwall
    stability bounds for ODE/rate-equation propagation of chaos.
- **Stochastic analysis gap:** Mathlib has discrete-time martingales and stopping times
  (`Mathlib/Probability/Martingale/Basic.lean`) and Brownian/Gaussian process constructions, but
  **no** continuous-time Itô stochastic integral or SDE solver.

### 2.2 This Repository (`lean/`)

- `lean/AnalysisBase/Monotone/VariationalInequality.lean`: defines `simplex`, `convex_simplex`,
  `isCompact_simplex`, `exists_weak_vi_convexHull`, and `exists_strong_vi`.
- `lean/MFG/` currently has no modules on `main`.

### 2.3 Pinned `TauCeti` (`.lake/packages/TauCeti`, accessible via `Interface/` per `plan.md` §14)

Confirming `.lake/packages/TauCeti/TauCeti` revealed three major empirical-measure modules already
proved and pinned:

1. **`TauCeti/Probability/Process/EmpiricalMeasure.lean`:**
   - `TauCeti.Probability.empiricalMeasureOfFintype` and `TauCeti.Probability.empiricalMeasure`:
     empirical measure $\frac{1}{|I|}\sum_{i \in I} \delta_{X_i(\omega)}$ as a genuine
     `MeasureTheory.Measure E` with `[IsProbabilityMeasure]` instance (`empiricalMeasure_isProbabilityMeasure`)
     and integral identity `integral_empiricalMeasureOfFintype`.
2. **`TauCeti/MeasureTheory/OptimalTransport/Wasserstein/Empirical.lean`:**
   - `TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae`: almost-sure convergence in $p$-Wasserstein
     extended distance ($1 \le p < \infty$) of empirical measures of i.i.d. random variables with
     finite $p$-th moment on any separable pseudometric space (`wassersteinEDist`).
3. **`TauCeti/Probability/DeFinetti/EmpiricalMeasure.lean`:**
   - `TauCeti.Probability.deFinetti_empiricalMeasure` and
     `TauCeti.Probability.deFinetti_tendsto_empiricalMeasure_apply`: Hewitt–Savage / de Finetti
     representation of exchangeable sequences via weak limits of empirical measures (directly
     relevant to Lacker/Fischer compactness limits of symmetric $N$-player equilibria in Group NP5).

Per `plan.md` §14, library statements in `lean/MFG/` never import `TauCeti` directly; any
continuous-space Wasserstein empirical convergence statement in Group NP5 should use the library's
own `AnalysisBase/Transport` Wasserstein interface wrapping `TauCeti`.

### 2.4 Sibling Repositories and Coordinated Sibling Plans

- **Read-only sibling Lean repositories** (`LeanForMFG`, `stationary MFG`, `WeakStrongUniqueness`,
  `DeGiorgi`): searched for `Nash`, `NPlayer`, `empirical`, and `chaos`; **zero** $N$-player or
  propagation-of-chaos declarations exist there.
- **Coordinated sibling plans in this project:**
  - `FIXED-POINTS-PLAN`: plans `brouwer_fixedPoint_compact_convex` (~190 lines via `TauCeti` sphere
    homology), which directly unlocks Nash's 1950 theorem (`nash1`) on finite products of simplices
    via Nash's continuous gain map—**without** needing Kakutani's set-valued fixed-point theorem.
  - `FINITE-STATE-PLAN`: plans `MFG/FiniteState` (`IsDiscreteTimeMFGSolution`,
    `IsFiniteStateMFGSolution`, `IsStationaryErgodicMFGSolution`, `IsStationaryDiscountedMFGSolution`),
    providing the target continuum/simplex MFG objects for Groups NP2 and NP3.
  - `LQ-PLAN`: plans `MFG/LinearQuadratic` (stationary isotropic LQG `BP`/`MR2928378` and
    finite-horizon LQG Riccati systems `Caines2`/`BSYY`), providing the target MFG solutions for
    Group NP4.

---

## 3. First Useful Group (`NP1`): Proposed Exact Lean 4 Statements

### 3.1 Choice of Setting (`plan.md` §14) and Scope of Group `NP1`

Per `plan.md` §14 (*"general measures and Banach spaces where no geometry enters and there's an
identified use, and explicit Euclidean, periodic or cylinder settings for calculus, Sobolev spaces
and PDE"*):

- Strategic-form Nash and $\varepsilon$-Nash equilibria (`IsEpsilonNash`, `IsNashEquilibrium`) and
  the abstract Nash Certainty Equivalence meta-theorem (`NP1.4`) require **no** geometry and apply
  uniformly across finite-state, LQ, and continuous-space games, so they are stated over general
  strategy types `A : Type*` and player index `Fin N`.
- Quantitative finite-state empirical-measure sensitivity (`NP1.2`), pairwise-independent $L^2/\ell^1$
  propagation of chaos (`NP1.3`), and the explicit $O(N^{-1/2})$ finite-state randomized
  $\varepsilon$-Nash theorem (`NP1.5`) use explicit finite types `[Fintype ι]` with concrete simplex
  vectors `ι → ℝ` and standard probability spaces `(Ω, P)`.
- The exact linear-quadratic $N$-player Nash uniqueness, self-impact $O(1/N)$ shift, and
  $O(1/N^2)$-Nash theorem (`NP1.6`) uses explicit `EuclideanSpace ℝ (Fin d)` matching `LQ-PLAN`.

Crucially, **Group `NP1` has zero external blockers**—it requires neither Brouwer's theorem nor Itô
calculus nor PDE theory, and builds directly on pinned Mathlib (`IndepFun.variance_sum`, inner
product spaces, and `Finset` algebra).

### 3.2 Candidate Definitions Requiring Owner Approval (`lean/MFG/Spec/NPlayer/Basic.lean`)

Only **three** short definitions are needed for Group `NP1`. Because every specification definition
is a contract requiring the project owner's approval, they are isolated here explicitly:

1. `MFG.Spec.NPlayer.IsEpsilonNash`: cost-minimization $\varepsilon$-Nash equilibrium
   ($\forall i \in \operatorname{Fin} N,\; \forall a \in A,\; J_i(\pi) \le J_i(\pi_{-i}, a) + \varepsilon$).
2. `MFG.Spec.NPlayer.IsNashEquilibrium`: exact Nash equilibrium (`IsEpsilonNash J 0 π`).
3. `MFG.Spec.NPlayer.empiricalDist`: empirical frequency vector
   $\mu^N_s(x) = \frac{1}{N}\#\{i \in \operatorname{Fin} N : x_i = s\}$ on `[Fintype ι]`.
   *(When `FINITE-STATE-PLAN` and `NPLAYER-PLAN` are implemented, the owner may also align the
   inline simplex subtype `{ p : ι → ℝ // (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 }` with `stdSimplex ℝ ι` or
   `MFG.Spec.FiniteState.ProbSimplex`.)*

### 3.3 Mathematical Summary of Group `NP1` (`MFG/NPlayer`, 6 Results)

1. **`NP1.1` (`empiricalDist_mem_simplex_and_sum`):** For $N \ge 1$ and $x \in \iota^N$,
   $\mu^N(x) \in \Delta(\iota)$ and $\sum_{s \in \iota} \mu^N_s(x)\,\varphi(s) = \frac{1}{N}\sum_{i=1}^N \varphi(x_i)$.
2. **`NP1.2` (`empiricalDist_update_l1_and_linf_le`):** Changing player $i$'s state to $s'$ moves
   $\mu^N(x)$ by at most $2/N$ in $\ell^1(\iota)$ and at most $1/N$ in $\ell^\infty(\iota)$.
3. **`NP1.3` (`empiricalDist_l2_and_l1_chaos_of_pairwise_indep`):** For pairwise independent
   random states $X_1, \dots, X_N : \Omega \to \iota$ with common marginal law $m_s = \mathbb{P}(X_i = s)$,
   $$\mathbb{E}\Bigl[\sum_{s \in \iota} \bigl(\mu^N_s(X) - m_s\bigr)^2\Bigr]
     = \frac{1 - \sum_{s \in \iota} m_s^2}{N} \le \frac{1}{N},
     \qquad
     \mathbb{E}\bigl[\|\mu^N(X) - m\|_{\ell^1(\iota)}\bigr] \le \sqrt{\frac{|\iota|}{N}}.$$
4. **`NP1.4` (`epsilonNash_of_meanField_approx`):** Abstract Nash Certainty Equivalence
   meta-theorem (`huangLargePopulationStochastic2006`, `Fischer`): if $a^* \in \arg\min_{a \in A} J_{\mathrm{mf}}(a, m^*)$,
   $J_i(a^*, \dots, a^*) \le J_{\mathrm{mf}}(a^*, m^*) + \delta_{\mathrm{eq}}$, and unilateral deviations satisfy
   $J_{\mathrm{mf}}(a, m^*) - \delta_{\mathrm{dev}} \le J_i(a, a^*_{-i})$ for $N \ge 1$, then
   $0 \le \delta_{\mathrm{eq}} + \delta_{\mathrm{dev}}$ and $(a^*, \dots, a^*)$ is a
   $(\delta_{\mathrm{eq}} + \delta_{\mathrm{dev}})$-Nash equilibrium.
5. **`NP1.5` (`finiteState_randomized_mfg_to_epsilonNash`):** If $c(s, \cdot)$ is $L$-Lipschitz on
   $\ell^1(\iota)$ and $p^* \in \Delta(\iota)$ is a symmetric mean-field equilibrium
   ($p^* \in \arg\min_{p \in \Delta(\iota)} \sum_{s \in \iota} p_s\,c(s, p^*)$), then independent
   sampling $(p^*, \dots, p^*)$ is a $2 L \bigl(\sqrt{|\iota|/N} + 1/N\bigr)$-Nash equilibrium of
   the $N$-player game (`gomesDiscreteTimeFinite2010` prototype).
6. **`NP1.6` (`static_lq_nplayer_unique_nash_and_limit`):** In the $d$-dimensional monotone
   linear-quadratic crowd game ($\kappa \ge 0$, $N \ge 1$) with cost
   $J_i(a) = \frac{1}{2}\|a_i - x_0\|^2 + \kappa \langle a_i, \frac{1}{N}\sum_{j=1}^N a_j\rangle$:
   (a) the $N$-player game has a **unique** Nash equilibrium (among all, even asymmetric, profiles),
   given by $a^{(N)}_i \equiv a^{(N)}_* = (1 + \kappa + \kappa/N)^{-1} x_0$;
   (b) the mean-field problem has a **unique** equilibrium $a^{(\infty)}_* = (1 + \kappa)^{-1} x_0$;
   (c) $\|a^{(N)}_* - a^{(\infty)}_*\| = \frac{\kappa}{(1+\kappa)(1+\kappa+\kappa/N) N}\|x_0\| = O(1/N)$;
   and (d) playing $a^{(\infty)}_*$ is an exact
   $\frac{\kappa^2 \|x_0\|^2}{2 (1+\kappa)^2 N (N + 2\kappa)}$-Nash equilibrium ($O(1/N^2)$).

### 3.4 Exact Compiled Lean 4 Code (Verified Against Pinned Mathlib)

The following file was compiled verbatim (outside the repository) with `lake env lean` and
`set_option autoImplicit false` against the pinned Mathlib (`v4.35.0`), exiting with code `0` and
only the 6 expected `declaration uses 'sorry'` warnings:

```lean
import Mathlib

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace MFG.Spec.NPlayer

/-- An `ε`-Nash equilibrium of an `N`-player cost-minimization game with common strategy space `A`:
no player `i` can strictly reduce their own cost `J i` by more than `ε` via a unilateral deviation
`Function.update π i a`. -/
def IsEpsilonNash {N : ℕ} {A : Type*} (J : Fin N → (Fin N → A) → ℝ) (ε : ℝ)
    (π : Fin N → A) : Prop :=
  ∀ (i : Fin N) (a : A), J i π ≤ J i (Function.update π i a) + ε

/-- An exact Nash equilibrium of an `N`-player cost-minimization game (`ε = 0`). -/
def IsNashEquilibrium {N : ℕ} {A : Type*} (J : Fin N → (Fin N → A) → ℝ)
    (π : Fin N → A) : Prop :=
  IsEpsilonNash J 0 π

/-- The empirical probability distribution on a finite state space `ι` induced by an `N`-player
configuration `x : Fin N → ι`. -/
noncomputable def empiricalDist {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Fin N → ι) (s : ι) : ℝ :=
  ((Finset.univ.filter (fun i : Fin N => x i = s)).card : ℝ) / (N : ℝ)

end MFG.Spec.NPlayer

namespace MFG.NPlayer

open MFG.Spec.NPlayer

/-- **NP1.1 (Empirical distribution simplex membership and observable identity):**
For `0 < N`, `empiricalDist x` lies in the probability simplex on `ι`, and integrating any
observable `φ : ι → ℝ` against `empiricalDist x` equals the `N`-particle sample average. -/
theorem empiricalDist_mem_simplex_and_sum {N : ℕ} (hN : 0 < N) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (x : Fin N → ι) :
    (∀ s : ι, 0 ≤ empiricalDist x s) ∧
    (∑ s : ι, empiricalDist x s = 1) ∧
    (∀ φ : ι → ℝ, ∑ s : ι, empiricalDist x s * φ s = ((N : ℝ)⁻¹) * ∑ i : Fin N, φ (x i)) := by
  sorry

/-- **NP1.2 (Unilateral single-player sensitivity of the empirical distribution):**
For `0 < N`, changing player `i`'s state to `s'` perturbs `empiricalDist x` by at most `2 / N`
in `ℓ¹(ι)` and at most `1 / N` in `ℓ∞(ι)`. -/
theorem empiricalDist_update_l1_and_linf_le {N : ℕ} (hN : 0 < N) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (x : Fin N → ι) (i : Fin N) (s' : ι) :
    (∑ s : ι, |empiricalDist (Function.update x i s') s - empiricalDist x s| ≤ 2 / (N : ℝ)) ∧
    (∀ s : ι, |empiricalDist (Function.update x i s') s - empiricalDist x s| ≤ 1 / (N : ℝ)) := by
  sorry

/-- **NP1.3 (Quantitative `L²` and `ℓ¹` propagation of chaos for pairwise independent particles):**
If `X : Fin N → Ω → ι` (`0 < N`) are pairwise independent random states on a probability space
`(Ω, P)` with common marginal distribution `m : ι → ℝ`, then the expected squared `ℓ²(ι)` error of
`empiricalDist` equals `(1 - ∑ s, (m s)^2) / N ≤ 1 / N`, and the expected `ℓ¹(ι)` error is at most
`√(|ι| / N)`. -/
theorem empiricalDist_l2_and_l1_chaos_of_pairwise_indep {N : ℕ} (hN : 0 < N)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : Fin N → Ω → ι)
    (hmeas : ∀ i : Fin N, Measurable (X i))
    (hindep : Pairwise fun i j : Fin N => ProbabilityTheory.IndepFun (X i) (X j) P)
    (m : ι → ℝ) (hm : ∀ (i : Fin N) (s : ι), (P {ω | X i ω = s}).toReal = m s) :
    (∫ ω, ∑ s : ι, (empiricalDist (fun i => X i ω) s - m s) ^ 2 ∂P =
      (1 - ∑ s : ι, (m s) ^ 2) / (N : ℝ)) ∧
    (∫ ω, ∑ s : ι, (empiricalDist (fun i => X i ω) s - m s) ^ 2 ∂P ≤ 1 / (N : ℝ)) ∧
    (∫ ω, ∑ s : ι, |empiricalDist (fun i => X i ω) s - m s| ∂P ≤
      Real.sqrt ((Fintype.card ι : ℝ) / (N : ℝ))) := by
  sorry

/-- **NP1.4 (Abstract Nash Certainty Equivalence / `ε`-Nash meta-theorem):**
If `a_star : A` is optimal for the mean-field cost `J_mf · m_star`, and in an `N`-player game
(`0 < N`) the symmetric profile `fun _ => a_star` approximates `J_mf a_star m_star` within `δ_eq`
from above while unilateral deviations are bounded below by `J_mf a m_star - δ_dev`, then
`0 ≤ δ_eq + δ_dev` and `fun _ => a_star` is a `(δ_eq + δ_dev)`-Nash equilibrium. -/
theorem epsilonNash_of_meanField_approx {N : ℕ} (hN : 0 < N) {A M : Type*}
    (J : Fin N → (Fin N → A) → ℝ) (J_mf : A → M → ℝ)
    (a_star : A) (m_star : M) (δ_eq δ_dev : ℝ)
    (h_opt : ∀ a : A, J_mf a_star m_star ≤ J_mf a m_star)
    (h_eq : ∀ i : Fin N, J i (fun _ => a_star) ≤ J_mf a_star m_star + δ_eq)
    (h_dev : ∀ (i : Fin N) (a : A),
      J_mf a m_star - δ_dev ≤ J i (Function.update (fun _ => a_star) i a)) :
    (0 ≤ δ_eq + δ_dev) ∧ IsEpsilonNash J (δ_eq + δ_dev) (fun _ => a_star) := by
  sorry

/-- **NP1.5 (Quantitative `O(N^{-1/2})` `ε`-Nash theorem for finite-state randomized games):**
Let `c : ι → (ι → ℝ) → ℝ` be `L`-Lipschitz in its empirical-measure argument with respect to
`ℓ¹(ι)`. If `p_star` in the probability simplex `Δ(ι)` is a symmetric mean-field equilibrium
(`∀ p ∈ Δ(ι), ∑ s, p_star s * c s p_star ≤ ∑ s, p s * c s p_star`), then independent sampling from
`p_star` by all `N` players (`0 < N`) forms a `2 * L * (√(|ι| / N) + 1 / N)`-Nash equilibrium of
the `N`-player expected-cost game. -/
theorem finiteState_randomized_mfg_to_epsilonNash {N : ℕ} (hN : 0 < N)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → (ι → ℝ) → ℝ) {L : ℝ} (hL_nonneg : 0 ≤ L)
    (hL : ∀ (s : ι) (μ ν : ι → ℝ), |c s μ - c s ν| ≤ L * ∑ r : ι, |μ r - ν r|)
    (p_star : { p : ι → ℝ // (∀ s : ι, 0 ≤ p s) ∧ ∑ s : ι, p s = 1 })
    (h_mfg : ∀ p : { p : ι → ℝ // (∀ s : ι, 0 ≤ p s) ∧ ∑ s : ι, p s = 1 },
      ∑ s : ι, p_star.1 s * c s p_star.1 ≤ ∑ s : ι, p.1 s * c s p_star.1) :
    let Δ := { p : ι → ℝ // (∀ s : ι, 0 ≤ p s) ∧ ∑ s : ι, p s = 1 }
    let J : Fin N → (Fin N → Δ) → ℝ := fun i π =>
      ∑ x : Fin N → ι, (∏ j : Fin N, (π j).1 (x j)) * c (x i) (empiricalDist x)
    IsEpsilonNash J (2 * L * (Real.sqrt ((Fintype.card ι : ℝ) / (N : ℝ)) + 1 / (N : ℝ)))
      (fun _ => p_star) := by
  sorry

/-- **NP1.6 (Exact `N`-player Nash equilibrium, self-impact `O(1/N)` shift, and `O(1/N²)`-Nash
bound in the monotone linear-quadratic crowd game):**
In `EuclideanSpace ℝ (Fin d)` with `0 < N` and monotone congestion coupling `0 ≤ κ`, consider the
symmetric `N`-player quadratic game with cost
`J_i(a) = (1 / 2) * ‖a_i - x₀‖^2 + κ * ⟪a_i, N⁻¹ • ∑ j, a_j⟫_ℝ`.
Then:
1. `a_N := (1 + κ + κ / N)⁻¹ • x₀` gives the unique Nash equilibrium of the `N`-player game
   (among all, possibly asymmetric, profiles `Fin N → EuclideanSpace ℝ (Fin d)`),
2. `a_mf := (1 + κ)⁻¹ • x₀` is the unique mean-field equilibrium,
3. `‖a_N - a_mf‖ = κ / ((1 + κ) * (1 + κ + κ / N) * N) * ‖x₀‖`, and
4. playing `a_mf` decentralizedly is a `(κ^2 * ‖x₀‖^2) / (2 * (1 + κ)^2 * N * (N + 2 * κ))`-Nash
   equilibrium of the `N`-player game. -/
theorem static_lq_nplayer_unique_nash_and_limit {d N : ℕ} (hN : 0 < N)
    (x₀ : EuclideanSpace ℝ (Fin d)) {κ : ℝ} (hκ : 0 ≤ κ) :
    let E := EuclideanSpace ℝ (Fin d)
    let J : Fin N → (Fin N → E) → ℝ := fun i a =>
      (1 / 2 : ℝ) * ‖a i - x₀‖ ^ 2 + κ * inner ℝ (a i) (((N : ℝ)⁻¹) • ∑ j : Fin N, a j)
    let a_N : E := ((1 + κ + κ / (N : ℝ))⁻¹) • x₀
    let a_mf : E := ((1 + κ)⁻¹) • x₀
    (∀ π : Fin N → E, IsNashEquilibrium J π ↔ π = fun _ => a_N) ∧
    (∀ m : E, (∀ v : E,
        (1 / 2 : ℝ) * ‖m - x₀‖ ^ 2 + κ * inner ℝ m m ≤
        (1 / 2 : ℝ) * ‖v - x₀‖ ^ 2 + κ * inner ℝ v m) ↔ m = a_mf) ∧
    ‖a_N - a_mf‖ = (κ / ((1 + κ) * (1 + κ + κ / (N : ℝ)) * (N : ℝ))) * ‖x₀‖ ∧
    IsEpsilonNash J
      ((κ ^ 2 * ‖x₀‖ ^ 2) / (2 * (1 + κ) ^ 2 * (N : ℝ) * ((N : ℝ) + 2 * κ)))
      (fun _ => a_mf) := by
  sorry

end MFG.NPlayer
```

---

## 4. Deliverable Groups (2 to 6 Results Each, Ordered Smallest Useful First)

Every group below belongs to Part II, Chapter `NPlayer` (`lean/MFG/NPlayer/`,
`Challenges/MFG/NPlayer/`, `vault/MFG/NPlayer/`, `book/MFG/NPlayer/` in `book/structure.toml`
lines 131–133), except for optional thin Wasserstein empirical-measure re-exports noted under
`NP5` (`AnalysisBase/Transport`, `book/structure.toml` lines 57–59).

| Group | Chapter (`book/structure.toml`) | Results | Prerequisites | Summary of Results |
|---|---|---:|---|---|
| **NP1** | `MFG/NPlayer` | 6 | Pinned Mathlib only | **(Compiled in §3.4.)** `empiricalDist` simplex/observable identity (`NP1.1`); $2/N$ unilateral sensitivity (`NP1.2`); $L^2/\ell^1$ pairwise-independent finite-state chaos (`NP1.3`); abstract NCE $\varepsilon$-Nash meta-theorem (`NP1.4`); static finite-state $O(N^{-1/2})$ $\varepsilon$-Nash (`NP1.5`); static LQ unique $N$-player Nash, $O(1/N)$ self-impact shift, and $O(1/N^2)$-Nash (`NP1.6`). |
| **NP2** | `MFG/NPlayer` | 5 | `NP1`, `AnalysisBase/FixedPoints` (Brouwer), `MFG/FiniteState` (discrete-time spec) | **Nash's Theorem and Discrete-Time Finite-State $N$-Player Games (`nash1`, `gomesDiscreteTimeFinite2010`, `Fischer`):** (1) Nash's existence theorem on $\prod_{i=1}^N \Delta(\iota_i)$ via Nash's continuous gain map + Brouwer (plus symmetric Nash existence via single-simplex Brouwer); (2) horizon-$K$ discrete-time finite-state Markov Nash existence by backward induction; (3) discrete-time empirical-measure propagation of chaos ($\sup_{k \le K} \mathbb{E}\|\mu^{N,k} - m^k\|_{\ell^1} \le C_K N^{-1/2}$) under Lipschitz transition kernels via discrete Gronwall; (4) decentralized $O(N^{-1/2})$-Nash equilibrium on $\{0, \dots, K\}$ from any `IsDiscreteTimeMFGSolution`; (5) subsequential (and full, under Lasry–Lions monotonicity) convergence as $N \to \infty$ of symmetric $N$-player Markov Nash equilibria to `IsDiscreteTimeMFGSolution`. |
| **NP3** | `MFG/NPlayer` | 4 | `NP1`, `MFG/FiniteState` (continuous-time ODE spec) | **Continuous-Time Finite-State Jump-Process $N$-Player Games (`gomesContinuousTimeFinite2013`, `BHK`, `CecchinPelino`):** (1) Kolmogorov forward equation and $O(1/N)$ $L^2$ propagation of chaos on $[0, T]$ for $N$ interacting finite-state Markov chains with empirical-measure-dependent jump rates via `ODE/Gronwall`; (2) continuous-time decentralized $O(N^{-1/2})$-Nash theorem from `IsFiniteStateMFGSolution`; (3) $O(1/N)$ defect of a $C^2$ simplex master field $U(t, s, \mu^N)$ plugged into the $N$-player backward HJB ODE system on $\iota^N$ (`CecchinPelino`, `bertucciMeanFieldGames2024`); (4) convergence $u^{N,i}(0, x) \to u(0, x_i)$ at rate $O(N^{-1/2})$ under Lasry–Lions monotonicity. |
| **NP4** | `MFG/NPlayer` | 5 | `NP1`, `MFG/LinearQuadratic` (`LQ1`, `LQ4`, `LQ6`) | **Linear-Quadratic $N$-Player Differential Games (`BP`, `MR3377926`, `Caines2`, `BSYY`, `MR2945936`):** (1) exact $N$-player coupled algebraic Riccati system, feedback gain $p_N$, ergodic cost $\lambda_N$, and invariant $N$-particle `multivariateGaussian` law on $(\mathbb{R}^d)^N$ for ergodic isotropic LQG (`BP` §3, requiring **no** Itô SDEs); (2) explicit $O(1/N)$ convergence $(p_N, \lambda_N) \to (p_\infty, \lambda_\infty)$ and $k$-marginal Gaussian propagation of chaos to $m_\infty^{\otimes k}$ (`BP` Thm. 4.1 & Cor. 4.3); (3) discounted infinite-horizon $N$-player LQG convergence (`MR3377926`); (4) finite-horizon $N$-player coupled Riccati ODE existence and $O(1/N)$ convergence to the MFG Riccati pair (`Caines2`, `BSYY`); (5) finite-horizon LQG decentralized $\varepsilon_N$-Nash rate and social-optimum vs Nash price-of-anarchy comparison (`Caines2`, `MR2945936`). |
| **NP5** | `MFG/NPlayer` (using `AnalysisBase/Transport` interface) | 4 | `NP1`, `AnalysisBase/Transport` (`TauCeti` empirical $W_1$ wrapper), `PDEBase/Control` | **Continuous-Space Nonlocal Propagation of Chaos and Deterministic $\varepsilon$-Nash (`Sz`, `Cardialaguet10`, `GPV` §10.1, `lacker4`):** (1) Dobrushin deterministic ODE stability $W_1(\mu_t, \nu_t) \le e^{L t} W_1(\mu_0, \nu_0)$ for $(x, W_1)$-Lipschitz McKean–Vlasov vector fields on $\mathbb{R}^d$; (2) a.s. uniform-in-time propagation of chaos $\sup_{t \in [0, T]} W_1(\mu^N_t, m_t) \to 0$ for i.i.d. initial positions (combining (1) with `TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae`); (3) deterministic nonlocal $\varepsilon_N$-Nash theorem (`Cardialaguet10` Thm. 1.5 / `GPV` §10.1) with $\varepsilon_N \le C(\mathbb{E}[W_1(\mu^N_0, m_0)] + 1/N)$; (4) open-loop exchangeable-limit / de Finetti characterization (`TauCeti.Probability.deFinetti_empiricalMeasure`, `Fischer`, `lacker4`)—leaving diffusive McKean–Vlasov SDEs and PDE Master-Equation convergence (`2015arXiv150902505C`, `ricciardiConvergenceProblemMean2023`) until `AnalysisBase/Stochastic` and `PDEBase/Parabolic` Schauder layers land. |

---

## 5. Imprecisions and Convention Differences in the Sources (Flagged Neutrally for the Owner)

1. **Self-included ($\mu^N = \frac{1}{N}\sum_{j=1}^N \delta_{X_j}$) vs self-excluded
   ($\mu^{N,-i} = \frac{1}{N-1}\sum_{j \ne i} \delta_{X_j}$) empirical measures:**
   `BP` (eq. (2.2)), `MR3377926`, and `CecchinPelino` couple player $i$ to the $(N-1)$-player
   empirical measure $\mu^{N,-i}$ (requiring $N \ge 2$), whereas `Cardialaguet10` (§1.3),
   `gomesDiscreteTimeFinite2010`, and `carmona2018probabilistic` often use the full empirical
   measure $\mu^N$ (well-defined for all $N \ge 1$). Because $\|\mu^N - \mu^{N,-i}\|_{\mathrm{TV}} \le \frac{2}{N}$
   for $N \ge 2$, both give the **same** $N \to \infty$ MFG limit and $O(N^{-1/2})$ $\varepsilon$-Nash
   rate, but they shift the **exact** $N$-player LQ feedback gain at order $O(1/N)$ (compare `NP1.6`,
   where self-inclusion produces $\kappa/N$ in $(1 + \kappa + \kappa/N)^{-1}$, whereas self-exclusion
   in a static one-shot game has zero direct self-sensitivity), and $\frac{1}{N-1}$ evaluates to the
   junk value `0` at $N = 1$ in Lean unless `(hN : 2 ≤ N)` is required. Both conventions are valid;
   Group `NP1` uses $\mu^N$ (`0 < N`), while Group `NP4` (`BP`) will state `(hN : 2 ≤ N)` where matching
   Bardi–Priuli's exact $(N-1)^{-1}$ formulas.
2. **Open-loop vs Markovian closed-loop $N$-player Nash equilibria (`BP`, `carmona2018probabilistic`
   Vol. I §2.1, `Fischer`, `lacker4`):**
   In dynamic $N$-player games ($K \ge 2$ steps or $T > 0$), open-loop controls $\alpha_i(t, \omega)$
   and state-feedback controls $\alpha_i(t, X_1(t), \dots, X_N(t))$ yield **different** exact
   $N$-player Nash equilibria: under closed-loop feedback, player $i$'s deviation alters $X_i(t)$ and
   thereby changes the other players' actions $\alpha^*_j(t, X(t))$ at rate $O(1/N)$ (`BP` §3).
   Several introductory MFG treatments pass silently between open-loop deviations (used in standard
   $\varepsilon$-Nash proofs, where the other $N-1$ players keep decentralized feedback
   $\alpha^*(t, X_j(t))$ depending only on their **own** state $X_j(t)$!) and full-state Markovian
   closed-loop Nash equilibria (used in Master-Equation convergence `2015arXiv150902505C`,
   `CecchinPelino`, `BP`). In Lean, the strategy type `A` passed to `IsEpsilonNash` makes this choice
   completely explicit and unambiguous.
3. **Dimension-dependent $W_1$ empirical convergence rates vs dimension-free $O(N^{-1/2})$ rates:**
   Informal remarks in continuous-space MFG lecture notes occasionally quote $\varepsilon_N = O(N^{-1/2})$
   without qualification for $W_1$-Lipschitz couplings on $\mathbb{R}^d$. In fact, for i.i.d. laws on
   $\mathbb{R}^d$, $\mathbb{E}[W_1(\mu^N_0, m_0)]$ is $O(N^{-1/2})$ for $d = 1$,
   $O(N^{-1/2} \log N)$ for $d = 2$, and $O(N^{-1/d})$ for $d \ge 3$ (whereas `TauCeti` currently
   proves qualitative a.s. convergence `tendsto_wassersteinEDist_empiricalMeasure_ae`). By contrast,
   the $O(N^{-1/2})$ rate **is** dimension-free on finite state spaces (`NP1.3`, `NP1.5`, with factor
   $\sqrt{|\iota|/N}$) and for linear/smooth-observable couplings such as LQG empirical means (`NP4`).
4. **Payoff maximization vs cost minimization and sign of $\varepsilon$:**
   Game-theory sources (`nash1`) maximize utility $u_i$, whereas the MFG literature (`GPV`, `BP`,
   `gomesDiscreteTimeFinite2010`, `Cardialaguet10`) minimizes cost $J_i$. `IsEpsilonNash` adopts cost
   minimization (`J i π ≤ J i (Function.update π i a) + ε`), under which substituting `a = π i`
   for any `i : Fin N` (`0 < N`) automatically implies `0 ≤ ε`.
