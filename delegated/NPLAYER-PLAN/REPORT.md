# Report: `NPLAYER-PLAN`

## What Was Done

1. **Verified clone and branch:** Confirmed `git branch --show-current` printed `work/NPLAYER-PLAN`
   inside `~/WorkLocal/lean4mfg/delegated/NPLAYER-PLAN` before doing any work.
2. **Surveyed papers, books, and bibliography:**
   - Checked all seven registered Part III papers (`paper_registry/ROADMAP.md`,
     `paper_registry/analysis/*.md`, and `literature/papers/*/*.tex`), confirming that none uses an
     $N$-player theorem inside its formal proof graph, while `GomesRicciardi2026` (`final_version.tex`,
     lines 350–369) and `GomesUcer2026` (`main.tex`, lines 475–484) cite the $N$-player /
     $\varepsilon$-Nash / Master-Equation convergence problem as motivation and downstream scope.
   - Checked `GomesPimentelVoskanyan2016.pdf` (`GPV`: Preface pp. 4–5, §2.5 p. 17 on $N$-player LQ
     games `BP`/`BP2`/`MR3377926`, and §10.1 pp. 91–93 on deterministic nonlocal $W_1$ MFGs
     `cardaliaguet` / `Cardialaguet10`).
   - Verified every bibliography key cited in `docs/NPLAYER_PLAN.md` programmatically against
     `bibliography/mfgv10_nn.bib` (42 existing keys, zero invented or renamed keys).
3. **Inventoried Mathlib, `lean/`, `TauCeti`, sibling plans, and sibling repositories:**
   - Confirmed Mathlib (`v4.35.0`) has zero strategic-form Nash/$\varepsilon$-Nash definitions and no
     continuous-time Itô/SDE layer, but already provides `ProbabilityTheory.IndepFun.variance_sum`,
     `variance_sum_pi`, `IdentDistrib`, `strong_law_ae`, `multivariateGaussian`, `Sion.exists_isSaddlePointOn`,
     and `ODE/Gronwall`.
   - Confirmed `TauCeti` already provides `empiricalMeasureOfFintype`,
     `tendsto_wassersteinEDist_empiricalMeasure_ae` ($W_p$ Glivenko–Cantelli on separable pseudometric
     spaces), and `deFinetti_empiricalMeasure`.
   - Aligned dependencies with sibling plans `FIXED-POINTS-PLAN`, `FINITE-STATE-PLAN`, and `LQ-PLAN`.
4. **Compiled Group `NP1` against the pinned Mathlib:**
   - Wrote `~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/NPlayerPlanScratch.lean`
     (outside the repository) with `set_option autoImplicit false`, three minimal candidate `Spec`
     definitions (`IsEpsilonNash`, `IsNashEquilibrium`, `empiricalDist`, explicitly flagged for owner
     approval), and six `sorry`-stubbed theorems (`empiricalDist_mem_simplex_and_sum`,
     `empiricalDist_update_l1_and_linf_le`, `empiricalDist_l2_and_l1_chaos_of_pairwise_indep`,
     `epsilonNash_of_meanField_approx`, `finiteState_randomized_mfg_to_epsilonNash`, and
     `static_lq_nplayer_unique_nash_and_limit`).
   - Compiled it sequentially with `lake env lean` (after checking no other `lake`/`lean` process was
     running), exiting with code `0` and only the 6 expected `declaration uses 'sorry'` warnings.
5. **Wrote `docs/NPLAYER_PLAN.md` and `delegated/NPLAYER-PLAN/REPORT.md`:**
   - Structured the roadmap into five deliverable groups (`NP1`–`NP5`, 4–6 results each, 24 results
     total) mapped to `MFG/NPlayer` in `book/structure.toml`.

## What I Am Unsure Of

- **Self-inclusion ($\frac{1}{N}\sum_{j=1}^N \delta_{X_j}$) vs self-exclusion
  ($\frac{1}{N-1}\sum_{j \ne i} \delta_{X_j}$) in `MFG/Spec/NPlayer`:** Both conventions appear across
  the canonical bibliography (`Cardialaguet10` and `gomesDiscreteTimeFinite2010` vs `BP` and
  `CecchinPelino`). Group `NP1` uses $\mu^N$ (`0 < N`), which avoids division by zero at $N = 1$ and
  already exhibits the genuine $O(1/N)$ self-impact shift in `NP1.6`; when `NP4` formalizes Bardi–Priuli
  (`BP`), the owner should decide whether to add an explicit `empiricalDistExcluding` (`2 ≤ N`) or
  present both formulas side by side.
- **Simplex representation across `MFG/FiniteState` and `MFG/NPlayer`:** `NP1.5` uses the transparent
  subtype `{ p : ι → ℝ // (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 }` so `NP1` needs no cross-chapter import;
  once `MFG/Spec/FiniteState` is approved by the owner, `MFG/NPlayer` can share the exact same simplex
  type (`stdSimplex ℝ ι` or `ProbSimplex ι`).

## Surprises

1. **`TauCeti` already has $W_p$ empirical Glivenko–Cantelli and de Finetti:**
   `TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae` and `TauCeti.Probability.deFinetti_empiricalMeasure`
   are already proved and pinned on `main`, removing the measure-theoretic bottleneck for deterministic
   nonlocal McKean–Vlasov propagation of chaos (`NP5`) once wrapped through `AnalysisBase/Interface/Transport.lean`.
2. **Stationary ergodic LQG $N$-player convergence (`BP`) needs zero Itô calculus:**
   Because the invariant law of the $N$-player Ornstein–Uhlenbeck system in `BP` §3 is an explicit
   finite-dimensional Gaussian solved via coupled algebraic Riccati/Lyapunov equations, both the
   $O(1/N)$ feedback convergence and $k$-marginal propagation of chaos in `NP4` can be formalized
   using Mathlib's `ProbabilityTheory.multivariateGaussian` well before `AnalysisBase/Stochastic`
   builds continuous-time SDEs.
3. **Quadratic tracking with $\frac{\kappa}{2}\|a_i - \bar a\|^2$ vs congestion $\kappa\langle a_i, \bar a\rangle$:**
   In a pure static game with $\frac{1}{2}\|a_i - x_0\|^2 + \frac{\kappa}{2}\|a_i - \bar a\|^2$, the
   self-impact factor $(1 - 1/N)$ multiplies $(a_i - \bar a)$, which vanishes identically at symmetric
   profiles $a_j \equiv a_*$ so $a^{(N)}_* = a^{(\infty)}_* = x_0$ trivially; by contrast, the Lasry–Lions
   monotone congestion coupling $\kappa \langle a_i, \bar a\rangle$ (`NP1.6`) exhibits both automatic
   symmetry of all Nash equilibria and a sharp non-vanishing $O(1/N)$ shift
   $a^{(N)}_* = (1 + \kappa + \kappa/N)^{-1} x_0 \ne (1 + \kappa)^{-1} x_0 = a^{(\infty)}_*$ together
   with an exact $O(1/N^2)$ decentralized Nash regret.
