Verdict: PASS

# Audit comparison: `GU-MFG-Iff-VI`

- **Note:** `vault/Papers/GomesUcer2026/GU-MFG-Iff-VI.md`
- **Lean declarations:** `TimeDependentMFGChallenge.Supplementary.isMFGSolution_iff_isVISolution`, `TimeDependentMFGChallenge.Supplementary.mem_valueClassU_iff`
- **Challenge:** `Challenges.Papers.GomesUcer2026.Supplementary` (`examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/Supplementary.lean:518-551`)
- **Source:** `gomesExistenceStructureFirstOrder2026`, `literature/papers/GomesUcer2026/main.tex`, Definition 1.7 (`def:u-classes-at-given-m`, `def:Um`, lines 380–392), citing Theorem 1.6 (`weak.is.strong`) and Lemma `strong.is.weak`
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

Under the assumptions of Theorem 1.6 (`weak.is.strong`) — Problem 1 setting, Assumption 1 (monotonicity), Assumption 2 (basic power growth, exponents $\alpha, \beta > 1$), and Assumption 5 (highest-order momentum term free of time/space/density) — Definition 1.7 defines $\mathcal{U}(m)$ for $m \in L^\beta(Q; \mathbb{R}_0^+)$ as the set of $u \in BV(Q)$ satisfying the five integrability bounds `integrability.further.du`, `.ut`, `.mdu`, `.H` (with `.m` on $m$) and the two conditions claimed equivalent by Theorem 1.6 and Lemma `strong.is.weak`:
1. $(m, u)$ is an MFG-solution (Definition 1.1);
2. $(m, u)$ is a VI-solution (Definition 1.3).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}`, `[Fact (0 < d)]` (both) | source | Positive dimension `d ≥ 1`, matching Theorem 1.6 (`GU-Theorem-Weak-Is-Strong`) |
| `(T : ℝ)`, `(H : ...)`, `(DpH : ...)`, `(m₀ uT : Field d)` | source | Problem 1 data |
| `hset : ProblemSetting` — `horizon_pos`, `periodic_H`, `aemeasurable_H`, `continuous_H_pm`, `hasFDerivAt_H_p`, `continuous_DpH_pm`, `initial_continuous`, `initial_periodic`, `initial_nonneg`, `terminal_contDiff`, `terminal_periodic` | source | All 11 fields of Problem 1 setting (`prob.mfg`) |
| `hmon : HypothesisMonotone` — `monotone` | source | Assumption 1 (`onH.monotone`) |
| `hpow : HypothesisPowerGrowth` — data `C`, `α`, `β`, `V` | source | Constants and potential of Assumption 2 (`onH.powergrowth`) |
| `hpow : HypothesisPowerGrowth` — `hC`, `hα`, `hβ`, `V_memLp`, `V_ge_one`, `V_integral_le`, `H_zero_momentum_upper`, `DpH_upper`, `H_lower` | source | All 9 property fields of Assumption 2 |
| `hhigh : HypothesisHighestOrderFree` — `R`, `R_monotone`, `R_ge_one`, `bound` | source | All 4 fields of Assumption 5 (`onH.highest-order-p.has-no-txm`) |
| `(m u : STField d)` (both) | source | Density and value function |
| `(Du : STGradient d)`, `(ν : SignedMeasure (SpaceTime d))`, `(u0 uEnd : Field d)` (`isMFGSolution_iff_isVISolution`) | source | Derivative/trace witnesses of `u` (shared across both sides of the equivalence) |
| `hreg : SolutionRegularity` — `density_memLp`, `gradient_memLp`, `timeDeriv_singular_nonneg`, `timeDeriv_negPart_memLp`, `shifted_energy_bounded` | source | All 5 fields covering `integrability.further.m`, `.du`, `.ut`, `.mdu` |
| `hH : HJUpperIntegrability` — `timeDeriv_singular_nonneg`, `posPart_memLp` | source | Both fields covering `integrability.further.H` |
| Conclusion (`isMFGSolution_iff_isVISolution`) | source | `IsMFGSolution ↔ IsVISolution` for the same derivative data |
| Conclusion (`mem_valueClassU_iff`) | source | `u ∈ ValueClassU` iff there exist derivative/trace witnesses satisfying `IsVISolution`, `SolutionRegularity`, and `HJUpperIntegrability` |

## Constants, witnesses, and checks

- **Constants and witnesses:** `isMFGSolution_iff_isVISolution` uses the same derivative witnesses `(Du, ν, u0, uEnd)` on both sides; `mem_valueClassU_iff` existentially quantifies `(Du, ν, u0, uEnd)` identically to `ValueClassU` (which unfolds to `IsRegularMFGPair`). No unspecified constants appear.
- **Vacuity and junk values:** Non-vacuous (satisfied by the solutions produced by Theorem 1.5 under Assumptions 1, 2, 5, and 7A/7B). Every integral in both `IsMFGSolution` and `IsVISolution` is guarded by explicit integrability/measurability conditions.
- **Note vs source vs Lean:** Faithful. The note explicitly documents that Lemma `strong.is.weak` alone is stated under Assumption 1 only in the paper, whereas here it is proved under the assumptions of Definition 1.7 (Assumptions 1, 2, 5 plus the five bounds), and that `d ≥ 1` follows `GU-Theorem-Weak-Is-Strong`.
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `GU-MFG-Iff-VI`.
