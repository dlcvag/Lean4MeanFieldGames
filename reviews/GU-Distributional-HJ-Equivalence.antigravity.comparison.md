Verdict: PASS

# Audit comparison: `GU-Distributional-HJ-Equivalence`

- **Note:** `vault/Papers/GomesUcer2026/GU-Distributional-HJ-Equivalence.md`
- **Lean declarations:** `TimeDependentMFGChallenge.Supplementary.hjDistributional_iff`, `TimeDependentMFGChallenge.Supplementary.hjDistributional_of_isMFGSolution`
- **Challenge:** `Challenges.Papers.GomesUcer2026.Supplementary` (`examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/Supplementary.lean:492-516`)
- **Source:** `gomesExistenceStructureFirstOrder2026`, `literature/papers/GomesUcer2026/main.tex`, Definition 1.1 (`def.strong.sol`, `def:hjb-strong`, lines 252–264)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

Definition 1.1 (`def:hjb-strong`, lines 258–264) states that for $(m, u) \in L^1(Q; \mathbb{R}_0^+) \times BV(Q)$ on $Q = (0, T) \times \mathbb{T}^d$ ($T > 0$), by the Lebesgue decomposition of the measure $du_t = u_t^{\mathrm{ac}}\,dx\,dt + du_t^{\mathrm{s}}$, the distributional inequality $-u_t + H(t, x, Du, m) \le 0$ in $Q$ is equivalent to the pair of conditions $u_t^{\mathrm{s}} \ge 0$ and $-u_t^{\mathrm{ac}} + H(t, x, Du, m) \le 0$ a.e. in $Q$. For the distributional inequality to make sense, $H(\cdot, Du, m)$ must be (locally) integrable; under Assumption 2 (basic power growth) this holds globally in $L^1(Q)$ for every MFG-solution, since $H = u_t^{\mathrm{ac}}$ a.e. on $\{m > 0\}$ and $-CV \le H \le u_t^{\mathrm{ac}}$ a.e. on $\{m = 0\}$ (so $\lvert H\rvert \le CV + \lvert u_t^{\mathrm{ac}}\rvert \in L^1(Q)$).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (both) | ruled (plan.md section 14) | Arbitrary dimension `d ∈ ℕ`, including `d = 0` |
| `{T : ℝ}`, `(hT : 0 < T)` (`hjDistributional_iff`); `(T : ℝ)` (`hjDistributional_of_isMFGSolution`) | source | Positive time horizon `T > 0` (supplied by `hset.horizon_pos` in the second theorem) |
| `(H : SpaceTime d → Point d → ℝ → ℝ)`, `(DpH : ...)` | source | Hamiltonian `H` and momentum gradient `D_p H` |
| `(m u : STField d)`, `(Du : STGradient d)`, `(ν : SignedMeasure (SpaceTime d))`, `(u0 uEnd : Field d)` | source | Candidate pair `(m, u)` and its BV/trace witnesses |
| `(m₀ uT : Field d)` (`hjDistributional_of_isMFGSolution`) | source | Initial density and terminal datum |
| `hu : IsBVCylinder` — `function_integrable`, `gradient_integrable`, `weak_gradient`, `timeDeriv_carried`, `initialTrace_integrable`, `terminalTrace_integrable`, `green` | source | All 7 fields expressing `u ∈ BV(Q)` with `Du ∈ L^1(Q)`, `ν` carried on `Q`, and interior traces `u0, uEnd` |
| `(hH : Integrable (fun z => H z (Du z) (m z)) (cylMeasure T d))` (`hjDistributional_iff`) | ruled (docs/SPEC_CHANGES.md, 26 Dec 2026) | Ensures `H(·, Du, m)` defines a distribution and eliminates junk integrals (proved for every MFG-solution under Assumption 2 in part 2) |
| `hset : ProblemSetting` — `horizon_pos`, `periodic_H`, `aemeasurable_H`, `continuous_H_pm`, `hasFDerivAt_H_p`, `continuous_DpH_pm`, `initial_continuous`, `initial_periodic`, `initial_nonneg`, `terminal_contDiff`, `terminal_periodic` | source | All 11 fields of Problem 1 setting (`prob.mfg`) |
| `hpow : HypothesisPowerGrowth` — data `C`, `α`, `β`, `V` | source | Constants and potential of Assumption 2 (`onH.powergrowth`) |
| `hpow : HypothesisPowerGrowth` — `hC`, `hα`, `hβ`, `V_memLp`, `V_ge_one`, `V_integral_le`, `H_zero_momentum_upper`, `DpH_upper`, `H_lower` | source | All 9 property fields of Assumption 2 (with paper's normalization `eq:assH.potential`; `exists_powerGrowth_of_euclidean` removes the norm and normalization differences) |
| `hsol : IsMFGSolution` — `density_integrable`, `density_nonneg`, `value_bv`, `flux_integrable`, `energy_integrable`, `hj_singular_nonneg`, `hj_le`, `hj_eq`, `transport`, `terminal_le`, `energy_ineq` | source | All 11 fields of Definition 1.1 (`def.strong.sol`) |
| Conclusion (`hjDistributional_iff`) | source | Equivalence of `HJDistributional` with `SingularPartNonneg ν ∧ ∀ᵐ z, -(timeDerivAC ν z) + H z (Du z) (m z) ≤ 0` |
| Conclusion (`hjDistributional_of_isMFGSolution`) | source | Every MFG-solution under Assumption 2 satisfies `HJDistributional` (including `H(·, Du, m) ∈ L^1(Q)`) |

## Constants, witnesses, and checks

- **Constants and witnesses:** Neither theorem introduces existential witnesses or unspecified constants.
- **Vacuity and junk values:** Non-vacuous (e.g., `H(z,p,m) = ‖p‖^2 - m + 1`, `m = 1`, `u = 0`, `ν = 0`). Part 1 takes `hH` explicitly and part 2 proves it, so `H` is always genuinely integrable.
- **Proof sketch for `d = 0` (`plan.md section 14`):** At `d = 0`, `UnitCube 0 = {0}` has mass `1`, `cylinder T 0 = (0, T) × {0}`, and `TestFunction 0` is `C^1(ℝ)` functions of time alone; the signed measure cutoff and Lebesgue decomposition on `(0, T)` work identically.
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `GU-Distributional-HJ-Equivalence`.
