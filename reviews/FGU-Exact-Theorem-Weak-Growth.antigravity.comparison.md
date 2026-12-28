Verdict: PASS

# Audit comparison: `FGU-Exact-Theorem-Weak-Growth`

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Theorem-Weak-Growth.md`
- **Lean declaration:** `StationaryMFGExact.exists_weakSolution_of_weakGrowth`
- **Challenge:** `Challenges.Papers.FerreiraGomesUcer2025.Exact` (`examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean:239-247`)
- **Source:** `ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Theorem `thm:main-weak.power.growth` (lines 327–329)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

Theorem `thm:main-weak.power.growth` assumes $d \in \mathbb{N}$, that $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ satisfies `onH.monotone` (including `(H1)`) and `onH.weakgrowth` (constants $C > 0$, $\alpha > 1$, $\beta > 0$, and continuous uniform-in-$x$ bound $f$ on $\mathbb{R}^d \times \mathbb{R}^+$), and that $V \in L^{\bar\beta'}(\mathbb{T}^d)$ with $\bar\beta = \beta + 1$, $\bar\gamma = \alpha(\beta + 1)/\beta$, and $\bar\beta' = (\beta + 1)/\beta$. It concludes that there exists a weak solution $(m, u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ in the sense of `def:weak`.

## Proof sketch for `d : ℕ` including `d = 0` (`plan.md section 14`)

For `d = 0`, `Point 0 = {0}`, `UnitCube 0 = {0}`, and `cubeMeasure 0` is the Dirac mass at `0`. Taking `m = fun _ => 1`, `u = fun x => V x - H x 0 1`, and `Du = 0`:
- `m ≥ 0`, `m ∈ L^1`, and `m ∈ L^{β+1}` since `cubeMeasure 0` has mass `1`.
- Every `φ ∈ SmoothPeriodic 0` is constant with `φ.gradient = 0`, so `HasSobolevGradient p u Du` holds for every `p` (in particular `1` and `α(β+1)/β`).
- For any admissible test pair `(μ, υ, Dυ)` with `c ≤ μ 0` (`c > 0`), the variational integrand on the singleton is `(-υ 0 - H 0 0 (μ 0) + V 0)(μ 0 - 1) + (μ 0 - 1)(υ 0 - (V 0 - H 0 0 1)) = (-H 0 0 (μ 0) + H 0 0 1)(μ 0 - 1)`, which is integrable on the singleton and nonnegative by `hmon.monotone` at `p₁ = p₂ = 0`, `m₁ = μ 0`, `m₂ = 1`.
Hence the theorem holds at `d = 0` as well as for all `d ≥ 1`.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md section 14) | Covers all `d ∈ ℕ`, including `d = 0` (proof sketch above) |
| `{C α β : ℝ}` | source | Growth constants from `onH.weakgrowth` |
| `(V : Field d)` | source | Potential `V` (no periodicity assumed; only values on `UnitCube d` matter) |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian `H` |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient `D_p H` |
| `hmon.aemeasurable_H` (`RegularityH` via `HypothesisMonotone`) | ruled (docs/SPEC_CHANGES.md, 26 Dec 2026) | `(H1)` Lebesgue measurability on `Q × ℝ^d × (0, ∞)` |
| `hmon.continuous_H` (`RegularityH` via `HypothesisMonotone`) | source | `(H1)` continuity of `H(x, ·, ·)` for a.e. `x` |
| `hmon.gradient_H` (`RegularityH` via `HypothesisMonotone`) | source | `(H1)` explicit `HasFDerivAt` tying `DpH` to `D_p H` |
| `hmon.continuous_DpH` (`RegularityH` via `HypothesisMonotone`) | source | `(H1)` continuity of `DpH(x, ·, ·)` for a.e. `x` |
| `hmon.monotone` (`HypothesisMonotone`) | source | Lasry–Lions monotonicity `hmon` |
| `hgrowth.C_pos`, `one_lt_α`, `β_pos` (`WeakGrowth`) | source | `0 < C`, `1 < α`, `0 < β` |
| `hgrowth.upper`, `lower` (`WeakGrowth`) | source | Exact Euclidean bounds `eq:assH.upper.weak` and `eq:assH.lower.weak` |
| `hgrowth.gradient_upper` (`WeakGrowth`) | ruled (docs/SPEC_CHANGES.md, 4 Nov 2026) | Uniform-in-`x` continuous bound `f` on `ℝ^d × (0, ∞)`, confirmed by author (16 Dec 2026, `FGU-UNIFORM-BOUND`) |
| `(hV : MemLp V (ENNReal.ofReal ((β + 1) / β)) (cubeMeasure d))` | source | `V ∈ L^{β̄'}(𝕋^d)` |
| Conclusion | source | Existence of `m, u, Du` with `IsWeakSolution V H DpH m u Du`, `m ∈ L^{β+1}(Q)`, and `HasSobolevGradient (α(β+1)/β) u Du` |

## Constants, witnesses, and checks

- **Constants and witnesses:** Witnesses `(m, u, Du)` depend on `(V, H, DpH)` and the parameters, matching `thm:main-weak.power.growth`. No unspecified constants appear in the conclusion.
- **Vacuity and junk values:** Non-vacuous (e.g., `H(x,p,m) = euclNorm p ^ 2 - m`, `V = 0`). `IsWeakSolution` includes `L^1 × W^{1,1}`, `m ≥ 0` a.e., positive essential infimum for test densities, and explicit integrability of the variational integrand.
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `FGU-Exact-Theorem-Weak-Growth`.
