Verdict: PASS

# Audit comparison: `FGU-Exact-Theorem-Congestion-Growth`

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Theorem-Congestion-Growth.md`
- **Lean declaration:** `StationaryMFGExact.exists_strongSolution_of_congestionGrowth`
- **Challenge:** `Challenges.Papers.FerreiraGomesUcer2025.Exact` (`examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean:229-237`)
- **Source:** `ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Theorem `thm:main-congestion.growth` (lines 320–322)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

Theorem `thm:main-congestion.growth` assumes $d \in \mathbb{N}$, that $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ satisfies `onH.monotone` (including `(H1)`) and `onH.congestiongrowth` (including `(H3)`, constants $C > 0$, $\alpha > 1$, $\beta > 0$, $\tau \in [0, 1]$), and that $V \in L^{\bar\beta'}(\mathbb{T}^d)$ with $\bar\beta = \beta + 1$, $\bar\gamma = \alpha(\beta + 1)/\beta$, and $\bar\beta' = (\beta + 1)/\beta$. It concludes that there exists a strong solution $(m, u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ in the sense of `def:strong`.

## Proof sketch for `d : ℕ` including `d = 0` (`plan.md section 14`)

For `d = 0`, `Point 0` is the singleton `{0}`, `UnitCube 0 = {0}`, and `cubeMeasure 0` is the Dirac mass at `0`. Taking `m = fun _ => 1`, `u = fun x => V x - H x 0 1`, and `Du = 0`:
- `m ≥ 0`, `m ∈ L^1` and `m ∈ L^{β+1}` since `cubeMeasure 0` has mass `1`.
- Every `φ ∈ SmoothPeriodic 0` is constant with `φ.gradient = 0`, so `HasSobolevGradient p u Du` holds for every `p` (in particular `p = 1` and `p = α(β+1)/β`).
- `flux DpH 0 0 1 = DpH 0 0 1` is integrable on the singleton, and `m - 1 = 0`, so the transport identity holds trivially.
- `extendedH H 0 0 1 = H 0 0 1 = V 0 - u 0`, giving both the Hamilton–Jacobi inequality and equality everywhere.
Hence the theorem holds at `d = 0` as well as for all `d ≥ 1`.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md section 14) | Covers all `d ∈ ℕ`, including `d = 0` (proof sketch above) |
| `{C α β τ : ℝ}` | source | Growth constants from `onH.congestiongrowth` |
| `(V : Field d)` | source | Potential `V` (no periodicity assumed; only values on `UnitCube d` matter) |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian `H` |
| `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient `D_p H` |
| `hmon.aemeasurable_H` (`RegularityH` via `HypothesisMonotone`) | ruled (docs/SPEC_CHANGES.md, 26 Dec 2026) | `(H1)` Lebesgue measurability on `Q × ℝ^d × (0, ∞)` |
| `hmon.continuous_H` (`RegularityH` via `HypothesisMonotone`) | source | `(H1)` continuity of `H(x, ·, ·)` for a.e. `x` |
| `hmon.gradient_H` (`RegularityH` via `HypothesisMonotone`) | source | `(H1)` explicit `HasFDerivAt` tying `DpH` to `D_p H` |
| `hmon.continuous_DpH` (`RegularityH` via `HypothesisMonotone`) | source | `(H1)` continuity of `DpH(x, ·, ·)` for a.e. `x` |
| `hmon.monotone` (`HypothesisMonotone`) | source | Lasry–Lions monotonicity `hmon` |
| `hgrowth.exists_limit` (`FluxLimit` via `CongestionGrowth`) | source | `(H3)` existence of `lim_{m→0⁺} m D_p H(x, p, m)` |
| `hgrowth.continuous_flux` (`FluxLimit` via `CongestionGrowth`) | source | `(H3)` continuity of `flux` on `ℝ^d × [0, ∞)` |
| `hgrowth.C_pos`, `one_lt_α`, `β_pos`, `τ_mem` (`CongestionGrowth`) | source | `0 < C`, `1 < α`, `0 < β`, `τ ∈ [0, 1]` |
| `hgrowth.upper`, `gradient_upper`, `lower` (`CongestionGrowth`) | source | Exact Euclidean bounds `eq:assH.upper.congestion`, `eq:assH.DpH.upper.congestion`, `eq:assH.lower.congestion` |
| `(hV : MemLp V (ENNReal.ofReal ((β + 1) / β)) (cubeMeasure d))` | source | `V ∈ L^{β̄'}(𝕋^d)` |
| Conclusion | source | Existence of `m, u, Du` with `IsStrongSolution V H DpH m u Du`, `m ∈ L^{β+1}(Q)`, and `HasSobolevGradient (α(β+1)/β) u Du` |

## Constants, witnesses, and checks

- **Constants and witnesses:** Witnesses `(m, u, Du)` depend on `(V, H, DpH)` and the parameters, matching the existential claim of `thm:main-congestion.growth`. No unspecified constants appear in the conclusion.
- **Vacuity and junk values:** Non-vacuous (e.g., `H(x,p,m) = euclNorm p ^ 2 - m`, `V = 0`). `(H2)` is guaranteed by `tendsto_extendedH`, `(H3)` by `hgrowth.toFluxLimit`, and `V` is measurable by `hV`. `IsStrongSolution` includes `L^1 × W^{1,1}` and `m ≥ 0` a.e., matching `def:strong`.
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `FGU-Exact-Theorem-Congestion-Growth`.
