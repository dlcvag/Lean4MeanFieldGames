Verdict: PASS

# Audit comparison: `FGU-Exact-Growth`

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Growth.md`
- **Lean declarations:** `StationaryMFGExact.PowerGrowth`, `.mk`, `StationaryMFGExact.CongestionGrowth`, `.mk`, `StationaryMFGExact.WeakGrowth`, `.mk`
- **File:** `examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean:124-162` (and `Spec/Exact.lean`)
- **Source:** `ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Assumptions `onH.powergrowth` (lines 458–465), `onH.congestiongrowth` (lines 468–475), and `onH.weakgrowth` (lines 477–485)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

All three assumptions presuppose `(H1)` and take real constants $C > 0$, $\alpha > 1$, $\beta > 0$ (plus $\tau \in [0, 1]$ for congestion growth), with all bounds holding for a.e. $x \in \mathbb{T}^d$, every $p \in \mathbb{R}^d$, and every $m > 0$, using the Euclidean norm $\lvert\cdot\rvert$:

1. **`onH.powergrowth`:** $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$, $\lvert D_p H(x, p, m)\rvert \le C(\lvert p\rvert^{\alpha - 1} + m^{\beta - \beta/\alpha} + 1)$, and $H(x, p, m) \ge \frac{1}{C}\lvert p\rvert^\alpha - C(m^\beta + 1)$.
2. **`onH.congestiongrowth`:** `(H3)` (`a:mDpHat0`) holds, $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$, $\lvert D_p H(x, p, m)\rvert \le C(\frac{1}{m} + \frac{1}{m^\tau})\lvert p\rvert^{\alpha(1+\tau/\beta)-1} + C(m^{\beta - \beta/\alpha} + \frac{1}{m})$, and $H(x, p, m) \ge \frac{1}{C}\frac{1}{m^\tau + 1}\lvert p\rvert^{\alpha(1+\tau/\beta)} - C(m^\beta + 1)$.
3. **`onH.weakgrowth`:** $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$, there is a continuous $f : \mathbb{R}^d \times (0, \infty) \to \mathbb{R}$ (independent of $x$, confirmed by an author on 16 December 2026) such that $\lvert D_p H(x, p, m)\rvert \le f(p, m)$, and $H(x, p, m) \ge \frac{1}{C}\lvert p\rvert^\alpha - C(m^\beta + 1)$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (all three) | ruled (plan.md section 14) | Arbitrary dimension `d ∈ ℕ`, including `d = 0` |
| `(C α β : ℝ)` (all three), `(τ : ℝ)` (`CongestionGrowth`) | source | Growth constants `C, α, β` (and congestion exponent `τ`) |
| `(H : Point d → Point d → ℝ → ℝ)` (all three) | source | Hamiltonian `H` |
| `(DpH : Point d → Point d → ℝ → Point d)` (all three) | source | Momentum gradient `D_p H` |
| `PowerGrowth.C_pos`, `one_lt_α`, `β_pos` | source | `0 < C`, `1 < α`, `0 < β` |
| `PowerGrowth.upper`, `gradient_upper`, `lower` | source | Exact bounds `eq:assH.upper.simple`, `eq:assH.DpH.upper.simple`, `eq:assH.lower.simple` with `euclNorm` for a.e. `x` and all `p, m > 0` |
| `CongestionGrowth.exists_limit`, `continuous_flux` (via `extends FluxLimit DpH`) | source | `(H3)` (`a:mDpHat0`), part of `onH.congestiongrowth` |
| `CongestionGrowth.C_pos`, `one_lt_α`, `β_pos`, `τ_mem` | source | `0 < C`, `1 < α`, `0 < β`, `τ ∈ [0, 1]` |
| `CongestionGrowth.upper`, `gradient_upper`, `lower` | source | Exact bounds `eq:assH.upper.congestion`, `eq:assH.DpH.upper.congestion`, `eq:assH.lower.congestion` with `euclNorm` |
| `WeakGrowth.C_pos`, `one_lt_α`, `β_pos` | source | `0 < C`, `1 < α`, `0 < β` |
| `WeakGrowth.upper`, `lower` | source | Exact bounds `eq:assH.upper.weak` and `eq:assH.lower.weak` with `euclNorm` |
| `WeakGrowth.gradient_upper` | ruled (docs/SPEC_CHANGES.md, 4 Nov 2026) | Uniform-in-`x` continuous bound `f` on `{(p, m) : 0 < m}`, confirmed by author (16 Dec 2026, `FGU-UNIFORM-BOUND`) |

## Separate verdicts for the definitions

1. **Body:** Exact match to `onH.powergrowth`, `onH.congestiongrowth`, and `onH.weakgrowth` with `euclNorm` (Euclidean norm) and `(H1)` cleanly factored out into `HypothesisMonotone`.
2. **Carrier / type:** All three are `Prop`-valued structures parameterized by `C α β (τ) H DpH`, with no bundled data constants hiding extra structure.
3. **Well-definedness independent of representatives:** Every quantifier in `upper`, `gradient_upper`, `lower`, and `FluxLimit` holds `∀ᵐ x ∂cubeMeasure d`, so modifying `H` or `DpH` on a null set of `x` (or outside `UnitCube d`, or at `m ≤ 0`) preserves all three predicates.
4. **Characterization vs consistency:** Each structure characterizes the corresponding growth assumption verbatim (given `HypothesisMonotone` for `(H1)`).
5. **Arbitrary choices / junk values:** All powers and quotients are evaluated only at `0 < m`, `0 < C`, and `euclNorm p ≥ 0` with `α - 1 > 0` and `α(1 + τ/β) - 1 > 0`, so no division by zero or negative power of zero arises. In `CongestionGrowth`, `flux` inside `continuous_flux` uses `limUnder`, which selects the unique limit guaranteed by `exists_limit` in the Hausdorff space `Point d`.

## Checks

- **Vacuity:** Non-vacuous; satisfied by the paper's prototypical examples (e.g., `H(x,p,m) = euclNorm p ^ 2 - m`, `DpH = 2 p`, `α = 2`, `β = 1`, `τ = 0`).
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `FGU-Exact-Growth`.
