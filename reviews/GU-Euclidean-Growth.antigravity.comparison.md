Verdict: PASS

# Audit comparison: `GU-Euclidean-Growth`

- **Note:** `vault/Papers/GomesUcer2026/GU-Euclidean-Growth.md`
- **Lean declarations:** `TimeDependentMFGChallenge.Hamiltonian.euclNorm`, `EuclideanPowerGrowth`, `.mk`, `EuclideanNoDensityHighOrder`, `.mk`, `EuclideanNoTimeSpaceHighOrder`, `.mk`, `EuclideanHighestOrderFree`, `.mk`, `EuclideanJointHighOrderFree`, `.mk`
- **File:** `examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/Supplementary.lean:445-486` (and `Spec/Supplementary.lean`)
- **Source:** `gomesExistenceStructureFirstOrder2026`, `literature/papers/GomesUcer2026/main.tex`, Assumptions 2–6 (`onH.powergrowth`, `onH.high-order-p.has-no-m`, `onH.remedy-bound`, `onH.highest-order-p.has-no-txm`, `onH.high-order-pm.has-no-tx`, lines 605–724)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

With $\alpha > 1$, $\beta > 1$, $\beta' = \beta/(\beta - 1)$, $C > 0$, $V \in L^{\beta'}(Q; \mathbb{R}_0^+)$, and Euclidean norm $\lvert p\rvert = (\sum_{i=1}^d p_i^2)^{1/2}$, before the paper's normalizations $V \ge 1$, $\int_Q V^{\beta'} \le C$, and $R \ge 1$:
- **Assumption 2 (`onH.powergrowth`):** For a.e. $z \in Q$ and all $p \in \mathbb{R}^d, m \ge 0$, $H(z, 0, m) \le -m^{\beta-1}/C + CV(z)$, $\lvert D_p H(z, p, m)\rvert \le C(\lvert p\rvert^{\alpha-1} + m^{(\alpha-1)(\beta-1)/\alpha} + V(z)^{(\alpha-1)/\alpha})$, and $H(z, p, m) \ge \lvert p\rvert^\alpha/C - C(m^{\beta-1} + V(z))$.
- **Assumption 3 (`onH.high-order-p.has-no-m`):** In addition to Assumption 2, $\lvert H(z, p, m) - H(z, p, 0)\rvert \le C(\lvert p\rvert^{\alpha(\beta-1)/\beta} + m^{\beta-1} + V(z))$.
- **Assumption 4 (`onH.remedy-bound`):** In addition to Assumption 2, for a.e. $z, z' \in Q$ and all $p$, $\lvert H(z, p, 0) - H(z', p, 0)\rvert \le C(\lvert p\rvert^{\alpha(\beta-1)/\beta} + V(z) + V(z'))$.
- **Assumption 5 (`onH.highest-order-p.has-no-txm`):** In addition to Assumption 2, there is a nondecreasing $R : \mathbb{R}_0^+ \to \mathbb{R}_0^+$ such that for a.e. $z, z' \in Q$ and all $p, m \ge 0$, $\lvert H(z, p, m) - H(z', p, 0)\rvert \le C R(m)(\lvert p\rvert^\alpha + V(z) + V(z'))^{1 - 1/C}$.
- **Assumption 6 (`onH.high-order-pm.has-no-tx`):** In addition to Assumption 2, for a.e. $z, \bar z, \tilde z \in Q$ and all $p, m \ge 0$, $\lvert H(z, p, m) - H(\bar z, p, 0) - H(\tilde z, 0, m)\rvert \le C(\lvert p\rvert^{\alpha(\beta-1)/\beta} + m^{\beta-1} + V(z) + V(\bar z) + V(\tilde z))^{1 - 1/C}$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (all declarations) | ruled (plan.md section 14) | Arbitrary dimension `d ∈ ℕ`, including `d = 0` |
| `(p : Point d)` (`euclNorm`) | source | Momentum vector `p ∈ ℝ^d` |
| `(T : ℝ)`, `(H : ...)`, `(DpH : ...)`, `(C α β : ℝ)`, `(V : STField d)` | source | Horizon, Hamiltonian, momentum gradient, shared constants, and potential |
| `EuclideanPowerGrowth.C_pos`, `one_lt_α`, `one_lt_β` | source | `0 < C`, `1 < α`, `1 < β` (`eq:alpha.beta`) |
| `EuclideanPowerGrowth.V_memLp`, `V_nonneg` | source | `V ∈ L^{β'}(Q)` and `V ≥ 0` a.e., before the normalization `V ≥ 1` and `∫ V^{β'} ≤ C` |
| `EuclideanPowerGrowth.upper`, `gradient_upper`, `lower` | source | Exact bounds `eq:assH.upper.simple`, `eq:assH.DpH.upper.simple`, `eq:assH.lower.simple` with `euclNorm` |
| `EuclideanNoDensityHighOrder.bound` | source | Exact bound `eq:high-order-p.has-no-m` with `euclNorm` (used together with Assumption 2) |
| `EuclideanNoTimeSpaceHighOrder.bound` | source | Exact bound `remedy-bound` with `euclNorm` and sequential a.e. quantifiers (used together with Assumption 2) |
| `EuclideanHighestOrderFree.exists_bound` | source | Exact bound `eq:devH-at-fixed.p-bound` with nondecreasing `R ≥ 0` on `[0, ∞)` and `euclNorm` (before `R ≥ 1`) |
| `EuclideanJointHighOrderFree.bound` | source | Exact triple-difference bound `eq:H.triple-deviation` with `euclNorm` and sequential a.e. quantifiers |

## Separate verdicts for the definitions

1. **Body:** `euclNorm` and all five assumption structures transcribe Assumptions 2–6 verbatim with the Euclidean norm, before the paper's normalizations `V ≥ 1`, `∫ V^{β'} ≤ C`, and `R ≥ 1`.
2. **Carrier / type:** All five assumption predicates are `Prop`-valued structures parameterized by the shared `C, α, β, V`.
3. **Well-definedness independent of representatives:** Every condition holds `∀ᵐ z ∂cylMeasure T d` (or via `MemLp`), so modifying `H, DpH, V` on null sets of `Q` or outside `Q` preserves every predicate.
4. **Characterization vs consistency:** Together with `EuclideanPowerGrowth` (as Assumptions 3–6 are stated "in addition to Assumption 2"), each structure characterizes its printed counterpart verbatim.
5. **Arbitrary choices / junk values:** Under `EuclideanPowerGrowth` on a nonempty cylinder (`T > 0`), the upper and lower bounds at `p = 0` give `(1/C - C) m^{β-1} ≤ 2 C V(z)` for all `m ≥ 0`, forcing `C ≥ 1`, so `1 - 1/C ∈ [0, 1)` and bases are nonnegative (only `0^0 = 1` occurs if `C = 1` and base `0`; if `T ≤ 0`, `cylMeasure T d = 0` and all bounds hold vacuously). `Real.sqrt` in `euclNorm` is always applied to a sum of squares. This is accurately explained in `## Fidelity`.

## Checks

- **Vacuity:** Non-vacuous (e.g., `H(z,p,m) = euclNorm p ^ 2 - m`, `V = 1`, `α = β = 2`, `C = 2`).
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `GU-Euclidean-Growth`.
