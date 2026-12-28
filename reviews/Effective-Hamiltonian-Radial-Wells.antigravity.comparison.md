# Fidelity Audit Comparison: Effective-Hamiltonian-Radial-Wells

- **Note:** `Effective-Hamiltonian-Radial-Wells` (`vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Radial-Wells.md`)
- **Lean declarations:** `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_of_radialWells`, `PDEBase.HamiltonJacobi.effectiveHamiltonian_neg_of_radialWells`, `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_radialWells_large_oscillation`
- **Challenge file:** `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianRadialWells.lean` (lines 40–55, 60–68, 75–86) and `.json`
- **Spec files:** `lean/PDEBase/Spec/HamiltonJacobi/RadialWells.lean`, `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Fingerprint:** `8abab104f5ccd1dbbd29fda90813175ac73c7d4db8f8a39064d950fa2c0ac02d`
- **Source:** `literature/books/Tran2021/chapter-periodic.tex`, Section 4.6.3 (setting lines 2045–2087, display `eq: H bar nonconvex general radial 1`), Theorem 4.35 (`Maintheorem`, lines 2090–2101; proof lines 2108–2126), Remark 4.36 (`rem:flat` (ii), lines 2143–2150), Section 4.6.4 (lines 2253–2259), and Section 4.6 standing assumptions (lines 1451–1453).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

## Premises from source

In `literature/books/Tran2021/chapter-periodic.tex` (Section 4.6.3, lines 2045–2150), consider a separable radial Hamiltonian `φ(|p|) - V(y)` with `V ∈ C(𝕋ⁿ)` and `φ ∈ C([0, ∞), ℝ)` satisfying `eq: H bar nonconvex general radial 1`:
1. There exist `m ∈ ℕ` (`m ≥ 1`) and `0 = s₀ < s₁ < ... < s_{2m} < ∞ = s_{2m+1}` such that `φ` is strictly increasing on `(s_{2i}, s_{2i+1})` (and `(s_{2m}, ∞)`), strictly decreasing on `(s_{2i+1}, s_{2i+2})`, with `φ(s₀) > φ(s₂) > ... > φ(s_{2m})`, `φ(s₁) < φ(s₃) < ... < φ(s_{2m-1})`, and `lim_{s → ∞} φ(s) = +∞`.
2. Monotone branches `φ₀, ..., φ_{2m} : [0, ∞) → ℝ`: for `0 ≤ i ≤ m`, `φ_{2i}` is continuous, strictly increasing, equals `φ` on `[s_{2i}, s_{2i+1}]` (or `[s_{2m}, ∞)` for `i = m`), `lim_{s → ∞} φ_{2i}(s) = +∞`, and `φ_{2i} ≥ φ_{2i+2}` (`i < m`); for `0 ≤ i ≤ m-1`, `φ_{2i+1}` is continuous, strictly decreasing, equals `φ` on `[s_{2i+1}, s_{2i+2}]`, `lim_{s → ∞} φ_{2i+1}(s) = -∞`, and `φ_{2i+1} ≤ φ_{2i+3}` (`i + 1 < m`).
3. Auxiliary Hamiltonians `H_{m-1}(p) = max {φ(|p|), φ_{2m-2}(|p|)}` and `k_{m-1}(s) = min {φ(s), φ_{2m-1}(s)}`, with effective Hamiltonians / cell constants `H̄_{m-1}, H̄_m, K̄_{m-1}, Φ̄_j` for `H_{m-1}(p) - V(y)`, `φ(|p|) - V(y)`, `k_{m-1}(|p|) - V(y)`, and `φ_j(|p|) - V(y)`.

Conclusions:
- **Theorem 4.35 (`Maintheorem`):**
  (1) `H̄_m = max {K̄_{m-1}, Φ̄_{2m}, φ(s_{2m}) - min_{𝕋ⁿ} V}` and `K̄_{m-1} = min {H̄_{m-1}, Φ̄_{2m-1}, φ(s_{2m-1}) - max_{𝕋ⁿ} V}`;
  (2) `H̄_m` and `K̄_{m-1}` are both even.
- **Remark 4.36 (ii):** If `osc_{𝕋ⁿ} V = max_{𝕋ⁿ} V - min_{𝕋ⁿ} V ≥ φ(s_{2m-1}) - φ(s_{2m})`, then `H̄_m = max {Φ̄_{2m}, φ(s_{2m}) - min_{𝕋ⁿ} V}` and `H̄_m` is level-set quasiconvex.

## Binder-by-binder and hypothesis comparison

All three Lean declarations share `{n m}`, `{s}`, `{φ}`, `{φs}`, `{V}`, `hφ`, `hφs`, `hV`, `hVp`, and `hHV`; specific binders for Theorem 1 (`eq_of_radialWells`), Theorem 2 (`neg_of_radialWells`), and Theorem 3 (`eq_max_of_radialWells_large_oscillation`) are indicated in Notes. Every field of `IsRadialWellProfile`, `IsRadialWellBranches`, and `IsPeriodicCoerciveHamiltonian` is listed explicitly.

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Ambient Euclidean and torus dimension `n` (all 3 theorems). |
| `{m : ℕ}` | source | Number of radial wells `m ≥ 1` (all 3 theorems). |
| `{s : ℕ → ℝ}` | source | Partition sequence `s₀, ..., s₂ₘ` (`0 = s 0 < ... < s (2*m)`, all 3 theorems). |
| `{φ : ℝ → ℝ}` | source | Radial profile `φ` on `[0, ∞)` (all 3 theorems). |
| `{φs : ℕ → ℝ → ℝ}` | source | Family of monotone branches `φs 0, ..., φs (2*m)` (all 3 theorems). |
| `{V : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Potential `V(y)` (all 3 theorems). |
| `hφ.one_le : 1 ≤ m` | source | `m ∈ ℕ` (`m ≥ 1` in Theorem 4.35, preventing `ℕ` subtraction underflow in `2*m - 2` and `2*m - 1`). |
| `hφ.s_zero : s 0 = 0` | source | Left endpoint `s₀ = 0` (`eq: H bar nonconvex general radial 1`). |
| `hφ.s_lt : ∀ i < 2 * m, s i < s (i + 1)` | source | Strict ordering `0 = s₀ < s₁ < ... < s₂ₘ`. |
| `hφ.continuousOn : ContinuousOn φ (Ici 0)` | source | `φ ∈ C([0, ∞), ℝ)`. |
| `hφ.strictMonoOn : ∀ i < m, StrictMonoOn φ (Icc (s (2 * i)) (s (2 * i + 1)))` | source | `φ` strictly increasing on `(s_{2i}, s_{2i+1})` for `i < m` (equivalent on closed `[s_{2i}, s_{2i+1}]` by continuity of `φ`). |
| `hφ.strictMonoOn_last : StrictMonoOn φ (Ici (s (2 * m)))` | source | `φ` strictly increasing on `(s_{2m}, ∞)` (closed `[s_{2m}, ∞)` equivalent by continuity). |
| `hφ.strictAntiOn : ∀ i < m, StrictAntiOn φ (Icc (s (2 * i + 1)) (s (2 * i + 2)))` | source | `φ` strictly decreasing on `(s_{2i+1}, s_{2i+2})` (closed interval equivalent by continuity). |
| `hφ.min_lt : ∀ i < m, φ (s (2 * i + 2)) < φ (s (2 * i))` | source | Decreasing local minima `φ(s₀) > φ(s₂) > ... > φ(s₂ₘ)`. |
| `hφ.max_lt : ∀ i, i + 1 < m → φ (s (2 * i + 1)) < φ (s (2 * i + 3))` | source | Increasing local maxima `φ(s₁) < φ(s₃) < ... < φ(s_{2m-1})`. |
| `hφ.tendsto_atTop : Tendsto φ atTop atTop` | source | Coercivity `φ(s₂ₘ₊₁) = ∞` (`φ(r) → +∞` as `r → +∞`). |
| `hφs.continuousOn_even : ∀ i ≤ m, ContinuousOn (φs (2 * i)) (Ici 0)` | source | Continuity of even branches `φ_{2i}` on `[0, ∞)`. |
| `hφs.strictMonoOn_even : ∀ i ≤ m, StrictMonoOn (φs (2 * i)) (Ici 0)` | source | Strict monotonicity of even branches `φ_{2i}` on `[0, ∞)`. |
| `hφs.eqOn_even : ∀ i < m, EqOn (φs (2 * i)) φ (Icc (s (2 * i)) (s (2 * i + 1)))` | source | `φ_{2i} = φ` on `[s_{2i}, s_{2i+1}]` for `i < m`. |
| `hφs.eqOn_last : EqOn (φs (2 * m)) φ (Ici (s (2 * m)))` | source | `φ_{2m} = φ` on `[s_{2m}, ∞)`. |
| `hφs.tendsto_even : ∀ i ≤ m, Tendsto (φs (2 * i)) atTop atTop` | source | `lim_{s → ∞} φ_{2i}(s) = +∞`. |
| `hφs.even_le : ∀ i < m, ∀ r, 0 ≤ r → φs (2 * i + 2) r ≤ φs (2 * i) r` | source | Ordering `φ_{2i} ≥ φ_{2i+2}` on `[0, ∞)`. |
| `hφs.continuousOn_odd : ∀ i < m, ContinuousOn (φs (2 * i + 1)) (Ici 0)` | source | Continuity of odd branches `φ_{2i+1}` on `[0, ∞)`. |
| `hφs.strictAntiOn_odd : ∀ i < m, StrictAntiOn (φs (2 * i + 1)) (Ici 0)` | source | Strict decrease of odd branches `φ_{2i+1}` on `[0, ∞)`. |
| `hφs.eqOn_odd : ∀ i < m, EqOn (φs (2 * i + 1)) φ (Icc (s (2 * i + 1)) (s (2 * i + 2)))` | source | `φ_{2i+1} = φ` on `[s_{2i+1}, s_{2i+2}]`. |
| `hφs.tendsto_odd : ∀ i < m, Tendsto (φs (2 * i + 1)) atTop atBot` | source | `lim_{s → ∞} φ_{2i+1}(s) = -∞`. |
| `hφs.odd_le : ∀ i, i + 1 < m → ∀ r, 0 ≤ r → φs (2 * i + 1) r ≤ φs (2 * i + 3) r` | source | Ordering `φ_{2i+1} ≤ φ_{2i+3}` on `[0, ∞)`. |
| `(hV : Continuous V)` | source | `V` is continuous (all 3 theorems). |
| `(hVp : IsPeriodic V)` | source | `V` is `ℤⁿ`-periodic (`V ∈ C(𝕋ⁿ)`, all 3 theorems). |
| `{y₀ y₁ : EuclideanSpace ℝ (Fin n)}` | source | Minimum and maximum points of `V` (Theorems 1 and 3). |
| `(hy₀ : ∀ y, V y₀ ≤ V y)` | source | `V y₀ = min_{𝕋ⁿ} V` (Theorems 1 and 3). |
| `(hy₁ : ∀ y, V y ≤ V y₁)` | source | `V y₁ = max_{𝕋ⁿ} V` (Theorems 1 and 3). |
| `hHV.continuous`, `hHV.periodic`, `hHV.coercive` | source | `IsPeriodicCoerciveHamiltonian` fields for `fun y q => φ ‖q‖ - V y` (all 3 theorems; supplies `effectiveHamiltonian hHV`). |
| `hΦV.continuous`, `hΦV.periodic`, `hΦV.coercive` | source | `IsPeriodicCoerciveHamiltonian` fields for `fun y q => φs (2 * m) ‖q‖ - V y` (Theorems 1 and 3; supplies `effectiveHamiltonian hΦV`). |
| `hHm1V.continuous`, `hHm1V.periodic`, `hHm1V.coercive` | source | `IsPeriodicCoerciveHamiltonian` fields for `fun y q => max (φ ‖q‖) (φs (2 * m - 2) ‖q‖) - V y` (Theorem 1 only; supplies `effectiveHamiltonian hHm1V`). |
| `(p : EuclideanSpace ℝ (Fin n))` | source | Evaluation momentum `p ∈ ℝⁿ` (Theorem 1 only). |
| `{k c : ℝ}` | source | Cell constants at `p` of `k_{m-1}(‖q‖) - V y` and `φ_{2m-1}(‖q‖) - V y` (Theorem 1 only). |
| `(hk : IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) p k)` | source | `k` represents `K̄_{m-1}(p)` for the anti-coercive Hamiltonian `k_{m-1}(‖q‖) - V y` (Theorem 1 only). |
| `(hc : IsCellConstant (fun y q => φs (2 * m - 1) ‖q‖ - V y) p c)` | source | `c` represents `Φ̄_{2m-1}(p)` for the anti-coercive Hamiltonian `φ_{2m-1}(‖q‖) - V y` (Theorem 1 only). |
| `(hosc : φ (s (2 * m - 1)) - φ (s (2 * m)) ≤ V y₁ - V y₀)` | source | Large-oscillation hypothesis `osc_{𝕋ⁿ} V ≥ φ(s_{2m-1}) - φ(s_{2m})` (Theorem 3 only). |

## Detailed comparison

1. **Handling of anti-coercive Hamiltonians (`K̄_{m-1}`, `Φ̄_{2m-1}`):**
   `IsPeriodicCoerciveHamiltonian` requires `+∞` coercivity as `‖q‖ → ∞`, whereas `φs (2*m - 1)` and `k_{m-1}` tend to `-∞`. Using `IsCellConstant` for `k_{m-1}(‖q‖) - V y` and `φs (2*m - 1) ‖q‖ - V y` faithfully captures `K̄_{m-1}(p)` and `Φ̄_{2m-1}(p)`: every periodic anti-coercive continuous Hamiltonian `G(y, q) - V(y)` has a unique cell constant at `p` (namely `-effectiveHamiltonian(-G(·, -·), -p)` via the sign/negation reflection of viscosity sub- and supersolutions). Quantifying over every cell constant `k, c` is equivalent to substituting the unique cell constants when they exist and is strictly clean (no junk `sInf` or `Classical.choose`). Notice also `effectiveHamiltonian_neg_of_radialWells` states evenness of `K̄_{m-1}` directly via `IsCellConstant`: any cell constant `k` at `p` is also a cell constant at `-p`.

2. **Piecewise equivalence of `H_{m-1}` and `k_{m-1}`:**
   The book writes both `H_{m-1}(p) = max {φ(|p|), φ_{2m-2}(|p|)}` and its piecewise evaluation `φ(|p|)` for `|p| ≤ s_{2m-1}`, `φ_{2m-2}(|p|)` for `|p| > s_{2m-1}`; likewise `k_{m-1}(s) = min {φ(s), φ_{2m-1}(s)}`. Using the `max`/`min` form avoids needing an extra hypothesis at `|p| = s_{2m-1}` or `s = s_{2m}` and holds identically under the profile and branch ordering axioms.

3. **No `ℕ` subtraction underflow:**
   Because `hφ.one_le : 1 ≤ m`, we have `2 ≤ 2 * m`, so both `2 * m - 2` and `2 * m - 1` equal the true mathematical integers `2m - 2` and `2m - 1`.

4. **Remark 4.36 (ii) vs Corollary 4.33 (`effectiveHamiltonian_eq_max_of_radialWells_large_oscillation`):**
   Setting `H_base(p) = φ(‖p‖) - φ(s_{2m})`, `U = ball 0 (s (2 * m))`, `H₁(p) = φs (2 * m) ‖p‖ - φ(s (2 * m))`, we get `max_{closure U} H_base = φ(s (2 * m - 1)) - φ(s (2 * m))`, so `hosc` matches `osc V ≥ φ(s_{2m-1}) - φ(s_{2m})`, and Corollary 4.33 yields `effectiveHamiltonian hHV p = max (effectiveHamiltonian hΦV p) (φ (s (2 * m)) - V y₀)` and `QuasiconvexOn ℝ Set.univ (effectiveHamiltonian hHV)` directly. Omitting Remark 4.36 (i) ("by approximation" for non-strict monotonicity without specifying valid branches `φ_j`) is justified and explicitly documented in `## Fidelity` item 3.

5. **Conclusions and quantifier / witness check:**
   None of the three theorems introduces existential witnesses or hidden constants; every conclusion is an exact equality, `IsCellConstant` implication, or `QuasiconvexOn ℝ Set.univ` statement for all `p`.

6. **Vacuity, junk values, source-vs-note, readability, and coherence:**
   - **Vacuity:** For any `m ≥ 1` and `n ≥ 1`, continuous piecewise-linear profiles `φ` and branches `φs` satisfying `IsRadialWellProfile` and `IsRadialWellBranches` with `V = 0` (or `V` with large oscillation for Theorem 3) exist, and cell constants exist by reflection of Theorem 4.3. At `n = 0`, Theorems 1 and 2 hold genuinely (`k = φ(0) - V 0`, etc.), while `hosc` in Theorem 3 fails because `V y₁ - V y₀ = 0 < φ(s_{2m-1}) - φ(s_{2m})`, avoiding any false claim at `n = 0`.
   - **Junk values:** None — no derivatives, integrals, division, or `sInf`/`sSup` appear in the statements (`y₀, y₁` witness the extrema of `V`).
   - **Note vs Lean:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Radial-Wells.md` (`## Statement`, `## Proof idea`, `## Fidelity`) accurately matches all three declarations and records all modeling choices.
   - **Coherence:** `python3 tools/mfg.py coherence` passed (`1421 notes, 0 problems`; no mechanical warnings).

Verdict: PASS
