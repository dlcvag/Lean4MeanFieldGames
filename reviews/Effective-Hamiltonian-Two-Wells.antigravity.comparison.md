# Fidelity Audit Comparison: Effective-Hamiltonian-Two-Wells

Rechecked on 13 December 2026; the statement is unchanged. (The earlier editorial slip in Proof idea describing K as quasiconcave has been fixed.)

- **Note:** `Effective-Hamiltonian-Two-Wells` (`vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Two-Wells.md`)
- **Lean declarations:** `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_min_of_radial_twoWells`, `PDEBase.HamiltonJacobi.effectiveHamiltonian_neg_of_radial_twoWells`
- **Challenge file:** `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianTwoWells.lean` (lines 45–68, 74–94) and `.json`
- **Spec files:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Fingerprint:** `0581d60763dbef13c16f49bba1c27d2ec9b639c37539ef4d262d285665c4f514`
- **Source:** `literature/books/Tran2021/chapter-periodic.tex`, Section 4.6.2 (`eq: H bar nonconvex radial 1` and `eq: H bar nonconvex radial 2`, lines 1818–1838; Lemma 4.34 `thm:rep2`, lines 1882–1904; proof lines 1911–2003).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

## Premises from source

In `literature/books/Tran2021/chapter-periodic.tex` (Section 4.6.2, lines 1818–1904), consider radial Hamiltonians `H(p) = φ(|p|)` and `Hᵢ(p) = φᵢ(|p|)` (`1 ≤ i ≤ 3`) where `φ, φ₁, φ₂, φ₃ ∈ C([0, ∞), ℝ)` satisfy:
1. `φ(0) > 0`, `φ(2) = 0`, `lim_{r → ∞} φ(r) = +∞`, `φ` strictly increasing on `[0, 1]` and `[2, ∞)`, and `φ` strictly decreasing on `[1, 2]`;
2. `φ₁ = φ` on `[2, ∞)`, `φ₁` strictly increasing on `[0, 2]`;
3. `φ₂ = φ` on `[1, 2]`, `φ₂` strictly decreasing on `[0, 1]` and `[2, ∞)`, and `lim_{r → ∞} φ₂(r) = -∞`;
4. `φ₃ = φ` on `[0, 1]`, `φ₃` strictly increasing on `[1, ∞)`, and `φ₃ > φ` in `(1, ∞)`.

Let `V ∈ C(𝕋ⁿ)` be a potential with `min_{𝕋ⁿ} V = 0`, and define `K(p) = min {φ₂(|p|), φ₃(|p|)}`. Letting `H̄`, `H̄ᵢ` (`1 ≤ i ≤ 3`), and `K̄` denote the effective Hamiltonians (or cell constants) for `H(p) - V(y)`, `Hᵢ(p) - V(y)`, and `K(p) - V(y)`:
- `H̄ = max {0, H̄₁, K̄} = max {0, H̄₁, min {H̄₂, H̄₃, φ(1) - max_{𝕋ⁿ} V}}`;
- both `H̄` and `K̄` are even.

## Binder-by-binder and hypothesis comparison

Both theorems (`effectiveHamiltonian_eq_max_min_of_radial_twoWells` and `effectiveHamiltonian_neg_of_radial_twoWells`) share the same radial profile, branch, potential, and coercive Hamiltonian hypotheses; `effectiveHamiltonian_eq_max_min_of_radial_twoWells` additionally binds `(p)`, `{c₂ k}`, `hc₂`, and `hk`. All fields of `IsPeriodicCoerciveHamiltonian` (`continuous`, `periodic`, `coercive`) are listed explicitly.

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Spatial dimension `n` of `ℝⁿ` and `𝕋ⁿ` (both theorems). |
| `{φ φ₁ φ₂ φ₃ : ℝ → ℝ}` | source | Radial profile `φ` and monotone auxiliary profiles `φ₁, φ₂, φ₃` (both theorems). |
| `{V : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Potential `V(y)` (both theorems). |
| `(hφ : ContinuousOn φ (Ici 0))` | source | `φ ∈ C([0, ∞), ℝ)`. |
| `(hφ0 : 0 < φ 0)` | source | `φ(0) > 0` (`eq: H bar nonconvex radial 1`). |
| `(hφ2 : φ 2 = 0)` | source | `φ(2) = 0`. |
| `(hφ_lim : Tendsto φ atTop atTop)` | source | `lim_{r → ∞} φ(r) = +∞`. |
| `(hφ_mono₁ : StrictMonoOn φ (Icc 0 1))` | source | `φ` strictly increasing on `[0, 1]`. |
| `(hφ_mono₂ : StrictMonoOn φ (Ici 2))` | source | `φ` strictly increasing on `[2, ∞)`. |
| `(hφ_anti : StrictAntiOn φ (Icc 1 2))` | source | `φ` strictly decreasing on `[1, 2]`. |
| `(hφ₁ : ContinuousOn φ₁ (Ici 0))` | source | `φ₁ ∈ C([0, ∞), ℝ)`. |
| `(hφ₁_eq : EqOn φ₁ φ (Ici 2))` | source | `φ₁ = φ` on `[2, ∞)` (`eq: H bar nonconvex radial 2`). |
| `(hφ₁_mono : StrictMonoOn φ₁ (Icc 0 2))` | source | `φ₁` strictly increasing on `[0, 2]` (strict monotonicity on `[2, ∞)` follows from `hφ₁_eq` and `hφ_mono₂`). |
| `(hφ₂ : ContinuousOn φ₂ (Ici 0))` | source | `φ₂ ∈ C([0, ∞), ℝ)`. |
| `(hφ₂_eq : EqOn φ₂ φ (Icc 1 2))` | source | `φ₂ = φ` on `[1, 2]`. |
| `(hφ₂_anti₁ : StrictAntiOn φ₂ (Icc 0 1))` | source | `φ₂` strictly decreasing on `[0, 1]`. |
| `(hφ₂_anti₂ : StrictAntiOn φ₂ (Ici 2))` | source | `φ₂` strictly decreasing on `[2, ∞)`. |
| `(hφ₂_lim : Tendsto φ₂ atTop atBot)` | source | `lim_{r → ∞} φ₂(r) = -∞`. |
| `(hφ₃ : ContinuousOn φ₃ (Ici 0))` | source | `φ₃ ∈ C([0, ∞), ℝ)`. |
| `(hφ₃_eq : EqOn φ₃ φ (Icc 0 1))` | source | `φ₃ = φ` on `[0, 1]`. |
| `(hφ₃_mono : StrictMonoOn φ₃ (Ici 1))` | source | `φ₃` strictly increasing on `[1, ∞)`. |
| `(hφ₃_gt : ∀ r, 1 < r → φ r < φ₃ r)` | source | `φ₃ > φ` in `(1, ∞)`. |
| `(hV : Continuous V)` | source | `V ∈ C(𝕋ⁿ)` continuity. |
| `(hVp : IsPeriodic V)` | source | `V` is `ℤⁿ`-periodic (`V ∈ C(𝕋ⁿ)`). |
| `(hVnn : ∀ y, 0 ≤ V y)` | source | `V ≥ 0`, paired with `hy₀` to express `min_{𝕋ⁿ} V = 0`. |
| `{y₀ y₁ : EuclideanSpace ℝ (Fin n)}` | source | Points attaining `min V` and `max V`. |
| `(hy₀ : V y₀ = 0)` | source | Completes `min_{𝕋ⁿ} V = V y₀ = 0`. |
| `(hy₁ : ∀ y, V y ≤ V y₁)` | source | `V y₁ = max_{𝕋ⁿ} V`. |
| `hHV.continuous`, `hHV.periodic`, `hHV.coercive` | source | `IsPeriodicCoerciveHamiltonian` fields for `fun y q => φ ‖q‖ - V y`; supplies `effectiveHamiltonian hHV` (both theorems). |
| `hH₁V.continuous`, `hH₁V.periodic`, `hH₁V.coercive` | source | `IsPeriodicCoerciveHamiltonian` fields for `fun y q => φ₁ ‖q‖ - V y`; supplies `effectiveHamiltonian hH₁V` (Theorem 1; carried in Theorem 2 directly from Lemma 4.34 hypotheses). |
| `hH₃V.continuous`, `hH₃V.periodic`, `hH₃V.coercive` | source | `IsPeriodicCoerciveHamiltonian` fields for `fun y q => φ₃ ‖q‖ - V y`; supplies `effectiveHamiltonian hH₃V` (Theorem 1; carried in Theorem 2 directly from Lemma 4.34 hypotheses). |
| `(p : EuclideanSpace ℝ (Fin n))` | source | Evaluation momentum `p ∈ ℝⁿ` (Theorem 1 only). |
| `{c₂ k : ℝ}` | source | Cell constants at `p` for `φ₂(‖q‖) - V y` and `K(q) - V y` (Theorem 1 only). |
| `(hc₂ : IsCellConstant (fun y q => φ₂ ‖q‖ - V y) p c₂)` | source | `c₂` represents `H̄₂(p)` for the anti-coercive Hamiltonian `φ₂(‖q‖) - V y` (Theorem 1 only). |
| `(hk : IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ₃ ‖q‖) - V y) p k)` | source | `k` represents `K̄(p)` for `K(q) - V y = min (φ₂ ‖q‖) (φ₃ ‖q‖) - V y` (Theorem 1 only). |

## Detailed comparison

1. **Handling of anti-coercive Hamiltonians (`H̄₂` and `K̄`):**
   Because `φ₂(r) → -∞` and `K(q) = min (φ₂ ‖q‖) (φ₃ ‖q‖) → -∞`, `IsPeriodicCoerciveHamiltonian` does not apply to `φ₂(‖q‖) - V y` or `K(q) - V y`. Using `IsCellConstant` for `c₂` and `k` (and stating evenness of `K̄` as `IsCellConstant ... p k → IsCellConstant ... (-p) k` in `effectiveHamiltonian_neg_of_radial_twoWells`) faithfully matches Lemma 4.34 without changing any meaning; existence and uniqueness of cell constants for periodic continuous anti-coercive Hamiltonians hold by reflection (`G(y, q) = -H(y, -q)`).

2. **Piecewise identity for `K`:**
   Under `hφ_mono₁`, `hφ_anti`, `hφ₂_eq`, `hφ₂_anti₁`, `hφ₂_anti₂`, `hφ₃_eq`, `hφ₃_mono`, `hφ₃_gt`:
   - On `[0, 1]`, `φ₂(r) ≥ φ₂(1) = φ(1) ≥ φ(r) = φ₃(r)`, so `min (φ₂ r) (φ₃ r) = φ₃(r) = φ(r)`.
   - On `[1, 2]`, `φ₃(r) > φ(r) = φ₂(r)` on `(1, 2]` and equal at `1`, so `min (φ₂ r) (φ₃ r) = φ₂(r) = φ(r)`.
   - On `[2, ∞)`, `φ₂(r) ≤ φ(2) = 0 < φ(r) < φ₃(r)`, so `min (φ₂ r) (φ₃ r) = φ₂(r)`.
   Thus `min (φ₂ ‖q‖) (φ₃ ‖q‖)` agrees identically with the book's piecewise expression for `K(q)`.

3. **Conclusions and quantifier / witness check:**
   Neither theorem introduces existential witnesses or hidden constants. Both equalities of `effectiveHamiltonian hHV p` and both evenness claims match `chapter-periodic.tex` lines 1890–1903 faithfully. Notice `effectiveHamiltonian_neg_of_radial_twoWells` matches Lemma 4.34 directly by carrying `hH₁V` and `hH₃V` alongside `hHV`.

4. **Vacuity, junk values, source-vs-note, readability, and coherence:**
   - **Vacuity check:** Satisfiable for all `n : ℕ` (including `n = 0`): for example, `φ(r) = 1 + r` on `[0, 1]`, `4 - 2r` on `[1, 2]`, `r - 2` on `[2, ∞)`; `φ₁(r) = r - 2`; `φ₂(r) = 4 - 2r`; `φ₃(r) = 1 + r` on `[0, 1]` and `2r` on `[1, ∞)`; `V = 0`. Every hypothesis holds cleanly and cell constants exist by Theorem 4.3 and reflection.
   - **Junk values:** None — no derivatives, integrals, division, or unguarded `sInf`/`sSup` appear.
   - **Note vs Lean:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Two-Wells.md` (`## Statement` and `## Fidelity`) matches both theorems accurately.
     *(The earlier editorial slip in `## Proof idea` describing `K` as quasiconcave has been fixed; only the minor note on `## Fidelity` line 39 regarding open vs closed intervals in lines 1823–1835 remains, non-blocking.)*
   - **Coherence:** `python3 tools/mfg.py coherence` passed (`1517 notes, 0 problems`; no mechanical warnings).

Verdict: PASS
