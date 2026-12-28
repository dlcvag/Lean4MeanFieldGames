# Fidelity Audit Comparison: Effective-Hamiltonian-Large-Oscillation

- **Note:** `Effective-Hamiltonian-Large-Oscillation` (`vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Large-Oscillation.md`)
- **Lean declarations:** `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_large_oscillation`, `PDEBase.HamiltonJacobi.quasiconvexOn_effectiveHamiltonian_of_large_oscillation`
- **Challenge file:** `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneWell.lean` (lines 42–62, 70–89) and `.json`
- **Spec files:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Fingerprint:** `092f68cfab3e4a0d8637c58de9e343cd22631d8e258dd0c70db869dd1d53ca44`
- **Source:** `literature/books/Tran2021/chapter-periodic.tex`, Corollary 4.33 (`cor:rep3`, lines 1750–1762; proof lines 1774–1806), Section 4.6 standing assumptions (lines 1451–1453), displays `eq: H bar nonconvex simplest case 1` and `eq: H bar nonconvex simplest case 2` (lines 1458–1474), and Section 4.6.4 (lines 2194–2205); `paper_registry/misprints/Tran2021.md` row 35 (`TRAN-THM-4-28-CLOSURE`).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

## Premises from source

In `literature/books/Tran2021/chapter-periodic.tex` (Corollary 4.33, lines 1750–1762, with Section 4.6.1 conditions lines 1451–1474), consider a separable Hamiltonian `H(p) - V(y)` where `H ∈ C(ℝⁿ)` is coercive and `V ∈ C(𝕋ⁿ)` (without fixing `min V = 0`), satisfying:
1. `min_{ℝⁿ} H = 0`, and there exists a bounded domain `U ⊂ ℝⁿ` such that `{H = 0} = ∂U`;
2. `H` is even (`H(p) = H(-p)`) and `H = max {H₁, H₂}` with `H₁, H₂ ∈ C(ℝⁿ)`;
3. `H₁` is coercive, level-set quasiconvex, even, `H₁ = H` in `ℝⁿ \ U`, and `H₁ < 0` in `U`;
4. `H₂` is even (quasiconcavity of `H₂` is explicitly dropped in `cor:rep3`), `H₂ = H` in `U`, `H₂ < 0` outside `closure U` (correcting the printed misprint `H₂ < 0` in `ℝⁿ \ U`, logged as `TRAN-THM-4-28-CLOSURE`), and `lim_{|p| → ∞} H₂(p) = -∞`;
5. `osc_{𝕋ⁿ} V = max_{𝕋ⁿ} V - min_{𝕋ⁿ} V ≥ max_{closure U} H (= max_{ℝⁿ} H₂)`.

Then:
- `H̄(p) = max {H̄₁(p), -min_{𝕋ⁿ} V}` for all `p ∈ ℝⁿ`;
- `H̄` is level-set quasiconvex on `ℝⁿ`.

## Binder-by-binder and hypothesis comparison

Both theorems (`effectiveHamiltonian_eq_max_of_large_oscillation` and `quasiconvexOn_effectiveHamiltonian_of_large_oscillation`) share identical hypotheses, with `effectiveHamiltonian_eq_max_of_large_oscillation` additionally binding `(p : EuclideanSpace ℝ (Fin n))` for the pointwise formula.

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Ambient Euclidean and torus dimension `n` (Chapter 1 / Appendix notation). |
| `{H H₁ H₂ V : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Separable kinetic Hamiltonian `H`, decomposition parts `H₁, H₂`, and potential `V`. |
| `{U : Set (EuclideanSpace ℝ (Fin n))}` | source | Bounded open set `U ⊂ ℝⁿ` (connectedness of "domain" omitted because it follows automatically; see note below). |
| `(hH_nn : ∀ p, 0 ≤ H p)` | source | First half of `min_{ℝⁿ} H = 0`. |
| `(hH_min : ∃ p, H p = 0)` | source | Second half of `min_{ℝⁿ} H = 0` (`H` attains `0`). |
| `(hU_open : IsOpen U)` | source | `U` is open (`domain` without redundancy of connectedness). |
| `(hU_bdd : Bornology.IsBounded U)` | source | `U` is bounded. |
| `(hH_zero : zero set of H equals frontier U)` | source | `{p : H p = 0} = ∂U` (`{H = 0} = frontier U` in Lean). |
| `(hH_even : ∀ p, H (-p) = H p)` | source | `H` is even. |
| `(hH_max : ∀ p, H p = max (H₁ p) (H₂ p))` | source | `H = max {H₁, H₂}`. |
| `(hH₁_cont : Continuous H₁)` | source | `H₁ ∈ C(ℝⁿ)`. |
| `(hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁)` | source | `H₁` is level-set quasiconvex on `ℝⁿ` (`∀ r, Convex ℝ {x : H₁ x ≤ r}`). |
| `(hH₁_even : ∀ p, H₁ (-p) = H₁ p)` | source | `H₁` is even. |
| `(hH₁_out : ∀ p ∉ U, H₁ p = H p)` | source | `H₁ = H` in `ℝⁿ \ U`. |
| `(hH₁_in : ∀ p ∈ U, H₁ p < 0)` | source | `H₁ < 0` in `U`. |
| `(hH₂_cont : Continuous H₂)` | source | `H₂ ∈ C(ℝⁿ)`. |
| `(hH₂_even : ∀ p, H₂ (-p) = H₂ p)` | source | `H₂` is even. |
| `(hH₂_in : ∀ p ∈ U, H₂ p = H p)` | source | `H₂ = H` in `U`. |
| `(hH₂_out : ∀ p ∉ closure U, H₂ p < 0)` | source | `H₂ < 0` off `closure U`: uses the logged correction to the printed `ℝⁿ \ U` (`paper_registry/misprints/Tran2021.md` row 35, `TRAN-THM-4-28-CLOSURE`), since `H₂ = H = 0` on `∂U` by continuity. |
| `(hH₂_lim : Tendsto H₂ (cocompact _) atBot)` | source | `lim_{|p| → ∞} H₂(p) = -∞` (cocompact filter agrees with `‖p‖ → ∞` on finite-dimensional `EuclideanSpace ℝ (Fin n)` for `n ≥ 1`). |
| `(hV : Continuous V)` | source | `V` is continuous (`V ∈ C(𝕋ⁿ)`). |
| `(hVp : IsPeriodic V)` | source | `V` is `ℤⁿ`-periodic (`V ∈ C(𝕋ⁿ)`). |
| `{y₀ y₁ : EuclideanSpace ℝ (Fin n)}` | source | Points attaining `min_{𝕋ⁿ} V` and `max_{𝕋ⁿ} V` (which always exist for continuous periodic `V`). |
| `(hy₀ : ∀ y, V y₀ ≤ V y)` | source | `V y₀ = min_{ℝⁿ} V = min_{𝕋ⁿ} V`. |
| `(hy₁ : ∀ y, V y ≤ V y₁)` | source | `V y₁ = max_{ℝⁿ} V = max_{𝕋ⁿ} V`. |
| `(hosc : ∀ p ∈ closure U, H p ≤ V y₁ - V y₀)` | source | `osc_{𝕋ⁿ} V = max V - min V ≥ max_{closure U} H`; the book's `max_{closure U} H = max_{ℝⁿ} H₂` follows automatically from `H₂ = H` on `closure U` (by continuity) and `H₂ < 0 ≤ max_{closure U} H` outside `closure U`. |
| `(hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))` — `continuous` | source | Continuity of `(y, p) ↦ H p - V y` (carries `H ∈ C(ℝⁿ)` and `V ∈ C(ℝⁿ)`). |
| `(hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))` — `periodic` | source | `ℤⁿ`-periodicity in `y` of `H p - V y` and witnesses `effectiveHamiltonian hHV`. |
| `(hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))` — `coercive` | source | Uniform coercivity of `H p - V y` as `‖p‖ → ∞` (carries coercivity of `H`). |
| `(hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y))` — `continuous` | source | Continuity of `H₁ p - V y`. |
| `(hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y))` — `periodic` | source | `ℤⁿ`-periodicity in `y` of `H₁ p - V y` and witnesses `effectiveHamiltonian hH₁V`. |
| `(hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y))` — `coercive` | source | Uniform coercivity of `H₁ p - V y` (carries coercivity of `H₁`). |
| `(p : EuclideanSpace ℝ (Fin n))` (in `effectiveHamiltonian_eq_max_of_large_oscillation` only) | source | Pointwise evaluation argument `p ∈ ℝⁿ` for the identity `H̄(p) = max (H̄₁ p) (-V y₀)`. |

## Detailed comparison

1. **Quantifiers and constants/witnesses:**
   Neither conclusion introduces any existential witness or hidden constant:
   - `effectiveHamiltonian_eq_max_of_large_oscillation` asserts the exact pointwise identity `effectiveHamiltonian hHV p = max (effectiveHamiltonian hH₁V p) (-V y₀)` for every `p`. Note that `-V y₀ = -min_{𝕋ⁿ} V` because `hy₀` states `∀ y, V y₀ ≤ V y`.
   - `quasiconvexOn_effectiveHamiltonian_of_large_oscillation` asserts `QuasiconvexOn ℝ Set.univ (effectiveHamiltonian hHV)`, whose Mathlib definition (`∀ r, Convex ℝ {x ∈ Set.univ | effectiveHamiltonian hHV x ≤ r}`) matches level-set quasiconvexity on `ℝⁿ`.

2. **Minor mathematical differences and soundness check:**
   - **Dropping connectedness of `U`:** The book writes "bounded domain `U ⊂ ℝⁿ`". Omitting connectedness does not weaken or falsify anything, because `hH₁_qconv`, `hH₁_in`, `hH₁_out`, `hH_nn` force `U = {p | H₁ p < 0}` to be convex (hence connected), open, bounded, symmetric (`-U = U` by `hH₁_even`), and nonempty (`frontier U` has a zero of `H` by `hH_min`, `hH_zero`, so `U ≠ ∅`, hence `0 ∈ U` by convexity and symmetry). Moreover, the Minkowski gauge `μ_U` gives an even norm on `ℝⁿ`, allowing construction of an explicit even quasiconcave majorant `H₂⁺` as in the book's proof.
   - **`max_{closure U} H = max_{ℝⁿ} H₂`:** Not needed as an extra hypothesis because continuity forces `H₂ = H ≥ 0` on `closure U` while `H₂ < 0` off `closure U`, and `frontier U ⊂ closure U` already contains a point with `H = 0`.
   - **Coercivity of `H` and `H₁`:** Carried directly by `hHV.coercive` and `hH₁V.coercive` since `V` is bounded.
   - **Misprint row 35 (`TRAN-THM-4-28-CLOSURE`):** Properly applied (`∀ p ∉ closure U, H₂ p < 0`) and logged in `paper_registry/misprints/Tran2021.md`.

3. **Vacuity, junk values, readability, and coherence:**
   - **Vacuity:** Satisfiable for all `n ≥ 1` (e.g. `H(p) = (‖p‖² - 1)²`, `U = ball 0 1`, `H₁(p) = ‖p‖² - 1` on `U` and `H(p)` outside `U`, `H₂(p) = H(p)` on `U` and `1 - ‖p‖²` outside `U`, and `V` periodic continuous with `V y₁ - V y₀ ≥ 1`). At `n = 0`, `frontier U = ∅` contradicts `hH_min` and `hH_zero`, so the theorem holds vacuously there (matching the PDE convention `n ≥ 1`, harmless).
   - **Junk values:** No derivatives, integrals, division, or unguarded `sInf`/`sSup` appear (`y₀, y₁` witness the extrema of `V` directly, and `effectiveHamiltonian` is well-defined by uniqueness of the cell constant under `hHV` and `hH₁V`).
   - **Note vs Lean:** `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Large-Oscillation.md` (`## Statement`, `## Proof idea`, `## Fidelity`) matches both challenge declarations accurately and documents all assumptions, the misprint choice, and why connectedness is omitted.
   - **Coherence:** `python3 tools/mfg.py coherence` passed (`1421 notes, 0 problems`; no mechanical warnings).

Verdict: PASS
