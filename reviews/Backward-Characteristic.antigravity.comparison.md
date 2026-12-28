# Fidelity Audit Comparison: Backward-Characteristic

- **Note:** `Backward-Characteristic` (`vault/PDEBase/HamiltonJacobi/Backward-Characteristic.md`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsBackwardCharacteristic`
- **Spec files:** `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean` (lines 57–66), `lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean` (lines 31–34), `lean/AnalysisBase/Spec/Convex/Basic.lean` (lines 37–39)
- **Fingerprint:** `e2ba8d0d189fc673340d9852367f5c9886f9e8e82abdea03cf43c02e179cfcbc`
- **Source:** `literature/books/Tran2021/chapter-convextorus.tex`, Theorem 6.11 (`thm: backward characteristics E-p`, lines 645–656, display `char` line 650), Section 6.3 (`eq: H Tonelli` lines 629–635, Lagrangian `L(y, v)` line 638 & `chapter2-HJ.tex` lines 488–493); `docs/SPEC_CHANGES.md` (13 December 2026).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

Verdict: PASS
Rechecked on 13 December 2026 (following commit `02dc1dc6c` on `fix/tran-objections-b` and `docs/SPEC_CHANGES.md` of 13 December 2026): `IsBackwardCharacteristic` gained the finiteness guard `∀ t : ℝ, t < 0 → BddAbove (range fun q => ⟪q, deriv ξ t⟫ - H (ξ t) q)`, which closes the `EReal.toReal` (`⊤ ↦ 0`) junk-value loophole for non-superlinear `H` while remaining invariant under extensions of `ξ` outside `(-∞, 0]` and holding automatically under `eq: H Tonelli`.

## Premises from source

In `literature/books/Tran2021/chapter-convextorus.tex` (Section 6.3, lines 625–656), under standing conditions on the dimension `n ∈ ℕ` and a Tonelli Hamiltonian `H` (`eq: H Tonelli`, lines 629–635) with Legendre transform Lagrangian `L(y, w) = sup_{q ∈ ℝⁿ} (q · w - H(y, q))` (finite and `C²` everywhere under `eq: H Tonelli`), for a fixed momentum `p ∈ ℝⁿ`, a Lipschitz cell solution `v` of `H(y, p + Dv) = H̄(p)` in `𝕋ⁿ` (lifted periodically to `ℝⁿ`), and a starting point `x ∈ 𝕋ⁿ` (lifted to `ℝⁿ`), a curve `ξ : (-∞, 0] → ℝⁿ` is a **backward characteristic** of `v` starting from `x` if:
1. `ξ` is `C¹` on `(-∞, 0]` with `ξ(0) = x`;
2. for all `t₂ < t₁ ≤ 0`,
   `p · ξ(t₁) + v(ξ(t₁)) - p · ξ(t₂) - v(ξ(t₂)) = ∫_{t₂}^{t₁} (L(ξ(t), ξ'(t)) + H̄(p)) dt`.

The book states this notion inside Theorem 6.11 specifically for `c = H̄(p)` and `v` solving the cell problem, whereas `IsBackwardCharacteristic` abstracts `c : ℝ` and `v : ℝⁿ → ℝ` as predicate parameters (`docs/SPEC_CHANGES.md`, 13 December 2026) and theorems instantiate `c = effectiveHamiltonian hH p` and `IsCellSolution H p (effectiveHamiltonian hH p) v`.

## Binder-by-binder and hypothesis comparison

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Dimension of ambient Euclidean space `ℝⁿ` and torus `𝕋ⁿ` (Chapter 1 / Appendix notation; includes `n = 0`). |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Hamiltonian `H(y, q)` whose Legendre transform gives `L = lagrangianOfHamiltonian H`. |
| `(p : EuclideanSpace ℝ (Fin n))` | source | Fixed momentum vector `p ∈ ℝⁿ`. |
| `(c : ℝ)` | source | Real energy level parameterizing `H̄(p)` in display `char` (`docs/SPEC_CHANGES.md`, 13 December 2026). |
| `(v : EuclideanSpace ℝ (Fin n) → ℝ)` | source | Potential/corrector function `v` appearing in `p · ξ + v(ξ)`. |
| `(x : EuclideanSpace ℝ (Fin n))` | source | Starting point `x = ξ(0)`. |
| `(ξ : ℝ → EuclideanSpace ℝ (Fin n))` | source | Candidate backward characteristic curve, totalized on `ℝ` with `Iic 0` representing `(-∞, 0]`. |

## Definition verdicts

1. **Body:**
   `IsBackwardCharacteristic H p c v x ξ` expands (`Characteristics.lean` lines 61–66) to:
   - `ContDiffOn ℝ 1 ξ (Iic 0)`: exact `C¹` regularity on `(-∞, 0]` (`UniqueDiffOn ℝ (Iic 0)` holds in Mathlib, so `C¹` on `Iic 0` is genuine one-sided differentiability at `0` with continuous derivative on `(-∞, 0]`).
   - `ξ 0 = x`: exact initial condition at `t = 0`.
   - `∀ t : ℝ, t < 0 → BddAbove (range fun q => ⟪q, deriv ξ t⟫ - H (ξ t) q)`: since `EuclideanSpace ℝ (Fin n)` is always nonempty, the `EReal` Fenchel conjugate `conjugate (fun q => (H (ξ t) q : EReal)) (innerSL ℝ (deriv ξ t))` is never `⊥` and is finite (`≠ ⊤`) iff this `BddAbove` condition holds. Thus for every `t < 0` (hence a.e. on every `[t₂, t₁] ⊆ (-∞, 0]`), `lagrangianOfHamiltonian H (ξ t) (deriv ξ t)` equals the genuine real supremum `sup_q (q · ξ'(t) - H(ξ(t), q))` and never falls back to `EReal.toReal ⊤ = 0`. Under `eq: H Tonelli`, quadratic lower growth of `H(y, ·)` makes this supremum finite for every `(y, w)`, so the clause holds automatically.
   - `∀ t₁ t₂ : ℝ, t₂ < t₁ → t₁ ≤ 0 → IntervalIntegrable (fun t => lagrangianOfHamiltonian H (ξ t) (deriv ξ t)) volume t₂ t₁ ∧ ⟪p, ξ t₁⟫ + v (ξ t₁) - ⟪p, ξ t₂⟫ - v (ξ t₂) = ∫ t in t₂..t₁, (lagrangianOfHamiltonian H (ξ t) (deriv ξ t) + c)`: matches the range `t₂ < t₁ ≤ 0` and every term and sign of display `char` (`chapter-convextorus.tex:650`), while `IntervalIntegrable` prevents Mathlib's `intervalIntegral` from collapsing to the junk value `0` on non-integrable functions.

2. **Carrier / type:**
   Uses curried `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ`, inner-product space `EuclideanSpace ℝ (Fin n)` for `p, x` and curve values, `ℝ` for `c`, and total function `ξ : ℝ → EuclideanSpace ℝ (Fin n)` restricted via `Iic 0` for `(-∞, 0] → ℝⁿ`, returning `Prop`. Idiomatic and consistent with `CellProblem.lean` and `Characteristics.lean`.

3. **Well-definedness independent of representatives:**
   - **Extension outside `(-∞, 0]`:** Invariant under altering `ξ` on `(0, ∞)`. `ContDiffOn ℝ 1 ξ (Iic 0)` and `ξ 0 = x` depend only on `ξ` on `Iic 0`. For every `t < 0`, `Iic 0` is a neighborhood of `t`, so `deriv ξ t` equals the true derivative of `ξ` on `(-∞, 0]`; crucially, the new `BddAbove` clause quantifies over `t < 0` (not `t ≤ 0`), so it too is independent of how `ξ` is extended to `(0, ∞)`. At the single endpoint `t = 0`, `{0}` has Lebesgue measure `0`, so `deriv ξ 0` does not affect `IntervalIntegrable` or the Bochner integral on `[t₂, t₁]`.
   - **Torus lift (`𝕋ⁿ` vs `ℝⁿ`):** When `H(·, q)` and `v` are `ℤⁿ`-periodic, translating `(x, ξ)` by `k ∈ ℤⁿ` cancels `⟪p, k⟫` in `⟪p, ξ t₁⟫ - ⟪p, ξ t₂⟫` and leaves `v(ξ t)`, the `BddAbove` condition, and `L(ξ t, deriv ξ t)` invariant.

4. **Exact characterization vs consistency:**
   Under the source's assumptions (`eq: H Tonelli`, periodic cell solution `v`, `c = H̄(p)`), `IsBackwardCharacteristic` characterizes Tran's backward characteristics exactly (necessary and sufficient): any `C¹((-∞, 0], ℝⁿ)` solution of display `char` extends (e.g. constantly for `t > 0`) to satisfy `IsBackwardCharacteristic` since under `eq: H Tonelli`, `L` is finite and continuous everywhere; conversely, any witness restricts to `(-∞, 0]` as a `C¹` curve with `ξ(0) = x` satisfying display `char` for all `t₂ < t₁ ≤ 0`. For arbitrary `H`, the added `BddAbove` and `IntervalIntegrable` clauses prevent false positives with infinite or non-integrable action (such as `H = 0`, `p = c = 0`, `v = 0`, `ξ(t) = t`).

5. **Dependence on arbitrary choices / junk values:**
   - No `Classical.choose` appears anywhere in `IsBackwardCharacteristic`.
   - `EReal.toReal ⊤ = 0` junk in `lagrangianOfHamiltonian` is blocked at every `t < 0` (a.e. on `[t₂, t₁]`) by `BddAbove`.
   - Bochner integral junk `0` is explicitly blocked by `IntervalIntegrable`.
   - Potential junk value of `deriv ξ 0` lives only on `{0}` of measure zero and cannot enter the `t < 0` finiteness clause or the integrals.

## Vacuity, source-vs-note, readability, and coherence

- **Vacuity check:** Non-vacuous. Take `H(y, q) = (1 / 2) * ‖q‖ ^ 2`, `v = 0`, `c = (1 / 2) * ‖p‖ ^ 2`, `ξ(t) = x + t • p`. Then `q ↦ ⟪q, p⟫ - (1 / 2) * ‖q‖ ^ 2` is bounded above by `(1 / 2) * ‖p‖ ^ 2`, `L(y, w) = (1 / 2) * ‖w‖ ^ 2`, `deriv ξ t = p`, the integrand is identically `‖p‖ ^ 2`, and `⟪p, ξ t₁⟫ - ⟪p, ξ t₂⟫ = (t₁ - t₂) * ‖p‖ ^ 2 = ∫_{t₂}^{t₁} ‖p‖ ^ 2 dt`. It is not identically true: the constant curve `ξ(t) = x` fails when `p ≠ 0`, and for `H = 0`, `p = c = 0`, `v = 0`, `ξ(t) = t` now fails the `BddAbove` clause.
- **Source vs note:** `vault/PDEBase/HamiltonJacobi/Backward-Characteristic.md` (`## Statement` and `## Fidelity`) matches `Characteristics.lean` lines 57–66 accurately, documenting all three clauses, the extension from `(-∞, 0]` to `ℝ`, why `deriv ξ 0` does not affect the integral, and why the finiteness and integrability clauses hold automatically under `eq: H Tonelli`.
  *(Non-blocking editorial observation outside the audited statement/fingerprint: YAML front matter `summary` line 4 still has the minor typo `L(xi, xi) + c` instead of `L(xi, xi') + c`.)*
- **Readability:** Clear, idiomatic Lean using standard Mathlib `ContDiffOn`, `BddAbove`, `IntervalIntegrable`, and `intervalIntegral`.
- **Coherence:** `python3 tools/mfg.py coherence` passed (`1517 notes, 0 problems`; no mechanical warnings).

Verdict: PASS
