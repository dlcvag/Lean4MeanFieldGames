# Fidelity Audit Comparison: Tonelli-Hamiltonian

Rechecked on 13 December 2026; the statement is unchanged. (Only `## Behaviour` was refined with the exact Taylor linear-term bound.)

- **Note:** `Tonelli-Hamiltonian` (`vault/PDEBase/HamiltonJacobi/Tonelli-Hamiltonian.md`)
- **Lean declarations:** `PDEBase.HamiltonJacobi.IsTonelliHamiltonian`, `PDEBase.HamiltonJacobi.IsTonelliHamiltonian.mk`
- **Spec file:** `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean` (lines 36–43)
- **Fingerprint:** `85b143904695eed3afdc01dbcd1fec79de93f292c930de3fc2cde017fd6c6831`
- **Source:** `literature/books/Tran2021/chapter-convextorus.tex`, Section 6.3, condition `eq: H Tonelli` (lines 629–635); `docs/SPEC_CHANGES.md` (13 December 2026).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

## Premises from source

In `literature/books/Tran2021/chapter-convextorus.tex` (Section 6.3, lines 629–635), condition `eq: H Tonelli` states:
- Dimension `n` (with `𝕋ⁿ × ℝⁿ`, where `𝕋ⁿ`-periodicity in `y` is already separated into `IsPeriodicCoerciveHamiltonian` in the library);
- `H ∈ C²(𝕋ⁿ × ℝⁿ)`, and there exists `θ > 0` such that
  `θ I_n ≤ D²ₚₚ H(y, p) ≤ θ⁻¹ I_n` for all `(y, p) ∈ 𝕋ⁿ × ℝⁿ`
  (where `I_n` is the `n × n` identity matrix).

## Binder-by-binder and hypothesis comparison

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Dimension `n` of ambient Euclidean space `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`). |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Curried Hamiltonian `H(y, p)`. |
| `(θ : ℝ)` | source | Uniform ellipticity / convexity constant `θ`. |
| `IsTonelliHamiltonian.theta_pos : 0 < θ` | source | `θ > 0` in `eq: H Tonelli`. |
| `IsTonelliHamiltonian.contDiff : ContDiff ℝ 2 (Function.uncurry H)` | source | `H ∈ C²` jointly in `(y, p)` on `ℝⁿ × ℝⁿ` (periodicity in `y` kept separate in `IsPeriodicCoerciveHamiltonian`). |
| `IsTonelliHamiltonian.hessian_lower : ∀ y p w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (H y)) p w w` | source | Quadratic-form formulation of `θ I_n ≤ D²ₚₚ H(y, p)` for all `w ∈ ℝⁿ`. |
| `IsTonelliHamiltonian.hessian_upper : ∀ y p w, fderiv ℝ (fderiv ℝ (H y)) p w w ≤ θ⁻¹ * ‖w‖ ^ 2` | source | Quadratic-form formulation of `D²ₚₚ H(y, p) ≤ θ⁻¹ I_n` for all `w ∈ ℝⁿ`. |

## Definition verdicts

1. **Body:**
   `IsTonelliHamiltonian H θ` (`Characteristics.lean:36-43`) packages the exact four fields `theta_pos`, `contDiff`, `hessian_lower`, and `hessian_upper`. Because `H` is `C²`, `p ↦ H y p` is twice Fréchet differentiable everywhere, so the second derivative bilinear form `(w₁, w₂) ↦ fderiv ℝ (fderiv ℝ (H y)) p w₁ w₂` is symmetric and its Rayleigh quotient `w ↦ fderiv ℝ (fderiv ℝ (H y)) p w w` lies between `θ ‖w‖²` and `θ⁻¹ ‖w‖²` if and only if the matrix inequality `θ I_n ≤ D²ₚₚ H(y, p) ≤ θ⁻¹ I_n` holds in the Loewner order.

2. **Carrier / type:**
   Uses curried `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ`, explicit constant `θ : ℝ`, and `Prop`-valued structure `IsTonelliHamiltonian` (with constructor `IsTonelliHamiltonian.mk`), matching `CellProblem.lean` and `Characteristics.lean`.

3. **Well-definedness independent of representatives:**
   Defined coordinate-freely on `EuclideanSpace ℝ (Fin n)` with canonical Euclidean norm `‖w‖`, invariant under orthonormal basis choices. Since periodicity in `y` is kept in `IsPeriodicCoerciveHamiltonian`, global `C²` on `ℝⁿ × ℝⁿ` matches `C²(𝕋ⁿ × ℝⁿ)` directly.

4. **Exact characterization vs consistency:**
   Together with `IsPeriodicCoerciveHamiltonian H`, `IsTonelliHamiltonian H θ` characterizes `eq: H Tonelli` (`chapter-convextorus.tex:629–635`) identically (both necessary and sufficient, including the case `θ > 1` where `θ < θ⁻¹` is empty/contradictory just as in the book's inequality `θ I_n ≤ D²ₚₚ H ≤ θ⁻¹ I_n`!).

5. **Dependence on arbitrary choices / junk values:**
   None — no `Classical.choose`. `theta_pos : 0 < θ` guarantees `θ ≠ 0`, preventing division-by-`0` junk in `θ⁻¹`. Joint `ContDiff ℝ 2 (Function.uncurry H)` implies `y ↦ p ↦ H y p` is `C²` in `p` everywhere (`ContDiff ℝ 2 (H y)` at every `y`), so `fderiv ℝ (fderiv ℝ (H y)) p` is always the genuine second Fréchet derivative and never Mathlib's `0` fallback.

## Vacuity, source-vs-note, readability, and coherence

- **Vacuity check:** Satisfiable (`H(y, p) = (1 / 2) * ‖p‖ ^ 2`, `θ = 1`, where `D²ₚₚ H(y, p)(w, w) = ‖w‖ ^ 2`, matching `1 * ‖w‖² ≤ ‖w‖² ≤ 1⁻¹ * ‖w‖²`) and not always true (`H(y, p) = ‖p‖ ^ 4` fails `hessian_lower` at `p = 0` when `n ≥ 1`).
- **Source vs note:** `vault/PDEBase/HamiltonJacobi/Tonelli-Hamiltonian.md` (`## Statement`, `## Behaviour`, `## Fidelity`) accurately presents the predicate, the separation of periodicity, the quadratic-form correspondence, and why `p ↦ H` of homogeneity degree `k ≠ 2` is incompatible.
- **Readability:** Clear, idiomatic Lean using `ContDiff ℝ 2` and `fderiv ℝ (fderiv ℝ (H y)) p`.
- **Coherence:** `python3 tools/mfg.py coherence` passed (`1421 notes, 0 problems`; no mechanical warnings).

Verdict: PASS
