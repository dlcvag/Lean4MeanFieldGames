# Fidelity Audit: Backward-Characteristic-Rate-Affine

- **Note:** `Backward-Characteristic-Rate-Affine` (`vault/PDEBase/HamiltonJacobi/Backward-Characteristic-Rate-Affine.md`)
- **Target:** `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_affine`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.BackwardCharacteristicsRate` (`Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.lean`, lines 71–82)
- **Specifications:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean`
- **Fingerprint:** `508f0ea2e33b8daefaf9d273a7adddda0889f32330ba17daa4042fb200b28d87`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications* (`literature/books/Tran2021/chapter-convextorus.tex`), Corollary 6.18 (`cor: quantitative large time average of backward characteristics`, statement lines 883–892, proof lines 895–916), standing assumptions `eq: H Tonelli` (lines 629–636) and Chapter 4 periodicity/coercivity; `docs/SPEC_CHANGES.md` (13 December 2026).

Verdict: PASS
Rechecked on 13 December 2026 (following commit `02dc1dc6c` on `fix/tran-objections-b` and `docs/SPEC_CHANGES.md` of 13 December 2026): all three defects of the earlier FAIL at `9a307944` have been resolved. `∃ C : ℝ` now precedes `v`, `x`, `ξ`, and `t`; the quotient is now the translation-invariant centered `t⁻¹ • (ξ t - ξ 0)` matching Tran's proof and equivalent to `ξ(t)/t` on `[0, 1]ⁿ`; and `vault/PDEBase/HamiltonJacobi/Backward-Characteristic-Rate-Affine.md` (`## Statement`, `## Proof idea`, `## Fidelity`) matches the source and challenge verbatim.

## Premises from the source

1. **Hypotheses (`chapter-convextorus.tex`, lines 629–636, 884–887):**
   - `eq: H Tonelli` and standing periodic/coercive assumptions of Section 6.3: $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H(y, p) \le \theta^{-1} I_n$ for all $(y, p) \in \mathbb{T}^n \times \mathbb{R}^n$ ($\theta > 0$).
   - Fixed $p \in \mathbb{R}^n$, with $\overline{H}$ affine ("linear in a neighborhood" per lines 905–908) on a ball around $p$: $\overline{H}(q) = \overline{H}(p) + g \cdot (q - p)$ for $q \in B(p, r)$ (so $g = D\overline{H}(p)$).
2. **Conclusion (`chapter-convextorus.tex`, lines 888–891):**
   There exists a constant $C = C(p) > 0$ depending **only on $H, \overline{H}, p$** (independent of $v$, $x$, $\xi$, and $t$) such that for every cell solution $v \in \mathrm{Lip}(\mathbb{T}^n)$ of $H(y, p + Dv) = \overline{H}(p)$, every starting point $x \in \mathbb{T}^n$, every backward characteristic $\xi$ of $v$ starting from $x$, and all $t < 0$,
   `‖(ξ(t) - ξ(0)) / t - D H̄(p)‖ ≤ C / (-t)`
   (equivalent to the printed `ξ(t) / t` for `x ∈ [0, 1]ⁿ`, since the two differ by `‖ξ(0)‖ / (-t) ≤ √n / (-t)`, while remaining invariant across lifts `x ∈ ℝⁿ`).

## Binder and hypothesis table

Every binder, hypothesis, conclusion quantifier, and field of `IsPeriodicCoerciveHamiltonian` and `IsTonelliHamiltonian` in `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_affine` (`Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.lean:71-82`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Dimension of ambient Euclidean space `EuclideanSpace ℝ (Fin n)` (includes $n = 0$). |
| `{θ : ℝ}` | source | Uniform ellipticity constant in `eq: H Tonelli` (`chapter-convextorus.tex`, line 632). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Autonomous Hamiltonian $H(y, q)$. |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `continuous : Continuous (Function.uncurry H)` | standing | Standing Chapter 4 continuity (`chapter-periodic.tex`, line 32; also implied by `hT.contDiff`). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `periodic : ∀ k y p, H (y + k) p = H y p` | source | $\mathbb{Z}^n$-periodicity in the first variable (`𝕋ⁿ × ℝⁿ` in `eq: H Tonelli`). |
| `(hH : IsPeriodicCoerciveHamiltonian H)` — field `coercive : ∀ M, ∃ R, ∀ y p, R ≤ ‖p‖ → M ≤ H y p` | standing | Uniform coercivity in $p$ (also implied by `hT` and `hH.periodic`). |
| `(hT : IsTonelliHamiltonian H θ)` — field `theta_pos : 0 < θ` | source | $\theta > 0$ (`chapter-convextorus.tex`, line 632). |
| `(hT : IsTonelliHamiltonian H θ)` — field `contDiff : ContDiff ℝ 2 (Function.uncurry H)` | source | $H \in C^2(\mathbb{R}^n \times \mathbb{R}^n)$ (`chapter-convextorus.tex`, line 632). |
| `(hT : IsTonelliHamiltonian H θ)` — field `hessian_lower : ∀ y p w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (H y)) p w w` | source | Lower bound $\theta I_n \le D^2_{pp} H(y, p)$ (`chapter-convextorus.tex`, line 633). |
| `(hT : IsTonelliHamiltonian H θ)` — field `hessian_upper : ∀ y p w, fderiv ℝ (fderiv ℝ (H y)) p w w ≤ θ⁻¹ * ‖w‖ ^ 2` | source | Upper bound $D^2_{pp} H(y, p) \le \theta^{-1} I_n$ (`chapter-convextorus.tex`, line 633). |
| `{p : EuclideanSpace ℝ (Fin n)}` | source | Fixed momentum $p \in \mathbb{R}^n$ (line 885). |
| `{g : EuclideanSpace ℝ (Fin n)}` | source | Affine gradient $g = D\overline{H}(p)$ (lines 885, 907). |
| `(haff : ∃ r > 0, ∀ q ∈ Metric.ball p r, effectiveHamiltonian hH q = effectiveHamiltonian hH p + inner ℝ g (q - p))` | source | Affine behavior of $\overline{H}$ on a ball around $p$ (lines 885, 905–908). |
| `v : EuclideanSpace ℝ (Fin n) → ℝ`, `Continuous v`, `IsPeriodic v`, `IsCellSolution H p (effectiveHamiltonian hH p) v` (inside `∃ C`) | source | Universally quantified inside `∃ C`: any continuous $\mathbb{Z}^n$-periodic viscosity solution of `(eq:E-p)` (automatically Lipschitz by coercivity). |
| `x : EuclideanSpace ℝ (Fin n)`, `ξ : ℝ → EuclideanSpace ℝ (Fin n)`, `IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ` (inside `∃ C`) | source | Universally quantified inside `∃ C`: any starting point `x` and backward characteristic `ξ` of `v` from `x` at level `H̄(p)`. |
| `t : ℝ`, `t < 0` (inside `∃ C`) | source | All negative times $t < 0$ (line 890). |

No `excess` hypotheses appear in the statement.

## Constants, witnesses, and comparison with source

- **Constants and witness dependencies:** `∃ C : ℝ` is quantified before `v`, `x`, `ξ`, and `t`, so `C` may depend only on `n`, `θ`, `H`, `p`, and `g` (where `g = D H̄(p)` and `H̄` are determined by `H` and `p`), matching Tran's `C = C(p) > 0 depending on H, H̄, p` (line 888) exactly. The bound holds uniformly in `(v, x, ξ)` for both `t < -1` (via `osc(v)` and `r`) and `-1 ≤ t < 0` (via the uniform velocity bound `‖ξ'‖ ≤ C₁` and `C₁ ≤ C₁ / (-t)`).
- **Centered quotient:** Using `t⁻¹ • (ξ t - ξ 0)` matches Tran's proof (`chapter-convextorus.tex:899-915`), is invariant under `ℤⁿ` translations of lifts `x ∈ ℝⁿ`, and is equivalent to the book's `ξ(t)/t` on `x ∈ [0, 1]ⁿ` (`## Fidelity`, line 28).
- **Source vs. note and note vs. Lean:** Exact match between Tran Corollary 6.18, `vault/PDEBase/HamiltonJacobi/Backward-Characteristic-Rate-Affine.md`, and `Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.lean:71-82`.
- **Vacuity and junk values:** Non-vacuous (e.g., $H(y, q) = \frac12 \|q\|^2 - V(y)$ with $C^2$ potential $V$ having a flat plateau of $\overline{H}$ at its minimum, Theorem 4.23; also trivially satisfied at $n = 0$). Division by `-t` and scaling `t⁻¹` occur only for `t < 0`. `IsBackwardCharacteristic` carries both `BddAbove` and `IntervalIntegrable`, and `effectiveHamiltonian` is uniquely pinned under `hH`.
- **Challenge configuration and mechanical warnings:** Listed in `Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.json` with standard `permitted_axioms`; `mfg.py coherence` reports `1517 notes, 0 problems` with zero warnings.

Verdict: PASS
