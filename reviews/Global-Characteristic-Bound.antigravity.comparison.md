# Fidelity Audit Comparison: `Global-Characteristic-Bound`

Rechecked and revised on 13 December 2026 after `PDEBase.HamiltonJacobi.IsGlobalCharacteristic` in `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean` was strengthened (adding continuity of `t ↦ gradient v (ξ t)` and differentiability of `H (ξ t)` at `p + gradient v (ξ t)`).

- **Note:** `Global-Characteristic-Bound` (`vault/PDEBase/HamiltonJacobi/Global-Characteristic-Bound.md`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.exists_globalCharacteristic_bound`
- **Challenge file:** `Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.lean` (lines 101–113) and `Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.json`
- **Spec files:** `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`, `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`
- **Fingerprint:** `14afcd9abb2ad2da0227145b11f35259746770b1c1bc64cac7488d6a23d24ddd`
- **Source:** `literature/books/Tran2021/appendix-2d-rate.tex`, Lemma G.2 (`lem:2d-general p`, lines 124–135; proof lines 137–164), Appendix G standing assumptions (lines 19–54) and Lemma G.1 (`lem:2d-rotation-rate`, lines 57–62); `literature/books/Tran2021/chapter-convextorus.tex`, Theorem 6.26 (lines 1354–1363); `paper_registry/misprints/Tran2021.md` rows 21 and 51 (`TRAN-THM-6-26-TONELLI-HOMOGENEOUS`).
- **Auditor:** `antigravity` (`antigravity-audit-1`), 2026-12-13

## Premises from source

In `literature/books/Tran2021/appendix-2d-rate.tex` (lines 19–54, 124–135) and `chapter-convextorus.tex` (lines 1354–1363):
- Dimension `n = 2`.
- Hamiltonian `H : 𝕋² × ℝ² → ℝ` is continuous, `ℤ²`-periodic in `y`, uniformly coercive and convex in `p` (the intended condition `condition H convex in torus` rather than the incompatible `eq: H Tonelli`, per `paper_registry/misprints/Tran2021.md` row 51, `TRAN-THM-6-26-TONELLI-HOMOGENEOUS`), positively homogeneous of degree `k > 1` (`H(y, λp) = λ^k H(y, p)` for `λ ≥ 0`), smooth (`C²`) away from `p = 0`, with strictly convex level curve `{p ∈ ℝ² : H(y, p) = 1}` for each `y ∈ 𝕋²`.
- Conclusion: there exists a constant `C > 0` independent of `p₀ ∈ ℝ²`, the cell solution `v₀`, and `t ∈ ℝ` (specifically the constant from Lemma G.1), such that for every `p₀ ∈ ℝ²`, `H̄` is differentiable at `p₀`, and for every Lipschitz (equivalently continuous, under coercivity) `ℤ²`-periodic viscosity solution `v₀` of `H(y, p₀ + Dv₀) = H̄(p₀)`, there exists a global characteristic `ξ₀ : ℝ → ℝ²` of `v₀` (a `C¹` curve along which `v₀` is `C¹` and `ξ₀'(t) = D_p H(ξ₀(t), p₀ + Dv₀(ξ₀(t)))`) satisfying
  `‖ξ₀(t) - ξ₀(0) - t D H̄(p₀)‖ ≤ C` for all `t ∈ ℝ`
  (using `D H̄(p₀)` rather than the misprinted `D H̄(p)` in line 132, logged in `paper_registry/misprints/Tran2021.md` row 21).

## Binder-by-binder and hypothesis comparison

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{k : ℝ}` | source | Homogeneity degree `k` (`chapter-convextorus.tex:1357`, `appendix-2d-rate.tex:125`). |
| `{H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}` | source | Hamiltonian `H(y, p)` in two dimensions (`n = 2`, `chapter-convextorus.tex:1355`). |
| `hH.continuous : Continuous (Function.uncurry H)` | source | Joint continuity of `H` (`IsPeriodicCoerciveHamiltonian`; intended condition in row 51 `TRAN-THM-6-26-TONELLI-HOMOGENEOUS`). |
| `hH.periodic` | source | `ℤ²`-periodicity of `H` in `y` (`IsPeriodicCoerciveHamiltonian`). |
| `hH.coercive` | source | Uniform coercivity `H(y, p) → +∞` as `‖p‖ → ∞` (`IsPeriodicCoerciveHamiltonian`; intended condition in row 51). |
| `(hconv : ∀ y, ConvexOn ℝ Set.univ (H y))` | source | Convexity of `p ↦ H(y, p)` (`condition H convex in torus`, replacing incompatible `eq: H Tonelli` per row 51 `TRAN-THM-6-26-TONELLI-HOMOGENEOUS`). |
| `(hk : 1 < k)` | source | `k > 1` assumed in Lemma G.2 (`appendix-2d-rate.tex:125`). |
| `(hhom : ∀ (lam : ℝ), 0 ≤ lam → ∀ y p, H y (lam • p) = lam ^ k * H y p)` | source | Positive homogeneity of degree `k` in `p` (`chapter-convextorus.tex:1357`; at `lam = 0`, `0 ^ k = 0` since `k > 1`). |
| `(hsmooth : ContDiffOn ℝ 2 (Function.uncurry H) (Set.univ ×ˢ {0}ᶜ))` | source | `C²` regularity away from `p = 0` (`appendix-2d-rate.tex:20, 36`; provides the `C²` auxiliary Hamiltonian `exp(H - 1)` on `{H ≥ 1/2}` without over-requiring `C^∞`). |
| `(hstrict : ∀ y, StrictConvex ℝ (sublevel set q with H y q ≤ 1))` | source | Strict convexity of the sublevel set `{q : H y q ≤ 1}` in `ℝ²` (`appendix-2d-rate.tex:20–24`: strictly convex level curve `{H(y, p) = 1}`, since `interior {q : H y q ≤ 1} = {q : H y q < 1}` for continuous coercive convex `k`-homogeneous `H`). |
| `p₀ : EuclideanSpace ℝ (Fin 2)` | source | Arbitrary momentum `p₀ ∈ ℝ²` (`appendix-2d-rate.tex:126`), quantified inside `∃ C`. |
| `v₀ : EuclideanSpace ℝ (Fin 2) → ℝ` | source | Cell-problem solution `v₀` at `p₀` (`appendix-2d-rate.tex:126–129`), quantified inside `∀ p₀`. |
| `Continuous v₀` and `IsPeriodic v₀` | source | Continuous `ℤ²`-periodic function representing `v₀ ∈ C(𝕋²)`; under uniform coercivity every continuous periodic cell solution is automatically Lipschitz, matching `v₀ ∈ Lip(𝕋²)` (`appendix-2d-rate.tex:126`). |
| `IsCellSolution H p₀ (effectiveHamiltonian hH p₀) v₀` | source | `v₀` is a viscosity solution of `H(y, p₀ + Dv₀) = H̄(p₀)` (`appendix-2d-rate.tex:126–129`). |
| `t : ℝ` | source | Time parameter `t ∈ ℝ` in the bound `‖ξ₀ t - ξ₀ 0 - t • gradient H̄ p₀‖ ≤ C` (`appendix-2d-rate.tex:132`). |

## Quantifier order, constants, and mathematical details

1. **Quantifiers and constants/witnesses:**
   - `∃ C` is placed **before** `∀ p₀`, `∀ v₀`, `∃ ξ₀`, `∀ t : ℝ`, matching `appendix-2d-rate.tex:134` (`C` depends only on `H`, independent of `p₀`, `v₀`, `ξ₀`, `t`). Since the norm is nonnegative, `C ≥ 0` follows automatically (taking `max C 1` yields a strictly positive constant).
   - `∃ ξ₀` sits inside `∀ p₀` and `∀ v₀`, so the characteristic witness `ξ₀` may depend on `H`, `p₀`, and `v₀`, matching line 130.

2. **Strengthened `IsGlobalCharacteristic`, differentiability, and absence of junk values:**
   - The conclusion explicitly asserts `DifferentiableAt ℝ (effectiveHamiltonian hH) p₀` for every `p₀ ∈ ℝ²`: for `p₀ ≠ 0` this is Appendix G line 31 (`H̄` is `C¹` away from `0`); for `p₀ = 0`, positive homogeneity of degree `k > 1` with coercivity and continuity on the unit circle gives `c ‖p‖ ^ k ≤ H̄(p) ≤ M ‖p‖ ^ k`, making `H̄` differentiable at `0` with `gradient H̄ 0 = 0`. Thus `gradient (effectiveHamiltonian hH) p₀` is never a junk value.
   - `IsGlobalCharacteristic H p₀ v₀ ξ₀` now requires `ContDiff ℝ 1 ξ₀`, `Continuous (fun t => gradient v₀ (ξ₀ t))`, and for every `t`, `DifferentiableAt ℝ v₀ (ξ₀ t)`, `DifferentiableAt ℝ (H (ξ₀ t)) (p₀ + gradient v₀ (ξ₀ t))`, and `deriv ξ₀ t = gradient (H (ξ₀ t)) (p₀ + gradient v₀ (ξ₀ t))`. Both added clauses hold in the theorem and match Tran's Appendix G (`v` is `C¹` along `ξ`, line 47):
     - For `p₀ = 0`: coercivity and `k`-homogeneity give `H(y, q) > 0` for `q ≠ 0` and `H(y, 0) = 0`, so `H̄(0) = 0`, every continuous periodic cell solution `v₀` is constant (`gradient v₀ ≡ 0`, continuous along `ξ₀`), `H(y, ·)` is differentiable at `0` with gradient `0` because `0 ≤ H(y, q) ≤ M ‖q‖ ^ k` with `k > 1`, and `ξ₀ ≡ 0` satisfies every clause.
     - For `p₀ ≠ 0`: `H̄(p₀) > 0`, and rescaling `τ = H̄(p₀) ^ (-1/k)` reduces to `p = τ • p₀` on `S₁`, where an orbit `ξ` in the projected Mather set of the `C²` strictly convex auxiliary Hamiltonian `exp(H - 1)` is `C¹` with `v = τ v₀` `C¹` along `ξ` and `H(ξ t, p + Dv(ξ t)) = 1 > 0` (so `p + Dv(ξ t) ≠ 0`, where `H` is `C²`). Reparametrizing `ξ₀(t) = ξ(τ ^ (1 - k) * t)` preserves all five clauses of `IsGlobalCharacteristic`.

3. **Misprint alignment:**
   - Properly replaces `DH̄(p)` (printed in line 132) by `gradient (effectiveHamiltonian hH) p₀` (row 21 of `paper_registry/misprints/Tran2021.md`).
   - Properly uses periodic coercive + convex in `p` + homogeneous of degree `k > 1` + `C²` off `{0}` (row 51, `TRAN-THM-6-26-TONELLI-HOMOGENEOUS`).

## Vacuity, source-vs-note, readability, and coherence

- **Vacuity check:** Satisfiable via `H(y, p) = ‖p‖ ^ 2` with `k = 2` (globally `C²`, strictly convex sublevel unit disk, uniformly coercive, `H̄(p) = ‖p‖ ^ 2`, `v₀` constant, `ξ₀(t) = 2 t • p₀`, `C = 0`).
- **Source vs note:** `vault/PDEBase/HamiltonJacobi/Global-Characteristic-Bound.md` (`## Statement` and `## Fidelity`) and its dependency `vault/PDEBase/HamiltonJacobi/Global-Characteristic.md` accurately match `exists_globalCharacteristic_bound`, `IsGlobalCharacteristic`, and both misprint choices.
- **Readability:** Clean, idiomatic Lean using standard Mathlib `ConvexOn`, `StrictConvex`, `ContDiffOn`, `DifferentiableAt`, and `gradient`.
- **Coherence:** `python3 tools/mfg.py coherence` reports zero mechanical warnings for `Global-Characteristic-Bound` (only two unrelated whole-repo built-book-edition notices on `main` because PDFs are built separately).

Verdict: PASS
