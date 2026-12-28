# Fidelity audit: `Mollifier-Regularization`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Mollifier-Regularization.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.mollify` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:88-90`)
- **Challenge:** none (library specification definition in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex` (lines 1179–1188) and `literature/books/Tran2021/appendix-HJ-notions.tex` (lines 146–157)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `d3bda1eff515d3f151cf341112e4d9a630a83752345e2997632a34da90992a6a`
- **Date:** 2026-12-13

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex` (lines 1179–1188) and `literature/books/Tran2021/appendix-HJ-notions.tex` (lines 146–157):
- Given a standard mollifier $\rho \in C^\infty_c(\mathbb{R}^n, [0, \infty))$ with $\operatorname{supp}(\rho) \subset B(0, 1)$ and $\int_{\mathbb{R}^n} \rho(x)\,dx = 1$, and a scale $\delta > 0$, define the scaled mollifier $\rho^\delta(y) = \delta^{-n}\rho(\delta^{-1} y)$ (`chapter-weakkam.tex`, line 1180; `appendix-HJ-notions.tex`, line 150).
- For a continuous function $u : \mathbb{R}^n \to \mathbb{R}$, its mollified regularization is the convolution
  $$u^\delta(x) = (\rho^\delta \star u)(x) = \int_{\mathbb{R}^n} \rho^\delta(x - z) u(z)\,dz = \int_{\mathbb{R}^n} \delta^{-n}\rho(\delta^{-1} y) u(x - y)\,dy,$$
  where changing variables $y = x - z$ matches Tran's convolution directly without requiring symmetry of $\rho$.

## Binder and parameter table

Every binder of `PDEBase.HamiltonJacobi.mollify` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:88-90`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `(ρ : EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Mollifier kernel $\rho$ (totalized beyond `IsStandardMollifier`, disclosed in `## Statement`). |
| `(δ : ℝ)` | `source` | Regularization scale $\delta$ (totalized beyond $\delta > 0$, disclosed in `## Statement` and `## Fidelity`). |
| `(u : EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Function $u : \mathbb{R}^n \to \mathbb{R}$ being regularized. |
| `(x : EuclideanSpace ℝ (Fin n))` | `source` | Evaluation point $x \in \mathbb{R}^n$. |

## Separate definition verdicts

1. **Body — PASS:**
   `∫ y, δ⁻¹ ^ n * ρ (δ⁻¹ • y) * u (x - y)` agrees identically with Tran's convolution $(\rho^\delta \star u)(x)$ after the translation-invariant change of variable $y = x - z$ (without assuming radial or even symmetry of $\rho$). Also evaluates cleanly for $n = 0$ (where `EuclideanSpace ℝ (Fin 0)` is `{0}` of measure `1` and `δ⁻¹ ^ 0 = 1`, giving `ρ 0 * u 0 = u 0` for a standard mollifier).
2. **Carrier / type — PASS:**
   Maps `(ρ, δ, u, x)` to `ℝ`, yielding a real-valued function `EuclideanSpace ℝ (Fin n) → ℝ` matching $u^\delta$.
3. **Well-defined independently of representatives — PASS:**
   Defined directly on Euclidean functions with no quotient representatives; $\mathbb{Z}^n$-periodicity of `u` transfers identically to `mollify ρ δ u`.
4. **Characterizes what the source means — PASS:**
   Exact formalization of Tran's scaled mollification $u^\delta = \rho^\delta * u$ (`chapter-weakkam.tex`, lines 1180–1181; `appendix-HJ-notions.tex`, lines 150–156).
5. **Dependence on arbitrary choice / junk values — PASS:**
   No `Classical.choose` is used. When $\delta > 0$, `IsStandardMollifier ρ`, and `u` is continuous, the integrand is continuous and compactly supported in `Metric.ball 0 δ`, so the Bochner integral is genuine. Outside $\delta > 0$ or for non-integrable data, Lean's `∫ = 0` convention applies and is explicitly disclosed in `## Fidelity` item 2, and every downstream target uses $\delta = \varepsilon^4 > 0$ with `IsStandardMollifier ρ` and continuous periodic `u`.

## Vault note and mechanical `mfg.py coherence` check

- `vault/PDEBase/HamiltonJacobi/Mollifier-Regularization.md` states the formula accurately, identifies the intended regime ($\delta > 0$, `Standard-Mollifier`), and discloses the $\delta \le 0$ / non-integrable fallback convention (minor non-blocking 3-line offset in `## Fidelity` item 1: cites lines `1176–1178`, which sit at `1180–1181` in `chapter-weakkam.tex`).
- `python3 tools/mfg.py coherence` reports `coherence: 1531 notes, 0 problems` with zero mechanical warnings on `Mollifier-Regularization`.
