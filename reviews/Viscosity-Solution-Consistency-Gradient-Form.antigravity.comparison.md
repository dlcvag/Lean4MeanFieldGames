# Fidelity Audit: Viscosity-Solution-Consistency-Gradient-Form

- **Note:** `Viscosity-Solution-Consistency-Gradient-Form` (`vault/PDEBase/HamiltonJacobi/Viscosity-Solution-Consistency-Gradient-Form.md`)
- **Target:** `PDEBase.HamiltonJacobi.tran_theorem_1_16`
- **Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyConsistency` (`Challenges/PDEBase/HamiltonJacobi/CauchyConsistency.lean`)
- **Proof:** `lean/PDEBase/HamiltonJacobi/CauchyConsistency.lean`
- **Fingerprint:** `75fa49703cb797f98c6bbe119ef321784b551c25f8e57cdebebdbb75686495a6`
- **Source:** Tran (2021), *Hamilton–Jacobi Equations: Theory and Applications* (`literature/books/Tran2021/chapter1-HJ.tex`), Theorem 1.16 (lines 755–761; proof lines 763–768), equation `Lec4-C` (lines 725–730), Definition 1.5 (lines 316–331), Lemma 1.15 (lines 736–741), and row 3 of `paper_registry/misprints/Tran2021.md`.

## Premises from the source

1. **Setting and equation (`chapter1-HJ.tex`, lines 725–730):** On $\mathbb{R}^n \times (0, \infty)$ ($n \in \mathbb{N}$), consider the Cauchy problem `Lec4-C`: $u_t + H(x, Du) = 0$ in $\mathbb{R}^n \times (0, \infty)$, $u(x, 0) = u_0(x)$ on $\mathbb{R}^n$.
2. **Solution hypothesis (`chapter1-HJ.tex`, line 756):** $u$ is a viscosity solution of `Lec4-C` "constructed by the vanishing viscosity method" (so $u \in \mathrm{BUC}(\mathbb{R}^n \times [0, T))$ for every $T > 0$ by Definition 1.5, and continuous/Lipschitz in context; the proof at lines 763–768 uses only continuity of $u$ on the open domain $\mathbb{R}^n \times (0, \infty)$ for Lemma 1.15 and the viscosity sub- and supersolution tests at $(x_0, t_0)$).
3. **Point of differentiability (`chapter1-HJ.tex`, line 757):** $(x_0, t_0) \in \mathbb{R}^n \times (0, \infty)$ is a point where $u$ is differentiable.
4. **Conclusion (`chapter1-HJ.tex`, lines 758–760; `paper_registry/misprints/Tran2021.md`, row 3):**
   $$u_t(x_0, t_0) + H(x_0, Du(x_0, t_0)) = 0.$$
   (The book prints $H(x, Du(x_0, t_0))$, a misprint for $H(x_0, Du(x_0, t_0))$ logged at row 3 of `paper_registry/misprints/Tran2021.md`.)

## Binder and hypothesis table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` | `source` | Dimension of spatial Euclidean space `EuclideanSpace ℝ (Fin n)`. Covers all $n \ge 0$; at $n = 0$ the space is a singleton, gradients vanish, and the conclusion reduces to $u_t(t_0, 0) + H(0, 0) = 0$, which still holds. |
| `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` | `source` | Position-momentum Hamiltonian $H(x, p)$; no regularity assumption is needed. |
| `u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ` | `source` | Time-first `(t, x)` ordering matching the library's `Viscosity.lean` (`docs/TRAN2021_PLAN.md` section 8, Q3). |
| `hu_cont : ContinuousOn u (Set.Ioi 0 ×ˢ Set.univ)` | `source` | Continuity on $(0, \infty) \times \mathbb{R}^n$, strictly weaker than Tran's $\mathrm{BUC}$ / vanishing-viscosity Lipschitz class and matching Lemma 1.15's hypothesis on the open set. |
| `hu.1 : IsViscositySubsolution (Set.Ioi 0) (fun _ x q => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u` | `source` | Viscosity subsolution test on the open set $(0, \infty) \times \mathbb{R}^n$ (Definition 1.5 and `chapter1-HJ.tex`, line 756). Because `Set.Ioi 0` is open, `IsLocalMaxOn` on `Set.Ioi 0 ×ˢ Set.univ` coincides with an ambient local maximum, equivalent to strict extrema against smooth/C¹ test functions (`Viscosity-Strict-Test-Equivalence`), and Riesz duality converts the spatial Fréchet derivative functional `q` to the gradient vector `p`. |
| `hu.2 : IsViscositySupersolution (Set.Ioi 0) (fun _ x q => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u` | `source` | Symmetric viscosity supersolution test on $(0, \infty) \times \mathbb{R}^n$. |
| `t₀ : ℝ` | `source` | Time coordinate (`chapter1-HJ.tex`, line 757). |
| `ht₀ : 0 < t₀` | `source` | Interior time condition $t_0 \in (0, \infty)$ (`chapter1-HJ.tex`, line 757). |
| `x₀ : EuclideanSpace ℝ (Fin n)` | `source` | Spatial coordinate (`chapter1-HJ.tex`, line 757). |
| `hdu : DifferentiableAt ℝ u (t₀, x₀)` | `source` | Differentiability of $u$ at `(t₀, x₀)` (`chapter1-HJ.tex`, line 757). |

## Constant and witness dependence

None: there are no existential witnesses or constants; the conclusion is a pointwise PDE identity at the given point `(t₀, x₀)`.

## Source vs. note and note vs. Lean

- **Source vs. note:** The note accurately states Theorem 1.16 (`chapter1-HJ.tex`, lines 755–761), explicitly disclosing the intended reading $H(x_0, Du(t_0, x_0))$ for the misprint $H(x, Du(x_0, t_0))$ (row 3 of `paper_registry/misprints/Tran2021.md`), time-first `(t, x)` coordinates, the Riesz correspondence between spatial linear functionals and gradients, the library's `IsViscositySolution` predicate (equivalent to Definition 1.5 with strict extrema via `Viscosity-Strict-Test-Equivalence`), and the weakening from "constructed by the vanishing viscosity method" ($\mathrm{BUC}$/Lipschitz) to arbitrary continuous viscosity solutions on $(0, \infty) \times \mathbb{R}^n$. Minor editorial observation: Fidelity item 1 cites proof lines `763–770` while the proof ends at line `768`; this does not affect the Statement or mathematical fidelity.
- **Note vs. Lean:** The Statement matches `PDEBase.HamiltonJacobi.tran_theorem_1_16` in `Challenges/PDEBase/HamiltonJacobi/CauchyConsistency.lean` and `lean/PDEBase/HamiltonJacobi/CauchyConsistency.lean` binder for binder:
  - $n \ge 0$, `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ`, `u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ`;
  - `hu_cont : ContinuousOn u (Set.Ioi 0 ×ˢ Set.univ)`;
  - `hu : IsViscositySolution (Set.Ioi 0) (fun _ x q => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u`;
  - `ht₀ : 0 < t₀` and `hdu : DifferentiableAt ℝ u (t₀, x₀)`;
  - conclusion `deriv (fun s => u (s, x₀)) t₀ + H x₀ (gradient (fun y => u (t₀, y)) x₀) = 0`.
  - The proof directly applies `viscositySolution_pde_eq_zero_of_differentiableAt isOpen_Ioi hu_cont hu ht₀ hdu`.

## Vacuity, junk values, readability, and mechanical warnings

- **Vacuity:** Non-vacuous. For any Hamiltonian $H(x, p) = H_0(p)$ independent of $x$, $u(t, x) = -t H_0(0)$ is smooth, solves $u_t + H_0(Du) = 0$ classically everywhere, and is a continuous viscosity solution differentiable everywhere.
- **Junk values:** `hdu : DifferentiableAt ℝ u (t₀, x₀)` implies differentiability of both partial slices `s ↦ u (s, x₀)` at `t₀` and `y ↦ u (t₀, y)` at `x₀`, so both `deriv (fun s => u (s, x₀)) t₀` and `gradient (fun y => u (t₀, y)) x₀` are genuine derivatives. Inside `IsViscositySolution`, every test function satisfies `ContDiff ℝ 1 φ`, so `fderiv ℝ φ (t₀, x₀)` is genuine. No integral, supremum, infimum, or division appears.
- **Readability:** Clear Euclidean formulation directly specializing `Viscosity-Solution-Consistency`.
- **Mechanical warnings:** `mfg.py coherence` ran cleanly with `1400 notes, 0 problems` and no warnings.

Verdict: PASS
