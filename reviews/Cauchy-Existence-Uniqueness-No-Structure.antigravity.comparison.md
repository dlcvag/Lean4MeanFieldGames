# Audit comparison: `Cauchy-Existence-Uniqueness-No-Structure`

Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged. Since the earlier audit at `d8139d11`, commit `1775183cd` added wikilinks to `[[Viscosity-Subsolution]]`, `[[Viscosity-Supersolution]]`, and `[[Viscosity-Solution]]` in the note's Statement section; the challenge, Lean declarations, and `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean` are unchanged.

## Source reconstruction (before reading note and Lean)

- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`, Remark 1.37 (lines 1874–1909) and Theorem 1.38 (`a priori estimate gives uniqueness`, lines 1911–1918), together with Remark 1.21, item 3 (lines 999–1017).
- **Premises in source:**
  - Spatial dimension $n$, autonomous Hamiltonian $H(x, p)$ satisfying `(con:H-coercive)` ($H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for all $R > 0$ and $\lim_{|p| \to \infty} \inf_x H(x, p) = +\infty$), with NO Lipschitz structure condition `(con:H-Lip)`.
  - Initial datum $u_0$ satisfying `(con:u-0-Perron)`: $u_0 \in C^1(\mathbb{R}^n)$ with $\|u_0\|_{C^1(\mathbb{R}^n)} < \infty$.
- **Conclusion in source:**
  - Comparison holds between Lipschitz sub- and supersolutions on $[0, T] \times \mathbb{R}^n$ using only boundedness and uniform continuity of $H$ on $\mathbb{R}^n \times \overline{B}(0, \Lambda)$ (Remark 1.21 item 3 / Remark 1.37).
  - Uniqueness holds among jointly Lipschitz viscosity solutions with bounded initial datum.
  - Under `(con:H-coercive)` and `(con:u-0-Perron)`, the Cauchy problem has a jointly Lipschitz viscosity solution $U$ (BUC on every slab), unique among jointly Lipschitz viscosity solutions (Remark 1.37 / Theorem 1.38).

## Binder table

Target declarations in `Challenges.PDEBase.HamiltonJacobi.CauchyExistenceNoStructure`:
`cauchy_comparison_of_lipschitz_solutions`, `cauchy_unique_of_lipschitz`, and `cauchy_existence_uniqueness_no_structure`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (all three) | source | Spatial dimension $n$ of $\mathbb{R}^n$ (extended to include $d = 0$ per `plan.md` section 14). |
| `{T Λ M : ℝ}`, `(hT : 0 < T)`, `(hΛ : 0 ≤ Λ)` (comparison) | source | Positive time horizon $T > 0$, spatial Lipschitz bound $\Lambda \ge 0$, and Hamiltonian bound $M$ on $\mathbb{R}^d \times \overline{B}(0, \Lambda)$. |
| `{H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` (all three) | source | Autonomous Hamiltonian $H(x, p)$. |
| `(hH_bdd)`, `(hH_uc)` (comparison) / `(hH_bdd)`, `(hH_buc)` (unique, existence) | source | Boundedness and uniform continuity of $H$ on $\mathbb{R}^d \times B(0, R)$ (or $\overline{B}(0, \Lambda)$) from `(con:H-coercive)` and Remark 1.21(3). |
| `(hcoer : ∀ M, ∃ R, ∀ x p, R ≤ ‖p‖ → M ≤ H x p)` (existence) | source | Uniform coercivity from `(con:H-coercive)`. |
| `{g : EuclideanSpace ℝ (Fin d) → ℝ}`, `(hg : ∃ M, ∀ x, abs (g x) ≤ M)` (unique) | source | Bounded initial datum $g$ (ensuring Lipschitz solutions are bounded on every slab $[0, T] \times \mathbb{R}^d$). |
| `{u₀ : EuclideanSpace ℝ (Fin d) → ℝ}`, `(hu₀ : ContDiff ℝ 1 u₀)`, `(hu₀_bdd)`, `(hDu₀)` (existence) | source | $u_0 \in C^1(\mathbb{R}^d)$ with $\|u_0\|_{C^1} < \infty$ from `(con:u-0-Perron)`. |
| `{u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` (comparison, unique) | source | Sub-/supersolution pair or two solutions. |
| `(hu_bdd)`, `(hu_uc)`, `(hv_bdd)`, `(hv_uc)` (comparison) | standing | Standing BUC class on $[0, T] \times \mathbb{R}^d$ for Cauchy comparison. |
| `(hu_lip)`, `(hv_lip)` (comparison, unique) | source | Lipschitz regularity of the competitors (Remark 1.37 / Remark 1.21 item 3). |
| `(hu_sub)`, `(hv_sup)` / `(hu_sol)`, `(hv_sol)` | source | Viscosity sub-/supersolution or solution hypotheses on $(0, T) \times \mathbb{R}^d$. |
| `(hinit)` / `(hu_init)`, `(hv_init)` | source | Initial ordering $u(0, \cdot) \le v(0, \cdot)$ or initial condition $u(0, \cdot) = v(0, \cdot) = g$. |

## Statement, constants, and fidelity check

- **Note vs. Lean/Challenge:** All three declarations in `Challenges/PDEBase/HamiltonJacobi/CauchyExistenceNoStructure.lean` match the note's Statement and Fidelity sections verbatim.
- **Constants and witnesses:** In `cauchy_existence_uniqueness_no_structure`, `U`, `L ≥ 0`, and `K ≥ 0` depend only on `(d, H, u₀)` and are uniform over all `t, s ≥ 0` and `x, y ∈ ℝ^d`. Uniqueness holds against every jointly Lipschitz viscosity solution `V` with `V(0, ·) = u₀` (matching Remark 1.37; Fidelity transparently discusses the uniqueness class relative to Theorem 1.38).
- **Vacuity and junk values:** Satisfiable by $H(x, p) = \|p\|$, $u_0 = 0$, $U = 0$ (and $u = v = 0$ for comparison/uniqueness). `fderiv ℝ u₀ x` is genuine because `hu₀ : ContDiff ℝ 1 u₀`.
- **Coherence warnings:** `mfg.py coherence` now reports `coherence: 1082 notes, 0 problems` (the missing wikilinks to `Viscosity-Solution`, `Viscosity-Subsolution`, and `Viscosity-Supersolution` noted earlier are now resolved; there are no argumentless `Prop`s or mathematical fidelity warnings in the closure).

## Verdict

Theorem verdict: **PASS**. All three theorems faithfully formalize Tran (2021), Remark 1.37 and Theorem 1.38 without the Lipschitz structure condition, with no excess hypotheses.
