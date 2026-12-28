# Audit comparison: `Viscosity-Uniqueness-Cauchy`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Sources:**
  - Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`, Corollary 1.24 (lines 1216–1222), immediate corollary of Theorem 1.23 (Comparison principle).
  - Lawrence C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §10.2, Theorem 1 (p. 587).
- **Premises in source:**
  - Spatial dimension $n$ (here $d \in \mathbb{N}$), positive time horizon $T > 0$, Lipschitz constant $C \ge 0$.
  - Time-independent Hamiltonian $H(x, p)$ satisfying `(con:H-Lip)`: $|H(x, p) - H(y, p)| \le C(1 + |p|)|x - y|$ and $|H(x, p) - H(x, q)| \le C|p - q|$.
  - Initial datum $g : \mathbb{R}^d \to \mathbb{R}$, and two viscosity solutions $u, v \in \mathrm{BUC}(\mathbb{R}^d \times [0, T])$ of $w_t + H(x, Dw) = 0$ on $(0, T) \times \mathbb{R}^d$ with $u(0, \cdot) = v(0, \cdot) = g$.
- **Conclusion in source:** $u = v$ on $[0, T] \times \mathbb{R}^d$.

## Binder table

Target declaration: `PDEBase.HamiltonJacobi.viscositySolution_unique` in `Challenges.PDEBase.HamiltonJacobi.ViscosityUniqueness`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Corollary 1.24 (extended to include $d = 0$ per `plan.md` section 14). |
| `{T : ℝ}`, `(hT : 0 < T)` | source | Positive time horizon $T > 0$ in Evans §10.2 Theorem 1 and Tran Theorem 1.23. |
| `{C : ℝ}`, `(hC : 0 ≤ C)` | source | Lipschitz constant $C$ in Tran `(con:H-Lip)` (relaxed from $C > 0$ to $C \ge 0$). |
| `{H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$ (written momentum-first $H_0(p, x)$). |
| `(hHp : ∀ p q x, abs (H₀ p x - H₀ q x) ≤ C * ‖p - q‖)` | source | Momentum Lipschitz condition in Tran `(con:H-Lip)` and Evans §10.2 (3). |
| `(hHx : ∀ p x y, abs (H₀ p x - H₀ p y) ≤ C * ‖x - y‖ * (1 + ‖p‖))` | source | Spatial Lipschitz condition in Tran `(con:H-Lip)` and Evans §10.2 (3). |
| `{g : EuclideanSpace ℝ (Fin d) → ℝ}` | source | Common initial datum $g$. |
| `{u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Two viscosity solutions $u, v$ on $[0, T] \times \mathbb{R}^d$. |
| `(hu_bdd : Bornology.IsBounded (u '' (Icc 0 T ×ˢ univ)))` | source | Boundedness of $u$ on $[0, T] \times \mathbb{R}^d$ ($u \in \mathrm{BUC}$). |
| `(hu_uc : UniformContinuousOn u (Icc 0 T ×ˢ univ))` | source | Uniform continuity of $u$ on $[0, T] \times \mathbb{R}^d$ ($u \in \mathrm{BUC}$). |
| `(hv_bdd : Bornology.IsBounded (v '' (Icc 0 T ×ˢ univ)))` | source | Boundedness of $v$ on $[0, T] \times \mathbb{R}^d$ ($v \in \mathrm{BUC}$). |
| `(hv_uc : UniformContinuousOn v (Icc 0 T ×ˢ univ))` | source | Uniform continuity of $v$ on $[0, T] \times \mathbb{R}^d$ ($v \in \mathrm{BUC}$). |
| `(hu_sol : IsViscositySolution (Ioo 0 T) (fun _ x p => H₀ p x) u)` | source | $u$ is a viscosity solution on $(0, T) \times \mathbb{R}^d$. |
| `(hv_sol : IsViscositySolution (Ioo 0 T) (fun _ x p => H₀ p x) v)` | source | $v$ is a viscosity solution on $(0, T) \times \mathbb{R}^d$. |
| `(hu_init : ∀ x, u (0, x) = g x)` | source | Initial condition $u(0, x) = g(x)$. |
| `(hv_init : ∀ x, v (0, x) = g x)` | source | Initial condition $v(0, x) = g(x)$. |

## Statement, constants, and fidelity check

- **Note vs. Lean/Challenge:** `PDEBase.HamiltonJacobi.viscositySolution_unique` in `Challenges/PDEBase/HamiltonJacobi/ViscosityUniqueness.lean` matches the note's generated signature verbatim.
- **No constants or witnesses:** Pure pointwise equality `∀ p ∈ Icc 0 T ×ˢ univ, u p = v p`.
- **Vacuity and junk values:** Satisfiable by $H_0 = 0$, $C = 0$, $u = v = g = 0$. No unguarded derivatives, integrals, or divisions appear.
- **Coherence warnings:** None reported for `Viscosity-Uniqueness-Cauchy`.

## Verdict

Theorem verdict: **PASS**. The statement faithfully formalizes uniqueness of bounded uniformly continuous viscosity solutions of the Cauchy problem (Tran Corollary 1.24, Evans §10.2 Theorem 1) with no excess hypotheses.
