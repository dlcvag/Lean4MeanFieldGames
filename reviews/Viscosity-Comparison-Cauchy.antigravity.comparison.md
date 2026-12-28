# Audit comparison: `Viscosity-Comparison-Cauchy`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Sources:**
  - Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`, Theorem 1.23 (`Comparison principle for Cauchy equation`, lines 1088–1093).
  - Lawrence C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §10.2, Theorem 1 (pp. 587–590).
- **Premises in source:**
  - Spatial dimension $n$ (here $d \in \mathbb{N}$), time horizon $T > 0$, Lipschitz constant $C > 0$ (here $C \ge 0$).
  - Time-independent Hamiltonian $H(x, p)$ satisfying `(con:H-Lip)`: $|H(x, p) - H(y, p)| \le C(1 + |p|)|x - y|$ and $|H(x, p) - H(x, q)| \le C|p - q|$.
  - Two functions $u, v \in \mathrm{BUC}(\mathbb{R}^n \times [0, T])$, where $u$ is a viscosity subsolution and $v$ is a viscosity supersolution of $w_t + H(x, Dw) = 0$ on $\mathbb{R}^n \times (0, T)$, with $u(x, 0) \le v(x, 0)$ for all $x \in \mathbb{R}^n$.
- **Conclusion in source:** $u(x, t) \le v(x, t)$ for all $(x, t) \in \mathbb{R}^n \times [0, T]$.

## Binder table

Target declaration: `PDEBase.HamiltonJacobi.viscosity_comparison` in `Challenges.PDEBase.HamiltonJacobi.ViscosityUniqueness`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Theorem 1.23 (extended to include $d = 0$ per `plan.md` section 14). |
| `{T : ℝ}`, `(hT : 0 < T)` | source | Positive time horizon $T > 0$ in Tran Theorem 1.23 and Evans §10.2 Theorem 1. |
| `{C : ℝ}`, `(hC : 0 ≤ C)` | source | Lipschitz constant $C$ in Tran `(con:H-Lip)` (relaxed from $C > 0$ to $C \ge 0$ to allow constant Hamiltonians). |
| `{H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}` | source | Time-independent Hamiltonian $H(x, p)$ (written momentum-first $H_0(p, x)$). |
| `(hHp : ∀ p q x, abs (H₀ p x - H₀ q x) ≤ C * ‖p - q‖)` | source | Momentum Lipschitz condition in Tran `(con:H-Lip)` and Evans §10.2 (3). |
| `(hHx : ∀ p x y, abs (H₀ p x - H₀ p y) ≤ C * ‖x - y‖ * (1 + ‖p‖))` | source | Spatial Lipschitz condition in Tran `(con:H-Lip)` and Evans §10.2 (3). |
| `{u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Subsolution $u$ and supersolution $v$ on $[0, T] \times \mathbb{R}^d$. |
| `(hu_bdd : Bornology.IsBounded (u '' (Icc 0 T ×ˢ univ)))` | source | Boundedness of $u$ on $[0, T] \times \mathbb{R}^d$ ($u \in \mathrm{BUC}$). |
| `(hu_uc : UniformContinuousOn u (Icc 0 T ×ˢ univ))` | source | Uniform continuity of $u$ on $[0, T] \times \mathbb{R}^d$ ($u \in \mathrm{BUC}$). |
| `(hv_bdd : Bornology.IsBounded (v '' (Icc 0 T ×ˢ univ)))` | source | Boundedness of $v$ on $[0, T] \times \mathbb{R}^d$ ($v \in \mathrm{BUC}$). |
| `(hv_uc : UniformContinuousOn v (Icc 0 T ×ˢ univ))` | source | Uniform continuity of $v$ on $[0, T] \times \mathbb{R}^d$ ($v \in \mathrm{BUC}$). |
| `(hu_sub : IsViscositySubsolution (Ioo 0 T) (fun _ x p => H₀ p x) u)` | source | $u$ is a viscosity subsolution of $\partial_t u + H_0(D_x u, x) = 0$ on $(0, T) \times \mathbb{R}^d$. |
| `(hv_sup : IsViscositySupersolution (Ioo 0 T) (fun _ x p => H₀ p x) v)` | source | $v$ is a viscosity supersolution of $\partial_t v + H_0(D_x v, x) = 0$ on $(0, T) \times \mathbb{R}^d$. |
| `(hinit : ∀ x, u (0, x) ≤ v (0, x))` | source | Initial comparison $u(0, x) \le v(0, x)$ for all $x \in \mathbb{R}^d$ (direct and slightly more general than $u(0, \cdot) \le u_0 \le v(0, \cdot)$). |

## Statement, constants, and fidelity check

- **Note vs. Lean/Challenge:** `PDEBase.HamiltonJacobi.viscosity_comparison` in `Challenges/PDEBase/HamiltonJacobi/ViscosityUniqueness.lean` matches the note's generated signature verbatim.
- **No constants or witnesses:** Pure universal comparison inequality `∀ p ∈ Icc 0 T ×ˢ univ, u p ≤ v p`.
- **Vacuity and junk values:** Satisfiable by $H_0 = 0$, $C = 0$, $u = v = 0$, or $H_0(p, x) = \|p\|$, $C = 1$, $u = v = 0$. No unguarded derivatives, integrals, or divisions appear.
- **Coherence warnings:** None reported for `Viscosity-Comparison-Cauchy`.

## Verdict

Theorem verdict: **PASS**. The statement faithfully formalizes the comparison principle for bounded uniformly continuous viscosity solutions of the Cauchy problem (Tran Theorem 1.23, Evans §10.2 Theorem 1) with no excess hypotheses.
