# Audit comparison: `Viscosity-Terminal-Time-Extrema`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Sources:**
  - Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`, Lemma 1.22 (`Extrema at terminal time t=T`, lines 1050–1056).
  - Lawrence C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §10.2, Lemma ("Extrema at a terminal time", pp. 586–587).
- **Premises in source:**
  - Spatial dimension $n$ (here $d \in \mathbb{N}$), positive time horizon $T > 0$, continuous Hamiltonian $H(x, p)$ (standing assumption in Tran §1.3 and Evans §10.2).
  - Continuous viscosity subsolution (resp. supersolution) $u$ of $u_t + H(x, Du) = 0$ on $(0, T) \times \mathbb{R}^n$.
  - Test function $\varphi \in C^1$ and point $(t_0, x_0) \in (0, T] \times \mathbb{R}^n$ where $u - \varphi$ has a local maximum (resp. minimum) relative to $(0, T] \times \mathbb{R}^n$ (Tran states strict global max over $(0, T] \times \mathbb{R}^n$; local non-strict max is stronger).
- **Conclusion in source:** $\varphi_t(t_0, x_0) + H(x_0, D\varphi(t_0, x_0)) \le 0$ (resp. $\ge 0$), including at $t_0 = T$.

## Binder table

Target declarations in `Challenges.PDEBase.HamiltonJacobi.ViscosityTerminal`:
`viscositySubsolution_terminal_max`, `viscositySupersolution_terminal_min`, and `viscositySolution_terminal_extrema`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (all three) | source | Spatial dimension $n$ of $\mathbb{R}^n$ (extended to include $d = 0$ per `plan.md` section 14). |
| `{T : ℝ}`, `(hT : 0 < T)` (all three) | source | Positive time horizon $T > 0$ in Tran Lemma 1.22 and Evans §10.2 Lemma. |
| `{H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}` (all three) | source | Autonomous Hamiltonian $H(x, p)$ (written momentum-first $H_0(p, x)$). |
| `(hH₀ : Continuous (Function.uncurry H₀))` (all three) | standing | Continuity of the Hamiltonian in Tran §1.3 and Evans §10.2 (used to pass to the limit $\varepsilon \to 0$). |
| `{u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` (all three) | source | Function $u$ on $(0, T] \times \mathbb{R}^d$. |
| `(hu : ContinuousOn u (Set.Ioc 0 T ×ˢ Set.univ))` (all three) | standing | Continuity of $u$ on $(0, T] \times \mathbb{R}^d$ (weaker than Tran/Evans's $\mathrm{BUC}([0, T] \times \mathbb{R}^d)$). |
| `(hsub)` / `(hsup)` / `(hsol)` | source | Viscosity subsolution / supersolution / solution of $\partial_t u + H_0(D_x u, x) = 0$ on $(0, T) \times \mathbb{R}^d$. |
| `{φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}`, `(hφ : ContDiff ℝ 1 φ)` | source | $C^1$ test function $\varphi$ (globally $C^1$, matching the library's viscosity definition). |
| `{t₀ : ℝ}`, `(ht₀ : t₀ ∈ Set.Ioc 0 T)`, `(x₀ : EuclideanSpace ℝ (Fin d))` | source | Point $(t_0, x_0) \in (0, T] \times \mathbb{R}^d$, including $t_0 = T$. |
| `(hmax)` / `(hmin)` (`IsLocalMaxOn` / `IsLocalMinOn` on `Ioc 0 T ×ˢ univ`) | source | Local extremum of $u - \varphi$ relative to $(0, T] \times \mathbb{R}^d$ (stronger than Tran's global strict extremum). |

## Statement, constants, and fidelity check

- **Note vs. Lean/Challenge:** All three declarations in `Challenges/PDEBase/HamiltonJacobi/ViscosityTerminal.lean` match the note's Statement and Fidelity sections verbatim.
- **No constants or witnesses:** Direct pointwise inequalities at $(t_0, x_0)$ with no existential constants.
- **Vacuity and junk values:** Satisfiable by $u = 0$, $H_0 = 0$, $\varphi = 0$. `fderiv ℝ φ (t₀, x₀)` is a genuine derivative because `hφ : ContDiff ℝ 1 φ`. No integral or division occurs in the statement.
- **Coherence warnings:** None reported for `Viscosity-Terminal-Time-Extrema`.

## Verdict

Theorem verdict: **PASS**. All three theorems faithfully formalize Tran Lemma 1.22 and Evans §10.2 Lemma on viscosity extrema at the terminal time $t = T$, with no excess hypotheses.
