# Audit comparison: `Viscosity-Subsolution-Difference`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Lemma 1.40 (`lem: finite speed 1`, `chapter1-HJ.tex`, lines 1942–1947, 1963–1971):

Assume `\eqref{con:H-Lip}`: there is $C > 0$ (or $C \ge 0$) such that $|H(x, p) - H(y, p)| \le C(1 + |p|)|x - y|$ and $|H(x, p) - H(x, q)| \le C|p - q|$ for all $x, y, p, q \in \mathbb{R}^n$. Let $u, v$ be a (continuous, standing assumption) viscosity subsolution and viscosity supersolution of $u_t + H(x, Du) = 0$ on $I \times \mathbb{R}^n$ (in Tran: $I = (0, \infty)$; generalized here to any open $I \subseteq \mathbb{R}$). Then $w = u - v$ is a viscosity subsolution of $w_t - C|Dw| = 0$ on $I \times \mathbb{R}^n$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.FiniteSpeedLemmas` declares `viscositySubsolution_sub_of_sub_sup` with the exact signature in the note. Allowing arbitrary open $I \subseteq \mathbb{R}$ and $C \ge 0$, and assuming only `ContinuousOn` on $I \times \mathbb{R}^d$ (no boundedness or uniform continuity needed), strictly generalizes Tran Lemma 1.40.
- **Constants and witnesses:** No existential witnesses; the propagation speed `C` in `-C * ‖p‖` matches Tran Lemma 1.40 verbatim.
- **Vacuity and junk values:** Satisfiable by $H_0 = 0$, $u = v = 0$, any $C \ge 0$. Inside `IsViscositySubsolution`/`Supersolution`, `fderiv` is evaluated only on globally `C¹` test functions. No integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Viscosity-Subsolution-Difference`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Lemma 1.40. |
| `{I : Set ℝ}` | source | Time domain $I \subseteq \mathbb{R}$ (generalizing $(0, \infty)$ in line 1969). |
| `(hI : IsOpen I)` | source | Openness of $I$ (matching $(0, \infty)$ in line 1969). |
| `{C : ℝ}` | source | Lipschitz constant / propagation speed $C$ in `\eqref{con:H-Lip}`. |
| `(hC : 0 ≤ C)` | source | Nonnegativity of $C$ (weakened from $C > 0$ in line 1942). |
| `{H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}` | source | Autonomous Hamiltonian $H(x, p)$ (written $H_0(p, x)$ with dual-gradient convention of `Viscosity.lean`). |
| `(hHp : ∀ p q x, abs (H₀ p x - H₀ q x) ≤ C * ‖p - q‖)` | source | Second inequality of `\eqref{con:H-Lip}` (line 1946). |
| `(hHx : ∀ p x y, abs (H₀ p x - H₀ p y) ≤ C * ‖x - y‖ * (1 + ‖p‖))` | source | First inequality of `\eqref{con:H-Lip}` (line 1945). |
| `{u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Subsolution $u$ and supersolution $v$ in Tran Lemma 1.40. |
| `(hu_cont : ContinuousOn u (I ×ˢ Set.univ))` | standing | Continuity of $u$ on $I \times \mathbb{R}^d$ (standing in Tran's viscosity solution definition). |
| `(hv_cont : ContinuousOn v (I ×ˢ Set.univ))` | standing | Continuity of $v$ on $I \times \mathbb{R}^d$ (standing in Tran's viscosity solution definition). |
| `(hu_sub : IsViscositySubsolution I (fun _ x p => H₀ p x) u)` | source | $u$ is a viscosity subsolution of $u_t + H(x, Du) = 0$ on $I \times \mathbb{R}^d$ (line 1965). |
| `(hv_sup : IsViscositySupersolution I (fun _ x p => H₀ p x) v)` | source | $v$ is a viscosity supersolution of $v_t + H(x, Dv) = 0$ on $I \times \mathbb{R}^d$ (line 1965). |
