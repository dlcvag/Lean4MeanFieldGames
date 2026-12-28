# Audit comparison: `Front-Propagation-Cone-Bound`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Lemma 1.41 (`lem: finite speed 2`, `chapter1-HJ.tex`, lines 2006–2013):

Let $C > 0$ (from the standing `\eqref{con:H-Lip}` of Section 1.10) and $R > 0$. Let $w$ be a viscosity subsolution of the front-propagation equation
$$
w_t - C |Dw| = 0 \qquad \text{in } \mathbb{R}^n \times (0, \infty)
$$
(in Tran's standing $\mathrm{BUC}$ comparison-principle class). Assume $w(x, 0) \le 0$ for all $x \in B(0, R)$. Then
$$
w(x, t) \le 0 \qquad \text{for all } x \in B(0, R - Ct) \text{ and } t \le \frac{R}{C}.
$$

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.FiniteSpeedLemmas` declares `viscositySubsolution_nonpos_in_cone` with the exact signature in the note. Restricting `hw_sub` to `Set.Ioo 0 (R / C)` and `hw_bdd`, `hw_uc` to `Set.Icc 0 (R / C) ×ˢ Set.univ` is weaker (better) than requiring them on all of $(0, \infty)$.
- **Constants and witnesses:** No existential witnesses in the conclusion; the cone speed `C` and initial radius `R` match Tran Lemma 1.41 directly.
- **Vacuity and junk values:** Satisfiable by $w \equiv 0$ or $w(t, x) = -t$ for any $C, R > 0$. The division `R / C` is guarded by `hC : 0 < C`. No unguarded derivatives, integrals, suprema, or infima appear.
- **Mechanical warnings:** None reported for `Front-Propagation-Cone-Bound`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Lemma 1.41. |
| `{C : ℝ}` | source | Propagation speed $C$ in $w_t - C \text{abs}(Dw) = 0$. |
| `{R : ℝ}` | source | Initial ball radius $R$ in Tran Lemma 1.41. |
| `(hC : 0 < C)` | source | Standing $C > 0$ from Section 1.10 (line 1942); guards division `R / C`. |
| `(hR : 0 < R)` | source | Stated $R > 0$ in Tran Lemma 1.41 (line 2008). |
| `{w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | source | Subsolution $w$ in Tran Lemma 1.41. |
| `(hw_bdd : Bornology.IsBounded (w '' (Set.Icc 0 (R / C) ×ˢ Set.univ)))` | standing | Boundedness of $w$ on $[0, R/C] \times \mathbb{R}^d$ (Tran's standing $\mathrm{BUC}$ class for the comparison principle). |
| `(hw_uc : UniformContinuousOn w (Set.Icc 0 (R / C) ×ˢ Set.univ))` | standing | Uniform continuity of $w$ on $[0, R/C] \times \mathbb{R}^d$ (Tran's standing $\mathrm{BUC}$ class for the comparison principle). |
| `(hw_sub : IsViscositySubsolution (Set.Ioo 0 (R / C)) (fun _ _ p => -C * ‖p‖) w)` | source | $w$ is a viscosity subsolution of $w_t - C \text{abs}(Dw) = 0$ (restricted to $(0, R/C)$). |
| `(hinit : ∀ x ∈ Metric.ball 0 R, w (0, x) ≤ 0)` | source | Initial condition $w(x, 0) \le 0$ for all $x \in B(0, R)$ (line 2008). |
