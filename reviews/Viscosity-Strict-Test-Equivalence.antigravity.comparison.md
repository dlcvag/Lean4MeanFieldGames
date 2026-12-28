# Audit comparison: `Viscosity-Strict-Test-Equivalence`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `literature/books/Tran2021/chapter1-HJ.tex`, Definition 1.5 and Remark 1.6 (lines 316–344), and Exercise 1.3 (line 383).
- **What the source states:**
  - In Tran Definition 1.5, $u$ is a viscosity subsolution (resp. supersolution) of $u_t + H(Du) = 0$ on $\mathbb{R}^n \times (0, T)$ if for every $\varphi \in C^1(\mathbb{R}^n \times (0, T))$ with $u(x_0, t_0) = \varphi(x_0, t_0)$ such that $u - \varphi$ has a strict max (resp. strict min) at $(x_0, t_0) \in \mathbb{R}^n \times (0, T)$, $\varphi_t(x_0, t_0) + H(D\varphi(x_0, t_0)) \le 0$ (resp. $\ge 0$). (Source prints $Du$ for $D\varphi$, misprint 1 in `paper_registry/misprints/Tran2021.md`.)
  - Exercise 1.3 and Remark 1.6 state that requiring a strict local max/min with $u(x_0, t_0) = \varphi(x_0, t_0)$ is equivalent to requiring a non-strict local max/min without normalization.

## Binder table

Target declarations in `Challenges.PDEBase.HamiltonJacobi.ViscosityStrictTest`:
`isViscositySubsolution_iff_strictLocalMax`, `isViscositySupersolution_iff_strictLocalMin`, and `isViscositySolution_iff_strictLocal`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (all three) | source | Spatial dimension $n$ of $\mathbb{R}^n$ (extended to include $d = 0$ per `plan.md` section 14). |
| `{I : Set ℝ}` (all three) | ruled | Open time domain $I \subseteq \mathbb{R}$ generalizing $(0, T)$ and $(0, \infty)$ (`plan.md` section 14 and `PDEBase.Spec.HamiltonJacobi.Viscosity`). |
| `(hI : IsOpen I)` (all three) | source | Openness of the time domain $I$: genuinely needed because `IsViscositySubsolution` tests `IsLocalMaxOn … (I ×ˢ univ)` while the RHS tests ambient punctured neighborhoods `𝓝[≠] (t₀, x₀)`, which coincide on `I ×ˢ univ` when `I` is open. |
| `{H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` (all three) | ruled | Time- and space-dependent Hamiltonian $H(t, x, p)$ generalizing Tran's autonomous $H(p)$ / $H(x, p)$ (`plan.md` section 14; the proof uses only that adding a quadratic centered at `(t₀, x₀)` leaves `fderiv` at `(t₀, x₀)` unchanged, which holds for arbitrary $H$). |
| `{u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` (all three) | source | Function $u$ being tested. |

## Statement, constants, and fidelity check

- **Note vs. Lean/Challenge:** All three declarations in `Challenges/PDEBase/HamiltonJacobi/ViscosityStrictTest.lean` match the note's Statement and Fidelity sections verbatim.
- **No constants or witnesses:** Pure logical equivalences (`↔`) with no existential constants.
- **Vacuity and junk values:** Holds for every $H$ and $u$ on any open $I \subseteq \mathbb{R}$. All test functions satisfy `ContDiff ℝ 1 φ`, so `fderiv ℝ φ (t₀, x₀)` is a genuine derivative.
- **Fidelity section:** Accurately documents the misprint `TRAN-DEF-TEST-GRADIENT`, global $C^1$ vs. $C^1(I \times \mathbb{R}^d)$, local vs. global strict extrema, and the separation of BUC and initial conditions from the interior viscosity predicate.
- **Coherence warnings:** None reported for `Viscosity-Strict-Test-Equivalence`.

## Verdict

Theorem verdict: **PASS**. All three equivalences faithfully bridge the library's non-strict viscosity definitions and Tran's strict-touching form with no excess hypotheses.
