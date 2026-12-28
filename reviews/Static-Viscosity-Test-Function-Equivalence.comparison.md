# Audit comparison: `Static-Viscosity-Test-Function-Equivalence`

Verdict: PASS
Rechecked on 7 December 2026; the statement is unchanged.
Rechecked on 10 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Definition 1.9 (`chapter1-HJ.tex`, lines 462–486), Theorem 1.8 (lines 403–407), and Exercises 1.2–1.3 (lines 377–387):

Let $\Omega \subset \mathbb{R}^n$ be an open set, $F : \Omega \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ (continuous in Tran's standing setting, though only needed for smooth test functions), and $u \in C(\Omega)$. Then the Fréchet-differential definition of viscosity subsolution / supersolution / solution on $\Omega$ is equivalent to testing against:
1. $C^1(\Omega)$ test functions with local maxima / minima;
2. globally $C^1(\mathbb{R}^n)$ test functions with local maxima / minima;
3. globally $C^1(\mathbb{R}^n)$ test functions with strict local maxima / minima;
4. globally $C^\infty(\mathbb{R}^n)$ test functions with local maxima / minima (for continuous $F$);
5. $C^\infty(\Omega)$ test functions with local maxima / minima (for continuous $F$).

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticViscosityTest` declares all fifteen equivalences matching the note verbatim. Omitting continuity of $F$ in Classes 1–3 strictly generalizes Tran's standing setting.
- **Constants and witnesses:** None (pure logical equivalences).
- **Vacuity and junk values:** Satisfiable by $\Omega = B(0, 1)$, $F(x, r, p) = \|p\|^2 - 1$, $u(x) = -\|x\|$. `gradient φ x₀` is always genuine because $\varphi$ is $C^1$ or $C^\infty$ globally or on the open set $\Omega \ni x_0$. No integrals, suprema, infima, or divisions appear.
- **Mechanical warnings:** None reported for `Static-Viscosity-Test-Function-Equivalence`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Definition 1.9 / Theorem 1.8. |
| `{Ω : Set (EuclideanSpace ℝ (Fin n))}` | source | Domain $\Omega \subseteq \mathbb{R}^n$ of the static PDE. |
| `(hΩ : IsOpen Ω)` | source | Stated "$\Omega \subset \mathbb{R}^n$ is a given open set" in Tran Definition 1.9 (line 472) / Theorem 1.8 (line 404). |
| `{F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Equation operator $F(x, r, p)$ in Tran Definition 1.9. |
| `(hF : ContinuousOn ... (Ω ×ˢ Set.univ ×ˢ Set.univ))` (in Class 4, `contDiff_infty` and `contDiffOn_infty`) | source | Continuity of $F$ on $\Omega \times \mathbb{R} \times \mathbb{R}^n$ from Tran Definition 1.9 (line 473); dropped in Classes 1–3. |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Candidate function $u$ (totalized on $\mathbb{R}^n$). |
| `(hu : ContinuousOn u Ω)` | source | Stated "$u \in C(\Omega)$" in Tran Definition 1.9 (line 477) and Theorem 1.8 (line 404). |
