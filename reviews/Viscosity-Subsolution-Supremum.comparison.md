# Audit comparison: `Viscosity-Subsolution-Supremum`

Rechecked on 4 December 2026; the statement is unchanged.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Lemma 1.29 (`inf of subsolution is subsolution`, `chapter1-HJ.tex`, lines 1458–1467; time-dependent counterpart invoked in Theorem 1.34 at line 1732):

Let $I \subseteq \mathbb{R}$ be open and $H(t, x, p)$ be continuous on $I \times \mathbb{R}^d \times (\mathbb{R}^d)^*$. Let $\{f_i\}_{i \in \iota}$ ($\iota$ nonempty; or a nonempty set $\mathcal{F}$) be a family of continuous viscosity subsolutions of $\partial_t u + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$. Assume that the pointwise supremum $u(z) = \sup_i f_i(z)$ (resp. $\sup \{v(z) : v \in \mathcal{F}\}$) is finite (pointwise bounded above) and continuous on $I \times \mathbb{R}^d$. Then $u$ is a viscosity subsolution of $\partial_t u + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$.

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscositySupremum` declares both `isViscositySubsolution_iSup` and `isViscositySubsolution_sSup` with the exact signatures in the note. All hypotheses match Tran Lemma 1.29 (adapted to the time-dependent PDE $\partial_t u + H(t, x, D_x u) = 0$ on $I \times \mathbb{R}^d$).
- **Constants and witnesses:** None in the conclusions.
- **Vacuity and junk values:** Satisfiable by $H = 0$, $\iota = \mathbb{N}$, $f_i \equiv -i$, with supremum $0$. `[Nonempty ι]` / `hF_ne` and `hbdd` ensure `⨆` / `sSup` is a genuine real supremum at every point of the open set $I \times \mathbb{R}^d$ (never Lean's junk value `0`). Inside `IsViscositySubsolution`, `fderiv` is evaluated only on globally `C¹` test functions. No integrals or divisions appear.
- **Mechanical warnings:** None reported for `Viscosity-Subsolution-Supremum`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Lemma 1.29 / Theorem 1.34. |
| `{ι : Type*}` (in `iSup`) | source | Index set $I$ of the family $\{u_i\}_{i \in I}$ in Tran Lemma 1.29. |
| `[Nonempty ι]` (in `iSup`) / `(hF_ne : F.Nonempty)` (in `sSup`) | standing | Nonemptiness of the index set / family (standing in Tran Lemma 1.29; ensures `⨆` / `sSup` is genuine). |
| `{I : Set ℝ}` | source | Open time domain $I \subseteq \mathbb{R}$ (generalizing $(0, \infty)$ in Theorem 1.34). |
| `(hI : IsOpen I)` | source | Openness of $I$ (matching $(0, \infty)$ in Theorem 1.34). |
| `{H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}` | source | Time-dependent Hamiltonian $H(t, x, p)$ (dual-gradient convention of `Viscosity.lean`). |
| `(hH_cont : ContinuousOn ... (I ×ˢ Set.univ ×ˢ Set.univ))` | source | Continuity of $H$ (counterpart of $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ in line 1459). |
| `{f : ι → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` (in `iSup`) / `{F : Set (...)}` (in `sSup`) | source | Family (or set) of viscosity subsolutions (line 1460). |
| `(hf_cont : ∀ i, ContinuousOn (f i) (I ×ˢ Set.univ))` (resp. `hF_cont`) | source | Continuity of each member on $I \times \mathbb{R}^d$ (line 1460). |
| `(hf_sub : ∀ i, IsViscositySubsolution I H (f i))` (resp. `hF_sub`) | source | Each member is a viscosity subsolution on $I \times \mathbb{R}^d$ (line 1460). |
| `(hbdd : ∀ z ∈ I ×ˢ Set.univ, BddAbove ...)` | source | Pointwise finiteness of the supremum on $I \times \mathbb{R}^d$ (line 1465: "Assume that $u$ is finite"). |
| `(_hu_cont : ContinuousOn ... (I ×ˢ Set.univ))` (resp. `hu_cont`) | source | Continuity of the supremum on $I \times \mathbb{R}^d$ (line 1465: "and continuous"). |
