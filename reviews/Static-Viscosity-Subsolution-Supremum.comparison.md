# Audit comparison: `Static-Viscosity-Subsolution-Supremum`

Verdict: PASS
Rechecked on 9 December 2026: the Lean statements are unchanged; the note's Statement and Fidelity sections were updated to state the viscosity condition using superdifferentials relative to $\Omega$ ($D^+_\Omega$, ruling R13 of 4 December 2026) and to record row 32 of `paper_registry/misprints/Tran2021.md`. Every row of the binder table and every verdict still holds.
Rechecked on 7 December 2026; the statement is unchanged.

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Lemma 1.29 (`inf of subsolution is subsolution`, `chapter1-HJ.tex`, lines 1456–1467):

1. Remark (line 1456): If $u_1, u_2$ are viscosity subsolutions of $u + H(x, Du) = 0$ on $\mathbb{R}^n$, then so is $\max\{u_1, u_2\}$.
2. Lemma 1.29 (lines 1458–1467): Assume $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$. Let $\{u_i\}_{i \in I}$ ($I$ nonempty) be a family of continuous viscosity subsolutions of $u + H(x, Du) = 0$ on $\mathbb{R}^n$. Let $u(x) = \sup_{i \in I} u_i(x)$ for all $x \in \mathbb{R}^n$, and assume $u$ is finite (pointwise bounded above) and continuous. Then $u$ is also a viscosity subsolution of $u + H(x, Du) = 0$.
3. Generalization: The same proof holds for a general continuous $F(x, r, p)$ on any open $\Omega \subseteq \mathbb{R}^n$ (and for `max` on any $\Omega$ and any $F$ without continuity).

## Fidelity, constants, and sanity checks

- **Note vs. Lean/challenge:** `Challenges.PDEBase.HamiltonJacobi.StaticSupremum` declares all five theorems (`isStaticViscositySubsolution_max`, `isStaticViscositySubsolution_iSup`, `isStaticViscositySubsolution_sSup`, `isStaticViscositySubsolution_add_max`, `isStaticViscositySubsolution_add_iSup`) with the exact signatures in the note. Parts 4 and 5 match Tran's line 1456 and Lemma 1.29 verbatim, while parts 1–3 generalize them to arbitrary open $\Omega$ and continuous $F(x, r, p)$ (and arbitrary $\Omega, F$ for `max`).
- **Constants and witnesses:** None in the conclusions.
- **Vacuity and junk values:** Satisfiable by $F(x, r, p) = r + \|p\|^2$, $f_i \equiv -i$ ($i \in \mathbb{N}$), with supremum $0$. In `iSup`, `sSup`, and `add_iSup`, `[Nonempty ι]` / `hℱ_ne` together with `hbdd` guarantee that `⨆ i, f i x` and `sSup ((fun v => v x) '' ℱ)` are genuine real suprema at every $x \in \Omega$ (never Lean's junk value `0`). Since $\Omega$ is open, `frechetSuperdiff` at $x \in \Omega$ depends only on values inside $\Omega$. No unguarded derivatives, integrals, or divisions appear.
- **Mechanical warnings:** None reported for `Static-Viscosity-Subsolution-Supremum`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Lemma 1.29. |
| `{ι : Type*}` (in `iSup`, `add_iSup`) | source | Index set $I$ of the family $\{u_i\}_{i \in I}$ in Tran Lemma 1.29. |
| `[Nonempty ι]` (in `iSup`, `add_iSup`) / `(hℱ_ne : ℱ.Nonempty)` (in `sSup`) | standing | Nonemptiness of the index set $I$ / family $\mathcal{F}$ (standing in Tran Lemma 1.29; ensures `⨆` / `sSup` is genuine). |
| `{Ω : Set (EuclideanSpace ℝ (Fin n))}` (in 1, 2, 3) | source | Domain $\Omega \subseteq \mathbb{R}^n$ (generalizing $\mathbb{R}^n$ in Tran Lemma 1.29). |
| `(hΩ : IsOpen Ω)` (in 2, 3) | standing | Openness of $\Omega$ (standing for PDE domains in Tran Definition 1.9). |
| `{F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}` (in 1, 2, 3) | source | General static PDE operator $F(x, r, p)$ (generalizing $r + H(x, p)$). |
| `(hF_cont : ContinuousOn ... (Ω ×ˢ Set.univ ×ˢ Set.univ))` (in 2, 3) | source | Continuity of $F$ on $\Omega \times \mathbb{R} \times \mathbb{R}^n$ (generalizing $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ in line 1459). |
| `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` (in 4, 5) | source | Static Hamiltonian $H(x, p)$ in Tran Lemma 1.29. |
| `(hH_cont : Continuous (Function.uncurry H))` (in 5) | source | Stated $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ in Tran Lemma 1.29 (line 1459). |
| `{u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}` (in 1, 4) | source | Two subsolutions $u_1, u_2$ in Tran line 1456. |
| `(hu₁, hu₂ : IsStaticViscositySubsolution ...)` (in 1, 4) | source | Subsolution hypotheses for $u_1, u_2$ (line 1456). |
| `{f : ι → EuclideanSpace ℝ (Fin n) → ℝ}` (in 2, 5) / `{ℱ : Set (...)}` (in 3) | source | Family $\{u_i\}_{i \in I}$ (or set $\mathcal{F}$) of subsolutions (line 1460). |
| `(hf_cont : ∀ i, ContinuousOn (f i) Ω)` (in 2) / `(hℱ_cont)` (in 3) / `(hf_cont : ∀ i, Continuous (f i))` (in 5) | source | Continuity of each member of the family (line 1460: "family of (continuous) subsolutions"). |
| `(hf_sub : ∀ i, IsStaticViscositySubsolution ...)` (in 2, 5) / `(hℱ_sub)` (in 3) | source | Each member is a viscosity subsolution (line 1460). |
| `(hbdd : ∀ x ∈ Ω, BddAbove ...)` (in 2, 3) / `(hbdd : ∀ x, BddAbove ...)` (in 5) | source | Finiteness of $u(x) = \sup_i u_i(x)$ (line 1465: "Assume that $u$ is finite"). |
| `(hu_cont : ContinuousOn (fun x => ...) Ω)` (in 2, 3) / `(hu_cont : Continuous ...)` (in 5) | source | Continuity of the supremum $u$ (line 1465: "and continuous"). |
