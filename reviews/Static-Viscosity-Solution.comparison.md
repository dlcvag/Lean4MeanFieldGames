# Audit comparison: `Static-Viscosity-Solution`

Revised on 6 December 2026 after ruling R13 (4 December 2026, `pending_decisions.md`, `docs/SPEC_CHANGES.md`): `IsStaticViscositySubsolution` and `IsStaticViscositySupersolution` now use the relative differentials `frechetSuperdiffWithin Ω u x` and `frechetSubdiffWithin Ω u x` (on `𝓝[Ω] x`), so the predicate depends only on values of `u` on `Ω` and agrees with Tran's ambient differentials on open `Ω`.

Verdict: PASS

## Source reconstruction

From Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Definition 1.9 (`viscos_sup_sub`, `chapter1-HJ.tex`, lines 468–486):

Let $\Omega \subset \mathbb{R}^n$ be an open set, $F : \Omega \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ a continuous function, and $u \in C(\Omega)$. Then $u$ is a viscosity solution of $F(x, u(x), Du(x)) = 0$ in $\Omega$ if it is both a viscosity subsolution ($F(x, u(x), p) \le 0$ for every $x \in \Omega$ and $p \in D^+ u(x)$) and a viscosity supersolution ($F(x, u(x), p) \ge 0$ for every $x \in \Omega$ and $p \in D^- u(x)$).

## Definition verdicts

1. **Body:** PASS. `IsStaticViscositySolution Ω F u` is defined as `IsStaticViscositySubsolution Ω F u ∧ IsStaticViscositySupersolution Ω F u`, which unfolds to `(∀ x ∈ Ω, ∀ p ∈ frechetSuperdiffWithin Ω u x, F x (u x) p ≤ 0) ∧ (∀ x ∈ Ω, ∀ p ∈ frechetSubdiffWithin Ω u x, 0 ≤ F x (u x) p)`. For open `Ω`, `𝓝[Ω] x = 𝓝 x`, so this matches Tran Definition 1.9 verbatim; for non-open `Ω`, it depends only on `u` on `Ω` (ruling R13 of 4 December 2026) and the extension is disclosed in the note.
2. **Carrier or type:** PASS. `Ω : Set (EuclideanSpace ℝ (Fin n))`, `F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ`, `u : EuclideanSpace ℝ (Fin n) → ℝ` with `{n : ℕ}` represent $\Omega \subseteq \mathbb{R}^n$, $F(x, r, p)$, and $u(x)$ via total functions on $\mathbb{R}^n$.
3. **Representative-independence:** PASS. No quotients or equivalence-class representatives appear, and by using `𝓝[Ω] x` the predicate depends only on the values of `u` on `Ω`.
4. **Characterization vs. consistency:** PASS. Gives an exact if-and-only-if characterization of Tran's viscosity solution predicate on open $\Omega$ for continuous $u$; keeping openness of $\Omega$ and continuity of $u$ and $F$ outside the predicate follows ruling R13 (part 2) and is explicitly documented in the note.
5. **Arbitrary choice / junk values:** PASS. No `Classical.choose`, `sSup`, `sInf`, `fderiv`, integral, or division appears (`frechetSuperdiffWithin` and `frechetSubdiffWithin` are defined directly via `∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x, ...`).

## Fidelity and sanity checks

- **Note vs. Lean:** The note accurately matches the Lean definition, its parameters, the separation of continuity/openness hypotheses, and the concrete example ($u(y) = -\text{abs}(y)$ for $p^2 - 1 = 0$).
- **Mechanical warnings:** None reported for `Static-Viscosity-Solution`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Tran Definition 1.9. |
| `(Ω : Set (EuclideanSpace ℝ (Fin n)))` | source | Domain $\Omega \subseteq \mathbb{R}^n$ of the static PDE. |
| `(F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Equation operator $F(x, r, p)$ in $F(x, u(x), Du(x)) = 0$ (totalized on $\mathbb{R}^n$). |
| `(u : EuclideanSpace ℝ (Fin n) → ℝ)` | source | Candidate function $u$ (totalized on $\mathbb{R}^n$; continuity kept outside the predicate). |
