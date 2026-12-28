# Fidelity audit of `Zero-Boundary-Integration-By-Parts`

## Premises from the source

- This note is a `project-lemma` (motivated by Evans Appendix C.2 Theorem 2 and Gilbarg–Trudinger Chapter 8):
  - Let $E$ be a finite-dimensional real inner-product space with an additive Haar measure $\mu$, $\Omega \subseteq E$ open (no boundary regularity assumed), $e \in E$, and $g : E \to \mathbb{R}$ Lipschitz and bounded.
  - Item 1: For $v \in W_0^{1,1}(\Omega)$, $\int_\Omega v \, \partial_e g \, d\mu = -\int_\Omega \langle \nabla v, e \rangle g \, d\mu$.
  - Item 2: The same holds if $\Omega$ is bounded and $v \in W^{1,1}(\Omega)$ agrees a.e. on $\Omega$ with a function $f$ continuous on $\overline{\Omega}$ and vanishing on $\partial\Omega$.
  - Item 3: For $u \in W^{2,2}(\Omega)$ whose first-order part lies in $W_0^{1,2}(\Omega)$, $\int_\Omega |\nabla u|^2 \, d\mu = -\int_\Omega u \, \Delta u \, d\mu$, where $\Delta u$ is the trace of the weak Hessian.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` with `[MeasurableSpace E]`, `[NormedAddCommGroup E]`, `[InnerProductSpace ℝ E]`, `[FiniteDimensional ℝ E]`, `[BorelSpace E]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, "owner ruling on the setting of the TauCeti Sobolev spaces"): permits any finite-dimensional real inner-product space `E`. |
| `{mu : Measure E}`, `[mu.IsAddHaarMeasure]` | `ruled` | `docs/SPEC_CHANGES.md` (25 November 2026, same owner ruling): permits any additive Haar measure `mu`. |
| `{Omega : Opens E}` | `source` | Arbitrary open set $\Omega \subseteq E$. |
| `{v : W1p mu Omega 1}`, `(hv : v ∈ w1p0Submodule mu Omega 1)` in item 1 | `source` | $v \in W_0^{1,1}(\Omega)$. |
| `(hb : Bornology.IsBounded (Omega : Set E))`, `{v : W1p mu Omega 1}`, `{f : E → ℝ}`, `(hf : ContinuousOn f (closure Omega))`, `(hf0 : ∀ x ∈ frontier Omega, f x = 0)`, `(hvf : value v =ᵐ[mu.restrict Omega] f)` in item 2 | `source` | Bounded $\Omega$ and $v \in W^{1,1}(\Omega)$ agreeing a.e. with $f \in C(\overline{\Omega})$ vanishing on $\partial\Omega$. |
| `{g : E → ℝ}`, `{K : NNReal}`, `(hg : LipschitzWith K g)`, `{M : ℝ}`, `(hgM : ∀ x, abs (g x) ≤ M)`, `(e : E)` in items 1–2 | `source` | Bounded Lipschitz function $g$ and direction $e \in E$. |
| `(u : Wkp mu Omega 2 2)`, `(hu : TauCeti.Wkp.firstOrder 1 u ∈ w1p0Submodule mu Omega 2)` in item 3 | `source` | $u \in W^{2,2}(\Omega) \cap W_0^{1,2}(\Omega)$. |

## Theorem verdicts (constants and witnesses)

No existential constants; all three conclusions are integral identities.

## Source vs. note vs. Lean

- Source against note: Project lemma; the Fidelity section accurately explains the relation to Evans Appendix C.2 and Gilbarg–Trudinger Chapter 8, notes the `lineDeriv` null-set convention, and cites the 25 November 2026 owner ruling.
- Note against Lean: All three declarations (`integral_value_mul_lineDeriv_eq_neg_of_mem_w1p0Submodule`, `integral_value_mul_lineDeriv_eq_neg_of_continuousOn_closure`, `integral_norm_gradient_sq_eq_neg_integral_value_mul_laplacian`) match the note's Statement and `Challenges.AnalysisBase.Sobolev.ZeroBoundaryParts` verbatim.
- Vacuity / junk values: Non-vacuous ($v = 0, g = 0$; $u = 0$). No junk integrals: in items 1–2, $v, \nabla v \in L^1(\Omega)$ and $g, \partial_e g \in L^\infty(\Omega)$ (with $\partial_e g$ existing a.e. by Rademacher's theorem), so both integrands are genuinely in $L^1(\Omega)$; in item 3, $u, \nabla u, \Delta u \in L^2(\Omega)$, so both integrands are genuinely in $L^1(\Omega)$.

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure and no missing links for `Zero-Boundary-Integration-By-Parts`. (It prints a task-lease warning `SOBOLEV-ZERO-BOUNDARY-PARTS is lease lapsed`, unrelated to statement fidelity.)

Verdict: PASS
