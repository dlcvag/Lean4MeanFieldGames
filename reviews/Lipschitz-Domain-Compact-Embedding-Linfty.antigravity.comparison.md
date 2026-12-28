# Fidelity audit of `Lipschitz-Domain-Compact-Embedding-Linfty`

## Premises from the source

- **Gilbarg and Trudinger (2001), Theorem 7.26(ii), p. 171**:
  - Standing assumptions: $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) is a bounded $C^{0,1}$ domain (note: boundedness is standing for Theorem 7.26; $C^{0,1}$ is defined in §6.2 p. 94 via local bi-Lipschitz boundary-flattening maps).
  - Hypotheses for $k = 1, m = 0$: $d < p < \infty$ (so $0 < 1 - d/p < 1$).
  - Conclusion: $W^{1,p}(\Omega)$ is compactly embedded in $C^{0,\beta}(\overline{\Omega})$ for every $0 \le \beta < 1 - d/p$ (in particular into $C^0(\overline{\Omega})$, hence into $L^\infty(\Omega)$).

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Ambient dimension $d = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$. |
| `{Ω : Opens (Ambient (n + 1))}` | `source` | Open set $\Omega \subseteq \mathbb{R}^{n+1}$. |
| `(hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))` | `standing` | Standing boundedness assumption for Rellich–Kondrachov / Theorem 7.26. |
| `(hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))` | `source` | Lipschitz-graph boundary condition; the note's Fidelity section explicitly records that this is narrower than Gilbarg–Trudinger's bi-Lipschitz $C^{0,1}$ class. |
| `{p : ℝ≥0∞}` | `source` | Sobolev exponent $p$, extended to include $p = \infty$ per `plan.md` section 14. |
| `[Fact (1 ≤ p)]` | `typing` | Typeclass required to form `W1p volume Ω p`; implied by `((n + 1 : ℕ) : ℝ≥0∞) < p`. |
| `(hp : ((n + 1 : ℕ) : ℝ≥0∞) < p)` | `ruled` | `plan.md` section 14 ("Endpoints"): matches Gilbarg–Trudinger's $d < p$ and includes $p = \infty$; see proof sketch below. |

## Proof sketch for the `plan.md` section 14 generalization ($p = \infty$)

Since $\Omega$ is bounded, $\operatorname{vol}(\Omega) < \infty$, so $W^{1,\infty}(\Omega) \hookrightarrow W^{1,r}(\Omega)$ continuously for any finite $r > n + 1$ (e.g., $r = n + 2$). Composing this continuous inclusion with the compact embedding $W^{1,r}(\Omega) \hookrightarrow L^\infty(\Omega)$ (from extension + Morrey into $C^{0, 1-(n+1)/r}(\overline{\Omega})$ + Arzelà–Ascoli into $C^0(\overline{\Omega}) \hookrightarrow L^\infty(\Omega)$) gives a compact bounded linear operator $W^{1,\infty}(\Omega) \to L^\infty(\Omega)$ agreeing a.e. with `value u`.

## Theorem verdicts (constants and witnesses)

- The existential witness `T : W1p volume Ω p →L[ℝ] Lp ℝ ⊤ (volume.restrict Ω)` depends only on `n, Ω, p` (independent of `u`) and is in fact unique since `(T u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict Ω] TauCeti.W1p.value u` fixes the $L^\infty$ equivalence class of `T u`.

## Source vs. note vs. Lean

- Source against note: The note's Statement describes the exact formalized theorem (compactness into $L^\infty(\Omega)$, locally Lipschitz-graph boundary, $n + 1 < p \le \infty$), and the Fidelity section transparently documents both the weaker target ($L^\infty$ vs. $C^{0,\beta}(\overline{\Omega})$), the narrower domain class (Lipschitz graph vs. bi-Lipschitz $C^{0,1}$), and the inclusion of $p = \infty$.
- Note against Lean: `exists_isCompactOperator_valueTop_of_hasLipschitzBoundary` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.LipschitzMorreyCompact` verbatim.
- Vacuity / junk values: Non-vacuous (e.g. unit ball in $\mathbb{R}^{n+1}$). No junk values.

## Mechanical warnings

`mfg.py coherence` reports no mechanical warnings for `Lipschitz-Domain-Compact-Embedding-Linfty`.

Verdict: PASS
