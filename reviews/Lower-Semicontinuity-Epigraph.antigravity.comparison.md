# Fidelity Audit: `Lower-Semicontinuity-Epigraph`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), `literature/books/foundations/Brezis2011.pdf`, Section 1.4, Fact 1 on lower semicontinuous functions, printed p. 10 (PDF p. 25); also I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (1999), Chapter I, Section 2.

- Setting: Brezis Chapter 1 works in a real normed vector space $E$ as its standing setting (Fact 1 on p. 10 is stated for an arbitrary topological space $E$).
- Function: $\phi : E \to (-\infty, +\infty]$ (Brezis excludes $-\infty$ throughout Section 1.4; Ekeland–Témam allows $[-\infty, +\infty]$; neither requires $\phi \not\equiv +\infty$).
- Real epigraph: $\operatorname{epi} \phi = \{[x, \lambda] \in E \times \mathbb{R} ; \phi(x) \le \lambda\}$ (with real heights $\lambda \in \mathbb{R}$, footnote 5 of Brezis p. 10).
- Conclusion: $\phi$ is lower semicontinuous if and only if $\operatorname{epi} \phi$ is closed in $E \times \mathbb{R}$.

## Binder and hypothesis table

Declaration audited: `AnalysisBase.Convex.lowerSemicontinuous_iff_closed_real_epigraph` (challenge `Challenges.AnalysisBase.Convex.Interfaces`, lines 22–25).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | typing | Underlying carrier type of the space. |
| `[NormedAddCommGroup E]` | standing | Standing real normed vector space setting of Brezis Chapter 1 (Fact 1 on p. 10 holds on any topological space; the Statement explicitly names a real normed space with the norm topology). |
| `[NormedSpace ℝ E]` | standing | Standing real normed vector space setting of Brezis Chapter 1. |
| `(f : E → EReal)` | source | Extended-real function $\phi : E \to [-\infty, +\infty]$. |
| `(hf : IsProper f)` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): requires both `∀ x, f x ≠ ⊥` and `∃ x, f x ≠ ⊤`, whereas the sources allow $\phi \equiv +\infty$ (and Ekeland–Témam allows $-\infty$). All three conditions of the ruling hold: the Statement explicitly states that $f$ is proper and that properness is a restriction, the Statement is true as written, and the Fidelity section states that the sources cover arbitrary extended-real functions including improper ones and that this note proves less. |

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Constants and witnesses:** None (pure logical equivalence `LowerSemicontinuous f ↔ IsClosed {z : E × ℝ | f z.1 ≤ (z.2 : EReal)}`).
- **Truth and edge cases:** True as written. For any `f : E → EReal`, `LowerSemicontinuous f` in Mathlib means `∀ x y, y < f x → ∀ᶠ x' in 𝓝 x, y < f x'`, which is equivalent to closedness of the real-height epigraph `{(x, t) ∈ E × ℝ | f x ≤ (t : EReal)}` in `E × ℝ` (equipped with the product topology). No junk values or coerced-infinity issues arise because `t : ℝ` is coerced cleanly to `(t : EReal)`.
- **Vacuity:** Trivially satisfiable, e.g. `E = ℝ`, `f x = (x^2 : EReal)`, which is proper and lower semicontinuous with closed real epigraph `{(x, t) | x^2 ≤ t}`.
- **Restricted-statement ruling check (`plan.md` section 7, 22 November 2026):** All three conditions are met for `(hf : IsProper f)`.

## Note vs. Lean comparison

The vault note `vault/AnalysisBase/Convex/Lower-Semicontinuity-Epigraph.md` matches the Lean signature in `Challenges/AnalysisBase/Convex/Interfaces.lean` exactly, including the real normed space setting, the properness restriction, and the real-height epigraph `{(x, t) ∈ E × ℝ | f(x) ≤ t}`.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `Lower-Semicontinuity-Epigraph`.
