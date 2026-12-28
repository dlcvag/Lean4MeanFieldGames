Verdict: PASS

## Source premises first

This note is tagged `project-lemma` with `sources: []`: no printed source defines this predicate under this name; it is the standard hypothesis that a probability space carries a uniform random variable on $[0, 1]$. From the note's design statement:

- A measure space $(\Omega, P)$ is *rich* if there exists a measurable $\Gamma : \Omega \to \mathbb{R}$ whose pushforward law is Lebesgue measure restricted to $[0, 1]$, i.e. $P \circ \Gamma^{-1} = \mathrm{Leb}|_{[0, 1]}$.

## Comparison of note and Lean against specification

- **Note:** `vault/AnalysisBase/Transport/Rich-Probability-Space.md`
- **Definition:** `AnalysisBase.Transport.IsRichSpace` in `lean/AnalysisBase/Spec/Transport/RichSpace.lean`
- **Exact match:** `∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Icc (0 : ℝ) 1)`. Since `(volume.restrict (Icc (0 : ℝ) 1)) Set.univ = 1` and `(P.map Γ) Set.univ = P Set.univ`, `IsRichSpace P` automatically implies `IsProbabilityMeasure P`.

### Separate verdicts for a definition

1. **Body:** PASS. Matches the note verbatim (`∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Icc (0 : ℝ) 1)`).
2. **Carrier or type:** PASS. `∀ {Ω : Type*} [MeasurableSpace Ω], Measure Ω → Prop`.
3. **Well-definedness independently of representatives:** PASS. Defined directly on a measure `P` with no quotient representatives.
4. **Characterization vs. mere consistency:** PASS. Exactly characterizes carrying a measurable uniform random variable on $[0, 1]$ (which forces $P$ to be a probability measure and enables realizing every law on a standard Borel space and every optimal coupling).
5. **Dependence on arbitrary choices / junk values:** PASS. Pure `Prop` with no `Classical.choose`, no integrals, no derivatives, and no division.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier. |
| `[MeasurableSpace Ω]` | source | $\sigma$-algebra on $\Omega$ needed for `Measurable Γ` and `Measure Ω`. |
| `(P : Measure Ω)` | source | Underlying measure (forced to have total mass $1$ by `P.map Γ = volume.restrict (Icc 0 1)`). |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
