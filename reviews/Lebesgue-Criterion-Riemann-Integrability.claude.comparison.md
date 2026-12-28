# Fidelity comparison: Lebesgue-Criterion-Riemann-Integrability

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean statement is Friedman's Theorem 2.11.1 for real-valued bounded functions on `[a, b]`, with Riemann integrability expressed through Mathlib's box integral with `IntegrationParams.Riemann` (constant gauge, tags in the closed subinterval, i.e. Riemann sums with mesh tending to 0) and "continuous a.e." expressed as continuity within `[a, b]` at `volume.restrict (Icc a b)`-almost every point. No hypothesis is in excess, and nothing depends on a junk value.

## Source premises (read before the Lean)

Friedman, *Foundations of Modern Analysis* (Dover 1982), `literature/books/foundations/Friedman1982.pdf` (scanned, no text layer; read from the page image, scan page 35 = printed pp. 62–63).

- Setting of §2.11: a real function `f` on a bounded interval `[a, b]`. Riemann sums `T = Σ f(ξ_i)(x_i − x_{i−1})` for partitions `Π` with `ξ_i ∈ [x_{i−1}, x_i]`; `f` is Riemann-integrable if there is `K` with `T → K` as `|Π| → 0` (mesh). Darboux integrability is mentioned as equivalent.
- Theorem 2.11.1: "A bounded function `f` on the bounded interval `[a, b]` is Riemann-integrable if and only if it is continuous a.e." Continuity is that of `f` as a function on `[a, b]`; "a.e." refers to Lebesgue measure on `[a, b]`.
- Quantification: for all `a, b` (a non-degenerate interval implicitly, `a < b`), for all bounded `f`. No constants.

## Note against source

The note states exactly this, with `a < b` and boundedness of `f` on `[a, b]`. Nothing is restricted beyond `a < b` (the case `a = b` is degenerate and trivial) and nothing is lost.

## Lean against note

`riemannIntegrable_iff_continuousWithinAt_ae (hab : a < b) (hb : IsBounded (f '' Icc a b))`:
`BoxIntegral.Integrable ⟨fun _ : Fin 1 => a, fun _ => b, _⟩ Riemann (fun x => f (x 0)) volume ↔ ∀ᵐ x ∂volume.restrict (Icc a b), ContinuousWithinAt f (Icc a b) x`.

- The box `(a, b]` in `Fin 1 → ℝ` with `IntegrationParams.Riemann` (`bRiemann = true`: constant `r`, tags in `Box.Icc J`) is the classical Riemann integral: tagged partitions of `[a, b]` with tags in each closed subinterval and mesh going to 0. Integrability with respect to `BoxAdditiveMap.volume` is convergence of these Riemann sums. Only values of `f` on `[a, b]` enter.
- `ContinuousWithinAt f (Icc a b) x` is continuity of `f|[a,b]`, as in the source; the a.e. quantifier is over Lebesgue measure on `[a, b]`.
- The challenge `Challenges.AnalysisBase.Lp.RiemannLebesgue` states the identical signature, and the Lean declaration matches it verbatim.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `a b : ℝ` | source | endpoints of the bounded interval |
| `hab : a < b` | typing | needed to build the `BoxIntegral.Box` (`lower_lt_upper`); the source's interval is non-degenerate |
| `f : ℝ → ℝ` | source | real function on `[a, b]`; values off `[a, b]` never enter either side |
| `hb : IsBounded (f '' Icc a b)` | source | "bounded function on `[a, b]`" |

## Vacuity and junk values

No `fderiv`, Bochner integral or division appears. `BoxIntegral.Integrable` is a genuine convergence predicate, not a totalized value. Hypotheses are satisfiable (any continuous `f`), and the equivalence is non-trivial in both directions (Dirichlet's function fails both sides).

## Constants and witnesses

None; the statement is an equivalence.

## Remarks

The note's `sources` field is empty while the Fidelity section cites Friedman; this is a metadata gap, not a statement fault.
