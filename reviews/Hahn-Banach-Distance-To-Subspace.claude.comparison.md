# Hahn-Banach-Distance-To-Subspace: Claude audit

Verdict: PASS. The Lean states Friedman's Theorem 4.8.3 exactly: a normed space over R or C, a linear subspace Y (not assumed closed), and x₀ at positive distance d. The conclusion gives x* ∈ X* with x*(x₀) = 1, ‖x*‖ = 1/d and x* = 0 on Y. The hypothesis d > 0 makes 1/d a genuine reciprocal.

## Premises from the source (read before the Lean)

Source: Friedman, *Foundations of Modern Analysis* (1982), `literature/books/foundations/Friedman1982.pdf`, printed p. 152 (PDF p. 80).

- Standing convention: scalars R or C (Sec. 4.1, p. 123). Section 4.8 proves Hahn–Banach for both, with the complex case on pp. 151–152.
- Theorem 4.8.3: Y is a linear subspace of a normed linear space X, and x₀ ∈ X satisfies inf_{y∈Y} ‖y − x₀‖ = d > 0. Then there is x* ∈ X* with x*(x₀) = 1, ‖x*‖ = 1/d, and x*(y) = 0 for all y ∈ Y. X is not assumed complete, and Y is not assumed closed.

## Note against source

The Statement is the same, with dist(x₀, Y) = inf ‖x₀ − y‖. Nothing is changed.

## Note against Lean

- `Y : Submodule 𝕜 E` is a linear subspace.
- `Metric.infDist x₀ ↑Y` is the infimum of dist(x₀, y) = ‖x₀ − y‖ over y ∈ Y. Y is nonempty (0 ∈ Y), so this is the true infimum and not the empty-set junk value 0.
- `hd : 0 < infDist` is d > 0.
- The conclusion is `∃ f : StrongDual 𝕜 E, f x₀ = 1 ∧ ‖f‖ = 1 / infDist ∧ ∀ y ∈ Y, f y = 0`, where `‖f‖` is the operator norm.
- The challenge `BanachComplements.lean` has the identical statement.

## Binders and hypotheses

| Binder or hypothesis | Classification | Where / reason |
|---|---|---|
| `𝕜`, `[RCLike 𝕜]` | standing | F = R or C |
| `E`, `[NormedAddCommGroup E]`, `[NormedSpace 𝕜 E]` | source | normed linear space X |
| `Y : Submodule 𝕜 E` | source | linear subspace |
| `x₀ : E` | source | the point |
| `hd : 0 < Metric.infDist x₀ ↑Y` | source | (4.8.6), d > 0 |

## Vacuity, junk values, readability

- Satisfiable: E = 𝕜, Y = {0}, x₀ = 1.
- Division 1/d is guarded by d > 0. infDist is not at its empty-set default.
- Readable.

## Constants and witnesses

The functional depends on Y and x₀, as in the source.
