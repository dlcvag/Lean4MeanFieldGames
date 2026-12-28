# Fidelity Audit: `ABGU-Partial-Derivatives`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), standing notation throughout Problem 1, Problem 2, Lemma 2.4, and Definition 1.4.

- Setting: closed space-time rectangle $\bar\Omega = [0, T] \times [0, 1]$ with time horizon $T > 0$ (time coordinate $t$ first, space coordinate $x$ second).
- For $f \in \mathcal{C}^1(\bar\Omega)$ (or $\mathcal{C}^2(\bar\Omega)$), $f_t = \partial_t f$ and $f_x = \partial_x f$ denote the partial derivatives in the time direction $(1, 0)$ and space direction $(0, 1)$, agreeing with the usual partial derivatives in $\Omega$ and the one-sided derivatives on $\partial\Omega$.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.partialT`, `RankingMFPChallenge.partialX` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `partialT`: `T : ℝ` | standing | Time horizon defining $\bar\Omega = [0, T] \times [0, 1]$ within which the derivative is taken. |
| `partialT`: `f : SpaceTime → ℝ` | source | Function $f(t, x)$ on $\bar\Omega$ (`SpaceTime := ℝ × ℝ`, time first, space second). |
| `partialT`: `z : SpaceTime` | source | Point $z = (t, x)$ at which the time derivative is evaluated. |
| `partialX`: `T : ℝ` | standing | Time horizon defining $\bar\Omega = [0, T] \times [0, 1]$ within which the derivative is taken. |
| `partialX`: `f : SpaceTime → ℝ` | source | Function $f(t, x)$ on $\bar\Omega$. |
| `partialX`: `z : SpaceTime` | source | Point $z = (t, x)$ at which the space derivative is evaluated. |

## Definition verdicts

- **Body:** PASS. `partialT T f z := fderivWithin ℝ f (closedRect T) z ((1 : ℝ), (0 : ℝ))` and `partialX T f z := fderivWithin ℝ f (closedRect T) z ((0 : ℝ), (1 : ℝ))`. With `SpaceTime := ℝ × ℝ` (time first, space second), `(1, 0)` and `(0, 1)` are the exact time and space unit directions.
- **Carrier / type:** PASS. `ℝ → (SpaceTime → ℝ) → SpaceTime → ℝ` is clean and standard. Taking `T` as a parameter is necessary because `fderivWithin` depends on `closedRect T`.
- **Well-definedness / independence of representatives:** PASS. For `z ∈ closedRect T`, `fderivWithin ℝ f (closedRect T) z` depends only on the values of `f` on `closedRect T`. Two total functions agreeing on `closedRect T` have identical `partialT` and `partialX` at every `z ∈ closedRect T`.
- **Characterization vs. consistency:** PASS. For `0 < T`, `closedRect T = Icc 0 T ×ˢ Icc 0 1` is convex with nonempty interior, so `UniqueDiffOn ℝ (closedRect T)` holds; thus on `C¹(Ω̄)` functions at points of `closedRect T`, `partialT` and `partialX` uniquely characterize the interior partial derivatives and boundary one-sided derivatives.
- **Vacuity, junk values, and arbitrary choices:** PASS. Outside `closedRect T`, at non-differentiable points, or when `T ≤ 0` (where `UniqueDiffOn` fails), `fderivWithin` falls back to `0` or an arbitrary `Classical.choose` derivative. Both the vault note (lines 15, 19, 29–31) and the Lean docstring disclose these defaults explicitly. In every theorem of the paper, `0 < T` holds and `partialT`, `partialX` are applied only to `ContDiffOn ℝ 1` (or `ℝ 2`) functions on `closedRect T` at points of `closedRect T`, where the derivative within `closedRect T` exists and is unique, so no junk value or arbitrary choice occurs.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Partial-Derivatives.md` matches `RankingMFPChallenge.partialT` and `RankingMFPChallenge.partialX` accurately and transparently documents the `fderivWithin` default values and the `T ≤ 0` behavior.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Partial-Derivatives`.
