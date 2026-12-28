# Fidelity Audit: `ABGU-Hamiltonian-Assumption`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Assumption 1 (`assump:H`, "Hamiltonian Properties", lines 412–421).

- Objects: autonomous Hamiltonian $H : [0, 1] \times \mathbb{R} \to \mathbb{R}$ and its momentum partial derivative $D_p H : [0, 1] \times \mathbb{R} \to \mathbb{R}$.
- Regularity (line 415): $H \in \mathcal{C}^1([0, 1] \times \mathbb{R})$ and $D_p H \in \mathcal{C}^1([0, 1] \times \mathbb{R})$.
- Coercivity / superlinearity (lines 417–419): for all $x \in [0, 1]$, $\lim_{|p| \to \infty} H(x, p) / |p| = +\infty$ (pointwise in $x$).
- Strict convexity (lines 417–419): for all $x \in [0, 1]$ and all $p \in \mathbb{R}$, $D_{pp} H(x, p) > 0$.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.HypothesisH`, `RankingMFPChallenge.HypothesisH.mk` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `H : ℝ → ℝ → ℝ` | source | Hamiltonian $H(x, p)$ from Assumption 1 (total function on $\mathbb{R} \times \mathbb{R}$, constrained only on $[0, 1] \times \mathbb{R}$). |
| `DpH : ℝ → ℝ → ℝ` | source | Momentum partial derivative $D_p H(x, p)$ from Assumption 1, supplied as an explicit argument and tied to $H$ by `hasDerivAt_p`. |
| `contDiffOn_H : ContDiffOn ℝ 1 (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ univ)` | source | Stated directly in Assumption 1 ($H \in \mathcal{C}^1([0, 1] \times \mathbb{R})$). |
| `hasDerivAt_p : ∀ x ∈ Icc (0 : ℝ) 1, ∀ p : ℝ, HasDerivAt (fun q => H x q) (DpH x p) p` | source | Identifies `DpH` as the genuine momentum derivative $\partial_p H$ on $[0, 1] \times \mathbb{R}$. |
| `contDiffOn_DpH : ContDiffOn ℝ 1 (Function.uncurry DpH) (Icc (0 : ℝ) 1 ×ˢ univ)` | source | Stated directly in Assumption 1 ($D_p H \in \mathcal{C}^1([0, 1] \times \mathbb{R})$). |
| `superlinear : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun p => H x p / abs p) (cocompact ℝ) atTop` | source | Stated directly in Assumption 1 (pointwise superlinearity as `abs p` tends to $+\infty$). |
| `DppH_pos : ∀ x ∈ Icc (0 : ℝ) 1, ∀ p : ℝ, 0 < deriv (fun q => DpH x q) p` | source | Stated directly in Assumption 1 ($D_{pp} H(x, p) > 0$ for all $x \in [0, 1]$ and $p \in \mathbb{R}$). |

## Definition verdicts

- **Body:** PASS. All five fields faithfully express Assumption 1 (`assump:H`, lines 412–421). In `ℝ`, `cocompact ℝ = atBot ⊔ atTop`, so `Tendsto (fun p => H x p / |p|) (cocompact ℝ) atTop` is equivalent to $\lim_{|p| \to \infty} H(x, p) / |p| = +\infty$ (pointwise in $x$, matching the source).
- **Carrier / type:** PASS. `H, DpH : ℝ → ℝ → ℝ` as curried total functions constrained on `Icc (0 : ℝ) 1 ×ˢ univ` is standard in Lean/Mathlib. Supplying `DpH` as an argument constrained by `hasDerivAt_p` determines `DpH` uniquely on `[0, 1] × ℝ` and avoids invoking `deriv` inside downstream PDE definitions.
- **Well-definedness / independence of representatives:** PASS. Every field inspects `H` and `DpH` only on `[0, 1] × ℝ`, so extensions outside `[0, 1] × ℝ` do not affect truth value.
- **Characterization vs. consistency:** PASS. The structure exactly characterizes Assumption 1 — neither weaker nor stronger.
- **Vacuity, junk values, and arbitrary choices:** PASS. In `superlinear`, division by `0` at `p = 0` occurs inside a compact neighborhood and does not affect the `cocompact ℝ` limit. In `DppH_pos`, `0 < deriv (fun q => DpH x q) p` cannot hold via the junk value `deriv = 0`, so it forces genuine differentiability in `p` (which also follows from `contDiffOn_DpH`). Non-vacuous: `H x p = p^2 / 2` and `DpH x p = p` satisfy all five fields. No `Classical.choose` or arbitrary choice is used.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Hamiltonian-Assumption.md` accurately describes all five fields of `RankingMFPChallenge.HypothesisH`, including the pointwise nature of superlinearity and why `0 < deriv ...` is non-vacuous.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Hamiltonian-Assumption`.
