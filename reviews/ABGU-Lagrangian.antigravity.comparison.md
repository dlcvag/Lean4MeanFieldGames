# Fidelity Audit: `ABGU-Lagrangian`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), equation `Legendre trans` (lines 263–265) and Remark 2.1 (`rem:Lagrangian`, lines 424–428).

- Objects: Hamiltonian $H : [0, 1] \times \mathbb{R} \to \mathbb{R}$, spatial coordinate $x \in [0, 1]$, velocity $v \in \mathbb{R}$.
- Formula for the Lagrangian (`Legendre trans`, line 264): $L(x, v) = \sup_{p \in \mathbb{R}} (-vp - H(x, p))$ (with the paper's sign convention $-vp$).
- Formula for the velocity derivative $D_v L(x, v)$ (Remark 2.1, line 427): partial derivative $\frac{\partial}{\partial v} L(x, v)$.
- Standing context: under Assumption 1 (`assump:H`), $H(x, \cdot)$ is $C^1$, superlinear, and strictly convex ($D_{pp} H > 0$) for every $x \in [0, 1]$, so the supremum is finite and attained and $L(x, \cdot)$ is differentiable everywhere on $\mathbb{R}$.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.lagrangian`, `RankingMFPChallenge.DvL` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `lagrangian`: `H : ℝ → ℝ → ℝ` | source | Hamiltonian $H(x, p)$ from `Legendre trans` (total function on $\mathbb{R} \times \mathbb{R}$). |
| `lagrangian`: `x : ℝ` | source | Spatial coordinate $x$ from `Legendre trans` (used for $x \in [0, 1]$). |
| `lagrangian`: `v : ℝ` | source | Velocity argument $v \in \mathbb{R}$ from `Legendre trans`. |
| `DvL`: `H : ℝ → ℝ → ℝ` | source | Hamiltonian $H(x, p)$ determining $L$ and hence $D_v L$. |
| `DvL`: `x : ℝ` | source | Spatial coordinate $x$ (used for $x \in [0, 1]$). |
| `DvL`: `v : ℝ` | source | Velocity argument $v \in \mathbb{R}$ at which the derivative is taken. |

## Definition verdicts

- **Body:** PASS. `lagrangian H x v := ⨆ p : ℝ, (-(v * p) - H x p)` matches `Legendre trans` (line 264) including the exact sign `-v * p - H x p`. `DvL H x v := deriv (fun w => lagrangian H x w) v` matches the partial derivative $D_v L(x, v)$ in velocity.
- **Carrier / type:** PASS. Real-valued functions `ℝ → ℝ → ℝ` (curried with `H`) are appropriate here because every theorem of the paper assumes `HypothesisH`, under which the supremum is finite for all $(x, v) \in [0, 1] \times \mathbb{R}$.
- **Well-definedness / independence of representatives:** PASS. For fixed $x$ and $v$, both `lagrangian H x v` and `DvL H x v` depend only on the slice `H x : ℝ → ℝ` and are independent of values of `H` at other $x$.
- **Characterization vs. consistency:** PASS. Both definitions compute $L$ and $D_v L$ directly from $H$, characterizing them uniquely rather than merely asserting consistency.
- **Vacuity, junk values, and arbitrary choices:** PASS. Outside Assumption 1, `sSup` in `ℝ` returns `0` for unbounded-above sets and `deriv` returns `0` where `L(x, ·)` is not differentiable. Both the vault note and Lean docstrings disclose these junk values explicitly; under Assumption 1 (`HypothesisH`) and $x \in [0, 1]$, superlinearity and strict convexity ensure the supremum is finite and attained and `L(x, ·)` is differentiable everywhere, so neither junk value is triggered in any theorem of the paper. No `Classical.choose` is used.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Lagrangian.md` accurately states both formulas, the paper's sign convention, and the junk-value behavior of real `sSup` and `deriv` outside Assumption 1.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Lagrangian`.
