# Fidelity Audit: `ABGU-Stationary-Example-Data`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Example 2.5 (`ex:smooth_construction`, stationary instance, lines 791–808).

- Potential: $\varphi(t, x) = \Phi(x) := \frac{1}{5}(8 - 3x)x$.
- Density: $m(t, x) = \frac{8}{5} - \frac{6}{5} x$ (strictly positive on $[0, 1]$ with $\int_0^1 m(x)\,dx = 1$).
- Autonomous Hamiltonian: $H(x, p) = \frac{p^2}{2} + \frac{1}{5}(8 - 3x)x$.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.exampleH`, `RankingMFPChallenge.exampleDensity` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `exampleH`: `x : ℝ` | source | Spatial variable $x$ of the stationary example Hamiltonian (lines 806–808). |
| `exampleH`: `p : ℝ` | source | Momentum variable $p$ of the stationary example Hamiltonian (lines 806–808). |
| `exampleDensity`: `x : ℝ` | source | Spatial variable $x$ of the stationary example density (line 797). |

## Definition verdicts

- **Body:** PASS. `exampleH x p := p ^ 2 / 2 + (8 - 3 * x) * x / 5` and `exampleDensity x := 8 / 5 - 6 / 5 * x` match lines 797 and 807 of `main.tex` verbatim.
- **Carrier / type:** PASS. `ℝ → ℝ → ℝ` and `ℝ → ℝ` match the paper's total-function conventions for Hamiltonians and densities.
- **Well-definedness / independence of representatives:** PASS. Elementary real polynomial formulas with no quotient or representative dependence.
- **Characterization vs. consistency:** PASS. Exact explicit formulas for the paper's stationary example.
- **Vacuity, junk values, and arbitrary choices:** PASS. Only elementary arithmetic with nonzero constant denominators `2` and `5`; no junk values and no `Classical.choose`.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Stationary-Example-Data.md` matches both `main.tex` (lines 791–808) and the Lean definitions verbatim. (Note: the "Point for the author" asks whether this instance is an acceptable representative; in fact it is printed verbatim in `main.tex` at lines 793–807.)

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Stationary-Example-Data`.
