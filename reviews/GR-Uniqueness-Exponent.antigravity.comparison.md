# Fidelity audit: `GR-Uniqueness-Exponent`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Uniqueness-Exponent.md`
- **Lean:** `GomesRicciardiChallenge.HypothesisUniqueness`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Assumption `hp4`, item `item9`, lines 757–762).
- **Fingerprint:** `669fa234f5694d0d165385f17e4900bda6ff353bcce0bde67e4b370cbcf16d3f`

## Premises first

From `final_version.tex`, Assumption `hp4`, item `item9` (lines 757–762):
- The growth exponents $q > 1$ and $r > 1$ in dimension $N \ge 1$ satisfy
  $$r > \frac{Nq}{Nq + q - N}.$$

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(N : ℕ)` | standing | Ambient spatial dimension $N$ |
| `(q : ℝ)` | source | Coupling growth exponent $q$ (`hp4`, l. 760) |
| `(r : ℝ)` | source | Hamiltonian growth exponent $r$ (`hp4`, l. 760) |

## Definition checks

- **Body:** `(N : ℝ) * q / ((N : ℝ) * q + q - N) < r`.
- **Carrier / type:** `Prop` on `ℕ → ℝ → ℝ → Prop`.
- **Representative independence:** Direct real inequality.
- **Characterization:** Word-for-word match to Assumption `hp4` item `item9`.
- **Arbitrary choice / junk values:** Division by zero cannot occur under `Hypothesis` ($q > 1$), because $Nq + q - N = N(q - 1) + q > 0$.

## Source vs note and note vs Lean

- Source vs note: Word-for-word match.
- Note vs Lean: Exact match.
- Non-vacuity: Satisfied by $N = 1, q = 2, r = 2$ ($2/3 < 2$).

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Uniqueness-Exponent`.

Verdict: PASS
