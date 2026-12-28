# Fidelity Audit: `ABGU-Boundary-Data`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Assumption 2 (`assump:positivity`, "Positivity of Boundary Data", lines 465–467), in the setting of Problem 1 (lines 281–283).

- Objects: initial and terminal density functions `m₀, m_T : [0, 1] → ℝ` (real-valued functions on the closed unit interval).
- Regularity: `m₀, m_T ∈ C¹([0, 1])`.
- Positivity: `m₀(x) > 0` and `m_T(x) > 0` for all `x ∈ [0, 1]`.
- Normalization: `∫₀¹ m₀(x) dx = 1` and `∫₀¹ m_T(x) dx = 1`.
- Standing conventions: Lebesgue/Riemann integral on `[0, 1]` (they agree for `C¹([0, 1])` functions). No other assumptions are part of Assumption 2.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.HypothesisData`, `RankingMFPChallenge.HypothesisData.mk` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `m₀ : ℝ → ℝ` | source | Initial density `m₀` from Assumption 2 (total function on `ℝ`, constrained only on `[0, 1]`). |
| `mT : ℝ → ℝ` | source | Terminal density `m_T` from Assumption 2 (total function on `ℝ`, constrained only on `[0, 1]`). |
| `contDiffOn_initial : ContDiffOn ℝ 1 m₀ (Icc (0 : ℝ) 1)` | source | Stated directly in Assumption 2 (`m₀ ∈ C¹([0, 1])`). |
| `contDiffOn_terminal : ContDiffOn ℝ 1 mT (Icc (0 : ℝ) 1)` | source | Stated directly in Assumption 2 (`m_T ∈ C¹([0, 1])`). |
| `initial_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < m₀ x` | source | Stated directly in Assumption 2 (`m₀(x) > 0` for all `x ∈ [0, 1]`). |
| `terminal_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < mT x` | source | Stated directly in Assumption 2 (`m_T(x) > 0` for all `x ∈ [0, 1]`). |
| `initial_mass : ∫ x in (0 : ℝ)..1, m₀ x = 1` | source | Stated directly in Assumption 2 (`∫₀¹ m₀(x) dx = 1`). |
| `terminal_mass : ∫ x in (0 : ℝ)..1, mT x = 1` | source | Stated directly in Assumption 2 (`∫₀¹ m_T(x) dx = 1`). |

## Definition verdicts

- **Body:** PASS. Each of the six fields corresponds one-to-one with the clauses of Assumption 2 (`assump:positivity`). `ContDiffOn ℝ 1 _ (Icc 0 1)` captures continuous differentiability on the closed interval `[0, 1]`, including one-sided derivatives at the endpoints.
- **Carrier / type:** PASS. `m₀, mT : ℝ → ℝ` as total functions constrained on `Icc (0 : ℝ) 1` is standard in Lean/Mathlib and avoids subtype coercions while imposing no condition outside `[0, 1]`.
- **Well-definedness / independence of representatives:** PASS. All six fields depend only on the values of `m₀` and `mT` on `[0, 1]`: `ContDiffOn` on `Icc 0 1`, pointwise positivity on `Icc 0 1`, and the interval integral on `0..1` (which depends only on `(0, 1]`). Any two extensions of the same `[0, 1]`-function to `ℝ` have identical truth value under `HypothesisData`.
- **Characterization vs. consistency:** PASS. The structure exactly characterizes Assumption 2; it is neither weaker nor stronger.
- **Vacuity, junk values, and arbitrary choices:** PASS. Because `ContDiffOn ℝ 1` implies `ContinuousOn` on the compact interval `[0, 1]`, both `m₀` and `mT` are interval-integrable on `0..1`, so the interval integrals cannot silently evaluate to the junk value `0` (and `0 = 1` would fail anyway). The predicate is non-vacuous: `m₀ = mT = fun _ => 1` satisfies all six fields. No `Classical.choose` or arbitrary choice is used.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Boundary-Data.md` accurately matches both Assumption 2 in the source and the Lean structure `RankingMFPChallenge.HypothesisData`, including the total-function domain convention and honesty of the integrals.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Boundary-Data`.
