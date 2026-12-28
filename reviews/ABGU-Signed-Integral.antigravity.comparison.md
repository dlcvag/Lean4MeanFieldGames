# Fidelity Audit: `ABGU-Signed-Integral`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Definition 1.4 (lines 370–381) and Theorem 3.5 (Gauss–Green formula for $BV(\Omega)$).

- Standing measure-theoretic notion: for a finite signed Borel/Radon measure $\nu$ on $\mathbb{R} \times \mathbb{R}$ with Jordan decomposition $\nu = \nu^+ - \nu^-$ and a real-valued function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ integrable with respect to the total variation $|\nu| = \nu^+ + \nu^-$, the signed integral is $\int f\,d\nu = \int f\,d\nu^+ - \int f\,d\nu^-$.

## Binder and hypothesis table

Declaration audited: `RankingMFPChallenge.integralSigned` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `ν : MeasureTheory.SignedMeasure SpaceTime` | standing | Finite signed Borel measure on $\mathbb{R} \times \mathbb{R}$ (Mathlib's `SignedMeasure` is finite by construction). |
| `f : SpaceTime → ℝ` | standing | Real-valued integrand on $\mathbb{R} \times \mathbb{R}$. |

## Definition verdicts

- **Body:** PASS. `(∫ z, f z ∂(ν.toJordanDecomposition.posPart)) - ∫ z, f z ∂(ν.toJordanDecomposition.negPart)` is the standard Jordan-decomposition definition of $\int f\,d\nu$.
- **Carrier / type:** PASS. `SignedMeasure SpaceTime → (SpaceTime → ℝ) → ℝ` is clean and directly matches the finite signed Radon measures $D_t \varphi, D_x \varphi$ of $BV(\Omega)$.
- **Well-definedness / independence of representatives:** PASS. The Jordan decomposition `ν.toJordanDecomposition` is canonical and unique, so `integralSigned ν f` depends only on `ν` and the $|\nu|$-a.e. equivalence class of `f`.
- **Characterization vs. consistency:** PASS. Uniquely characterizes $\int f\,d\nu$ whenever $f \in L^1(|\nu|)$.
- **Vacuity, junk values, and arbitrary choices:** PASS. Bochner integration returns `0` if `f` is not integrable against `ν⁺` or `ν⁻`. The vault note (lines 19, 27) explicitly discloses this convention (with a concrete non-integrable example) and explains that downstream uses (`IsBVRect`, `IsWeakSolution`) apply `integralSigned` only to measures carried by the bounded open rectangle `openRect T` and functions continuous on the compact `closedRect T` (hence bounded and measurable, so both integrals are honest). No arbitrary choice is introduced.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Signed-Integral.md` matches `RankingMFPChallenge.integralSigned` accurately and clearly documents the Bochner-integral default for non-integrable functions.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Signed-Integral`.
