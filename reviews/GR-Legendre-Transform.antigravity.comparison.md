# Fidelity audit: `GR-Legendre-Transform`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Legendre-Transform.md`
- **Lean:** `GomesRicciardiChallenge.Hstar`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (eq. `legtransH`, lines 455–459).
- **Fingerprint:** `87cd7321f25350acb010ff5febbd8c30d1aac89066c448f69f9eb42615863867`

## Premises first

From `final_version.tex` (lines 455–459):
- For $H : \Omega \times \mathbb{R}^N \to \mathbb{R}$, the Legendre transform $H^* : \Omega \times \mathbb{R}^N \to \mathbb{R} \cup \{+\infty\}$ is
  $$H^*(x, p^*) = \sup_{p \in \mathbb{R}^N} \{ p \cdot p^* - H(x, p) \}.$$
- Under Assumption `hp` item `item2` ($H(x,p) \ge C^{-1}|p|^r - C$ with $r > 1$), the supremum is finite for every $(x, p^*) \in \Omega \times \mathbb{R}^N$ (Remark `rem21`, lines 634–636).

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}` | standing | Ambient spatial dimension |
| `(H : Point N → Point N → ℝ)` | source | Hamiltonian $H(x, q)$ (l. 455) |
| `(x : Point N)` | source | Spatial point $x$ (l. 458) |
| `(p : Point N)` | source | Dual variable $p^*$ (l. 458) |

## Definition checks

- **Body:** `⨆ q : Point N, (q ⬝ p - H x q)`.
- **Carrier / type:** Returns `ℝ` (via Mathlib's real `iSup`) rather than `EReal`.
- **Representative independence:** Direct pointwise supremum over `Point N`.
- **Characterization:** Agrees with the paper's $H^*(x, p^*)$ wherever the supremum is finite (which holds on all of $\Omega \times \mathbb{R}^N$ under `Hypothesis.H_growth`). Outside that scope, `iSup` returns the junk value `0` when unbounded above; both the Lean docstring and the note's Statement explicitly document this convention.
- **Arbitrary choice / junk values:** Real `iSup` defaults to `0` if unbounded above; harmless in all challenge uses because `Hypothesis` forces superlinear lower growth ($r > 1$) on $\Omega$, and the note's Statement explicitly records the convention.

## Source vs note and note vs Lean

- Source vs note: Accurate; Statement explicitly states the real-supremum convention, and Fidelity explains why it never triggers under `Hypothesis`.
- Note vs Lean: Exact match.
- Non-vacuity: For $H(x, q) = \frac{1}{2}|q|^2$, $H^*(x, p) = \frac{1}{2}|p|^2$.

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Legendre-Transform`.

Verdict: PASS
