# Fidelity audit: `GR-Terminal-Pairing`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Terminal-Pairing.md`
- **Lean:** `GomesRicciardiChallenge.terminalPairing`, `GomesRicciardiChallenge.gradField`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Definition `defmfg` item 5, line 815; Proposition `pro33`, eq. `defmt`, lines 974–996; Remark `remark35`, lines 1070–1093).
- **Fingerprint:** `be4e06618ce258bf623d827c668853ca3008f547528c0f5ef226c28c5814a3d8`

## Premises first

From `final_version.tex`:
- In Definition `defmfg` (line 815), the energy equality contains $\int_\Omega m(T, x) u_T(x) \, dx = \langle m(T), u_T \rangle$.
- In Proposition `pro33` (`defmt`, line 994) and Remark `remark35` (lines 1080–1089), for $(m, w)$ solving the weak transport equation,
  $$\int_\Omega u_T(x) m(T, dx) = \iint_{Q_T} w(t, x) \cdot \nabla u_T(x) \, dx \, dt + \int_\Omega u_T(x) m_0(x) \, dx + \int_0^T \!\! \int_{\partial\Omega} u_T(x) j(t, x) \, dx \, dt.$$

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}` | standing | Ambient spatial dimension |
| `(a b : Point N)` (in `terminalPairing`) | source | Box endpoints |
| `(T : ℝ)` (in `terminalPairing`) | source | Terminal time $T$ |
| `(m0 : Point N → ℝ)` (in `terminalPairing`) | source | Initial density $m_0$ (`remark35`, l. 1080) |
| `(j : SpaceTime N → ℝ)` (in `terminalPairing`) | source | Boundary inflow $j$ (`remark35`, l. 1080) |
| `(uT : Point N → ℝ)` | source | Terminal cost $u_T$ (`remark35`, l. 1080) |
| `(w : SpaceTime N → Point N)` (in `terminalPairing`) | ruled | Flux $w$ in the explicit formula replacing the normal-trace definition; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 4) |
| `(x : Point N)` (in `gradField`) | source | Spatial point $x$ where $\nabla u_T(x)$ is evaluated |

## Definition checks

- **Body:**
  - `gradField uT x := fun i => fderiv ℝ uT x (Pi.single i 1)`.
  - `terminalPairing a b T m0 j uT w := (∫ z, (w z ⬝ gradField uT z.2) ∂(cylMeasure a b T)) + (∫ x, uT x * m0 x ∂(boxMeasure a b)) + ∫ z, j z * uT z.2 ∂(lateralMeasure a b T)`.
- **Carrier / type:** `gradField` returns `Point N`; `terminalPairing` returns `ℝ`.
- **Representative independence:** Invariant under modifying `w` on `cylMeasure`-null sets, `m0` on `boxMeasure`-null sets, and `j` on `lateralMeasure`-null sets.
- **Characterization:** Matches the paper's Remark `remark35` formula (lines 1080–1089) exactly; adopting the explicit formula as the definition of $\langle m(T), u_T \rangle$ rather than normal-trace theory was accepted by the owner on 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 4).
- **Arbitrary choice / junk values:** `gradField` uses `fderiv`, which is the genuine gradient on the open set `boxOpen a b` whenever `uT` is $C^1$ on `boxClosed a b` (as in `Hypothesis.uT_c1`). For arbitrary non-integrable arguments, Lean's Bochner integral defaults to `0`, but under `Hypothesis` + `HypothesisPositive` + `IsWeakSolution` all three integrands are integrable (as verified in `GR-Weak-Solution`).

## Source vs note and note vs Lean

- Source vs note: Accurate; Fidelity explains the relation to `pro33`/`remark35` and cites the 24 November 2026 owner decision (`docs/GR_GU_QUESTIONS.md`, question 4).
- Note vs Lean: Exact match for both declarations.
- Non-vacuity: For $u_T = 0$, `gradField 0 = 0` and `terminalPairing = 0`.

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Terminal-Pairing`.

Verdict: PASS
