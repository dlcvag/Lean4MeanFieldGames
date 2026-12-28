# Fidelity audit: `GR-Signed-Integral`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Signed-Integral.md`
- **Lean:** `GomesRicciardiChallenge.integralSigned`, `GomesRicciardiChallenge.timeDerivAC`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Definition `defmfg` item 2, lines 798–800; proof of `teo:ex_mfg`, lines 2141–2157).
- **Fingerprint:** `7cc8fbd95ae241bfa3639467284065ed059dff1f6b819667c37e6ca77d0c1286`

## Premises first

From `final_version.tex`:
- For a value function $u \in BV(Q_T)$, its distributional time derivative $u_t$ is a finite signed Radon measure on $Q_T$.
- Integration against $u_t$ is $\int \varphi \, du_t = \int \varphi \, du_t^+ - \int \varphi \, du_t^-$ via Jordan decomposition.
- The Lebesgue decomposition of $u_t$ with respect to Lebesgue measure on $Q_T$ is $u_t = u_t^{ac} + u_t^s$ (lines 800, 2141), where $u_t^{ac}$ is the Radon–Nikodym density of the absolutely continuous part.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}` | standing | Ambient spatial dimension |
| `(τ : SignedMeasure (SpaceTime N))` | source | Finite signed measure representing $u_t$ (l. 800) |
| `(f : SpaceTime N → ℝ)` (in `integralSigned`) | source | Integrand $\varphi$ integrated against $\tau$ |

## Definition checks

- **Body:**
  - `integralSigned τ f := (∫ z, f z ∂(τ.toJordanDecomposition.posPart)) - ∫ z, f z ∂(τ.toJordanDecomposition.negPart)`.
  - `timeDerivAC τ := τ.rnDeriv (volume : Measure (SpaceTime N))`.
- **Carrier / type:** `integralSigned` returns `ℝ`; `timeDerivAC` returns `SpaceTime N → ℝ`.
- **Representative independence:** `integralSigned` is invariant under changing `f` on `|τ|`-null sets; `timeDerivAC τ` is uniquely determined up to Lebesgue-null sets (and used only inside `∀ᵐ z ∂(cylMeasure a b T)` in `IsWeakSolution.hj_eq`).
- **Characterization:** Exact Jordan-decomposition integral and Lebesgue-decomposition Radon–Nikodym density (since `τ` is finite and `volume` on `SpaceTime N` is $\sigma$-finite, `SignedMeasure.rnDeriv` in Mathlib is precisely the density of the absolutely continuous part).
- **Arbitrary choice / junk values:** For non-integrable `f`, Bochner integral in Lean returns `0`; Fidelity explicitly documents this and notes that every use of `integralSigned` in the challenge is against a bounded continuous `TestC1` function, where integrability holds automatically. `timeDerivAC` picks a canonical measurable representative of the Radon–Nikodym derivative, which is harmless because it is only evaluated a.e.

## Source vs note and note vs Lean

- Source vs note: Accurate.
- Note vs Lean: Exact match for both declarations.
- Non-vacuity: For $\tau = 0$, `integralSigned 0 f = 0` and `timeDerivAC 0 =ᵐ 0`.

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Signed-Integral`.

Verdict: PASS
