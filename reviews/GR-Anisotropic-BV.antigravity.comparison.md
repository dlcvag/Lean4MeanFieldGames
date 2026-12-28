# Fidelity audit: `GR-Anisotropic-BV`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Anisotropic-BV.md`
- **Lean:** `GomesRicciardiChallenge.IsAnisoBV`, `GomesRicciardiChallenge.IsAnisoBV.mk`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Definition `defmfg`, lines 779–818; Problem `var3`, lines 1301–1313; Corollary `cor:strong_grad`, line 2012).
- **Fingerprint:** `da31dd6d7874b4a6607e1e06f7dc3a4c4cbaeb5a678a6ec2cf76c40f60c686c1`

## Premises first

From `final_version.tex`:
- Setting: $\Omega = \prod_{i=1}^N (a_i, b_i) \subset \mathbb{R}^N$ ($a_i < b_i$, $N \ge 1$) and $T > 0$, $Q_T = [0,T] \times \Omega$.
- In Definition `defmfg` (line 780) and Problem `var3` (line 1301), $u \in BV(Q_T)$ with spatial gradient $\nabla u \in L^r(Q_T)$ (in particular $L^1(Q_T; \mathbb{R}^N)$, and `cor:strong_grad` at line 2012 gives $u \in L^1(0,T; W^{1,1}(\Omega))$).
- Its time derivative $u_t$ is a finite signed Radon measure on the open cylinder (line 800).
- Because $u \in BV(Q_T)$, its traces $u(0,\cdot)$ on $\{0\} \times \Omega$, $u(T,\cdot)$ on $\{T\} \times \Omega$, and $u|_{\partial\Omega}$ on $(0,T) \times \partial\Omega$ are well-defined in $L^1$ (lines 795, 814, 1313) and satisfy the Gauss–Green integration-by-parts identities against $C^1(\overline{Q}_T)$ test functions.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}` | standing | Ambient spatial dimension of $\mathbb{R}^N$ |
| `(a b : Point N)` | source | Box endpoints $a_i, b_i$ (`hprect`, item 10, l. 2342) |
| `(T : ℝ)` | source | Terminal time $T$ (`problem_mfg`, l. 377) |
| `(u : SpaceTime N → ℝ)` | source | Value function $u$ (`defmfg`, l. 780) |
| `(g : SpaceTime N → Point N)` | ruled | Spatial gradient witness $\nabla u$; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 2) |
| `(τ : SignedMeasure (SpaceTime N))` | ruled | Time-derivative measure witness $u_t$; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 2) |
| `(u0 : Point N → ℝ)` | ruled | Initial trace witness $u(0,\cdot)$; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 2) |
| `(uEnd : Point N → ℝ)` | ruled | Terminal trace witness $u(T,\cdot)$; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 2) |
| `(uLat : SpaceTime N → ℝ)` | ruled | Lateral trace witness $u|_{\partial\Omega}$; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 2) |
| `IsAnisoBV.integrable_u` | source | $u \in L^1(Q_T)$ (part of $BV(Q_T)$) |
| `IsAnisoBV.integrable_g` | source | $\nabla u \in L^1(Q_T; \mathbb{R}^N)$ (`cor:strong_grad`, l. 2012; `defmfg` item 4, l. 810) |
| `IsAnisoBV.carried` | standing | $u_t$ is a measure on the open cylinder $(0,T)\times\Omega$, so boundary jumps are accounted for by traces |
| `IsAnisoBV.integrable_u0` | source | Initial trace $u(0,\cdot) \in L^1(\Omega)$ |
| `IsAnisoBV.integrable_uEnd` | source | Terminal trace $u(T,\cdot) \in L^1(\Omega)$ |
| `IsAnisoBV.integrable_uLat` | source | Lateral trace $u|_{\partial\Omega} \in L^1((0,T)\times\partial\Omega)$ |
| `IsAnisoBV.green_time` | ruled | Integration by parts in time tying $u$, $\tau$, $u_0$, $u_{\mathrm{End}}$; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 2) |
| `IsAnisoBV.green_space` | ruled | Integration by parts in space tying $u$, $g$, $u_{\mathrm{Lat}}$; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 2) |

## Definition checks

- **Body:** Both `green_time` and `green_space` have the exact signs of the Gauss–Green formula on $(0,T) \times \prod_i (a_i, b_i)$: $\iint u \varphi_t = -\int \varphi \, d\tau + \int_\Omega u(T)\varphi(T) - \int_\Omega u(0)\varphi(0)$ and $\iint (u \partial_{x_i}\varphi + g_i \varphi) = \int_0^T\!\int_{\{x_i=b_i\}} u_{\rm lat}\varphi - \int_0^T\!\int_{\{x_i=a_i\}} u_{\rm lat}\varphi$.
- **Carrier / type:** `Prop`-valued structure on `SpaceTime N → ℝ` and its derivative/trace witnesses, matching the box setting.
- **Representative independence:** Modifying $u$, $g$, $u_0$, $u_{\rm End}$, or $u_{\rm Lat}$ on null sets of `cylMeasure`, `boxMeasure`, or `lateralMeasure` preserves all integrability fields and all integrals (each `lateralFaceMeasure` is a summand of `lateralMeasure`).
- **Characterization:** Characterizes anisotropic $BV$ functions on the box cylinder ($u \in BV(Q_T)$ with $\nabla_x u \in L^1$) together with their unique (a.e.) traces, rather than merely being consistent with it.
- **Arbitrary choice / junk values:** Uses no `Classical.choose`. Every test $\varphi \in \mathrm{TestC1}$ is $C^1$ everywhere hence bounded on the bounded cylinder, box, and faces, and all functions $u, g_i, u_0, u_{\rm End}, u_{\rm Lat}$ are explicitly integrable while $\tau$ is a finite signed measure carried on the open cylinder; therefore no integral defaults to $0$ by non-integrability.

## Source vs note and note vs Lean

- Source vs note: The note accurately states all fields and documents the witness-based representation and the 24 November 2026 owner decision (`docs/GR_GU_QUESTIONS.md`, question 2).
- Note vs Lean: Every clause in the Statement matches the corresponding field of `IsAnisoBV` in `MainTheorems.lean` / `Spec/Definitions.lean`.
- Non-vacuity: Satisfied by $u \equiv 0$ with zero witnesses $g = 0, \tau = 0, u_0 = u_{\rm End} = u_{\rm Lat} = 0$ (and by any constant function).

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Anisotropic-BV`.

Verdict: PASS
