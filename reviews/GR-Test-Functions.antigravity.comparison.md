# Fidelity audit: `GR-Test-Functions`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Test-Functions.md`
- **Lean:** `GomesRicciardiChallenge.TestC1`, `TestC1.mk`, `TestC1.toFun`, `TestC1.timeDeriv`, `TestC1.spaceDeriv`, `TestTimeC1`, `TestTimeC1.mk`, `TestTimeC1.toFun`, `TestTimeC1.dt`, `TestLip`, `TestLip.mk`, `TestLip.toFun`, `TestLip.timeDeriv`, `TestLip.spaceGrad`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Problem `var1`, l. 467, 508; Problem `var2`, l. 489–492; Definition `defmfg`, l. 789–791; Problem `var3`, l. 1309).
- **Fingerprint:** `04c2705f6f76669a87b9471c073e47af0ec4c5684751cce1cf5a883f2fd256c6`

## Premises first

From `final_version.tex`:
- $C^1$ tests: functions in $\mathcal{C}^1([0,T] \times \overline{\Omega})$ (l. 467, 508) with time derivative $\varphi_t$ and spatial partial derivatives $\partial_{x_i}\varphi$, not required to vanish on the boundary.
- Time-$C^1$ tests: $\phi \in \mathcal{C}_c^{1,0}((0,T] \times \overline{\Omega})$ (l. 789–791, 1309) — continuous on $(0,T] \times \overline{\Omega}$, $C^1$ in time with continuous time derivative $\phi_t$, and compactly supported in $(0,T] \times \overline{\Omega}$ (equivalently vanishing near $t = 0$, since $\overline{\Omega}$ is compact).
- Lipschitz tests: $\xi \in W^{1,\infty}(Q_T)$ with $\xi(T, \cdot) = 0$ (l. 489–492).

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(N : ℕ)` / `{N : ℕ}` | standing | Ambient spatial dimension |
| `TestC1.toFun : SpaceTime N → ℝ` | source | Underlying function $\varphi$ |
| `TestC1.smooth : ContDiff ℝ 1 toFun` | source | $\varphi \in C^1(\mathbb{R}\times\mathbb{R}^N)$, representing $C^1(\overline{Q}_T)$ |
| `TestC1.timeDeriv`, `TestC1.spaceDeriv`: `(φ : TestC1 N)`, `(i : Fin N)`, `(z : SpaceTime N)` | source | Test function, coordinate index, evaluation point |
| `TestTimeC1.toFun : SpaceTime N → ℝ` | source | Underlying function $\phi$ (`defmfg` item 1, l. 790) |
| `TestTimeC1.dt : SpaceTime N → ℝ` | source | Time derivative $\phi_t$ (`defmfg` item 1, l. 790) |
| `TestTimeC1.continuous : Continuous toFun` | source | Continuity of $\phi$ (l. 790) |
| `TestTimeC1.continuous_dt : Continuous dt` | source | Continuity of $\phi_t$ (l. 790) |
| `TestTimeC1.hasDerivAt` | source | `dt (t, x)` is the genuine time derivative of $s \mapsto \phi(s, x)$ at $t$ (l. 790) |
| `TestTimeC1.vanishes_near_zero` | source | $\exists \delta > 0,\ \forall t \le \delta,\ \forall x,\ \phi(t,x) = 0$, encoding compact support in $(0,T] \times \overline{\Omega}$ (l. 790) |
| `TestLip`: `(a b : Point N)`, `(T : ℝ)` | source | Box endpoints and terminal time defining $\overline{Q}_T$ |
| `TestLip.toFun : SpaceTime N → ℝ` | source | Underlying function $\xi$ (`var2`, l. 489) |
| `TestLip.lipschitz : ∃ K : ℝ≥0, LipschitzOnWith K toFun (closedCylinder a b T)` | ruled | $W^{1,\infty}(Q_T)$ test class; owner decision of 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 6) |
| `TestLip.zero_top : ∀ x ∈ boxClosed a b, toFun (T, x) = 0` | source | $\xi(T, \cdot) = 0$ (`var2`, l. 489) |
| `TestLip.timeDeriv`, `TestLip.spaceGrad`: `(ξ : TestLip N a b T)`, `(z : SpaceTime N)` | source | Test function and evaluation point for $\xi_t$, $\nabla\xi$ |

## Definition checks

- **Body:**
  - `TestC1` uses `ContDiff ℝ 1` on $\mathbb{R} \times \mathbb{R}^N$, so `fderiv` in `timeDeriv` and `spaceDeriv` is everywhere the true derivative.
  - `TestTimeC1` witnesses `dt` via `HasDerivAt` at every $(t, x)$, avoiding `fderiv` junk values altogether.
  - `TestLip` uses `LipschitzOnWith` on `closedCylinder` and `zero_top` on `boxClosed`; `timeDeriv` and `spaceGrad` use `fderiv`, which agrees with the weak gradient a.e. on the open cylinder by Rademacher's theorem.
- **Carrier / type:** Bundled `Type`-valued structures over `SpaceTime N → ℝ`.
- **Representative independence:** Not quotient-based; in `TestLip`, values outside `closedCylinder` do not affect `LipschitzOnWith`, `zero_top`, or integrals over `cylinder`/`boxOpen`/`lateralSet`.
- **Characterization:** Faithfully characterizes the three test spaces of the paper (for `TestC1`, restrictions of global $C^1$ functions coincide with $C^1(\overline{Q}_T)$ on a box; for `TestTimeC1`, compact support in $(0,T]\times\overline{\Omega}$ is vanishing for $t \le \delta$ since $\overline{\Omega}$ is compact; for `TestLip`, Lipschitz functions on the convex closed cylinder are $W^{1,\infty}(Q_T)$).
- **Arbitrary choice / junk values:** `TestLip.timeDeriv` and `TestLip.spaceGrad` take value `0` at points of nondifferentiability, which form a Lebesgue-null set of the cylinder by Rademacher's theorem; the note's Statement explicitly documents this convention.

## Source vs note and note vs Lean

- Source vs note: Accurate; Fidelity documents all three classes and cites the 24 November 2026 owner decision (`docs/GR_GU_QUESTIONS.md`, question 6).
- Note vs Lean: All 14 declarations match the note's Statement verbatim.
- Non-vacuity: The zero function inhabits all three classes.

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Test-Functions`.

Verdict: PASS
