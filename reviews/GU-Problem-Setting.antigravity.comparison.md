# Fidelity audit: GU-Problem-Setting

Rechecked on 4 December 2026; the statement is unchanged.

**Note:** `vault/Papers/GomesUcer2026/GU-Problem-Setting.md`
**Lean:** `TimeDependentMFGChallenge.Hamiltonian.ProblemSetting`, `TimeDependentMFGChallenge.Hamiltonian.ProblemSetting.mk`, `TimeDependentMFGChallenge.Hamiltonian.dotFunctional`
**Challenge:** none (definition in `examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/MainTheorems.lean` and `Spec/Definitions.lean`)
**Auditor:** `antigravity` (`antigravity-audit-1`)

## Premises first (from the source)

**Source:** Gomes–Üçer, *Existence and Structure for First-Order Time-Dependent Mean-Field Games with Local Couplings* (`literature/papers/GomesUcer2026/main.tex`, Section 1, lines 202–219, Problem 1 `prob.mfg`).

From the source:
- **Standing assumptions (l. 202, 205):** Finite time horizon $[0, T]$ (implicitly $T > 0$), state space the $d$-dimensional flat torus $\mathbb{T}^d$ ($d \in \mathbb{N}$), open space-time cylinder $Q := (0, T) \times \mathbb{T}^d$.
- **Hamiltonian (l. 206):** $H : Q \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R}$, Lebesgue measurable, such that for a.e. $(t, x) \in Q$, the map $(p, m) \mapsto H(t, x, p, m)$ and its $p$-gradient $D_p H(t, x, p, m)$ are continuous on $\mathbb{R}^d \times \mathbb{R}^+_0$.
- **Boundary data (l. 207):** Initial distribution $m_0 \in C(\mathbb{T}^d; \mathbb{R}^+_0)$ and terminal cost $u_T \in C^1(\mathbb{T}^d; \mathbb{R})$.

## Table of binders

### `TimeDependentMFGChallenge.Hamiltonian.dotFunctional`

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (`main.tex` l. 202) |
| `(q : Point d)` | `typing` | Vector $q \in \mathbb{R}^d$ representing the gradient |

### `TimeDependentMFGChallenge.Hamiltonian.ProblemSetting` (and `ProblemSetting.mk`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (`main.tex` l. 202) |
| `(T : ℝ)` | `source` | Time horizon $T$ (`main.tex` l. 202, 205) |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | `source` | Hamiltonian $H(t, x, p, m)$ (`main.tex` l. 206), totalized on $\mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}$ |
| `(DpH : SpaceTime d → Point d → ℝ → Point d)` | `source` | Momentum gradient $D_p H(t, x, p, m)$ (`main.tex` l. 206) |
| `(m₀ : Field d)` | `source` | Initial distribution $m_0$ (`main.tex` l. 207) |
| `(uT : Field d)` | `source` | Terminal cost $u_T$ (`main.tex` l. 207) |
| `horizon_pos : 0 < T` | `standing` | $Q = (0, T) \times \mathbb{T}^d$ over a finite horizon $[0, T]$ (`main.tex` l. 202, 205) |
| `periodic_H : ∀ p m, 0 ≤ m → IsPeriodicInSpace (fun z => H z p m)` | `standing` | Torus $\mathbb{T}^d$ represented via $\mathbb{Z}^d$-periodic functions on $\mathbb{R}^d$; extending periodicity to all $t \in \mathbb{R}$ is harmless because any $H$ on $(0, T) \times \mathbb{T}^d$ extends by $0$ outside $(0, T)$ |
| `aemeasurable_H : ∀ p m, 0 ≤ m → AEMeasurable (fun z => H z p m) (cylMeasure T d)` | `ruled` | Owner's decision of 30 November 2026 in `docs/SPEC_CHANGES.md` (replacing `measurable_H` to resolve `GU-BOREL-H`); Carathéodory section Lebesgue measurability on $Q$, implied by joint Lebesgue measurability + continuity via `Caratheodory-AE-Sections-Of-Product` |
| `continuous_H_pm : ∀ᵐ z ∂cylMeasure T d, ContinuousOn (fun pm => H z pm.1 pm.2) (ℝ^d × [0, ∞))` | `source` | Continuity of $(p, m) \mapsto H(t, x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+_0$ for a.e. $(t, x) \in Q$ (`main.tex` l. 206) |
| `hasFDerivAt_H_p : ∀ᵐ z ∂cylMeasure T d, ∀ p m, 0 ≤ m → HasFDerivAt (fun q => H z q m) (dotFunctional (DpH z p m)) p` | `source` | `DpH` is the $p$-gradient of $H$ for a.e. $(t, x) \in Q$ (`main.tex` l. 206) |
| `continuous_DpH_pm : ∀ᵐ z ∂cylMeasure T d, ContinuousOn (fun pm => DpH z pm.1 pm.2) (ℝ^d × [0, ∞))` | `source` | Continuity of $(p, m) \mapsto D_p H(t, x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+_0$ for a.e. $(t, x) \in Q$ (`main.tex` l. 206) |
| `initial_continuous : Continuous m₀` | `source` | $m_0 \in C(\mathbb{T}^d; \mathbb{R}^+_0)$ (`main.tex` l. 207) |
| `initial_periodic : IsPeriodic m₀` | `source` | $m_0$ defined on $\mathbb{T}^d$ (`main.tex` l. 207) |
| `initial_nonneg : ∀ x, 0 ≤ m₀ x` | `source` | $m_0$ takes values in $\mathbb{R}^+_0$ (`main.tex` l. 207) |
| `terminal_contDiff : ContDiff ℝ 1 uT` | `source` | $u_T \in C^1(\mathbb{T}^d; \mathbb{R})$ (`main.tex` l. 207) |
| `terminal_periodic : IsPeriodic uT` | `source` | $u_T$ defined on $\mathbb{T}^d$ (`main.tex` l. 207) |

## Definition verdicts

### `dotFunctional`
- **Body:** `∑ i, q i • ContinuousLinearMap.proj i` evaluates on `w : Fin d → ℝ` to `∑ i, q i * w i`, matching $\langle q, w \rangle$. Exact.
- **Carrier / type:** `Point d →L[ℝ] ℝ` on `Fin d → ℝ`. Exact (continuous linear functional independent of norm equivalence).
- **Well-defined independently of representatives:** Pointwise on `Point d`, no representatives involved.
- **Characterization:** Exact linear functional for the dot product with `q`.
- **Arbitrary choice / junk values:** None.

### `ProblemSetting` (and `ProblemSetting.mk`)
- **Body:** Conjunction of the 11 fields above, faithfully encoding Problem 1 (`prob.mfg`) with the 30 November 2026 Carathéodory Lebesgue-measurability field `aemeasurable_H`.
- **Carrier / type:** `Prop`-valued structure on `(T, H, DpH, m₀, uT)`.
- **Well-defined independently of representatives:** All space-time measurability, continuity, and differentiability conditions are stated `cylMeasure T d`-almost everywhere or as `AEMeasurable ... (cylMeasure T d)`. `m₀` and `uT` are continuous/$C^1$ periodic functions on $\mathbb{R}^d$, so their pointwise values are canonical. `periodic_H` is pointwise on the periodic-function representative of $H$.
- **Characterization:** Faithfully characterizes the setting of Problem 1. In particular, `aemeasurable_H` together with `continuous_H_pm` captures Carathéodory Hamiltonians and is implied by joint Lebesgue measurability on $Q \times \mathbb{R}^d \times [0, \infty)$ together with `continuous_H_pm`.
- **Arbitrary choice / junk values:** None. Uses `HasFDerivAt` directly (no junk `fderiv`), and no Bochner integral, division, or `Classical.choose`.

## Comparison and checks

- **Source against note:** `vault/Papers/GomesUcer2026/GU-Problem-Setting.md` matches Problem 1 (`main.tex` ll. 204–219) and accurately documents all conventions and the 30 November 2026 change to `aemeasurable_H`.
- **Note against Lean:** Every bullet in the note's Statement matches the corresponding field of `ProblemSetting` and `dotFunctional`.
- **Vacuity:** Non-vacuous ($T = 1$, $H \equiv 0$, $D_p H \equiv 0$, $m_0 \equiv 1$, $u_T \equiv 0$ satisfy all 11 fields).
- **Mechanical warnings (`mfg.py coherence`):** None for `GU-Problem-Setting`.

Verdict: PASS
