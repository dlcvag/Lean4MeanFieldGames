# Fidelity Comparison: `FGU-Strong-Transport-Condition`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Definition 1.2 (`def:strong`), lines 261–262 and item 2, equation `def:transport-strong`, lines 270–276):

- **Parameters:**
  - Spatial dimension $d \in \mathbb{N}$ and torus $\mathbb{T}^d$.
  - Extended flux $J : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R}^d$ (`a:mDpHat0`), density $m : \mathbb{T}^d \to \mathbb{R}^+_0$, and spatial weak gradient $Du : \mathbb{T}^d \to \mathbb{R}^d$.
- **Definition:**
  The transport condition of a strong solution holds in the sense that $m \in L^1(\mathbb{T}^d)$, $J(\cdot, Du, m) \in L^1(\mathbb{T}^d; \mathbb{R}^d)$, and for all $\varphi \in C^\infty(\mathbb{T}^d)$ (`def:transport-strong`, line 272):
  $$\int_{\mathbb{T}^d} \bigl[(m(x) - 1)\varphi(x) + J(x, Du(x), m(x)) \cdot D\varphi(x)\bigr] \, dx = 0.$$

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(J : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))` | `source` | Extended flux $J(x, p, m)$ from (H3) (`a:mDpHat0`) or Remark 2.6 (`rmk:implied-a`). |
| `(Du : Fin d → (Fin d → ℝ) → ℝ)` | `source` | Coordinate weak partial derivatives $Du = (\partial_1 u, \dots, \partial_d u)$. |
| `(m : (Fin d → ℝ) → ℝ)` | `source` | Density function $m(x)$ on the coordinate model. |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** `IsStrongSolutionTransport J Du m` conjoins `Integrable m (volume.restrict (UnitCube d))`, `Integrable (fun x => J x (fun i => Du i x) (m x)) (volume.restrict (UnitCube d))`, and the weak transport equation `∫ x in UnitCube d, ((m x - 1) * φ x + J x (fun i => Du i x) (m x) ⬝ᵥ fun i => partialDeriv i φ x) = 0` for all `φ` satisfying `SmoothPeriodic φ`, matching `def:strong` (line 261) and `def:transport-strong` (lines 271–274), as recorded in `docs/SPEC_CHANGES.md` ("4 November 2026: FGU periodic weak derivative and solution definitions").
2. **Verdict on Carrier/Type (`PASS`):** `IsStrongSolutionTransport` is a `Prop`-valued predicate on `J, Du, m` factored out of `IsStrongSolution`.
3. **Verdict on Representative Independence (`PASS`):** Both `Integrable` clauses and the set integral over `UnitCube d` are invariant under modifying `m` or `Du` on any Lebesgue-null subset of `UnitCube d`.
4. **Verdict on Characterizing the Source Concept (`PASS`):** Together with the ambient requirements of `IsStrongSolution` and the identification of `J` with $m D_p H$ in the main theorem hypotheses (`simpleFlux DpH` or `LimitingFlux DpH J`), `IsStrongSolutionTransport` characterizes item 2 of Definition 1.2 (`def:strong`).
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** Because `m` and `x ↦ J x (Du x) (m x)` are explicitly required to be `Integrable` on the finite-measure set `UnitCube d`, and every `SmoothPeriodic φ` has continuous (hence bounded on `UnitCube d`) values and partial derivatives `partialDeriv i φ`, the integrand in `IsStrongSolutionTransport` is always Bochner integrable and never hits the Bochner-integral `0` junk value, nor does `partialDeriv i φ` ever hit the `fderiv = 0` junk value.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
