Verdict: PASS
Rechecked on 19 December 2026; the Lean statement is unchanged, and the vault note now explicitly documents `AEMeasurable` on non-complete spaces (with the Wiener-space `W_t + 1_A` example) and the p. 15 citation.

## Source & Premises Reconstruction

The source is B. Øksendal, *Stochastic Differential Equations* (6th edition, 2003 / 6th corrected printing 2013; `MR2001996`), Section 2.2, printed pp. 12–15:
- Definition 2.2.1 (p. 12): Fix $x \in \mathbb{R}^n$, define the heat kernel $p(t, x, y) = (2\pi t)^{-n/2} \exp(-\lvert x - y \rvert^2 / (2t))$ for $t > 0$ (with $p(0, x, y)\,dy = \delta_x(y)$), and define finite-dimensional distributions (2.2.1)–(2.2.2) for $0 \le t_1 \le \cdots \le t_k$. A process $\{B_t\}_{t \ge 0}$ on a probability space $(\Omega, \mathcal{F}, P^x)$ satisfying (2.2.2) is a (version of) $n$-dimensional Brownian motion started at $x$; Øksendal observes $P^x(B_0 = x) = 1$.
- Continuous-path convention (pp. 13–14, via Kolmogorov's continuity theorem, Theorem 2.2.3): "From now on we will assume that $B_t$ is such a continuous version."
- Coordinate characterization (2.2.15, p. 15): "If $B_t = (B_t^{(1)}, \dots, B_t^{(n)})$ is $n$-dimensional Brownian motion, then the 1-dimensional processes $\{B_t^{(j)}\}_{t \ge 0}$, $1 \le j \le n$ are independent, 1-dimensional Brownian motions."

## Comparison: Vault Note vs. Lean Declarations

In `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean`, `vault/AnalysisBase/Stochastic/Brownian-Motion.md` documents:
- `IsPreBrownianMotion {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (P : Measure Ω) : Prop` with fields `isPreBrownianReal_coord : ∀ i, IsPreBrownianReal (fun t ω ↦ B t ω i - x i) P` and `iIndepFun_coord : iIndepFun (fun i ω t ↦ B t ω i) P` (plus constructor `.mk` and projections `.isPreBrownianReal_coord`, `.iIndepFun_coord`).
- `IsBrownianMotion {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (P : Measure Ω) : Prop extends IsPreBrownianMotion B x P` with field `cont : ∀ᵐ ω ∂P, Continuous (B · ω)` (plus `.mk`, `.toIsPreBrownianMotion`, `.cont`).

Both predicates match the vault note and Øksendal Definition 2.2.1 / (2.2.15) under the recorded coordinate-form ruling ST1.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}`, `[MeasurableSpace Ω]` | source | Measurable sample space $(\Omega, \mathcal{F})$ of Øksendal Definition 2.2.1. |
| `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ in Definition 2.2.1. |
| `(B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Process indexed by `ℝ≥0` (matching Mathlib's `IsPreBrownianReal`) valued in Euclidean $\mathbb{R}^n$. |
| `(x : EuclideanSpace ℝ (Fin n))` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Starting point $x \in \mathbb{R}^n$ passed as a parameter rather than written on the measure $P^x$. |
| `(P : Measure Ω)` | source | Measure $P$ on $(\Omega, \mathcal{F})$; `iIndepFun` forces `IsProbabilityMeasure P` (even when `n = 0`). |
| `isPreBrownianReal_coord : ∀ i, IsPreBrownianReal (fun t ω ↦ B t ω i - x i) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Coordinate form (2.2.15): each shifted coordinate has the finite-dimensional laws of real Brownian motion started at $0$. |
| `iIndepFun_coord : iIndepFun (fun i ω t ↦ B t ω i) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Coordinate form (2.2.15): the $n$ coordinate processes are mutually independent (as maps into `ℝ≥0 → ℝ` with product $\sigma$-algebra). |
| `cont : ∀ᵐ ω ∂P, Continuous (B · ω)` (in `IsBrownianMotion`) | source | Continuous-path convention adopted by Øksendal on pp. 13–14 (a.e. continuity for the Euclidean path, equivalent to a.e. continuity of each coordinate). |

*(The associated constructors `.mk` and projections `.isPreBrownianReal_coord`, `.iIndepFun_coord`, `.toIsPreBrownianMotion`, `.cont` introduce no additional binders or hypotheses beyond these fields.)*

## Definition Verdicts

1. **Body:** Clean and exact. `IsPreBrownianReal` encodes all finite-dimensional centred Gaussian laws with covariance `min s t` via Mathlib's `HasLaw` (requiring `AEMeasurable` rather than strict measurability; on a complete space as in Øksendal pp. 8–9 these coincide, while on a non-complete space e.g. Wiener space with `B_t = W_t + 1_A` for non-Borel `A ⊆ N` of measure `0`, `B_0` need not be measurable — now documented explicitly in the note's Statement and Fidelity sections), and subtracting the constant `x i` commutes with independence of coordinate paths (`fun i ω t ↦ B t ω i` vs. `fun i ω t ↦ B t ω i - x i`). `cont` asks `∀ᵐ ω ∂P, Continuous (B · ω)` in the Euclidean topology, matching coordinatewise a.s. continuity since `Fin n` is finite.
2. **Carrier or type:** Both `IsPreBrownianMotion` and `IsBrownianMotion` are `Prop`-valued structures on arbitrary `(Ω, mΩ, P)`, `n : ℕ`, `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)`, and `x : EuclideanSpace ℝ (Fin n)`.
3. **Well-definedness independently of representatives:** `IsPreBrownianReal` and `iIndepFun` are invariant under modifications (`∀ t, B t =ᵐ[P] C t` for `IsPreBrownianReal`, and `P`-a.e. path equality for `iIndepFun`); `cont` intentionally distinguishes continuous versions from discontinuous modifications, matching Øksendal Definition 2.2.2 and Exercise 2.9.
4. **Characterization vs. consistency:** Characterizes Øksendal Definition 2.2.1 in the coordinate form (2.2.15) (and the continuous version of pp. 13–14 for `IsBrownianMotion`). Because the $n$-dimensional heat kernel factors as the product of $n$ one-dimensional heat kernels, independent real pre-Brownian coordinates give exactly the joint laws (2.2.2), force `IsProbabilityMeasure P` (from `iIndepFun`), and force `B 0 = x` $P$-a.s. (from `IsPreBrownianReal.eval_zero_ae_eq_zero`). For `n = 0`, `EuclideanSpace ℝ (Fin 0)` is a singleton so `B 0 = x` and continuity are trivial while `iIndepFun_coord` still requires `IsProbabilityMeasure P` (consistent with `p(t, x, y)` integrating to $1$ over $\mathbb{R}^0$).
5. **Dependence on arbitrary choices / junk values:** None. Neither definition uses `Classical.choose` or any junk-value convention.

## Mechanical Warnings

`mfg.py coherence` reports no warnings for `Brownian-Motion`.
