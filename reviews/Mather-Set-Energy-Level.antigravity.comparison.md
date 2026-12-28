# Fidelity audit: `Mather-Set-Energy-Level`

- **Note:** `vault/PDEBase/Control/Mather-Set-Energy-Level.md` (`Mather-Set-Energy-Level`)
- **Lean declaration:** `PDEBase.Control.matherSet_subset_energyLevel` in `Challenges/PDEBase/Control/MatherMeasures.lean:106-112`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `040b8c8d37fd39ea807d608c30a7ca51db1669c4d00fb9234f22b7e7c0c6e9d1`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Lemma 7.13 (lines 455–461; proof lines 463–470), under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1 and 2 of 13 December 2026, lines 883–884)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ for some $\theta > 0$ (equivalently $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$).
2. **Conclusion (`chapter-weakkam.tex:459`):**
   $$\widetilde{\mathcal{M}}_0 \subset \left\{ (x, v) \in \mathbb{T}^n \times \mathbb{R}^n : H(x, D_v L(x, v)) = \overline{H}(0) \right\}.$$

## Exact Lean signature

```lean
theorem matherSet_subset_energyLevel {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    matherSet L ⊆
      {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        hamOfTonelli L z.1 (DvL L z.1 z.2) = c}
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{T}^n \times \mathbb{R}^n$. |
| `{θ : ℝ}` | `standing` | Uniform convexity / Hessian bound constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex:27-28`). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ in `eq: L weak KAM` (`chapter-weakkam.tex:24-30`). |
| `hL.theta_pos : 0 < θ` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta > 0$ (`chapter-weakkam.tex:27`). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | Field of `IsPeriodicTonelli L θ`: $\mathbb{Z}^n$-periodicity in position (`chapter-weakkam.tex:27`). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | Field of `IsPeriodicTonelli L θ`: $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex:27`). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | Field of `IsPeriodicTonelli L θ`: $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex:28`). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | Field of `IsPeriodicTonelli L θ`: $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex:28`). |
| `{c : ℝ}` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2)` | Effective Hamiltonian constant $c = \overline{H}(0)$ introduced via `IsCellConstant` rather than `effectiveHamiltonian`. |
| `(hc : IsCellConstant (hamOfTonelli L) 0 c)` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2)` | Existence of a continuous $\mathbb{Z}^n$-periodic cell solution at $c$, which uniquely forces $c = \overline{H}(0)$. |

## Evaluation

1. **Constants and witnesses:** None; direct set inclusion.
2. **Mathematical truth & junk values:** Mathematically true (Lemma 7.13: a continuous periodic cell solution `u` from `hc` calibrates every orbit in `matherSet L`, so `u` is differentiable at `z.1` with `Du(z.1) = DvL L z.1 z.2` and `H(z.1, DvL L z.1 z.2) = c`; holds trivially for $n = 0$). Under `IsPeriodicTonelli L θ`, `DvL` is the genuine partial velocity gradient and `velOfMom`/`hamOfTonelli` avoid fallback branches; both sides are $\mathbb{Z}^n$-invariant in `z.1` (matching owner decision 1 for lifted Mather sets).
3. **Vacuity:** Non-vacuous since `matherSet L` is nonempty (`isLeast_integral_flowInvariant`); for $L(x, v) = \frac12 \lVert v \rVert^2$, $c = 0$, $\widetilde{\mathcal{M}}_0 = \mathbb{R}^n \times \{0\}$, and the energy level $\{H(x, D_v L(x, v)) = 0\}$ equals $\mathbb{R}^n \times \{0\}$ sharply.
4. **Note and coherence checks:** `vault/PDEBase/Control/Mather-Set-Energy-Level.md` matches the Lean declaration and rulings accurately (minor non-blocking note: cites proof lines 464–471 vs actual 463–470). `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
