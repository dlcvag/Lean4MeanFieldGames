# Fidelity audit: `Projected-Mather-Subset-Aubry`

- **Note:** `vault/PDEBase/Control/Projected-Mather-Subset-Aubry.md` (`Projected-Mather-Subset-Aubry`)
- **Lean declaration:** `PDEBase.Control.projectedMatherSet_subset_projectedAubrySet` in `Challenges/PDEBase/Control/MatherMeasures.lean:230-234`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `d3cbcb785e3a96fd45a23eefe3e7c6541527e4a554757e3a4e0e9544e81b0279`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.45 (`thm: Mather subset Aubry`, lines 1970–1976; proof lines 1979–2005), under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30)
- **Rulings / findings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1 and 2 of 13 December 2026, lines 883–884) and `paper_registry/Tran2021.toml` (`TRAN-THM-7-45-ALPHA-LIMIT`, lines 120–127)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ for some $\theta > 0$ (equivalently $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$).
2. **Conclusion (`chapter-weakkam.tex:1974`):** $\mathcal{M}_0 \subset \mathcal{A}$ (at $P = 0$). (Tran's printed proof has an unjustified $\alpha$-limit claim at line 1985, recorded in `TRAN-THM-7-45-ALPHA-LIMIT`, while the theorem statement itself is true.)

## Exact Lean signature

```lean
theorem projectedMatherSet_subset_projectedAubrySet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    projectedMatherSet L ⊆ projectedAubrySet (hamOfTonelli L) c
```

## Binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{T}^n$. |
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

1. **Constants and witnesses:** None; direct set inclusion `projectedMatherSet L ⊆ projectedAubrySet (hamOfTonelli L) c`.
2. **Mathematical truth & junk values:** Mathematically true (for any Mather measure $\mu$, $\mu$-a.e. point of its support is recurrent by Poincaré recurrence and has a calibrated orbit by Lemma 7.12, hence lies in $\mathcal{A}$ via the loop characterization; density of recurrent points and closedness of $\mathcal{A}$ give $\mathcal{M}_0 \subseteq \mathcal{A}$; holds trivially for $n = 0$). Both sets are $\mathbb{Z}^n$-invariant lifts to $\mathbb{R}^n$ per owner decision 1. Under `IsPeriodicTonelli L θ` and `hc`, `periodicMetricSubsolution` has a nonempty bounded-above set of differences and `hamOfTonelli` avoids fallbacks.
3. **Vacuity:** Non-vacuous and non-trivial: for $L(x, v) = \frac12 \lVert v \rVert^2 + V(x)$ with periodic $V \ge 0$ vanishing precisely on $\mathbb{Z}^n$, both sets equal $\mathbb{Z}^n$, a nonempty proper subset of $\mathbb{R}^n$.
4. **Note and coherence checks:** `vault/PDEBase/Control/Projected-Mather-Subset-Aubry.md` matches the Lean declaration, owner decisions 1–2, and finding `TRAN-THM-7-45-ALPHA-LIMIT` accurately. `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
