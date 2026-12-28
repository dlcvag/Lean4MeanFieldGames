# Fidelity audit: `Projected-Mather-Set-Second-Difference`

- **Note:** `vault/PDEBase/Control/Projected-Mather-Set-Second-Difference.md` (`Projected-Mather-Set-Second-Difference`)
- **Lean declaration:** `PDEBase.Control.secondDifference_le_projectedMatherSet` in `Challenges/PDEBase/Control/MatherMeasures.lean:134-140`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `f833c04de86ef9d3f4725c387a1ec30e53cbc6322479feb6c3bf91b37f8dab4c`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.15 (`thm: Lipschitz graph thm 1`, lines 516–523; proof lines 526–572), under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1, 2, and 8 of 13 December 2026, lines 883, 884, 890)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ for some $\theta > 0$ (equivalently $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$).
2. **Cell-problem solution (`chapter-weakkam.tex:518`):** $u \in \mathrm{Lip}(\mathbb{T}^n)$ solves `eq: cell weak KAM` for $P = 0$.
3. **Conclusion (`chapter-weakkam.tex:519-522`):** There exists $C > 0$ depending only on $H$ (independent of $u$) such that for all $x \in \mathcal{M}_0$ and all $h \in \mathbb{R}^n$,
   $$\lvert u(x + h) + u(x - h) - 2u(x) \rvert \le C \lvert h \rvert^2.$$

## Exact Lean signature

```lean
theorem secondDifference_le_projectedMatherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    ∃ C : ℝ, ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ), Continuous u → IsPeriodic u →
      IsCellSolution (hamOfTonelli L) 0 c u → ∀ x ∈ projectedMatherSet L,
        ∀ h : EuclideanSpace ℝ (Fin n), |u (x + h) + u (x - h) - 2 * u x| ≤ C * ‖h‖ ^ 2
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
| `c : ℝ` (quantified after `∃ C`) | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2; owner decision 8)` | Effective Hamiltonian constant $c = \overline{H}(0)$, forced uniquely by `IsCellSolution`, quantified after `∃ C` so `C` depends only on `L`. |
| `u : EuclideanSpace ℝ (Fin n) → ℝ` (quantified after `∃ C`) | `source` | Cell-problem solution $u$ (`chapter-weakkam.tex:518`), quantified after `∃ C` per owner decision 8. |
| `Continuous u` (inside conclusion) | `source` | Continuity of $u$; equivalent to $u \in \mathrm{Lip}(\mathbb{T}^n)$ under `IsPeriodicTonelli L θ` (and strictly weaker as a hypothesis). |
| `IsPeriodic u` (inside conclusion) | `source` | $\mathbb{Z}^n$-periodicity representing a function on $\mathbb{T}^n$ (`chapter-weakkam.tex:518`). |
| `IsCellSolution (hamOfTonelli L) 0 c u` (inside conclusion) | `source` | $u$ solves $H(x, Du) = c$ (`chapter-weakkam.tex:518`), forcing $c = \overline{H}(0)$ per owner decision 2. |

## Evaluation

1. **Constants and witnesses:** `∃ C : ℝ` is quantified before `c` and `u`, so `C` depends only on `L` (and `n, θ`), matching Tran's "depending only on $H$" and owner decision 8 (`docs/proposals/TRAN-CH7-STATEMENTS.md:890`). Omitting `C > 0` is logically equivalent because `‖h‖ ^ 2 ≥ 0`, so replacing `C` by `max C 1 > 0` preserves the inequality.
2. **Mathematical truth check:** For $\lVert h \rVert \le 1$, calibration on $[0, 1]$ and $[-1, 0]$ plus Taylor expansion of $C^2$ $L$ along orbits in $\widetilde{\mathcal{M}}_0$ (with speed bounded uniformly in $L$ by Lemma 7.13) yields $\lvert u(x + h) + u(x - h) - 2 u(x) \rvert \le C_1 \lVert h \rVert^2$. For $\lVert h \rVert \ge 1$, uniform coercivity of `hamOfTonelli L` gives a uniform Lipschitz constant $R_L$ for every continuous periodic cell solution $u$, so $\lvert u(x + h) + u(x - h) - 2 u(x) \rvert \le 2 \mathrm{osc}(u) \le 2 R_L \sqrt{n} \lVert h \rVert^2$. Holds trivially for $n = 0$.
3. **Junk values & vacuity:** No derivative or integral expressions in the conclusion, so no junk-value traps. Non-vacuous since `projectedMatherSet L` is nonempty (`isLeast_integral_flowInvariant`); non-trivial on mechanical examples where $\mathcal{M}_0 = \mathbb{Z}^n$ and the second-difference bound goes strictly beyond Lipschitz continuity.
4. **Note and coherence checks:** `vault/PDEBase/Control/Projected-Mather-Set-Second-Difference.md` matches the Lean declaration, owner decision 8, and misprint row 76 accurately (minor non-blocking note: cites proof lines 526–573 vs actual 526–572). `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
