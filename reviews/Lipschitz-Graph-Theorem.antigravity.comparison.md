# Fidelity audit: `Lipschitz-Graph-Theorem`

- **Note:** `vault/PDEBase/Control/Lipschitz-Graph-Theorem.md` (`Lipschitz-Graph-Theorem`)
- **Lean declaration:** `PDEBase.Control.lipschitzGraph_projectedMatherSet` in `Challenges/PDEBase/Control/MatherMeasures.lean:148-158`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `1c7b97ae422fb06701c2e7a68adbe80b3f63ba6a1f2289a2bd48dbeb848f46ae`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.16 (`thm: Lipschitz graph thm 2`, lines 577–591; proof lines 593–644) under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1, 2, and 8 of 13 December 2026, lines 883, 884, 890)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ for some $\theta > 0$ (equivalently $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$).
2. **Cell-problem solution (`chapter-weakkam.tex:579`):** $u \in \mathrm{Lip}(\mathbb{T}^n)$ is a solution to `eq: cell weak KAM` for $P = 0$: $H(x, Du) = \overline{H}(0)$ in $\mathbb{T}^n$.
3. **Conclusion (`chapter-weakkam.tex:580-590`):** There exists $C > 0$ depending only on $H$ (independent of $u$) such that:
   - (i) for all $x \in \mathcal{M}_0$ and $y \in \mathbb{T}^n$, $\lvert u(y) - u(x) - Du(x) \cdot (y - x) \rvert \le C \lvert y - x \rvert^2$ (implicitly asserting $u$ is differentiable at $x \in \mathcal{M}_0$);
   - (ii) for all $x, y \in \mathcal{M}_0$, $\lvert Du(x) - Du(y) \rvert \le C \lvert x - y \rvert$.

## Exact Lean signature

```lean
theorem lipschitzGraph_projectedMatherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    ∃ C : ℝ, ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ), Continuous u → IsPeriodic u →
      IsCellSolution (hamOfTonelli L) 0 c u →
        (∀ x ∈ projectedMatherSet L, DifferentiableAt ℝ u x ∧
          ∀ y : EuclideanSpace ℝ (Fin n),
            |u y - u x - inner ℝ (gradient u x) (y - x)| ≤ C * ‖y - x‖ ^ 2) ∧
        ∀ x ∈ projectedMatherSet L, ∀ y ∈ projectedMatherSet L,
          ‖gradient u x - gradient u y‖ ≤ C * ‖x - y‖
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
| `c : ℝ` (quantified after `∃ C`) | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2; owner decision 8)` | Effective Hamiltonian constant $c = \overline{H}(0)$, uniquely forced by `IsCellSolution`, quantified after `∃ C` so `C` depends only on `L`. |
| `u : EuclideanSpace ℝ (Fin n) → ℝ` (quantified after `∃ C`) | `source` | Cell-problem solution $u$ (`chapter-weakkam.tex:579`), quantified after `∃ C` per owner decision 8. |
| `Continuous u` (inside conclusion) | `source` | Continuity of $u$; under `IsPeriodicTonelli L θ`, coercivity of `hamOfTonelli L` forces every continuous periodic viscosity cell solution to be Lipschitz, so `Continuous u` is equivalent to $u \in \mathrm{Lip}(\mathbb{T}^n)$ (and strictly weaker as a hypothesis). |
| `IsPeriodic u` (inside conclusion) | `source` | $\mathbb{Z}^n$-periodicity representing a function on $\mathbb{T}^n$ (`chapter-weakkam.tex:579`). |
| `IsCellSolution (hamOfTonelli L) 0 c u` (inside conclusion) | `source` | $u$ solves the cell problem $H(x, Du) = c$ (`chapter-weakkam.tex:579`), forcing $c = \overline{H}(0)$ per owner decision 2. |

## Evaluation

1. **Constants and witnesses:** `∃ C : ℝ` is quantified before `c` and `u`, so `C` depends only on `L` (and `n, θ`), matching Tran's "depending only on $H$" and owner decision 8 (`docs/proposals/TRAN-CH7-STATEMENTS.md:890`). Omitting `C > 0` is logically equivalent because both RHS terms multiply `C` by nonnegative quantities (`‖y - x‖ ^ 2 ≥ 0`, `‖x - y‖ ≥ 0`), so replacing `C` by `max C 1 > 0` preserves both bounds.
2. **Mathematical truth check (including all $y \in \mathbb{R}^n$):** For $\lVert y - x \rVert \le 1$, Taylor expansion of $C^2$ $L$ along the calibrated orbit through $(x, v) \in \widetilde{\mathcal{M}}_0$ (whose speed is bounded uniformly in $L$ by Lemma 7.13) plus the Euler–Lagrange equation gives $\lvert u(y) - u(x) - Du(x) \cdot (y - x) \rvert \le C_1 \lVert y - x \rVert^2$. For $\lVert y - x \rVert \ge 1$, uniform coercivity of $H = \mathrm{hamOfTonelli}(L)$ gives a uniform Lipschitz constant $R_L$ for every cell solution $u$, hence $\lvert u(y) - u(x) - Du(x) \cdot (y - x) \rvert \le R_L \sqrt{n} + R_L \lVert y - x \rVert \le R_L (\sqrt{n} + 1) \lVert y - x \rVert^2$. Thus (i) holds for all $y \in \mathbb{R}^n$ with $C$ depending only on $L$, and (ii) follows from (i) verbatim as in Tran's proof (and is equivalent to the torus-distance Lipschitz bound since `projectedMatherSet L` is $\mathbb{Z}^n$-invariant and `gradient u` is $\mathbb{Z}^n$-periodic). Holds trivially for $n = 0$.
3. **Junk values & vacuity:** `DifferentiableAt ℝ u x` is stated explicitly for every $x \in \mathrm{projectedMatherSet}\ L$, ensuring `gradient u x` in both (i) and (ii) is genuine everywhere with no `fderiv` fallback. Non-vacuous: Mather measures exist for every periodic Tonelli Lagrangian (`isLeast_integral_flowInvariant`), so `projectedMatherSet L` is nonempty; for $L(x, v) = \frac12 \lVert v \rVert^2$, $\mathcal{M}_0 = \mathbb{R}^n$.
4. **Note and coherence checks:** `vault/PDEBase/Control/Lipschitz-Graph-Theorem.md` matches the Lean declaration and documents owner decision 8 and misprint row 77 accurately (minor non-blocking note: cites proof lines 594–651 vs actual 593–644). `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
