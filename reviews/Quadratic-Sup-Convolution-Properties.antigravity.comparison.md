# Fidelity audit: `Quadratic-Sup-Convolution-Properties`

- **Note:** `vault/AnalysisBase/Convex/Quadratic-Sup-Convolution-Properties.md`
- **Lean declarations:**
  - `AnalysisBase.Convex.quadraticSupConvolution_bounds`
  - `AnalysisBase.Convex.convexOn_quadraticSupConvolution_add_sq`
  - `AnalysisBase.Convex.quadraticSupConvolution_isSupergradient_norm_le_and_shift`
  - `AnalysisBase.Convex.quadraticInfConvolution_eq_neg_quadraticSupConvolution`
- **Challenge:** `Challenges/AnalysisBase/Convex/QuadraticSupConvolution.lean` (lines 25–60) and `Challenges/AnalysisBase/Convex/QuadraticSupConvolution.json`
- **Implementation:** `lean/AnalysisBase/Convex/QuadraticSupConvolution.lean` (lines 44–160) and `lean/AnalysisBase/Convex/QuadraticSupConvolutionDifferentials.lean` (lines 166–240)
- **Fingerprint:** `c4d402de2a0446e1561e7b2306a6f0895e3f2b8f6ba23b22f2cc14e40bc0a93d`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix F, remark after Definition F.1 (`appendix-sup-convolution.tex`, lines 39–43) and Proposition F.2 (`prop: properties of sup-convolutions`, lines 46–61; proof lines 66–109), using Definition F.1 (lines 22–35).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-sup-convolution.tex` (lines 22–61):
- **Definition F.1 (lines 22–35):** For bounded $u : \mathbb{R}^n \to \mathbb{R}$ and $\varepsilon > 0$,
  $$u^\varepsilon(x) = \sup_{y \in \mathbb{R}^n}\left(u(y) - \frac{|y - x|^2}{2\varepsilon}\right), \qquad u_\varepsilon(x) = \inf_{y \in \mathbb{R}^n}\left(u(y) + \frac{|y - x|^2}{2\varepsilon}\right).$$
- **Duality identity (lines 39–43):** For $x \in \mathbb{R}^n$, $u_\varepsilon(x) = -(-u)^\varepsilon(x)$.
- **Proposition F.2 (lines 46–61):** Assume $u : \mathbb{R}^n \to \mathbb{R}$ is upper semicontinuous in $\mathbb{R}^n$, $\varepsilon > 0$, and there exists $M > 0$ such that $\|u\|_{L^\infty(\mathbb{R}^n)} \le M$ (pointwise $|u(y)| \le M$ for all $y \in \mathbb{R}^n$, as used in lines 69 and 73). Then:
  - (i) $-M \le u(x) \le u^\varepsilon(x) \le M$ for all $x \in \mathbb{R}^n$;
  - (ii) $x \mapsto u^\varepsilon(x) + \frac{|x|^2}{2\varepsilon}$ is convex in $\mathbb{R}^n$;
  - (iii) if $p \in D^+ u^\varepsilon(x)$ for some $x \in \mathbb{R}^n$, then $|p| \le 2\sqrt{M/\varepsilon}$ and $p \in D^+ u(x + \varepsilon p)$.

## Binder and hypothesis audit

### `quadraticInfConvolution_eq_neg_quadraticSupConvolution`

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `ε` | `(ε : ℝ)` | source | Parameter $\varepsilon$; holds unconditionally for all $\varepsilon \in \mathbb{R}$, generalizing $\varepsilon > 0$. |
| `u` | `(u : EuclideanSpace ℝ (Fin n) → ℝ)` | source | Function $u : \mathbb{R}^n \to \mathbb{R}$; holds without boundedness via `Real.sInf_def`. |
| `x` | `(x : EuclideanSpace ℝ (Fin n))` | source | Evaluation point $x \in \mathbb{R}^n$. |

### `quadraticSupConvolution_bounds` and `convexOn_quadraticSupConvolution_add_sq`

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient dimension $n$. |
| `ε` | `{ε : ℝ}` | source | Regularization parameter $\varepsilon$. |
| `M` | `{M : ℝ}` | source | Uniform bound $M$ on $u$ (drops the unneeded strictness $M > 0$; $M \ge 0$ follows from `hbound`). |
| `hε` | `(hε : 0 < ε)` | source | Positivity $\varepsilon > 0$ from Definition F.1 (line 26). |
| `u` | `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Function $u : \mathbb{R}^n \to \mathbb{R}$ (omitting upper semicontinuity strictly strengthens parts (i) and (ii)). |
| `hbound` | `(hbound : ∀ y, abs (u y) ≤ M)` (written with absolute-value bars in Lean) | source | Pointwise bound $\lvert u(y) \rvert \le M$ for all $y \in \mathbb{R}^n$, matching Tran's $\lVert u \rVert_{L^\infty(\mathbb{R}^n)} \le M$ for a pointwise function. |
| `x` (`quadraticSupConvolution_bounds` only) | `(x : EuclideanSpace ℝ (Fin n))` | source | Evaluation point $x \in \mathbb{R}^n$. |

### `quadraticSupConvolution_isSupergradient_norm_le_and_shift`

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient dimension $n$. |
| `ε` | `{ε : ℝ}` | source | Regularization parameter $\varepsilon$. |
| `M` | `{M : ℝ}` | source | Uniform bound $M$ on $u$ ($M \ge 0$ follows from `hbound`). |
| `hε` | `(hε : 0 < ε)` | source | Positivity $\varepsilon > 0$. |
| `u` | `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Function $u : \mathbb{R}^n \to \mathbb{R}$. |
| `husc` | `(husc : UpperSemicontinuous u)` | source | Upper semicontinuity of $u$ on $\mathbb{R}^n$ (line 47), essential for attainment of the supremum in part (iii). |
| `hbound` | `(hbound : ∀ y, abs (u y) ≤ M)` (written with absolute-value bars in Lean) | source | Pointwise bound $\lvert u(y) \rvert \le M$ for all $y \in \mathbb{R}^n$ (line 48). |
| `x`, `p` | `{x p : EuclideanSpace ℝ (Fin n)}` | source | Point $x \in \mathbb{R}^n$ and supergradient vector $p \in \mathbb{R}^n$ (line 56). |
| `hp` | `(hp : IsSupergradient (quadraticSupConvolution ε u) x p)` | source | Membership $p \in D^+ u^\varepsilon(x)$ (line 56). |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- **Constants:** None are existential. The explicit bound `2 * Real.sqrt (M / ε)` and shift `x + ε • p` match Proposition F.2(iii) (`|p| ≤ 2 √(M/ε)` and `x + ε p`) verbatim. Since `M ≥ 0` (from `|u 0| ≤ M`) and `ε > 0`, `M / ε ≥ 0`, so `Real.sqrt (M / ε)` never takes a negative-input junk value.
- **Definitions in closure:**
  - `quadraticSupConvolution ε u x = ⨆ y, (u y - ‖y - x‖ ^ 2 / (2 * ε))` and `quadraticInfConvolution ε u x = ⨅ y, (u y + ‖y - x‖ ^ 2 / (2 * ε))` (`lean/AnalysisBase/Spec/Convex/QuadraticSupConvolution.lean:30–39`): match Definition F.1. Under `0 < ε` and `∀ y, |u y| ≤ M`, `2 * ε > 0` (no division by zero) and the family is nonempty and bounded above by `M`, so `⨆` in `ℝ` is a genuine finite supremum (never a conditionally complete lattice junk value).
  - `IsSupergradient u x p` (`lean/AnalysisBase/Spec/Convex/FrechetDifferentials.lean:33–34`): `∀ ε > 0, ∀ᶠ h in 𝓝 0, u (x + h) ≤ u x + inner ℝ p h + ε * ‖h‖`, matching Tran's Fréchet superdifferential $D^+ u(x)$ of Definition 1.7.
  - `ConvexOn ℝ Set.univ`: Mathlib's standard convexity on all of $\mathbb{R}^n$.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Satisfiable by $u \equiv 0$, $M = 0$, $\varepsilon = 1$ (and for non-zero supergradients, e.g., $u(x) = \sin(x_0)$ with $M = 1$ when $n \ge 1$). Part (iii) is non-trivial and genuinely needs `UpperSemicontinuous u`: if $u(y) = 1$ for $y \ne 0$ and $u(0) = 0$ on $\mathbb{R}$, then $u^\varepsilon \equiv 1$ so $0 \in D^+ u^\varepsilon(0)$, while $0 \notin D^+ u(0)$.
- **Challenge/implementation match:** `Challenges/AnalysisBase/Convex/QuadraticSupConvolution.lean:28–60` matches `lean/AnalysisBase/Convex/QuadraticSupConvolution.lean:47–49, 125–128, 152–154`, `lean/AnalysisBase/Convex/QuadraticSupConvolutionDifferentials.lean:170–174`, and `Challenges/AnalysisBase/Convex/QuadraticSupConvolution.json:5–8`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-sup-convolution.tex`, lines 39–43 and 46–109; omission of `UpperSemicontinuous` in parts 1–2; pointwise bound vs $L^\infty$ notation; `ConvexOn ℝ Set.univ`), and vacuity check accurately match all four Lean declarations and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Quadratic-Sup-Convolution-Properties` (the note links to both Lean dependencies: `[[Frechet-Supergradient]]` and `[[Quadratic-Sup-Convolution]]`).
