# Fidelity audit: `Closed-Minimizing-Lipschitz-Graph`

- **Note:** `vault/PDEBase/Control/Closed-Minimizing-Lipschitz-Graph.md` (`Closed-Minimizing-Lipschitz-Graph`)
- **Lean declaration:** `PDEBase.Control.closed_minimizing_lipschitzGraph` in `Challenges/PDEBase/Control/MatherMeasures.lean:194-209`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `163072bfc0bd974cdc7c4f7d719d332b4932f5a2ee4a784edd3063f075458807`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Theorem 7.21 (`thm: weak invariance Lip graph`, lines 792–797; proof lines 799–820), referring to Theorem 7.19 (lines 760–767), Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30), and holonomic class $\mathcal{F}$ (lines 656–661)
- **Rulings / findings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1, 2, 3, and 5 of 13 December 2026, lines 883–887) and `paper_registry/Tran2021.toml` (`TRAN-LEM-7-20-CONSTANT`, `TRAN-LEM-7-17-INTEGRABILITY`)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ for some $\theta > 0$ on $\mathbb{T}^n \times \mathbb{R}^n$; equivalently, the Legendre Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ satisfies $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$.
2. **Settings of Theorem 7.19 (`chapter-weakkam.tex:760-767`):** $\nu \in \mathcal{F} \subset \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ is a holonomic probability measure (on `TorusPhase n` per owner decision 1, with $\int \lVert v \rVert \, d\nu < \infty$ required under owner decision 3 / `TRAN-LEM-7-17-INTEGRABILITY`) satisfying $\overline{H}(0) = -\int_{\mathbb{T}^n \times \mathbb{R}^n} L(x, v) \, d\nu(x, v)$ (implicitly $L \in L^1(\nu)$).
3. **Cell-problem solution (`chapter-weakkam.tex:794`):** $u \in \mathrm{Lip}(\mathbb{T}^n)$ is a solution to `eq: cell 0`, i.e., $H(x, Du) = \overline{H}(0)$ in $\mathbb{T}^n$ (forward reference to line 907, misprint row 70).
4. **Conclusions (`chapter-weakkam.tex:795-796`):** (i) For $(x, v) \in \mathrm{spt}(\nu)$, $u$ is differentiable at $x$ and $Du(x) = D_v L(x, v)$; (ii) $\nu$ is supported on a Lipschitz graph in $\mathbb{T}^n \times \mathbb{R}^n$. (Tran's printed proof uses the false Lemma 7.20; owner decision 5 retains Theorem 7.21 as printed and permits an alternative valid proof route.)

## Exact Lean signature

```lean
theorem closed_minimizing_lipschitzGraph {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 c u)
    {ν : MeasureTheory.ProbabilityMeasure (TorusPhase n)}
    (hν : IsClosedMeasure (ν : MeasureTheory.Measure (TorusPhase n)))
    (hνL : MeasureTheory.Integrable (torusLagrangian L)
      (ν : MeasureTheory.Measure (TorusPhase n)))
    (hmin : ∫ q, torusLagrangian L q ∂(ν : MeasureTheory.Measure (TorusPhase n)) = -c) :
    (∀ z ∈ torusPhaseProj n ⁻¹' (ν : MeasureTheory.Measure (TorusPhase n)).support,
      DifferentiableAt ℝ u z.1 ∧ gradient u z.1 = DvL L z.1 z.2) ∧
    ∃ C : ℝ, ∀ z ∈ torusPhaseProj n ⁻¹' (ν : MeasureTheory.Measure (TorusPhase n)).support,
      ∀ w ∈ torusPhaseProj n ⁻¹' (ν : MeasureTheory.Measure (TorusPhase n)).support,
        ‖z.2 - w.2‖ ≤ C * ‖z.1 - w.1‖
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
| `{c : ℝ}` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2)` | Effective Hamiltonian constant $c = \overline{H}(0)$, uniquely determined by the given cell solution $u$. |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Cell-problem solution $u$ (`chapter-weakkam.tex:794`). |
| `(hu_cont : Continuous u)` | `source` | Continuity of $u$; under `IsPeriodicTonelli L θ`, coercivity of `hamOfTonelli L` forces every continuous periodic viscosity cell solution to be Lipschitz, so `Continuous u` is equivalent to $u \in \mathrm{Lip}(\mathbb{T}^n)$ (and strictly weaker as a hypothesis). |
| `(hu_per : IsPeriodic u)` | `source` | $\mathbb{Z}^n$-periodicity representing a function on $\mathbb{T}^n$ (`chapter-weakkam.tex:794`). |
| `(hu : IsCellSolution (hamOfTonelli L) 0 c u)` | `source` | $u$ solves the cell problem $H(x, Du) = c$ (`chapter-weakkam.tex:794`), which also forces $c = \overline{H}(0)$ per owner decision 2. |
| `{ν : MeasureTheory.ProbabilityMeasure (TorusPhase n)}` | `source` | Probability measure $\nu \in \mathcal{P}(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex:762`; `TorusPhase n` per owner decision 1, `docs/proposals/TRAN-CH7-STATEMENTS.md:883`). |
| `hν.1 : MeasureTheory.Integrable (fun q : TorusPhase n => ‖q.2‖) ↑ν` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 3; paper_registry/Tran2021.toml, TRAN-LEM-7-17-INTEGRABILITY)` | First conjunct of `IsClosedMeasure`: speed integrability $\int \lVert v \rVert \, d\nu < \infty$. |
| `hν.2 : ∀ φ, ContDiff ℝ 1 φ → IsPeriodic φ → ∫ q, inner ℝ q.2 (gradient φ (torusSection n q.1)) ∂↑ν = 0` | `source` | Second conjunct of `IsClosedMeasure`: holonomic constraint $\int v \cdot D\varphi(x) \, d\nu = 0$ for all $\varphi \in C^1(\mathbb{T}^n)$ (`chapter-weakkam.tex:658`). |
| `(hνL : MeasureTheory.Integrable (torusLagrangian L) ↑ν)` | `source` | Faithful encoding of the finite integral $-\int L \, d\nu = \overline{H}(0)$ (`chapter-weakkam.tex:764`), excluding Lean's `0`-value fallback for non-integrable Bochner integrals. |
| `(hmin : ∫ q, torusLagrangian L q ∂↑ν = -c)` | `source` | Minimizing action identity $\overline{H}(0) = -\int L \, d\nu$ (`chapter-weakkam.tex:764`). |

## Evaluation

1. **Constants and witnesses:** The single existential constant `C : ℝ` in the Lipschitz graph bound is quantified inside the conclusion, matching Tran's statement ("supported on a Lipschitz graph in $\mathbb{T}^n \times \mathbb{R}^n$", making no independence claim, consistent with owner decision 8).
2. **Equivalence of lifted Lipschitz graph condition:** Because `torusPhaseProj n ⁻¹' (↑ν).support` is $\mathbb{Z}^n$-invariant in the position coordinate, `‖z.2 - w.2‖ ≤ C * ‖z.1 - w.1‖` on the lifted preimage is logically equivalent to `‖v - w‖ ≤ C * dist_{𝕋ⁿ}([x], [y])` on `(↑ν).support`: minimizing over integer translates $x + k$ gives the torus distance (and forces $v = w$ when $[x] = [y]$), while `dist_{𝕋ⁿ}([x], [y]) ≤ ‖x - y‖` gives the converse.
3. **Mathematical truth & junk values:** Mathematically true (Mañé / Bernard / Fathi–Siconolfi; holds trivially for $n = 0$). Owner decision 5 authorizes proving it without Tran's faulty Lemma 7.20 route. `Measure.support` is Mathlib's topological support. `DifferentiableAt ℝ u z.1` accompanies `gradient u z.1`, and `ContDiff ℝ 2 (Function.uncurry L)` ensures `DvL L z.1 z.2` is genuine everywhere; `hνL` and `hν.1` eliminate Bochner-integral `0` fallbacks.
4. **Vacuity:** Non-vacuous: $L(x, v) = \frac12 \lVert v \rVert^2$, $c = 0$, $u = 0$, $\nu = \delta_{([0], 0)}$ satisfies all hypotheses. Non-trivial: $\mathrm{Leb}_{\mathbb{T}^1} \otimes \frac12(\delta_1 + \delta_{-1})$ is closed with non-graph support and is properly excluded by `hmin` ($\int L \, d\nu = \frac12 \ne 0$).
5. **Note and coherence checks:** `vault/PDEBase/Control/Closed-Minimizing-Lipschitz-Graph.md` matches the Lean declaration and documents owner decisions 2 and 5, `TRAN-LEM-7-20-CONSTANT`, and misprint rows 70, 78, and 79. `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
