# Fidelity audit: `Mather-Set-Calibrated`

- **Note:** `vault/PDEBase/Control/Mather-Set-Calibrated.md` (`Mather-Set-Calibrated`)
- **Lean declaration:** `PDEBase.Control.isCalibrated_matherSet` in `Challenges/PDEBase/Control/MatherMeasures.lean:92-101`
- **Challenge:** `Challenges.PDEBase.Control.MatherMeasures`
- **Fingerprint:** `111fd425832333f024d5039400e21cc48f5a9c24163042c02cbe7762a0c33301`
- **Source:** `literature/books/Tran2021/chapter-weakkam.tex`, Lemma 7.12 (`lem: invariant of points in Mather set`, lines 427–435; proof lines 438–451), under Chapter 7 standing assumptions `eq: H weak KAM` / `eq: L weak KAM` (lines 17–30)
- **Rulings:** `docs/proposals/TRAN-CH7-STATEMENTS.md` (owner decisions 1 and 2 of 13 December 2026, lines 883–884)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Date:** `2026-12-13`

## Premises first (from source)

1. **Chapter 7 standing assumptions (`eq: H weak KAM` / `eq: L weak KAM`, `chapter-weakkam.tex:17-30`):** $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ for some $\theta > 0$ (equivalently $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$).
2. **Cell-problem solution (`chapter-weakkam.tex:429`):** $u \in \mathrm{Lip}(\mathbb{T}^n)$ solves `eq: cell weak KAM` for $P = 0$.
3. **Mather set point and times (`chapter-weakkam.tex:430-431`):** $(x, v) \in \widetilde{\mathcal{M}}_0$ and $t \le t'$.
4. **Conclusion (`chapter-weakkam.tex:432-434`):**
   $$u(\pi(\Phi_{t'}(x, v))) - u(\pi(\Phi_t(x, v))) = \int_t^{t'} \left(L(\Phi_s(x, v)) + \overline{H}(0)\right) ds.$$

## Exact Lean signature

```lean
theorem isCalibrated_matherSet {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 c u)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ matherSet L)
    {t t' : ℝ} (htt' : t ≤ t') :
    u (eulerLagrangeFlow L t' z).1 - u (eulerLagrangeFlow L t z).1 =
      ∫ s in t..t', (L (eulerLagrangeFlow L s z).1 (eulerLagrangeFlow L s z).2 + c)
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
| `{c : ℝ}` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2)` | Effective Hamiltonian constant $c = \overline{H}(0)$, forced uniquely by the cell solution $u$. |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Cell-problem solution $u$ (`chapter-weakkam.tex:429`). |
| `(hu_cont : Continuous u)` | `source` | Continuity of $u$; equivalent to $u \in \mathrm{Lip}(\mathbb{T}^n)$ under `IsPeriodicTonelli L θ` (and strictly weaker as a hypothesis). |
| `(hu_per : IsPeriodic u)` | `source` | $\mathbb{Z}^n$-periodicity representing a function on $\mathbb{T}^n$ (`chapter-weakkam.tex:429`). |
| `(hu : IsCellSolution (hamOfTonelli L) 0 c u)` | `source` | $u$ solves the cell problem $H(x, Du) = c$ (`chapter-weakkam.tex:429`), fixing $c = \overline{H}(0)$ per owner decision 2. |
| `{z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}` | `source` | Lifted phase-space point $(x, v)$ (`chapter-weakkam.tex:430`; lifted set per owner decision 1). |
| `(hz : z ∈ matherSet L)` | `source` | $(x, v) \in \widetilde{\mathcal{M}}_0$ (`chapter-weakkam.tex:430`; lifted Mather set per owner decision 1). |
| `{t : ℝ}` | `source` | Initial time $t \in \mathbb{R}$ (`chapter-weakkam.tex:431`). |
| `{t' : ℝ}` | `source` | Final time $t' \in \mathbb{R}$ (`chapter-weakkam.tex:431`). |
| `(htt' : t ≤ t')` | `source` | Time ordering $t \le t'$ (`chapter-weakkam.tex:431`). |

## Evaluation

1. **Constants and witnesses:** None; exact equality.
2. **Mathematical truth & junk values:** Mathematically true (Lemma 7.12: subsolution inequality gives $\le$; integrating over any Mather measure $\mu$ forces equality on $\mathrm{supp}(\mu)$ by continuity; joint continuity of `eulerLagrangeFlow`, $u$, and $L$ passes equality to the closure $\widetilde{\mathcal{M}}_0$; holds trivially for $n = 0$). Under `IsPeriodicTonelli L θ`, `s ↦ L (eulerLagrangeFlow L s z).1 (eulerLagrangeFlow L s z).2 + c` is continuous on $[t, t']$, hence interval-integrable (genuine integral); `eulerLagrangeFlow` avoids its fallback and is $\mathbb{Z}^n$-equivariant, so both sides are independent of lift representatives.
3. **Vacuity:** Non-vacuous since `matherSet L` is nonempty (`isLeast_integral_flowInvariant`); e.g., $L(x, v) = \frac12 \lVert v \rVert^2$ has $\widetilde{\mathcal{M}}_0 = \mathbb{R}^n \times \{0\}$, $c = 0$, $u \equiv \mathrm{const}$.
4. **Note and coherence checks:** `vault/PDEBase/Control/Mather-Set-Calibrated.md` matches the Lean declaration accurately (minor non-blocking note: cites proof lines 440–452 vs actual 438–451). `python3 tools/mfg.py coherence` reports `1544 notes, 0 problems` and zero warnings.

Verdict: PASS
