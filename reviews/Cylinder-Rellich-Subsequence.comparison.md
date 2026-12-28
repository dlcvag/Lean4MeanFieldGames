# Audit comparison: `Cylinder-Rellich-Subsequence`

Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged. Commit `a8eb648de` only refactored private helper lemmas in `lean/AnalysisBase/Sobolev/CylinderRellich.lean`; the note `vault/AnalysisBase/Sobolev/Cylinder-Rellich-Subsequence.md`, `Challenges/AnalysisBase/Sobolev/CylinderRellich.lean`, `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`, and the target signature `AnalysisBase.Sobolev.cylinder_rellich_subsequence` are unchanged since `39c03f19`.

## Source reconstruction

- **Source:** Periodic space-time cylinder analogue of L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.7, Theorem 1 (p. 286) and Remark (p. 289), and H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 9.16 (pp. 285–286).
- **Premises in source:**
  - Bounded domain (here the space-time cylinder $(0, T) \times \mathbb{T}^d$ with $T > 0$, $d \in \mathbb{N}$).
  - Exponent $1 \le p \le \infty$ (both Evans p. 289 and Brezis p. 285 include the compact embedding into $L^\infty$ at $p = \infty$).
  - A bounded sequence $(u_n)$ in $W^{1,p}$.
- **Conclusion in source:** $(u_n)$ has a subsequence whose values converge strongly in $L^p$ (for all $1 \le p \le \infty$).

## Binder table

Target declaration: `AnalysisBase.Sobolev.cylinder_rellich_subsequence` in `Challenges/AnalysisBase/Sobolev/CylinderRellich.lean:26` and `lean/AnalysisBase/Sobolev/CylinderRellich.lean:604`, using `SobolevGraph`, `CylinderLp`, and `valueMap` from `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`:

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | `ruled (plan.md, section 14)` | Spatial torus dimension $d$ of $\mathbb{T}^d$ in the periodic cylinder setting (`plan.md` section 14 and decision D3; includes $d = 0$, where $\mathbb{T}^0$ is a point and $(0, T) \times \mathbb{T}^0 \cong (0, T)$). |
| `{T : ℝ}`, `(hT : 0 < T)` | `ruled (plan.md, section 14)` | Positive time horizon $T > 0$ of $(0, T) \times \mathbb{T}^d$ (`plan.md` section 14 and decision D3). |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p \in [1, \infty]$ of Rellich–Kondrachov. |
| `[Fact (1 ≤ p)]` | `source` | Lower bound $1 \le p \le \infty$ of Rellich–Kondrachov (and typeclass witness required by `SobolevGraph d T p`). |
| `{u : ℕ → SobolevGraph d T p}`, `(hu : Bornology.IsBounded (Set.range u))` | `source` | Bounded sequence $(u_n)$ in $W^{1,p}((0, T) \times \mathbb{T}^d)$ (the finite-product max norm on `SobolevGraph` is equivalent to the standard $W^{1,p}$ norm). |

## Proof sketch for the periodic cylinder setting (`plan.md`, section 14)

For any $d \ge 0$, $T > 0$, and $1 \le p \le \infty$, the cylinder $(0, T) \times \mathbb{T}^d$ has finite measure $T$, no spatial boundary, and two time faces. For a bounded family in `SobolevGraph d T p`, spatial translations are controlled in $L^p$ by the weak spatial derivatives on $\mathbb{T}^d$ (trivial when $d = 0$), and time averaging / inward time shifts are controlled in $L^p$ by the weak time derivative on $(0, T)$ (including $p = \infty$ via the Lipschitz/canonical time representative). Smoothing with a continuous space-time kernel produces a uniformly bounded, equicontinuous family on the compact closed cylinder $[0, T] \times \mathbb{T}^d$ whose $L^p$-distance from the original values vanishes uniformly with the smoothing radius; finite nets via Arzelà–Ascoli yield total boundedness and hence a strongly $L^p$-convergent subsequence.

## Comparison and resolution of earlier objection

- **Resolution of earlier objection:** The previous excess hypothesis `(hp : p ≠ ⊤)` has been removed from both `Challenges/AnalysisBase/Sobolev/CylinderRellich.lean` and `lean/AnalysisBase/Sobolev/CylinderRellich.lean`. The theorem now covers the full range $1 \le p \le \infty$, matching Evans (p. 289) and Brezis (Theorem 9.16, p. 285), including both endpoints $p = 1$ and $p = \infty$.
- **Note vs. Lean/Challenge:** The Lean signature, challenge signature, and note's generated signature match verbatim.
- **Witnesses:** The existential limit `f : CylinderLp d T p` and strictly increasing subsequence `φ : ℕ → ℕ` depend on the sequence `u` and parameters `(d, T, p)`, matching the sequential compactness statement in the sources.
- **Vacuity and junk values:** Satisfiable by $d = 1$, $T = 1$, $p = 2$ (or $p = 1, \infty$), $u_n = 0$, $f = 0$, $\varphi = \mathrm{id}$. `CylinderLp` uses native `Lp` classes on the finite measure `cylinderMeasure d T`, with no junk derivatives or integrals.
- **Coherence warnings:** `mfg.py coherence` reports `coherence: 1097 notes, 0 problems` (no warnings for `Cylinder-Rellich-Subsequence`).

## Verdict

Theorem verdict: **PASS**. With `(hp : p ≠ ⊤)` removed, the statement covers the full sharp range $1 \le p \le \infty$ with no excess hypotheses and faithfully formalizes sequential Rellich compactness on the periodic space-time cylinder.
