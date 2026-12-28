# Fidelity Audit: `AG-BD-Norm`

Verdict: PASS

Rechecked on 10 December 2026 (post-`741bffdec`): the Lean definition `CrowdCollision.bdNorm` is unchanged (`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:209` and `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:222`). The note's Statement and Fidelity sections were refined so they no longer claim that the value outside integrable fields is `0`, noting instead that the first term vanishes when $|w|$ is not integrable on $\Omega$ while the second term (`symGradVariation`) may still be nonzero. Every row of the binder table and every definition verdict holds.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §2 (Notation, lines 362, 406–414) and §4 (equation `eq:dense_BD_norm`, lines 912–920).

- Standing assumption (§2, line 362): $\Omega \subset \mathbb{R}^2$ is a bounded simply connected domain with Lipschitz boundary (in particular, an open planar set).
- Definition (§2, lines 406–414): For $w \in L^1(\Omega; \mathbb{R}^2)$, $Ew = (Dw + Dw^\top)/2$ in the sense of distributions, $BD(\Omega) := \{w \in L^1(\Omega; \mathbb{R}^2) : Ew \in \mathcal{M}(\Omega; \mathbb{R}^{2\times 2}_{\mathrm{sym}})\}$, $\mathbb{R}^{2\times 2}_{\mathrm{sym}}$ carries the Frobenius norm, and
  $$\|w\|_{BD(\Omega)} := \|w\|_{L^1(\Omega)} + |Ew|(\Omega),$$
  with the Euclidean norm on $\mathbb{R}^2$.

## 2. Table of binders and hypotheses

The definition `CrowdCollision.bdNorm` in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:209` (and identically in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:222`) has three parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(w₁ : ℝ × ℝ → ℝ)` | `source` | First component of the vector field $w = (w_1, w_2)$ (§2, line 406). |
| `(w₂ : ℝ × ℝ → ℝ)` | `source` | Second component of the vector field $w = (w_1, w_2)$ (§2, line 406). |

## 3. Definition verdicts

- **Body:** `ENNReal.ofReal (∫ p in Ω, √(w₁ p ^ 2 + w₂ p ^ 2)) + symGradVariation Ω w₁ w₂` matches $\|w\|_{L^1(\Omega)} + |Ew|(\Omega)$ verbatim for integrable $w = (w_1, w_2)$ on an open set $\Omega$: `√(w₁ p ^ 2 + w₂ p ^ 2)` is the Euclidean norm $|w(p)|$ (nonnegative and integrable whenever $w_1, w_2$ are integrable on $\Omega$), and `symGradVariation Ω w₁ w₂` is the supremum of $-\int_\Omega w \cdot \operatorname{div} \Sigma$ over symmetric $\Sigma \in C_c^\infty(\Omega; \mathbb{R}^{2\times 2}_{\mathrm{sym}})$ with Frobenius norm squared $\sigma_{11}^2 + 2\sigma_{12}^2 + \sigma_{22}^2 \le 1$.
- **Carrier / type:** Returns `ENNReal` ($[0, \infty]$), accommodating possibly infinite symmetric-gradient variation on general $L^1$ fields, with $w \in BD(\Omega)$ when the value is finite (for $w \in L^1(\Omega; \mathbb{R}^2)$).
- **Well-definedness independently of representatives:** Modifying $w_1$ or $w_2$ on a Lebesgue-null subset of $\Omega$ leaves both the Bochner integral $\int_\Omega \sqrt{w_1^2 + w_2^2}$ and every pairing in `symGradVariation` unchanged, hence leaves `bdNorm Ω w₁ w₂` unchanged.
- **Characterization vs. consistency:** Exact characterization of $\|w\|_{BD(\Omega)}$ in $[0, \infty]$ for $w \in L^1(\Omega; \mathbb{R}^2)$ on open $\Omega$ (by Riesz representation, `symGradVariation Ω w₁ w₂ < ⊤` iff $Ew \in \mathcal{M}(\Omega; \mathbb{R}^{2\times 2}_{\mathrm{sym}})$, with equal total variation).
- **Arbitrary choice / junk values:** No `Classical.choose`. Because the definition is total on arbitrary functions `w₁ w₂ : ℝ × ℝ → ℝ`:
  - The first term returns `0` (not `⊤`) when the scalar function $|w| = \sqrt{w_1^2 + w_2^2}$ is not integrable on $\Omega$ (and conversely, a non-measurable $w$ whose norm $|w|$ is integrable on $\Omega$ still produces a nonzero Bochner integral $\int_\Omega |w|$).
  - Outside integrable $w$, the second term `symGradVariation Ω w₁ w₂` need not vanish (for example, if $w_1$ is non-integrable everywhere while $w_2(x, y) = y$ on $(0, 1)^2$, test fields with $\sigma_{11} = \sigma_{12} = 0$ annihilate $w_1$ pointwise and yield nonzero pairings).
  - Both behaviors are transparently documented in the Statement and Fidelity sections of the note, and the theorem using `bdNorm` (`CrowdCollision.bdNorm_perpGrad`) explicitly assumes `IsOpen Ω` and integrability of the components.

## 4. Source against note and note against Lean

The prose Statement and Fidelity sections in `vault/Papers/AshrafyanGomes2026/AG-BD-Norm.md` accurately describe `CrowdCollision.bdNorm` both on its intended domain ($w \in L^1(\Omega; \mathbb{R}^2)$) and outside it, and match the paper's definition in §2 (`main_lipschitz_final.tex`, line 414; the note and Lean docstring cite line 416, a minor 2-line offset).

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported no statement-level warnings for `AG-BD-Norm` (only stale generated outputs `book/Papers/AshrafyanGomes2026/AG-BD-Norm.tex` and `docs/ledger.csv` following the recent edit to `AG-BD-Norm.md`, which recording the audit refreshes).
