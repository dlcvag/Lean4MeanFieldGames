# Fidelity Audit: `AG-Annular-Sector`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §6.1, lines 2186–2203.

- For $0 < \rho < R$ and $0 < \alpha < 2\pi$, the annular sector is $\Omega = \{r e(\theta) : \rho < r < R,\ 0 < \theta < \alpha\}$.
- Since $\alpha < 2\pi$ and $\rho > 0$, $\theta$ admits a smooth branch on a neighborhood of $\overline\Omega$.

## 2. Table of binders and hypotheses

The note covers two definitions (`CrowdCollision.annularSector` and `CrowdCollision.sectorAngle`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(ρ : ℝ)` (`annularSector`) | `source` | Inner radius $\rho$ (§6.1, line 2199). |
| `(R : ℝ)` (`annularSector`) | `source` | Outer radius $R$ (§6.1, line 2199). |
| `(α : ℝ)` (both definitions) | `source` | Opening angle $\alpha$ (§6.1, line 2199). |
| `(p : ℝ × ℝ)` (`sectorAngle`) | `source` | Point $(x, y) \in \mathbb{R}^2$ (§6.1, line 2187). |

## 3. Definition verdicts

- **Body:** `annularSector ρ R α` is the image of `(ρ, R) × (0, α)` under `(r, θ) ↦ (r cos θ, r sin θ)`, matching $\{r e(\theta) : \rho < r < R, 0 < \theta < \alpha\}$ verbatim. `sectorAngle α p = α / 2 + Complex.arg (⟨p.1, p.2⟩ * Complex.exp (-(α / 2 : ℝ) * Complex.I))` is an explicit branch of the polar angle taking values in $(\alpha/2 - \pi, \alpha/2 + \pi]$ that equals $\theta \in [0, \alpha]$ on the closed sector away from $0$ and is smooth on a neighborhood of $\overline\Omega$ when $0 < \alpha < 2\pi$ and $\rho > 0$.
- **Carrier / type:** `annularSector` returns `Set (ℝ × ℝ)`; `sectorAngle` returns `ℝ`.
- **Well-definedness independently of representatives:** Pointwise functions of real parameters/coordinates; no quotients or representatives involved.
- **Characterization vs. consistency:** `annularSector` exactly characterizes $\Omega$; `sectorAngle` fixes one explicit smooth branch of $\theta$ on a neighborhood of $\overline\Omega$ (uniquely determined on the connected sector by agreeing with $\theta \in [0, \alpha]$).
- **Arbitrary choice / junk values:** No `Classical.choose`. At $p = (0, 0)$ (outside the sector for $\rho > 0$), `Complex.arg 0 = 0` gives $\alpha/2$; on the opposite ray (outside $\overline\Omega$ for $0 < \alpha < 2\pi$), `Complex.arg` jumps; all theorems restrict to $\rho > 0$ and $0 < \alpha < 2\pi$.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Annular-Sector.md` and the Lean definitions `CrowdCollision.annularSector` and `CrowdCollision.sectorAngle` match §6.1 accurately.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Annular-Sector`.
