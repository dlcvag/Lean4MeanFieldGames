# Fidelity Audit: `AG-Local-Regularity`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §3, Assumption A1 (`ass:local_regularity`, lines 424–434).

- On a planar domain $\Omega \subset \mathbb{R}^2$, a velocity field $v$, density $m$, and exponent $\alpha$ satisfy Assumption A1 when:
  $$v \in C^{1,\alpha}_{\mathrm{loc}}(\Omega; \mathbb{R}^2), \qquad m \in C^{0,1}_{\mathrm{loc}}(\Omega), \qquad m \ge 0 \text{ on } \Omega, \qquad \alpha \in (0, 1].$$

## 2. Table of binders and hypotheses

The structure `CrowdCollision.LocalRegularity` (and its constructor `LocalRegularity.mk`) has four parameters and six `Prop` fields:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(m : ℝ × ℝ → ℝ)` | `source` | Crowd density $m$ (Assumption A1, line 429). |
| `(v : ℝ × ℝ → ℝ × ℝ)` | `source` | Velocity field $v$ (Assumption A1, line 427). |
| `(α : ℝ≥0)` | `source` | Hölder exponent $\alpha$ (Assumption A1, line 433). |
| `alpha_pos : 0 < α` | `source` | $\alpha > 0$ (Assumption A1, line 433). |
| `alpha_le_one : α ≤ 1` | `source` | $\alpha \le 1$ (Assumption A1, line 433). |
| `contDiffOn : ContDiffOn ℝ 1 v Ω` | `source` | $v \in C^1(\Omega; \mathbb{R}^2)$ (Assumption A1, line 427). |
| `holder : ∀ K ⊆ Ω, IsCompact K → ∃ C, HolderOnWith C α (fderiv ℝ v) K` | `source` | Local $\alpha$-Hölder continuity of $Dv$ on compact subsets of $\Omega$ (Assumption A1, line 427). |
| `lipschitz : ∀ K ⊆ Ω, IsCompact K → ∃ C, LipschitzOnWith C m K` | `source` | Local Lipschitz continuity $m \in C^{0,1}_{\mathrm{loc}}(\Omega)$ on compact subsets of $\Omega$ (Assumption A1, line 429). |
| `nonneg : ∀ x ∈ Ω, 0 ≤ m x` | `source` | Nonnegativity $m \ge 0$ on $\Omega$ (Assumption A1, line 431). |

## 3. Definition verdicts

- **Body:** The six fields of `LocalRegularity` capture every clause of Assumption A1 (`0 < α ≤ 1`, $v \in C^1(\Omega)$, $Dv$ locally $\alpha$-Hölder on compact subsets, $m$ locally Lipschitz on compact subsets, $m \ge 0$ on $\Omega$).
- **Carrier / type:** Structure in `Prop` taking `(Ω, m, v, α)`.
- **Well-definedness independently of representatives:** Depends only on the values of `m` and `v` on `Ω` (since `Ω` is open in all uses, `fderiv ℝ v` on `Ω` depends only on `v` restricted to `Ω`); no representatives involved.
- **Characterization vs. consistency:** Exact characterization of Assumption A1 on any open set $\Omega \subseteq \mathbb{R}^2$ (on $\mathbb{R} \times \mathbb{R}$, the sup norm and Euclidean norm are equivalent, so local Hölder and Lipschitz regularity on compact subsets agree with the Euclidean definitions).
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values on open $\Omega$ (where `ContDiffOn ℝ 1 v Ω` ensures `fderiv ℝ v` is genuine at every point of `Ω`).

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Local-Regularity.md` and `CrowdCollision.LocalRegularity` match Assumption A1 (`ass:local_regularity`) verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Local-Regularity`.
