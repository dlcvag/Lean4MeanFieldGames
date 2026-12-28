Verdict: PASS
Rechecked on 21 December 2026; `CrowdCollision.squareFamily_nonuniqueness` (`MainTheorems.lean:587-599`, `docs/SPEC_CHANGES.md`, 21 Dec 2026) combines the two previously audited targets `squareFamily_isMin` and `squareFamily_injective` verbatim as one conjunction (the 4 proof-step lemmas stay proved in the solution).

Note: `AG-Square-Nonuniqueness` (`vault/Papers/AshrafyanGomes2026/AG-Square-Nonuniqueness.md`)
Source: `ashrafyanQuantifyingMinimizingCollision2026` — Ashrafyan and Gomes (2026), *Quantifying and minimizing collision intensity in stationary crowd flow* (`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`), Proposition 6.3 (`prop:nonuniqueness`, lines 2406–2472).
Challenge: `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` (`CrowdCollision.squareFamily_nonuniqueness`).

## Source premises

Ashrafyan and Gomes (2026), Proposition 6.3 (lines 2406–2472):
- Domain: $\Omega = (0, 1)^2$ (`unitSquare`).
- Admissible classes $\mathcal{A}_{xy}$ and $\mathcal{B}_{xy}$ with lifting $\psi_b(x, y) = xy$.
- Family: $\psi_a(x, y) = xy + a \sin(\pi x)\sin(\pi y)$ (`squareFamily a`) for $0 \le a \le \pi^{-2}$.
- Conclusions:
  - $TD^2 \psi_a = (2 + 2a\pi^2 \cos(\pi x)\cos(\pi y), 0)$ everywhere (`TD2_squareFamily`, stated for all $a, p$), with first component $> 0$ on $(0, 1)^2$ for $0 \le a \le \pi^{-2}$ (`TD2_squareFamily_fst_pos`);
  - $J[\psi_a] = 2/\pi$ (`denseEnergy_squareFamily`), $\mathcal{C}_a = \frac{2}{\pi}(1 + a\pi^2 \cos(\pi x)\cos(\pi y))$ on $(0, 1)^2$, and $\lVert \mathcal{C}_a \rVert_{L^\infty(\Omega)} = \frac{2}{\pi}(1 + a\pi^2)$ (`intensity_squareFamily`, stated via `IsLUB` of the image on `unitSquare`);
  - Distinct $a \ne b$ in $[0, \pi^{-2}]$ give distinct stream functions and distinct collision intensities on $(0, 1)^2$ (`squareFamily_injective`);
  - Every $\psi_a$ ($0 \le a \le \pi^{-2}$) lies in $\mathcal{A}_{xy}$ and $\mathcal{B}_{xy}$ and minimizes both $J$ on $\mathcal{A}_{xy}$ and $\mathcal{J}$ on $\mathcal{B}_{xy}$, with minimum value $2/\pi$ (`squareFamily_isMin`).

Note: `paper_registry/misprints/AshrafyanGomes2026.md` lists no misprints.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `a b : ℝ` (quantified inside conclusion) | source | Family parameters $a, b \in [0, \pi^{-2}]$ in Proposition 6.3. |
| `0 ≤ a`, `a ≤ (π ^ 2)⁻¹`, `0 ≤ b`, `b ≤ (π ^ 2)⁻¹` | source | Parameter range $[0, \pi^{-2}]$ of Proposition 6.3. |
| `a ≠ b` | source | Distinct parameter values in $[0, \pi^{-2}]$. |

## Conclusion, junk values, and vacuity

- **Conclusion:** `squareFamily_nonuniqueness` captures both assertions of Proposition 6.3 faithfully: every `squareFamily a` (`0 ≤ a ≤ π⁻²`) lies in `classA`, `classB`, minimizes `energyA` and `energyB` with minimum values `2 / π` and `ENNReal.ofReal (2 / π)`, and distinct `a ≠ b` in `[0, π⁻²]` give distinct stream functions and distinct local collision intensities on `unitSquare`.
- **Junk values:** `squareFamily a` is $C^\infty$ on all of $\mathbb{R}^2$, so `dx`, `dy`, `TD2`, `intensity`, and `classA`/`energyA` take their genuine, non-junk values on bounded `unitSquare`.
- **Vacuity / satisfiability:** Satisfiable and nontrivial (e.g., $a = 0$ and $a = \pi^{-2}$ give distinct minimizers in $[0, \pi^{-2}]$ with peak intensities $2/\pi$ vs. $4/\pi$).
- **Coherence:** `mfg.py coherence` reports `1859 notes, 0 problems` with no warnings for `AG-Square-Nonuniqueness`.
