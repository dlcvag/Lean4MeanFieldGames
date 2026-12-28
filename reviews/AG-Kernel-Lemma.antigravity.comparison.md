# Fidelity Audit: `AG-Kernel-Lemma`

Verdict: PASS
Rechecked on 21 December 2026; target updated to `CrowdCollision.eq_kernelPoly_of_TD2VanishesOn_loc` (`MainTheorems.lean:388-391`, `docs/SPEC_CHANGES.md`, 21 Dec 2026), matching the authors' 21 December 2026 revision of Lemma 4.1 (assuming `LocallyIntegrableOn u Ω`, strictly stronger than the earlier `MemW11 Ω u` version).

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.3, Lemma 4.1 (`lem:dense_distributional_kernel`, lines 773–783).

- **Standing assumptions (§2, line 362):** $\Omega \subset \mathbb{R}^2$ is a domain (in particular open).
- **Explicit premises of Lemma 4.1 (lines 775–776; revised 21 December 2026, lines 781–792):**
  - $\Omega$ is connected (and open).
  - $u \in L^1_{\mathrm{loc}}(\Omega)$ (weakened from $u \in W^{1,1}(\Omega)$ in the 21 December 2026 revision, logged in `docs/SPEC_CHANGES.md`).
  - $TD^2 u = 0$ in distributions on $\Omega$.
- **Conclusion (lines 777–782):**
  - There exist constants $\alpha, \beta, \gamma, \delta \in \mathbb{R}$ such that
    $$u(x, y) = \frac{\alpha}{2}(x^2 + y^2) + \beta x + \gamma y + \delta$$
    almost everywhere in $\Omega$.

## 2. Table of binders and hypotheses

The statement `CrowdCollision.eq_kernelPoly_of_TD2VanishesOn_loc` uses `MeasureTheory.LocallyIntegrableOn`, `TD2VanishesOn`, and `kernelPoly`. Every binder and hypothesis is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(hΩ : IsOpen Ω)` | `standing` | Openness of $\Omega$ (§2, line 362; strictly weaker than bounded simply connected Lipschitz domain). |
| `(hc : IsConnected Ω)` | `source` | Connectedness of $\Omega$ (Lemma 4.1, line 775; Mathlib's `IsConnected` includes nonemptiness, matching a domain). |
| `{u : ℝ × ℝ → ℝ}` | `source` | Function $u$ (Lemma 4.1, line 775). |
| `(hu : LocallyIntegrableOn u Ω)` | ruled (docs/SPEC_CHANGES.md, 21 Dec 2026) | Matches the authors' 21 December 2026 revision `u ∈ L¹_loc(Ω)` (strictly weaker hypothesis / stronger theorem than `MemW11 Ω u`, and directly true by mollifying on balls `B_r(c)` with `closure (B_{4r}(c)) ⊆ Ω`). |
| `(h : TD2VanishesOn Ω u)` | `source` | $TD^2 u = 0$ in distributions on $\Omega$ (Lemma 4.1, line 776). |

## 3. Constants and witnesses in the conclusion

The conclusion asserts the existence of four real constants $\alpha, \beta, \gamma, \delta \in \mathbb{R}$ (depending on $\Omega$ and $u$) such that $u = \frac{\alpha}{2}(x^2 + y^2) + \beta x + \gamma y + \delta$ a.e. on $\Omega$, matching Lemma 4.1 verbatim.

## 4. Source against note

- Every premise and the conclusion match Lemma 4.1 (`lem:dense_distributional_kernel`) word for word, with $\Omega$ generalized from a bounded simply connected Lipschitz domain to any connected open subset of $\mathbb{R}^2$.
- `TD2VanishesOn Ω u` requires `∫ p in Ω, u p * dx (dy φ) p = 0 ∧ ∫ p in Ω, u p * (dx (dx φ) p - dy (dy φ) p) = 0` for all `φ ∈ C_c^∞(Ω)`, which is the exact distributional meaning of $2 u_{xy} = 0$ and $u_{xx} - u_{yy} = 0$.

## 5. Note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Kernel-Lemma.md`, the challenge signature in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:388-391`, and the proved theorem signature `CrowdCollision.eq_kernelPoly_of_TD2VanishesOn_loc` in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/KernelLemma.lean` agree completely.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $\Omega = (0, 1)^2$, $u(x, y) = \frac{1}{2}(x^2 + y^2)$).
- **Junk values:** For every test function `φ ∈ C_c^∞(Ω)`, `tsupport φ` is a compact subset of `Ω`; `LocallyIntegrableOn u Ω` implies `IntegrableOn u (tsupport φ)`, so `u * dx (dy φ)` and `u * (dx (dx φ) - dy (dy φ))` are genuinely integrable on `Ω` (no Bochner `0` junk value).
- **Definitions:** `LocallyIntegrableOn`, `TD2VanishesOn`, and `kernelPoly` match the revised paper's definitions verbatim.
- **Readability:** Clean and concise.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1859 notes, 0 problems` and no warnings for `AG-Kernel-Lemma`.
