# Audit comparison: `Variation-Seminorm`

Verdict: PASS

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.1, Definition 5.1 (printed p. 194) with the standing open-set convention of §5.1 (printed p. 193). Not a separately numbered theorem in the source, but an immediate consequence of the variational supremum definition.
- **Premises in source:**
  - Dimension $d \in \mathbb{N}$ and an open set $\Omega \subseteq \mathbb{R}^d$.
  - Locally integrable functions $u, v \in L^1_{\mathrm{loc}}(\Omega)$ and a real scalar $c \in \mathbb{R}$.
- **Conclusion in source:** $V_\Omega(u + v) \le V_\Omega(u) + V_\Omega(v)$ and $V_\Omega(cu) = |c|\,V_\Omega(u)$ in $[0, \infty]$ (with $0 \cdot \infty = 0$).

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.variation_seminorm` in `Challenges.AnalysisBase.BoundedVariation.VariationAlgebra`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Ambient Euclidean dimension $d$ of $\mathbb{R}^d$ (includes $d = 0$, where variation is `0`). |
| `{Ω : Set (E d)}` | source | Domain $\Omega \subseteq \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | standing | Open-set convention of Evans–Gariepy §5.1 (p. 193) for BV domains. |
| `{u v : E d → ℝ}` | source | Ambient real-valued functions $u, v$. |
| `(hu : LocallyIntegrableOn u Ω volume)` | source | Local integrability $u \in L^1_{\mathrm{loc}}(\Omega)$ from Evans–Gariepy §5.1 Definition 5.1, ensuring all divergence pairings are honest integrals. |
| `(hv : LocallyIntegrableOn v Ω volume)` | source | Local integrability $v \in L^1_{\mathrm{loc}}(\Omega)$ from Evans–Gariepy §5.1 Definition 5.1, ensuring all divergence pairings are honest integrals. |
| `(c : ℝ)` | source | Real scalar $c \in \mathbb{R}$ for absolute homogeneity. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** `hu` and `hv` ensure that `u * div φ.val`, `v * div φ.val`, `(u + v) * div φ.val`, and `(c • u) * div φ.val` are all integrable on `Ω` for every compactly supported `φ : UnitField d Ω`, so no default-zero Bochner integrals occur. In `ℝ≥0∞`, `ENNReal.ofReal (abs c) * variation Ω u` handles `c = 0` and infinite variation consistently (`0 * ⊤ = 0 = variation Ω 0`).
- **Note vs. Lean:** The note's Statement and Fidelity section match `variation_seminorm` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Variation-Seminorm`.
