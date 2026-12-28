# Fidelity audit: `Power-Growth-Monotone-Hypothesis`

- **Note:** `vault/MFG/Systems/Power-Growth-Monotone-Hypothesis.md`
- **Lean declarations (2):** `MFG.Systems.PowerGrowth.HypothesisMonotone`, `HypothesisMonotone.mk` (`lean/MFG/Spec/Systems/PowerGrowth.lean:97–103`)
- **Challenge:** none (library specification `Prop` structure in `Spec/`)
- **Fingerprint:** `b0f70b6f7194445c723a2b07919a2d78e85df175852a52597e63025acc1895ec`
- **Source:** Rita Ferreira, Diogo Gomes, and Melih Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Assumption `onH.monotone` and inequality `hmon`, lines 420–430, together with `(H1)` `a:regularityH`, lines 380–381), moved unchanged into `Spec/` on 12 December 2026 (`docs/SPEC_CHANGES.md`).

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` (lines 379–381 and 420–430):
- $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ satisfies `(H1)` (`a:regularityH`: measurable on $\mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+$, with $(p, m) \mapsto H(x, p, m)$ and $(p, m) \mapsto D_p H(x, p, m)$ continuous on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x \in \mathbb{T}^d$), and for a.e. $x \in \mathbb{T}^d$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times \mathbb{R}^+$:
  $$\bigl(-H(x, p_1, m_1) + H(x, p_2, m_2)\bigr)(m_1 - m_2) + \bigl(m_1 D_p H(x, p_1, m_1) - m_2 D_p H(x, p_2, m_2)\bigr) \cdot (p_1 - p_2) \ge 0.$$

## Binder and hypothesis audit

Every parameter of `HypothesisMonotone` and every field of `HypothesisMonotone.mk` (including the five inherited fields of `RegularityH`) in `lean/MFG/Spec/Systems/PowerGrowth.lean:81–103` is listed below:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `d` | `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ and $\mathbb{R}^d$, lifted via `Point d = Fin d → ℝ`. |
| `H` | `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ lifted to $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}$. |
| `DpH` | `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H(x, p, m)$ linked to `H` via `hasFDerivAt_H_p`. |
| `periodic_H` (from `RegularityH`) | `∀ p m, 0 < m → IsPeriodic (fun x => H x p m)` | source | $\mathbb{Z}^d$-periodicity in $x$ for $m > 0$, lifting $H$ from $\mathbb{T}^d$ to $\mathbb{R}^d$. |
| `measurable_H` (from `RegularityH`) | `Measurable (fun xpm : Point d × Point d × {m : ℝ // 0 < m} => ...)` | source | Joint measurability of $H$ on $\mathbb{R}^d \times \mathbb{R}^d \times (0, \infty)$ from `(H1)`. |
| `continuous_H_pm` (from `RegularityH`) | `∀ᵐ x ∂cubeMeasure d, ContinuousOn (fun (p, m) => H x p m)` on the open half-space `0 < m` | source | Continuity of $(p, m) \mapsto H(x, p, m)$ on $\mathbb{R}^d \times (0, \infty)$ for a.e. $x \in [0, 1)^d$ from `(H1)`. |
| `hasFDerivAt_H_p` (from `RegularityH`) | `∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → HasFDerivAt (fun q => H x q m) (dotFunctional (DpH x p m)) p` | source | Identifies `DpH x p m` as the genuine Fréchet momentum gradient $D_p H(x, p, m)$ for a.e. $x \in [0, 1)^d$ and all $p \in \mathbb{R}^d, m > 0$. |
| `continuous_DpH_pm` (from `RegularityH`) | `∀ᵐ x ∂cubeMeasure d, ContinuousOn (fun (p, m) => DpH x p m)` on the open half-space `0 < m` | source | Continuity of $(p, m) \mapsto D_p H(x, p, m)$ on $\mathbb{R}^d \times (0, \infty)$ for a.e. $x \in [0, 1)^d$ from `(H1)`. |
| `monotone` | `∀ᵐ x ∂cubeMeasure d, ∀ p₁ m₁ p₂ m₂, 0 < m₁ → 0 < m₂ → 0 ≤ (-H x p₁ m₁ + H x p₂ m₂) * (m₁ - m₂) + dotProduct (m₁ • DpH x p₁ m₁ - m₂ • DpH x p₂ m₂) (p₁ - p₂)` | source | Exact Lasry–Lions monotonicity inequality `hmon` (`FGU-monotone_revised.tex:426–427`) on $[0, 1)^d$. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `HypothesisMonotone H DpH` extends `RegularityH H DpH` with the exact inequality `hmon`, matching signs, factors, quantifiers (`∀ᵐ x ∂cubeMeasure d`, all `p₁, p₂ ∈ ℝᵈ`, all `0 < m₁, m₂`), and the standard Euclidean `dotProduct` verbatim.
2. **Carrier / type — PASS:**
   - `Prop`-valued structure over `Point d = Fin d → ℝ` and `cubeMeasure d`, matching `Power-Growth-Coordinate-Setting` and `Power-Growth-Regularity-H1`.
3. **Well-defined independently of representatives — PASS:**
   - All pointwise conditions are quantified `∀ᵐ x ∂cubeMeasure d` on the fundamental cell `[0, 1)^d`, with `periodic_H` ensuring $H$ descends to $\mathbb{T}^d$ for $m > 0$.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of FGU 2025 Assumption `onH.monotone`. Because `RegularityH` is extended, `DpH` is guaranteed to be the actual momentum gradient (preventing an arbitrary uncoupled vector field). Satisfiable and non-trivial: $H(x, p, m) = \frac{1}{2}\lvert p \rvert_2^2 - m$ with $D_p H = p$ gives $(m_1 - m_2)^2 + \frac{1}{2}(m_1 + m_2)\lvert p_1 - p_2 \rvert_2^2 \ge 0$, while $H(x, p, m) = m$ fails monotonicity. All three cited consequences (`hamiltonian_antitone`, `hamiltonian_convex` in `lean/MFG/Systems/PowerGrowthEstimates.lean` and `monotone_boundary` in `lean/MFG/Systems/PowerGrowthBoundary.lean`) exist verbatim.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose`, `fderiv` fallback, division, integral, or `sSup`/`sInf` occurs (`HasFDerivAt` asserts genuine Fréchet differentiability).

## Vault note and mechanical `mfg.py coherence` check

- `vault/MFG/Systems/Power-Growth-Monotone-Hypothesis.md` accurately states Assumption `onH.monotone`, links `[[Power-Growth-Regularity-H1]]` and `[[Power-Growth-Coordinate-Setting]]`, correctly contrasts it with `[[Lasry-Lions-Monotone-Condition]]`, and verifies the quadratic example.
- `mfg.py coherence` reports `1401 notes, 0 problems` with zero mechanical warnings and no zero-argument `Prop` in the closure of `Power-Growth-Monotone-Hypothesis`.
