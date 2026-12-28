# Fidelity audit: `Power-Growth-Exponents`

- **Note:** `vault/MFG/Systems/Power-Growth-Exponents.md`
- **Lean declarations (3):** `MFG.Systems.PowerGrowth.betaBar`, `gammaBar`, `betaBar'` (`lean/MFG/Spec/Systems/PowerGrowth.lean:72–78`)
- **Challenge:** none (library specification definitions in `Spec/`)
- **Fingerprint:** `e2d5994c34e77c13621d375e1f4d654a532656ff7f970c92f24df18b6d21bbbc`
- **Source:** Rita Ferreira, Diogo Gomes, and Melih Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, equation `eq:gamma`, lines 488–493), moved unchanged into `Spec/` on 12 December 2026 (`docs/SPEC_CHANGES.md`).

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` (lines 459, 488–493):
- Given growth parameters $\alpha > 1$ and $\beta > 0$ from Assumptions `onH.powergrowth`, `onH.congestiongrowth`, or `onH.weakgrowth`:
  $$\bar{\beta} = \beta + 1, \qquad \bar{\gamma} = \alpha \frac{\beta + 1}{\beta},$$
  with $\bar{\beta}' = \frac{\bar{\beta}}{\bar{\beta} - 1} = \frac{\beta + 1}{\beta}$ the Hölder conjugate of $\bar{\beta}$, satisfying $\bar{\gamma} = \alpha \bar{\beta}'$ and $\beta \bar{\beta}' = \bar{\beta}$.

## Binder and hypothesis audit

Every binder across `betaBar`, `gammaBar`, and `betaBar'` (`lean/MFG/Spec/Systems/PowerGrowth.lean:72–78`) is listed below (none uses a bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `α` | `(α : ℝ)` (`gammaBar`) | source | Momentum growth exponent $\alpha$ (total in `ℝ`; theorems supply `1 < α`). |
| `β` | `(β : ℝ)` (`betaBar`, `gammaBar`, `betaBar'`) | source | Density growth exponent $\beta$ (total in `ℝ`; theorems supply `0 < β`). |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `betaBar β := β + 1`, `gammaBar α β := α * (β + 1) / β`, and `betaBar' β := (β + 1) / β` match `\eqref{eq:gamma}` and $\bar{\beta}' = \frac{\bar{\beta}}{\bar{\beta} - 1}$ verbatim for $\beta > 0$.
2. **Carrier / type — PASS:**
   - Real-valued total functions `ℝ → ℝ` (`betaBar`, `betaBar'`) and `ℝ → ℝ → ℝ` (`gammaBar`), standard in Lean/Mathlib.
3. **Well-defined independently of representatives — PASS:**
   - Direct algebraic formulas on `ℝ` with no quotient or representative choice.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of $\bar{\beta}$, $\bar{\gamma}$, and $\bar{\beta}'$ in FGU 2025 for $\alpha > 1$ and $\beta > 0$. All six lemmas cited in `## Behaviour` (`betaBar_gt_one`, `betaBar'_gt_one`, `gammaBar_gt_one`, `betaBar_holderConjugate`, `gammaBar_eq`, `beta_mul_betaBar'`) exist verbatim in `lean/MFG/Systems/PowerGrowth.lean:51–78`.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose`, integral, or `sSup`/`sInf` occurs. Division by `β = 0` evaluates to Lean's convention `a / 0 = 0`, which `vault/MFG/Systems/Power-Growth-Exponents.md:15` explicitly discloses (`\bar\gamma = \bar\beta' = 0` when `\beta = 0`), accurately noting that the definitions assume nothing while each theorem in `MFG.Systems.PowerGrowth` takes only the hypotheses it needs from among $\alpha > 1$ and $\beta > 0$ (verified against `lean/MFG/Systems/PowerGrowth.lean:51–142`: e.g. `betaBar_gt_one` assumes `0 < β`, `drift_density_exponent` assumes `1 < α`, and `gammaBar_eq` assumes neither, while `HypothesisPowerGrowth` includes both).

## Vault note and mechanical `mfg.py coherence` check

- `vault/MFG/Systems/Power-Growth-Exponents.md` (with revised `## Statement` wording on line 15; `lean/MFG/Spec/Systems/PowerGrowth.lean:72–78` unchanged) matches all three Lean definitions, discloses the `β = 0` division convention, and accurately cites FGU 2025 lines 488–493 and `MFG.Systems.PowerGrowth`.
- `mfg.py coherence` reports `1561 notes, 0 problems` with zero mechanical warnings and no zero-argument `Prop` in the closure of `Power-Growth-Exponents`.
