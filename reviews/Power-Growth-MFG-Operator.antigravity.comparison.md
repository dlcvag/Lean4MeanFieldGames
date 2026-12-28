# Fidelity audit: `Power-Growth-MFG-Operator`

- **Note:** `vault/MFG/Weak/Power-Growth-MFG-Operator.md`
- **Lean declaration:** `MFG.Weak.PowerGrowth.A` (`lean/MFG/Spec/Weak/PowerGrowthOperator.lean:38–44`)
- **Challenge:** none (library specification definition in `Spec/`)
- **Fingerprint:** `48b9322b7ac8276be20b9f6d6f270990e5c236c73ed3088069d481a7869e4013`
- **Source:** Rita Ferreira, Diogo Gomes, and Melih Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Section 4, equation `defAepsi` at $\varepsilon = 0$, lines 901–933), moved unchanged into `Spec/` on 12 December 2026 (`docs/SPEC_CHANGES.md`).

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` (lines 901–933):
- Under Assumption `onH.monotone` and Assumption `onH.powergrowth` (with parameters $C > 0, \alpha > 1, \beta > 0$ and exponents $\bar{\beta} = \beta + 1$, $\bar{\gamma} = \alpha(\beta + 1)/\beta$, $\bar{\beta}' = (\beta + 1)/\beta$) and $V \in L^{\bar{\beta}'}(\mathbb{T}^d)$:
- Domain: $\mathcal{K} = L^{\bar{\beta}}(\mathbb{T}^d; \mathbb{R}_0^+) \times W^{1, \bar{\gamma}}(\mathbb{T}^d) \subset X = L^{\bar{\beta}}(\mathbb{T}^d) \times W^{1, \bar{\gamma}}(\mathbb{T}^d)$.
- The unregularized MFG operator $A : \mathcal{K} \to X^* = L^{\bar{\beta}'}(\mathbb{T}^d) \times W^{-1, \bar{\gamma}'}(\mathbb{T}^d)$ (the $\varepsilon = 0$ part of `\eqref{defAepsi}`) sends $(m, u) \in \mathcal{K}$ to the continuous linear functional defined for $(\eta, \nu) \in X$ by
  $$\langle A[m, u], (\eta, \nu) \rangle = \int_{\mathbb{T}^d} \bigl(-u - H(x, Du, m) + V(x)\bigr)\,\eta\,dx + \int_{\mathbb{T}^d} \bigl(m D_p H(x, Du, m) \cdot D\nu + (m - 1)\,\nu\bigr)\,dx,$$
  where $H$ and $m D_p H$ at $m = 0$ are evaluated via `(H2)` and `(H3)`.

## Binder and hypothesis audit

Every binder of `MFG.Weak.PowerGrowth.A` (`lean/MFG/Spec/Weak/PowerGrowthOperator.lean:38–42`), including every field of `HypothesisMonotone` (6 fields) and `HypothesisPowerGrowth` (9 fields), is listed below:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `d` | `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ and $\mathbb{R}^d$. |
| `H` | `{H : Point d → Point d → ℝ → ℝ}` | source | Hamiltonian $H(x, p, m)$ lifted to coordinate space. |
| `DpH` | `{DpH : Point d → Point d → ℝ → Point d}` | source | Momentum gradient $D_p H(x, p, m)$. |
| `V` | `{V : Field d}` | source | Potential $V(x)$ on coordinate space (periodicity is not needed since only its values on $[0, 1)^d$ enter the cube integral). |
| `hmon` (`periodic_H`) | `∀ p m, 0 < m → IsPeriodic (fun x => H x p m)` | source | $\mathbb{Z}^d$-periodicity of $H$ for $m > 0$ from `(H1)`. |
| `hmon` (`measurable_H`) | `Measurable` on `Point d × Point d × {m : ℝ // 0 < m}` | source | Joint measurability of $H$ from `(H1)`. |
| `hmon` (`continuous_H_pm`) | `∀ᵐ x ∂cubeMeasure d, ContinuousOn (fun (p, m) => H x p m)` on `0 < m` | source | Continuity of $H(x, \cdot, \cdot)$ on $\mathbb{R}^d \times (0, \infty)$ from `(H1)`. |
| `hmon` (`hasFDerivAt_H_p`) | `∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → HasFDerivAt (fun q => H x q m) (dotFunctional (DpH x p m)) p` | source | Identifies `DpH` as the genuine momentum gradient of `H` from `(H1)`. |
| `hmon` (`continuous_DpH_pm`) | `∀ᵐ x ∂cubeMeasure d, ContinuousOn (fun (p, m) => DpH x p m)` on `0 < m` | source | Continuity of $D_p H(x, \cdot, \cdot)$ on $\mathbb{R}^d \times (0, \infty)$ from `(H1)`. |
| `hmon` (`monotone`) | `∀ᵐ x ∂cubeMeasure d`, Lasry–Lions monotonicity inequality `hmon` for `0 < m₁, m₂` | source | Assumption `onH.monotone` (`FGU-monotone_revised.tex:420–430`). |
| `hpow` (`C`, `α`, `β`, `hC`, `hα`, `hβ`) | `C > 0`, `α > 1`, `β > 0` | source | Growth constants and positivity conditions of Assumption `onH.powergrowth` (`FGU-monotone_revised.tex:459`). |
| `hpow` (`H_zero_momentum_upper`) | `∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m → H x 0 m ≤ -(m ^ β) / C + C` | source | Bound `eq:assH.upper.simple` (`FGU-monotone_revised.tex:461`). |
| `hpow` (`DpH_upper`) | `∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → ‖DpH x p m‖ ≤ C * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1)` | source | Bound `eq:assH.DpH.upper.simple` (`FGU-monotone_revised.tex:463`, sup norm). |
| `hpow` (`H_lower`) | `∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → H x p m ≥ (‖p‖ ^ α) / C - C * (m ^ β + 1)` | source | Bound `eq:assH.lower.simple` (`FGU-monotone_revised.tex:464`, sup norm). |
| `hV` | `(hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)` | source | Potential integrability $V \in L^{\bar{\beta}'}(\mathbb{T}^d)$ (`FGU-monotone_revised.tex:315, 916`). |
| `w` | `(w : X hpow)` | source | Input pair $(m, u) \in L^{\bar{\beta}}(\mathbb{T}^d) \times W^{1, \bar{\gamma}}(\mathbb{T}^d)$. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `if hw : w ∈ K hpow then (exists_operator_functional hmon hpow hV hw).choose else 0`.
   - For `w ∈ K hpow`, `exists_operator_functional` (`lean/MFG/Weak/PowerGrowthPairing.lean:110–183`) and `A_apply` (`lean/MFG/Weak/PowerGrowthOperator.lean:35–47`) give the exact cube integral matching all three terms and signs of `\eqref{defAepsi}` at $\varepsilon = 0$: `(-u - Hfin(x, Du, m) + V) * η + simpleFlux(x, Du, m) ⬝ Dv + (m - 1) * v`.
   - For `w ∉ K hpow`, `A` returns `0` (`A_of_not_mem`), extending the paper's domain $\mathcal{K}$ to a total map on `X hpow`, explicitly disclosed in `## Statement` (line 19) and `## Fidelity` (line 34).
2. **Carrier / type — PASS:**
   - Maps `X hpow` to `StrongDual ℝ (X hpow)`, i.e. $L^{\bar{\beta}}(\mathbb{T}^d) \times W^{1, \bar{\gamma}}(\mathbb{T}^d) \to (L^{\bar{\beta}}(\mathbb{T}^d) \times W^{1, \bar{\gamma}}(\mathbb{T}^d))^*$, matching the paper's $L^{\bar{\beta}'} \times W^{-1, \bar{\gamma}'}$.
3. **Well-defined independently of representatives — PASS:**
   - `A` takes quotient Banach-space elements `w, z : X hpow` and integrates `densityRep`, `valueRep`, and `gradientRep` against `cubeMeasure d`. Since `torusQuotient d` is measure-preserving between `cubeMeasure d` and `torusMeasure d`, changing any representative on a null set leaves the integral unchanged, so `A hmon hpow hV w` is strictly invariant under representative choices.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of the unregularized MFG operator of `\eqref{defAepsi}` on `K hpow`, with `Hfin` and `simpleFlux` agreeing a.e. with `(H2)` and `(H3)` under `hmon` and `hpow`. Every cited theorem (`A_apply`, `A_of_not_mem`, `isMonotoneOperator_A` in `lean/MFG/Weak/PowerGrowthOperator.lean` and `exists_operator_functional`, `integrable_operator_integrand` in `lean/MFG/Weak/PowerGrowthPairing.lean`) exists verbatim.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - Although `A` uses `(exists_operator_functional hmon hpow hV hw).choose`, a continuous linear functional `L : StrongDual ℝ (X hpow)` is **uniquely determined** by its evaluation on every `z : X hpow` (`ContinuousLinearMap.ext`), so `.choose` selects the unique canonical functional and depends on no arbitrary choice (explicitly noted in `## Statement` line 21 and `## Fidelity` line 37).
   - `integrable_operator_integrand` (`PowerGrowthPairing.lean:100–107`) guarantees the integrand is integrable for every `w ∈ K hpow` and `z : X hpow`, and `hamiltonian_bddAbove` ensures `Hfin` never hits the `csSup` unbounded-set junk value a.e. under `hmon` and `hpow`. The value `0` off `K hpow` is a disclosed totalization unused on `K hpow`.

## Vault note and mechanical `mfg.py coherence` check

- `vault/MFG/Weak/Power-Growth-MFG-Operator.md` accurately matches Lean and FGU 2025 `\eqref{defAepsi}`, discloses totalization off `K`, `Classical.choose` uniqueness, and non-periodicity of `V`, and links all dependencies.
- `mfg.py coherence` reports `1401 notes, 0 problems` with zero mechanical warnings and no zero-argument `Prop` in the closure of `Power-Growth-MFG-Operator`.
