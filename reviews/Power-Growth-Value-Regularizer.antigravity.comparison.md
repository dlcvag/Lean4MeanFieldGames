# Fidelity audit: `Power-Growth-Value-Regularizer`

- **Note:** `vault/MFG/Weak/Power-Growth-Value-Regularizer.md`
- **Declarations:** `MFG.Weak.PowerGrowth.valueRegularizer`, `MFG.Weak.PowerGrowth.regularizedOperator` (`lean/MFG/Spec/Weak/PowerGrowthOperator.lean:51–61`)
- **Challenge:** none (library specification definitions in `Spec/`)
- **Source:** Ferreira, Gomes, and Üçer (2025), `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Section `sec:proof-power-growth`, equation `defAepsi` (lines 901–935)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `a492cad9173a5da3ae6b5d96ead6792930a16829d1232d822f2643e645fc24d9`
- **Date:** 2026-12-13

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` (Section `sec:proof-power-growth`, lines 901–935):
- Standing assumptions of Theorem `thm:main-simple.power.growth`: Assumption `onH.monotone` (regularity `(H1)` and Lasry–Lions monotonicity `(A1)`), Assumption `onH.powergrowth` (simple power-growth bounds with $C > 0$, $\alpha > 1$, $\beta > 0$, exponents $\bar\beta = \beta + 1 > 1$, $\bar\gamma = \alpha(\beta + 1)/\beta > 1$, $\bar\beta' = (\beta + 1)/\beta$), and $V \in L^{\bar\beta'}(\mathbb{T}^d)$.
- Ambient space $X = L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$, cone $\mathcal{K} = L^{\bar\beta}(\mathbb{T}^d; \mathbb{R}^+_0) \times W^{1,\bar\gamma}(\mathbb{T}^d)$, and regularization parameter $\varepsilon > 0$.
- The regularized operator $A_\varepsilon : \mathcal{K} \to L^{\bar\beta'}(\mathbb{T}^d) \times W^{-1,\bar\gamma'}(\mathbb{T}^d)$ in `\eqref{defAepsi}` is $A + \varepsilon J$, where the value-function regularization term is
  $$\langle J(m, u), (\eta, \nu) \rangle = \int_{\mathbb{T}^d} \bigl(|Du|^{\bar\gamma - 2} Du \cdot D\nu + |u|^{\bar\gamma - 2} u\,\nu\bigr)\,dx,$$
  with Euclidean gradient norm $|Du|$ and no dependence on the density components $m$ or $\eta$.

## Binder and hypothesis audit

Every binder of `MFG.Weak.PowerGrowth.valueRegularizer` and `MFG.Weak.PowerGrowth.regularizedOperator` (`lean/MFG/Spec/Weak/PowerGrowthOperator.lean:47–61`), including every field of `HypothesisMonotone` (6 fields) and `HypothesisPowerGrowth` (9 fields), is listed below:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `d` | `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ and $\mathbb{R}^d$. |
| `H` | `{H : Point d → Point d → ℝ → ℝ}` | source | Hamiltonian in `regularizedOperator` (via `A`); implicit index of `hpow` in `valueRegularizer`. |
| `DpH` | `{DpH : Point d → Point d → ℝ → Point d}` | source | Momentum gradient $D_p H$ in `regularizedOperator` (via `A`); implicit index of `hpow` in `valueRegularizer`. |
| `V` | `{V : Field d}` (`regularizedOperator`) | source | Potential $V(x)$ on coordinate space, entering `A`. |
| `hmon` (`periodic_H`) | `∀ p m, 0 < m → IsPeriodic (fun x => H x p m)` (`regularizedOperator`) | source | $\mathbb{Z}^d$-periodicity of $H$ for $m > 0$ from `(H1)`. |
| `hmon` (`measurable_H`) | `Measurable` on `Point d × Point d × {m : ℝ // 0 < m}` (`regularizedOperator`) | source | Joint measurability of $H$ from `(H1)`. |
| `hmon` (`continuous_H_pm`) | `∀ᵐ x ∂cubeMeasure d, ContinuousOn (fun (p, m) => H x p m)` on `0 < m` (`regularizedOperator`) | source | Continuity of $H(x, \cdot, \cdot)$ on $\mathbb{R}^d \times (0, \infty)$ from `(H1)`. |
| `hmon` (`hasFDerivAt_H_p`) | `∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → HasFDerivAt (fun q => H x q m) (dotFunctional (DpH x p m)) p` (`regularizedOperator`) | source | Momentum Fréchet differentiability of $H$ with gradient `DpH` from `(H1)`. |
| `hmon` (`continuous_DpH_pm`) | `∀ᵐ x ∂cubeMeasure d, ContinuousOn (fun (p, m) => DpH x p m)` on `0 < m` (`regularizedOperator`) | source | Continuity of $D_p H(x, \cdot, \cdot)$ on $\mathbb{R}^d \times (0, \infty)$ from `(H1)`. |
| `hmon` (`monotone`) | `∀ᵐ x ∂cubeMeasure d`, Lasry–Lions monotonicity inequality for `0 < m₁, m₂` (`regularizedOperator`) | source | Assumption `onH.monotone`. |
| `hpow` (`C`) | `C : ℝ` | source | Growth constant of Assumption `onH.powergrowth` (enters `regularizedOperator` via `A`; standing unused field in `valueRegularizer`). |
| `hpow` (`α`) | `α : ℝ` | source | Momentum exponent $\alpha$ entering $\bar\gamma = \alpha(\beta + 1)/\beta$. |
| `hpow` (`β`) | `β : ℝ` | source | Density exponent $\beta$ entering $\bar\beta = \beta + 1$ and $\bar\gamma = \alpha(\beta + 1)/\beta$. |
| `hpow` (`hC`) | `0 < C` | source | Positivity of growth constant (enters `regularizedOperator` via `A`; standing unused field in `valueRegularizer`). |
| `hpow` (`hα`) | `1 < α` | source | Exponent bound ensuring $\bar\gamma > 1$ via `gammaBar_gt_one`. |
| `hpow` (`hβ`) | `0 < β` | source | Exponent bound ensuring $\bar\beta, \bar\gamma > 1$. |
| `hpow` (`H_zero_momentum_upper`) | `∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m → H x 0 m ≤ -(m ^ β) / C + C` | source | Bound `eq:assH.upper.simple` (enters `regularizedOperator` via `A`; standing unused field in `valueRegularizer`). |
| `hpow` (`DpH_upper`) | `∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → ‖DpH x p m‖ ≤ C * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1)` | source | Bound `eq:assH.DpH.upper.simple` (enters `regularizedOperator` via `A`; standing unused field in `valueRegularizer`). |
| `hpow` (`H_lower`) | `∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → H x p m ≥ (‖p‖ ^ α) / C - C * (m ^ β + 1)` | source | Bound `eq:assH.lower.simple` (enters `regularizedOperator` via `A`; standing unused field in `valueRegularizer`). |
| `hV` | `(hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)` (`regularizedOperator`) | source | Potential integrability $V \in L^{\bar\beta'}(\mathbb{T}^d)$. |
| `ε` | `(ε : ℝ)` (`regularizedOperator`) | source | Regularization parameter; defined for all real $\varepsilon$ (disclosed in `## Statement` and `## Fidelity`), while theorems require $\varepsilon \ge 0$ or $\varepsilon > 0$. |
| `w` | `(w : X hpow)` (`valueRegularizer`; domain of `regularizedOperator`) | source | Pair $(m, u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `valueRegularizer hpow w` is `(AnalysisBase.Sobolev.Torus.regularizerIso (gammaBar_gt_one hpow.hα hpow.hβ) w.2).comp (ContinuousLinearMap.snd ℝ _ _)`. Applied to `z = (η, v)`, this evaluates `regularizerIso` on `(w.2, z.2)`, yielding $\int_{\mathbb{T}^d} |u|^{\bar\gamma - 2} u\,v\,dx + \int_{\mathbb{T}^d} |Du|^{\bar\gamma - 2} Du \cdot Dv\,dx$ with Euclidean gradient length $|Du|$ and zero dependence on $m$ or $\eta$, matching `\eqref{defAepsi}` lines 930–931.
   - `regularizedOperator hmon hpow hV ε` is `A hmon hpow hV + ε • valueRegularizer hpow`, i.e. $w \mapsto A(w) + \varepsilon J(w)$, matching $A_\varepsilon$ of `\eqref{defAepsi}` on `K hpow`.
2. **Carrier / type — PASS:**
   - `valueRegularizer hpow : X hpow → StrongDual ℝ (X hpow)` and `regularizedOperator hmon hpow hV ε : X hpow → StrongDual ℝ (X hpow)`, matching $X \to X^* = L^{\bar\beta'}(\mathbb{T}^d) \times W^{-1,\bar\gamma'}(\mathbb{T}^d)$.
3. **Well-defined independently of representatives — PASS:**
   - `valueRegularizer` operates directly on the quotient Sobolev class `w.2 : W1p d (ENNReal.ofReal (gammaBar hpow.α hpow.β))` through `AnalysisBase.Sobolev.Torus.regularizerIso`, which is canonical on `W1p` classes and strictly independent of a.e. representatives. `regularizedOperator` sums `A` (already canonical on `X hpow`) and `ε • valueRegularizer`.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of the isotropic $\bar\gamma$-Laplacian regularizer and $A_\varepsilon$ in `\eqref{defAepsi}`. The note explicitly clarifies (`## Fidelity`, line 34) that the paper's prose remark identifying the term as the Gâteaux derivative of $\frac{1}{\bar\gamma}\|u\|_{W^{1,\bar\gamma}}^{\bar\gamma}$ refers to the $\ell^{\bar\gamma}$-product Sobolev norm, whereas Lean implements the exact integral formula of `\eqref{defAepsi}`.
   - Every theorem cited in `## Behaviour` (`valueRegularizer_apply`, `valueRegularizer_apply_density`, `valueRegularizer_self_nonneg`, `isMonotoneOperator_regularized`, `isHemicontinuousOperator_regularized`, `isCoerciveOperator_regularized`) exists verbatim in `lean/MFG/Weak/PowerGrowthRegularized.lean` (lines 121, 167, 173, 297, 305, 430). Note that `isHemicontinuousOperator_regularized` holds for all `ε : ℝ` (hence in particular for `ε ≥ 0`).
5. **Dependence on arbitrary choice / junk values — PASS:**
   - `valueRegularizer` uses no `Classical.choose` and handles $1 < \bar\gamma < 2$ at zero without division-by-zero junk via `powerMap` (`if w = 0 then 0 else ‖w‖^(p-2) • w`).
   - `regularizedOperator` inherits `A`'s unique/canonical `.choose` on `K hpow` and disclosed totalization (`0` off `K hpow`, so `regularizedOperator` evaluates to `ε • valueRegularizer` off `K hpow`), and accepts all `ε : ℝ` with theorems guarding `0 ≤ ε` or `0 < ε`.

## Vault note and mechanical `mfg.py coherence` check

- `vault/MFG/Weak/Power-Growth-Value-Regularizer.md` accurately matches Lean and FGU 2025 `\eqref{defAepsi}`, discloses the norm-vs-formula note from line 934 and totalization over all real $\varepsilon$, and links its dependencies.
- `mfg.py coherence` reports `1401 notes, 0 problems` with zero mechanical warnings.
