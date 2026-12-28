# Fidelity Audit: `Uniform-Estimates-Split-Constant`

Verdict: PASS

Rechecked and revised on 15 December 2026 against fingerprint `25ef7a4752b38eeca8a9994ecd9c72ebb87e6b2b1b0a10dd479bb390219848bd` (since prior audit commit `58db03b7`): the Lean signature `MFG.Weak.PowerGrowth.uniform_estimates_split` and `vault/MFG/Weak/Uniform-Estimates-Split-Constant.md` are unchanged, while `MFG.Weak.PowerGrowth.CoercivityBounds` in `lean/MFG/Spec/Weak/PowerGrowthOperator.lean` (lines 72–82) gained the three fields `hc : 0 < c`, `hα : 1 < α`, and `hβ : 0 < β` (`docs/SPEC_CHANGES.md`, 15 December 2026). Because `uniform_estimates_split` already assumes `hc : 0 < c`, `hα : 1 < α`, and `hβ : 0 < β` as outer hypotheses, the theorem's mathematical content is logically unchanged, zero excess assumptions enter, and every verdict continues to hold.

Earlier check (13 December 2026, fingerprint `07b014f90db9851a9b1c0451e61e261996898c6bdca7ba4a374e2cf38c2c6b99`) confirmed that moving the supporting definitions into `Spec/` left the theorem unchanged. Earlier check (11 December 2026, fingerprint `bba581e3f2517253ad40a0184b6d6187c9c62fa3b37784488ef3a2f13abd1f55`) confirmed that all three earlier note defects were fixed.

## Source compared

- Rita Ferreira, Diogo Gomes, and Melih Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`), `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`: Theorem `thm:main-simple.power.growth` (lines 314–316), Theorem `thm:main-weak.power.growth` (lines 327–329), Remark `rmk:onC` (lines 369–371), Assumptions (H1), (A1), (A2) (lines 379–493), operator `defAepsi` (lines 925–933), Lemma `lem:strong.is.strong` (lines 1147–1186), Theorem `thm:apriori-simple.power.growth` (lines 1190–1270), Proposition `prop:boundsHepsilon` (lines 1781–1818), operator `defAepsi.delta` (lines 1826–1834), and Theorem `thm:apriori-weak.power.growth` (lines 1881–1895).
- Misprints file checked: `paper_registry/misprints/FerreiraGomesUcer2025.md` (no entry alters the uniform estimate or regularized operator).

## Formal declarations inspected

- Lean theorem: `MFG.Weak.PowerGrowth.uniform_estimates_split` in `lean/MFG/Weak/PowerGrowthAprioriSplit.lean` (lines 412–423).
- Supporting definitions inspected: `MFG.Weak.PowerGrowth.A`, `valueRegularizer`, `regularizedOperator`, `CoercivityBounds` (`lean/MFG/Spec/Weak/PowerGrowthOperator.lean`, lines 39–82), `valueRegularizer_apply` (`lean/MFG/Weak/PowerGrowthRegularized.lean`, lines 121–123), `AnalysisBase.Sobolev.Torus.regularizerIso` (`lean/AnalysisBase/Spec/Sobolev/TorusRegularizerIso.lean`, lines 103–106), `A_apply`, `A_of_not_mem` (`lean/MFG/Weak/PowerGrowthOperator.lean`, lines 35–55), `MFG.Weak.PowerGrowth.X`, `K` (`lean/MFG/Spec/Weak/PowerGrowthSpace.lean`, lines 52–58), and `MFG.Systems.PowerGrowth.{RegularityH, HypothesisMonotone, HypothesisPowerGrowth, MemLpPer, simpleFlux, Hfin}` (`lean/MFG/Spec/Systems/PowerGrowth.lean`, lines 64–134).
- Challenge: none.
- Vault note: `vault/MFG/Weak/Uniform-Estimates-Split-Constant.md` (cross-referencing `vault/MFG/Weak/Uniform-Estimates-Split-Constant-Regularizer.md` and `vault/MFG/Weak/Power-Growth-Coercivity-Bounds.md`).
- Auditor: `antigravity` (`antigravity-audit-1`), 2026-12-15.

## Premises reconstructed from the source

In `FGU-monotone_revised.tex` (Theorems `thm:apriori-simple.power.growth` and `thm:apriori-weak.power.growth`), given $d$, exponents $\alpha > 1$, $\beta > 0$ ($\bar\beta = \beta + 1$, $\bar\gamma = \alpha(\beta + 1)/\beta$, $\bar\beta' = (\beta + 1)/\beta$), a potential $V \in L^{\bar\beta'}(\mathbb{T}^d)$ with $\lVert V \rVert_{L^{\bar\beta'}} \le R$, and a Hamiltonian $H$ satisfying (H1), (A1), (A2) (with arbitrary constant $C > 0$) plus the two uniform coercivity bounds with constant $c > 0$, let $A_\varepsilon = A + \varepsilon J : \mathcal{K} \to X^*$ be the regularized operator of `\eqref{defAepsi}` / `\eqref{defAepsi.delta}`, where
$$
\langle A(m, u), (\eta, v) \rangle = \int_{\mathbb{T}^d} \bigl((-u - H(x, Du, m) + V)\,\eta + m\,D_p H(x, Du, m) \cdot Dv + (m - 1)\,v\bigr)\, dx
$$
and $J$ is the isotropic $\bar\gamma$-Laplacian regularizer
$$
\langle J(m, u), (\eta, v) \rangle = \int_{\mathbb{T}^d} \bigl(\lvert Du \rvert_2^{\bar\gamma - 2} Du \cdot Dv + \lvert u \rvert^{\bar\gamma - 2} u\,v\bigr)\, dx.
$$
Then for every $\varepsilon \ge 0$ and every $w = (m, u) \in \mathcal{K}$ solving $\langle A_\varepsilon(w), v - w \rangle \ge 0$ ($\forall v \in \mathcal{K}$), $\lVert m \rVert_{L^{\bar\beta}}^{\bar\beta} + \lVert u \rVert_{W^{1,\bar\gamma}}^{\bar\gamma} \le C_0$ for a constant $C_0 > 0$ depending only on $d, c, \alpha, \beta, R$ (independent of $C$, $H$, $V$, $\varepsilon$, and $w$).

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(d : ℕ)` | source | Spatial dimension $d$ of $\mathbb{T}^d$ (includes $d = 0$, where the theorem remains valid). |
| `{c : ℝ}`, `(hc : 0 < c)` | source | Uniform coercivity constant $c > 0$ (`prop:boundsHepsilon` / `thm:apriori-weak.power.growth`, lines 1782, 1894). |
| `{α : ℝ}`, `(hα : 1 < α)` | source | Momentum growth exponent $\alpha > 1$ (`onH.powergrowth`, line 459). |
| `{β : ℝ}`, `(hβ : 0 < β)` | source | Density growth exponent $\beta > 0$ (`onH.powergrowth`, line 459). |
| `{R : ℝ}`, `(hR : 0 ≤ R)` | source | Upper bound on $\lVert V \rVert_{L^{\bar\beta'}}$ so $C_0$ depends only on $(d, c, \alpha, \beta, R)$ (Remark `rmk:onC`, line 369). |
| `H : Point d → Point d → ℝ → ℝ`, `DpH : Point d → Point d → ℝ → Point d` | source | Hamiltonian $H$ and its momentum gradient $D_p H$ in cube coordinates (`Point d = Fin d → ℝ` with sup norm). |
| `hmon.periodic_H` (`RegularityH` field) | source | $\mathbb{Z}^d$-periodicity of $x \mapsto H(x, p, m)$ encoding domain $\mathbb{T}^d$ (line 381). |
| `hmon.measurable_H` (`RegularityH` field) | source | Joint Borel measurability of $H$ on $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}^+$ (open finding `FGU-BOREL`). |
| `hmon.continuous_H_pm` (`RegularityH` field) | source | Continuity of $(p, m) \mapsto H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (H1, line 381). |
| `hmon.hasFDerivAt_H_p` (`RegularityH` field) | source | $D_p H(x, p, m)$ is the Fréchet $p$-derivative of $H(x, \cdot, m)$ for a.e. $x$, all $p$, $m > 0$ (H1, line 381). |
| `hmon.continuous_DpH_pm` (`RegularityH` field) | source | Continuity of $(p, m) \mapsto D_p H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (H1, line 381). |
| `hmon.monotone` (`HypothesisMonotone` field) | source | Lasry–Lions monotonicity `\eqref{hmon}` (A1, lines 420–430). |
| `hpow.C`, `hpow.hC : 0 < hpow.C` (`HypothesisPowerGrowth` fields) | source | Arbitrary power-growth constant $C > 0$ (line 459; $C_0$ is independent of `hpow.C`). |
| `hpow.α`, `hpow.hα : 1 < hpow.α` (`HypothesisPowerGrowth` fields) | source | Momentum growth exponent in `hpow` (line 459). |
| `hpow.β`, `hpow.hβ : 0 < hpow.β` (`HypothesisPowerGrowth` fields) | source | Density growth exponent in `hpow` (line 459). |
| `hpow.α = α`, `hpow.β = β` | typing | Identifies the bundled exponent fields of `hpow` with the outer parameters `α`, `β`. |
| `hpow.H_zero_momentum_upper` (`HypothesisPowerGrowth` field) | source | Zero-momentum upper bound `\eqref{eq:assH.upper.simple}` with `hpow.C` (line 461). |
| `hpow.DpH_upper` (`HypothesisPowerGrowth` field) | source | Upper bound on $\lVert D_p H \rVert$ `\eqref{eq:assH.DpH.upper.simple}` with `hpow.C` (line 463), used only qualitatively. |
| `hpow.H_lower` (`HypothesisPowerGrowth` field) | source | Lower bound `\eqref{eq:assH.lower.simple}` with `hpow.C` (line 464). |
| `CoercivityBounds.H_zero_momentum_upper` (`CoercivityBounds` field) | source | Uniform zero-momentum upper bound with constant $c > 0$ (`prop:boundsHepsilon` at $p = 0$, line 1784). |
| `CoercivityBounds.H_lower` (`CoercivityBounds` field) | source | Uniform lower bound `\eqref{eq:H-epsilon.lower.uniform}` with constant $c > 0$ (line 1786). |
| `CoercivityBounds.hc : 0 < c`, `CoercivityBounds.hα : 1 < α`, `CoercivityBounds.hβ : 0 < β` (`CoercivityBounds` fields added 15 Dec 2026) | source | Positivity and exponent conditions of `onH.powergrowth` (line 459), already satisfied by outer hypotheses `hc`, `hα`, `hβ`. |
| `V : Field d`, `hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V`, `lpNorm V ... (cubeMeasure d) ≤ R` | source | Potential $V \in L^{\bar\beta'}([0, 1)^d)$ (identified with $L^{\bar\beta'}(\mathbb{T}^d)$, no periodicity needed) bounded by $R$ (lines 315, 328). |
| `ε : ℝ`, `0 ≤ ε` | source | Regularization weight $\varepsilon \ge 0$ (matches Lemma `lem:strong.is.strong`, line 1148, and extends $0 < \varepsilon \le 1$ of `thm:apriori-weak.power.growth`). |
| `w ∈ K hpow` | source | Candidate solution $w = (m, u) \in \mathcal{K}$ (line 1191). |
| `∀ v ∈ K hpow, 0 ≤ (regularizedOperator hmon hpow hV ε w) (v - w)` | source | Strong variational inequality `\eqref{eq:Aepsi.strong-ineq}` for $A + \varepsilon J$ with `J = valueRegularizer` (`regularizerIso`, lines 925–933 and 1826–1834). |

No `excess` binders or hypotheses.

## Source against note and Note against Lean

1. **Operator $A$:** Lines 23–29 of `vault/MFG/Weak/Uniform-Estimates-Split-Constant.md` give the complete pairing including `+ (m - 1) v`, `Hfin`, `simpleFlux`, and `A(w) = 0` for `w ∉ K`, matching `A_apply` (`lean/MFG/Weak/PowerGrowthOperator.lean:35–47`) and `FGU-monotone_revised.tex` (lines 925–933, 1826–1834).
2. **Value regularizer $J$:** Lines 29–35 state the isotropic $\bar\gamma$-Laplacian regularizer with Euclidean gradient length, matching `valueRegularizer_apply`, `regularizerIso_apply`, and `FGU-monotone_revised.tex` (lines 1831–1832).
3. **Potential $V$:** Line 15 specifies $V \in L^{\bar\beta'}([0, 1)^d)$ with `(no periodicity is assumed)` and $\lVert V \rVert_{L^{\bar\beta'}} \le R$, matching `MemLpPer` and `lpNorm V ... (cubeMeasure d) ≤ R`.
4. **Norms and sup norm cross-reference:** Line 35 cross-references `[[Uniform-Estimates-Split-Constant-Regularizer]]` and `[[Power-Growth-Coercivity-Bounds]]`, preserving the theorem up to a $d$-dependent adjustment of $c$.

## Witness / constant dependence, vacuity, and junk values

- **Constant dependence:** `∃ C₀ : ℝ, 0 < C₀ ∧ ∀ H DpH hmon hpow ... V hV hVR ε hε w hw hvi, ...` quantifies $C_0$ strictly before $H, D_p H, h_{\mathrm{mon}}, h_{\mathrm{pow}}$ (hence before `hpow.C`), $V$, $\varepsilon$, and $w$. Thus $C_0$ depends only on $(d, c, \alpha, \beta, R)$, matching Remark `rmk:onC` and Theorem `thm:apriori-weak.power.growth`.
- **Conclusion:** Bounds both $\lVert m \rVert_{L^{\bar\beta}}^{\bar\beta} + \lVert u \rVert_{W^{1, \bar\gamma}}^{\bar\gamma} \le C_0$ (as in `thm:apriori-weak.power.growth`, line 1887) and the product norm $\lVert w \rVert_X \le C_0$ (slightly stronger, explicitly noted).
- **Vacuity:** Non-vacuous for any $d \ge 0$, $c \ge 1$, $\alpha > 1$, $\beta > 0$, $R \ge 0$ (e.g., $H(x, p, m) = \sum_i \lvert p_i \rvert^\alpha / c - m^\beta / c$, $V \equiv 0$, $\varepsilon = 0$, $w = (1, 1)$).
- **Junk values:** Both `hc : 0 < c`, `hα : 1 < α`, `hβ : 0 < β` and the matching fields of `CoercivityBounds` eliminate division by zero and `Real.zero_rpow` junk values; `hV : MemLpPer ... V` ensures `lpNorm` is finite; `Hfin` equals the right limit at $0^+$ a.e. under `HypothesisMonotone` and `HypothesisPowerGrowth`.

## Mechanical warnings from `mfg.py coherence`

- `python3 tools/mfg.py coherence` reports `coherence: 1565 notes, 0 problems` with zero mechanical warnings.
