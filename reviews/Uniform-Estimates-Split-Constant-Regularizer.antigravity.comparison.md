# Fidelity Audit: `Uniform-Estimates-Split-Constant-Regularizer`

Verdict: PASS

Rechecked and revised on 15 December 2026 against fingerprint `044e7e02f724fc1bfdfd744808ea6e99ba4649d7f5738b48d1a69461bed55ad0` (since prior audit commit `a0ddeb4c`): the Lean signature `MFG.Weak.PowerGrowth.uniform_estimates_split_of_regularizer` and `vault/MFG/Weak/Uniform-Estimates-Split-Constant-Regularizer.md` are unchanged, while `MFG.Weak.PowerGrowth.CoercivityBounds` in `lean/MFG/Spec/Weak/PowerGrowthOperator.lean` (lines 72–82) gained the three fields `hc : 0 < c`, `hα : 1 < α`, and `hβ : 0 < β` (`docs/SPEC_CHANGES.md`, 15 December 2026). Because `uniform_estimates_split_of_regularizer` already assumes `hc : 0 < c`, `hα : 1 < α`, and `hβ : 0 < β` as outer hypotheses, the theorem's mathematical content is logically unchanged, zero excess assumptions enter, and every verdict continues to hold.

Earlier check (13 December 2026, fingerprint `2e4c9f997e85c190baf1f60f598b5edc3b023d8623995358734cf2c04934b106`) confirmed that moving the supporting definitions into `Spec/` left the theorem unchanged. Earlier check (11 December 2026, fingerprint `fd01b5348cbce5dc1cc80344f02a10d9c94b86ef9261a759886eff6b1f96dd75`) confirmed that all earlier note defects were fixed.

## Source compared

- Rita Ferreira, Diogo Gomes, and Melih Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`), `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`: Theorem `thm:main-simple.power.growth` (lines 314–316), Theorem `thm:main-weak.power.growth` (lines 327–329), Remark `rmk:onC` (lines 369–371), Assumptions (H1), (A1), (A2), (A4) (lines 379–493), operator definition `defAepsi` (lines 925–933), Lemma `lem:strong.is.strong` (lines 1147–1186), Theorem `thm:apriori-simple.power.growth` (lines 1190–1270), Proposition `prop:boundsHepsilon` (lines 1781–1818), operator `defAepsi.delta` (lines 1826–1834), and Theorem `thm:apriori-weak.power.growth` (lines 1881–1895).
- Misprints file checked: `paper_registry/misprints/FerreiraGomesUcer2025.md` (no entry alters the uniform estimate or operator definition).

## Formal declarations inspected

- Lean theorem: `MFG.Weak.PowerGrowth.uniform_estimates_split_of_regularizer` in `lean/MFG/Weak/PowerGrowthAprioriSplit.lean` (lines 326–340).
- Structures and operator definitions inspected: `MFG.Systems.PowerGrowth.RegularityH`, `HypothesisMonotone`, `HypothesisPowerGrowth`, `MemLpPer`, `simpleFlux`, `Hfin` (`lean/MFG/Spec/Systems/PowerGrowth.lean`, lines 64–134), `MFG.Weak.PowerGrowth.X`, `K` (`lean/MFG/Spec/Weak/PowerGrowthSpace.lean`, lines 52–58), `MFG.Weak.PowerGrowth.A`, `CoercivityBounds` (`lean/MFG/Spec/Weak/PowerGrowthOperator.lean`, lines 39–46, 72–82), and `A_apply`, `A_of_not_mem` (`lean/MFG/Weak/PowerGrowthOperator.lean`, lines 35–55).
- Challenge: none.
- Vault note: `vault/MFG/Weak/Uniform-Estimates-Split-Constant-Regularizer.md`.
- Auditor: `antigravity` (`antigravity-audit-1`), 2026-12-15.

## Premises reconstructed from the source

In `FGU-monotone_revised.tex` (Theorems `thm:apriori-simple.power.growth` and `thm:apriori-weak.power.growth`), given $d$, exponents $\alpha > 1$, $\beta > 0$ (with $\bar\beta = \beta + 1$, $\bar\gamma = \alpha(\beta + 1)/\beta$, $\bar\beta' = (\beta + 1)/\beta$), a potential $V \in L^{\bar\beta'}(\mathbb{T}^d)$ with $\lVert V \rVert_{L^{\bar\beta'}} \le R$, and a Hamiltonian $H$ satisfying (H1), (A1), (A2) (with some constant $C > 0$) together with the two coercivity bounds $H(x, 0, m) \le -m^\beta/c + c$ and $H(x, p, m) \ge \lvert p \rvert^\alpha/c - c(m^\beta + 1)$ for a uniform constant $c > 0$, let $A : \mathcal{K} \to X^*$ be the MFG operator
$$
\langle A(m, u), (\eta, v) \rangle = \int_{\mathbb{T}^d} \bigl((-u - H(x, Du, m) + V)\,\eta + m\,D_p H(x, Du, m) \cdot Dv + (m - 1)\,v\bigr)\, dx.
$$
For any $\varepsilon \ge 0$ and any regularizer $J : X \to X^*$ vanishing on density variations $(\eta, 0)$ and satisfying $\langle J(w), w \rangle \ge 0$ (generalizing the paper's $\bar\gamma$-Laplacian), any solution $w = (m, u) \in \mathcal{K}$ of $\langle (A + \varepsilon J)(w), v - w \rangle \ge 0$ ($\forall v \in \mathcal{K}$) obeys $\lVert m \rVert_{L^{\bar\beta}}^{\bar\beta} + \lVert u \rVert_{W^{1,\bar\gamma}}^{\bar\gamma} \le C_0$ for a constant $C_0 > 0$ depending only on $d, c, \alpha, \beta, R$ (and not on $C$, $H$, $V$, $\varepsilon$, $J$, or $w$).

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(d : ℕ)` | source | Spatial dimension $d$ of $\mathbb{T}^d$ (includes $d = 0$, where the theorem remains valid). |
| `{c : ℝ}`, `(hc : 0 < c)` | source | Uniform coercivity constant $c > 0$ from `prop:boundsHepsilon` / `thm:apriori-weak.power.growth` (lines 1782, 1894). |
| `{α : ℝ}`, `(hα : 1 < α)` | source | Momentum growth exponent $\alpha > 1$ (`onH.powergrowth`, line 459). |
| `{β : ℝ}`, `(hβ : 0 < β)` | source | Density growth exponent $\beta > 0$ (`onH.powergrowth`, line 459). |
| `{R : ℝ}`, `(hR : 0 ≤ R)` | source | Upper bound on $\lVert V \rVert_{L^{\bar\beta'}}$ so $C_0$ depends only on $(d, c, \alpha, \beta, R)$ (Remark `rmk:onC`, line 369). |
| `H : Point d → Point d → ℝ → ℝ`, `DpH : Point d → Point d → ℝ → Point d` | source | Hamiltonian $H$ and its momentum gradient $D_p H$ in cube coordinates (`Point d = Fin d → ℝ` with sup norm). |
| `hmon.periodic_H` (`RegularityH` field) | source | $\mathbb{Z}^d$-periodicity of $x \mapsto H(x, p, m)$ encoding domain $\mathbb{T}^d$ (line 381). |
| `hmon.measurable_H` (`RegularityH` field) | source | Joint Borel measurability of $H$ on $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}^+$ (stricter than Lebesgue measurability; open finding `FGU-BOREL`). |
| `hmon.continuous_H_pm` (`RegularityH` field) | source | Continuity of $(p, m) \mapsto H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (H1, line 381). |
| `hmon.hasFDerivAt_H_p` (`RegularityH` field) | source | $D_p H(x, p, m)$ is the Fréchet $p$-derivative of $H(x, \cdot, m)$ for a.e. $x$, all $p$, $m > 0$ (H1, line 381). |
| `hmon.continuous_DpH_pm` (`RegularityH` field) | source | Continuity of $(p, m) \mapsto D_p H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (H1, line 381). |
| `hmon.monotone` (`HypothesisMonotone` field) | source | Lasry–Lions monotonicity `\eqref{hmon}` (A1, lines 420–430). |
| `hpow.C`, `hpow.hC : 0 < hpow.C` (`HypothesisPowerGrowth` fields) | source | Arbitrary power-growth constant $C > 0$ (line 459; $C_0$ does not depend on `hpow.C`). |
| `hpow.α`, `hpow.hα : 1 < hpow.α` (`HypothesisPowerGrowth` fields) | source | Momentum growth exponent in `hpow` (line 459). |
| `hpow.β`, `hpow.hβ : 0 < hpow.β` (`HypothesisPowerGrowth` fields) | source | Density growth exponent in `hpow` (line 459). |
| `hpow.α = α`, `hpow.β = β` | typing | Links the bundled exponent fields of `hpow` to the outer parameters `α`, `β`. |
| `hpow.H_zero_momentum_upper` (`HypothesisPowerGrowth` field) | source | Zero-momentum upper bound `\eqref{eq:assH.upper.simple}` with `hpow.C` (line 461). |
| `hpow.DpH_upper` (`HypothesisPowerGrowth` field) | source | Upper bound on $\lVert D_p H \rVert$ `\eqref{eq:assH.DpH.upper.simple}` with `hpow.C` (line 463), used only qualitatively for integrability of `A`. |
| `hpow.H_lower` (`HypothesisPowerGrowth` field) | source | Lower bound `\eqref{eq:assH.lower.simple}` with `hpow.C` (line 464). |
| `CoercivityBounds.H_zero_momentum_upper` (`CoercivityBounds` field) | source | Uniform zero-momentum upper bound with constant $c > 0$ (`prop:boundsHepsilon` at $p = 0$, line 1784). |
| `CoercivityBounds.H_lower` (`CoercivityBounds` field) | source | Uniform lower bound `\eqref{eq:H-epsilon.lower.uniform}` with constant $c > 0$ (line 1786). |
| `CoercivityBounds.hc : 0 < c`, `CoercivityBounds.hα : 1 < α`, `CoercivityBounds.hβ : 0 < β` (`CoercivityBounds` fields added 15 Dec 2026) | source | Positivity and exponent conditions of `onH.powergrowth` (line 459), already satisfied by outer hypotheses `hc`, `hα`, `hβ`. |
| `V : Field d`, `hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V`, `lpNorm V ... (cubeMeasure d) ≤ R` | source | Potential $V \in L^{\bar\beta'}([0, 1)^d)$ (no periodicity assumed; identified with $L^{\bar\beta'}(\mathbb{T}^d)$) bounded by $R$ (lines 315, 328). |
| `J : X hpow → StrongDual ℝ (X hpow)` | ruled (plan.md section 14) | Abstract regularizer generalizing the paper's $\bar\gamma$-Laplacian (`defAepsi`, line 930); proof sketch below. |
| `ε : ℝ`, `0 ≤ ε` | source | Regularization weight $\varepsilon \ge 0$ (includes $\varepsilon = 0$, matching Lemma `lem:strong.is.strong`, line 1148). |
| `w ∈ K hpow` | source | Candidate solution $w = (m, u) \in \mathcal{K} = L^{\bar\beta}(\mathbb{T}^d; \mathbb{R}^+_0) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ (line 1191). |
| `∀ η, (J w) (η, 0) = 0` | ruled (plan.md section 14) | Abstract condition satisfied by the paper's $\bar\gamma$-Laplacian, ensuring density variations isolate the Hamilton–Jacobi inequalities; proof sketch below. |
| `0 ≤ (J w) w` | ruled (plan.md section 14) | Abstract condition satisfied by the paper's $\bar\gamma$-Laplacian ($\int (\lvert Du \rvert^{\bar\gamma} + \lvert u \rvert^{\bar\gamma}) \ge 0$), ensuring $\varepsilon \langle J(w), w \rangle \ge 0$ drops with the right sign in the energy bound; proof sketch below. |
| `∀ v ∈ K hpow, 0 ≤ ((A hmon hpow hV + ε • J) w) (v - w)` | source | Strong variational inequality `\eqref{eq:Aepsi.strong-ineq}` (line 1150). |

No `excess` binders or hypotheses.

**Proof sketch for the `ruled (plan.md section 14)` abstract-regularizer generalization:** In the proof of Theorems `thm:apriori-simple.power.growth` and `thm:apriori-weak.power.growth` (`FGU-monotone_revised.tex`, lines 1150–1270 and 1881–1895), the regularizer $J$ enters in exactly two places. First, testing the variational inequality with $v = (m + \eta, u)$ for admissible density perturbations $\eta$ uses $\langle J(w), (\eta, 0) \rangle = 0$ so that $J$ vanishes from the Hamilton–Jacobi inequality $u + H^{\mathrm{fin}}(x, Du, m) - V \le 0$ a.e., which combined with `CoercivityBounds.H_lower` bounds $\int u$ above and yields the gradient bound via Poincaré–Wirtinger. Second, testing with $v = (0, 0) \in K$ gives $\langle A(w), w \rangle + \varepsilon \langle J(w), w \rangle \le 0$; because $\varepsilon \ge 0$ and $\langle J(w), w \rangle \ge 0$, the regularization term drops to yield $\langle A(w), w \rangle \le 0$, which combined with convexity of $H$ in $p$ and `CoercivityBounds.H_zero_momentum_upper` bounds $\int u$ below by $\lVert m \rVert_{L^{\bar\beta}}^{\bar\beta} / c$ minus lower-order terms. Combining the upper and lower bounds on $\int u$ closes the uniform estimate on $\lVert m \rVert_{L^{\bar\beta}}^{\bar\beta} + \lVert u \rVert_{W^{1, \bar\gamma}}^{\bar\gamma}$ and $\lVert w \rVert_X$ with a constant $C_0$ depending only on $(d, c, \alpha, \beta, R)$.

## Source against note and Note against Lean

1. **Operator $A$ and zero-density extensions:** Lines 20 and 23 of `vault/MFG/Weak/Uniform-Estimates-Split-Constant-Regularizer.md` give the full pairing including `+ (m - 1) v`, `Hfin`, `simpleFlux`, and $A = 0$ off $K$, matching `A_apply` (`lean/MFG/Weak/PowerGrowthOperator.lean`, lines 35–47) and `FGU-monotone_revised.tex` (lines 925–933, 1826–1834).
2. **Potential $V$:** Line 17 states $V \in L^{\bar\beta'}([0, 1)^d)$ `(no periodicity is assumed)` with $\|V\|_{L^{\bar\beta'}} \le R$, matching `MemLpPer` and `lpNorm V ... (cubeMeasure d) ≤ R`.
3. **Spaces, norms, and abstract regularizer:** Line 17 accurately describes the max product norm on $X$ and max norm on $W^{1, \bar\gamma}$, and lines 23–27 accurately state the abstract regularizer conditions and variational inequality.

## Witness / constant dependence, vacuity, and junk values

- **Constant dependence:** `∃ C₀ : ℝ, 0 < C₀ ∧ ∀ H DpH hmon hpow ... V hV hVR J ε hε w hw hJ0 hJw hvi, ...` places $C_0$ outside all problem data, so $C_0$ depends only on $(d, c, \alpha, \beta, R)$ and never on `hpow.C`, $H$, $V$, $J$, $\varepsilon$, or $w$, matching Remark `rmk:onC` and Theorem `thm:apriori-weak.power.growth`.
- **Conclusion:** Bounds both $\lVert m \rVert_{L^{\bar\beta}}^{\bar\beta} + \lVert u \rVert_{W^{1, \bar\gamma}}^{\bar\gamma} \le C_0$ (matching the paper) and $\lVert w \rVert_X \le C_0$ (slightly stronger, noted in `## Fidelity`).
- **Vacuity:** Non-vacuous for any $d \ge 0$, $c \ge 1$, $\alpha > 1$, $\beta > 0$, $R \ge 0$: e.g., $d = 1$, $H(x, p, m) = \lvert p \rvert^\alpha - m^\beta$, $D_p H = \alpha \lvert p \rvert^{\alpha - 2} p$, $V \equiv 0$, $J = 0$, $\varepsilon = 0$, $w = (1, 1) \in K$ satisfies $A(w) = 0$ and all hypotheses.
- **Junk values:** Both `hc : 0 < c`, `hα : 1 < α`, `hβ : 0 < β` and the matching fields of `CoercivityBounds` prevent division by zero and `Real.zero_rpow` junk values; `hV : MemLpPer ... V` ensures `lpNorm` is finite; `Hfin` equals the right limit at $0^+$ a.e. under `HypothesisMonotone` and `HypothesisPowerGrowth`.

## Mechanical warnings from `mfg.py coherence`

- `python3 tools/mfg.py coherence` reports `coherence: 1565 notes, 0 problems` with zero mechanical warnings.
