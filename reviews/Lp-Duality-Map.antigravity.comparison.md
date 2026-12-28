# Fidelity audit: `Lp-Duality-Map`

- **Note:** `vault/AnalysisBase/Lp/Lp-Duality-Map.md`
- **Lean declarations (2):**
  - `AnalysisBase.Lp.dualityMap` (`lean/AnalysisBase/Spec/Lp/DualityMap.lean:47–56`)
  - `AnalysisBase.Lp.memLp_dualityPower` (`lean/AnalysisBase/Spec/Lp/DualityMap.lean:34–44`)
- **Challenge:** none (library specification definition and its elaborating integrability lemma in `Spec/`)
- **Fingerprint:** `205432a129f23084f6b71a305468339987dff66aa43a531f10cc6ab8b5b4ae22`
- **Source:** Standard monotone-operator theory on real $L^p$ spaces (no numbered textbook source listed in frontmatter; supports the $p$-Laplacian/isotropic regularizer of `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, moved unchanged into `Spec/` on 12 December 2026 per `docs/SPEC_CHANGES.md`).

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In the standard monotone-operator setting on real $L^p$ spaces (no geometry, general measure space per `plan.md` section 14):
- Let $(X, \Sigma, \mu)$ be an arbitrary measure space (no finiteness or $\sigma$-finiteness assumed).
- Let $p \in (1, \infty)$ be real, with Hölder conjugate $q = \frac{p}{p - 1} \in (1, \infty)$ satisfying $\frac{1}{p} + \frac{1}{q} = 1$ and $(p - 1)q = p$.
- For $f \in L^p(\mu; \mathbb{R})$, the signed power $\operatorname{sgn}(f)\lvert f \rvert^{p - 1}$ (written $\lvert f \rvert^{p - 2} f$ with the continuous value $0$ at $f = 0$) satisfies $\lvert \lvert f \rvert^{p - 2} f \rvert^q = \lvert f \rvert^p \in L^1(\mu)$, hence belongs to $L^q(\mu; \mathbb{R})$ with $L^q$-norm $\lVert f \rVert_{L^p}^{p - 1}$.
- The (unnormalized) $L^p$ duality map $J_p : L^p(\mu; \mathbb{R}) \to (L^p(\mu; \mathbb{R}))^*$ sends $f$ to the bounded linear functional
  $$g \mapsto \int_X \lvert f \rvert^{p - 2} f g \, d\mu \qquad (g \in L^p(\mu; \mathbb{R})),$$
  which satisfies $\langle J_p(f), f \rangle = \lVert f \rVert_{L^p}^p$ and $\lVert J_p(f) \rVert_{(L^p)^*} = \lVert f \rVert_{L^p}^{p - 1}$.

## Binder and hypothesis audit

Every binder of `AnalysisBase.Lp.memLp_dualityPower` (`lean/AnalysisBase/Spec/Lp/DualityMap.lean:34–36`) and `AnalysisBase.Lp.dualityMap` (`lean/AnalysisBase/Spec/Lp/DualityMap.lean:47–49`) is listed below (neither uses a project-defined bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `α` | `{α : Type*}` (`memLp_dualityPower`, `dualityMap`) | standing | Underlying carrier of the arbitrary measure space $(X, \Sigma, \mu)$ (general measure setting of `plan.md` section 14). |
| `[MeasurableSpace α]` | `[MeasurableSpace α]` (`memLp_dualityPower`, `dualityMap`) | typing | Measurable-space structure needed to state `Measure α` and `Lp`. |
| `μ` | `{μ : Measure α}` (`memLp_dualityPower`, `dualityMap`) | source | Arbitrary measure $\mu$; no finiteness or $\sigma$-finiteness assumed. |
| `p` | `{p : ℝ}` (`memLp_dualityPower`, `dualityMap`) | source | Real exponent $p$. |
| `[Fact (1 ≤ ENNReal.ofReal p)]` | `[Fact (1 ≤ ENNReal.ofReal p)]` (`dualityMap` only) | typing | Mathlib typeclass required for the `NormedAddCommGroup` / `StrongDual` instance on `Lp ℝ (ENNReal.ofReal p) μ`; mathematically implied by `hp : 1 < p`. |
| `hp` | `(hp : 1 < p)` (`memLp_dualityPower`, `dualityMap`) | source | Exponent condition $p > 1$, ensuring $1 < q = p / (p - 1) < \infty$. |
| `f` | `(f : Lp ℝ (ENNReal.ofReal p) μ)` (`memLp_dualityPower`, `dualityMap`) | source | Real-valued function class $f \in L^p(\mu)$. |

No `excess` hypotheses appear.

## Separate definition verdicts (`dualityMap`)

1. **Body — PASS:**
   - `dualityMap` sets `q := Real.conjExponent p` ($= p/(p - 1)$), proves `ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p)`, lifts `fun x => |f x| ^ (p - 2) * f x` to `Lp ℝ (ENNReal.ofReal q) μ` via `(memLp_dualityPower hp f).toLp`, and applies Mathlib's continuous bilinear Hölder pairing `(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal q) (ENNReal.ofReal p)`.
   - By `AnalysisBase.Lp.dualityMap_apply` (`lean/AnalysisBase/Lp/DualityMap.lean:46–54`), evaluating `dualityMap hp f g` yields the exact Bochner integral $\int \lvert f(x) \rvert^{p - 2} f(x) g(x) \, d\mu(x)$, with integrability proved unconditionally for all $f, g \in L^p(\mu)$ (`integrable_dualityMap`).
2. **Carrier / type — PASS:**
   - `dualityMap` has codomain `StrongDual ℝ (Lp ℝ (ENNReal.ofReal p) μ)`, the continuous real dual of $L^p(\mu; \mathbb{R})$, over an arbitrary measure space `(α, μ)` with no finiteness or $\sigma$-finiteness restriction.
3. **Well-defined independently of representatives — PASS:**
   - Although `fun x => |f x| ^ (p - 2) * f x` applies the `CoeFun` representative of `f : Lp ℝ (ENNReal.ofReal p) μ`, two $\mu$-a.e. equal representatives produce $\mu$-a.e. equal pointwise powers, so both `MemLp` and `.toLp` in `Lp ℝ (ENNReal.ofReal q) μ` are independent of the representative chosen for `f`. Likewise `lpPairing` depends only on the $L^p$ equivalence class of `g`.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of the unnormalized real $L^p$ duality map (the Fréchet derivative of $f \mapsto \frac{1}{p}\lVert f \rVert_{L^p}^p$), satisfying $\langle J_p(f), f \rangle = \lVert f \rVert_{L^p}^p$ (`dualityMap_self`) and $\lVert J_p(f) \rVert \le \lVert f \rVert_{L^p}^{p - 1}$ (`norm_dualityMap_le`), with monotonicity, coercivity, and continuity proved in `AnalysisBase.Lp.DualityMap`. `## Fidelity` explicitly distinguishes it from the normalized Banach-space duality map $\lVert f \rVert^{2 - p} \lvert f \rvert^{p - 2} f$.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` occurs in the definition (the internal `CoeFun` representative of `f : Lp` is quotiented back to `Lp` via `.toLp`, leaving the value canonical).
   - At $f(x) = 0$: for $p \neq 2$ (including $1 < p < 2$, where $p - 2 < 0$), Mathlib gives `|0| ^ (p - 2) * 0 = 0 * 0 = 0`, and for $p = 2$, `|0| ^ 0 * 0 = 1 * 0 = 0`. Thus `|t| ^ (p - 2) * t` equals the continuous signed power $\operatorname{sgn}(t)\lvert t \rvert^{p - 1}$ everywhere on $\mathbb{R}$ for every $p > 1$, with no junk value.
   - Because `|f x| ^ (p - 2) * f x * g x` is integrable for all $f, g \in L^p(\mu)$, the Bochner integral never produces a non-integrable junk value `0`.

## Theorem check (`memLp_dualityPower`)

- **Constants and witnesses:** `memLp_dualityPower` has no existential constants or witnesses in its conclusion; it holds universally for every `(α, μ, p > 1, f)` with exact conjugate exponent `Real.conjExponent p = p / (p - 1)`.
- **Vacuity / non-triviality:** Non-vacuous and exact; on `ℝ`, `|t| ^ (p - 2) * t` coincides with `AnalysisBase.Monotone.powerMap p t`, matching the link to `[[Power-Map]]` in `vault/AnalysisBase/Lp/Lp-Duality-Map.md:19`.

## Vault note and mechanical `mfg.py coherence` check

- `vault/AnalysisBase/Lp/Lp-Duality-Map.md` accurately describes both `dualityMap` and `memLp_dualityPower`, the properties in `AnalysisBase.Lp.DualityMap`, and the unnormalized convention.
- `mfg.py coherence` reports `1401 notes, 0 problems` with zero mechanical warnings and no zero-argument `Prop` in the closure of `Lp-Duality-Map`.
