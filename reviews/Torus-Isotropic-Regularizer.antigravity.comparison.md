# Fidelity audit: `Torus-Isotropic-Regularizer`

- **Note:** `vault/AnalysisBase/Sobolev/Torus-Isotropic-Regularizer.md`
- **Lean declarations (8):** `AnalysisBase.Sobolev.Torus.regularizerIso`, `isoPairing`, `isoFluxCoord`, `isoFlux`, `memLp_isoFluxCoord`, `continuous_isoFluxCoord`, `abs_isoFluxCoord_le`, `isoFluxCoord_growth` (`lean/AnalysisBase/Spec/Sobolev/TorusRegularizerIso.lean:45–106`)
- **Challenge:** none (library specification definitions and their elaborating helper lemmas in `Spec/`)
- **Fingerprint:** `e363d30c94be01f0d4f9cb562ec91133fbd45598176f1785dcccd8863d53e9db`
- **Source:** Rita Ferreira, Diogo Gomes, and Melih Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, equation `defAepsi`, lines 924–934; also `defAepsi.delta`, lines 1826–1834), moved into `Spec/` on 12 December 2026 (`docs/SPEC_CHANGES.md`).

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` (lines 901–934):
- Spatial domain: the $d$-dimensional flat torus $\mathbb{T}^d$ with Lebesgue/normalized Haar measure.
- Regularization exponent: $\bar{\gamma} > 1$ (generalized here to any real $p > 1$, with Hölder conjugate $q = p / (p - 1)$).
- For $u \in W^{1,p}(\mathbb{T}^d)$, the isotropic $p$-Laplacian + $L^p$ regularization term in `\eqref{defAepsi}` defines the continuous linear functional $R_p(u) \in (W^{1,p}(\mathbb{T}^d))^*$ given for $v \in W^{1,p}(\mathbb{T}^d)$ by
  $$\langle R_p(u), v \rangle = \int_{\mathbb{T}^d} \bigl(\lvert u \rvert^{p - 2} u v + \lvert Du \rvert^{p - 2} Du \cdot Dv\bigr)\,dx,$$
  where $\lvert Du \rvert$ is the Euclidean norm of the weak gradient $Du$. This is the Gâteaux derivative of $u \mapsto \frac{1}{p}\int_{\mathbb{T}^d}(\lvert u \rvert^p + \lvert Du \rvert^p)\,dx$ and satisfies $\langle R_p(u), u \rangle = \lVert u \rVert_{L^p}^p + \lVert \lvert Du \rvert \rVert_{L^p}^p$.

## Binder and hypothesis audit

Every binder across all eight declarations in `lean/AnalysisBase/Spec/Sobolev/TorusRegularizerIso.lean:45–106` is listed below (none introduces a new bundled structure; `W1p` is the already-audited torus Sobolev space):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `d` | `{d : ℕ}` (`isoFluxCoord`, `continuous_isoFluxCoord`, `abs_isoFluxCoord_le`, `isoFluxCoord_growth`, `memLp_isoFluxCoord`, `isoFlux`, `regularizerIso`) | source | Spatial dimension $d$ of $\mathbb{T}^d$ and $\mathbb{R}^d$ (includes $d = 0$, where the gradient sum is empty and only the $L^p$ value term remains). |
| `p` | `{p : ℝ}` or `(p : ℝ)` (all 8 declarations) | ruled (plan.md, section 14) | Real exponent $p$, generalizing FGU's $\bar{\gamma} > 1$ to arbitrary $p > 1$; the construction holds for every $p > 1$ by the exact same Hölder pairing and Nemytskii bound (`q = p / (p - 1) > 1`, `‖powerMap p w‖ = ‖w‖^(p-1)`). |
| `[Fact (1 ≤ ENNReal.ofReal p)]` | `[Fact (1 ≤ ENNReal.ofReal p)]` (`isoPairing`, `memLp_isoFluxCoord`, `isoFlux`, `regularizerIso`) | typing | Mathlib typeclass required for `Lp`, `W1p`, and `StrongDual` instances; mathematically implied by `hp : 1 < p` (and omitted via `omit` on `continuous_isoFluxCoord`, `abs_isoFluxCoord_le`, `isoFluxCoord_growth`). |
| `hp` | `(hp : 1 < p)` (all except `isoFluxCoord`) | source | Exponent condition $p > 1$ ensuring $q = p/(p-1) \in (1, \infty)$ and continuity/integrability of the flux. |
| `α`, `[MeasurableSpace α]`, `μ` | `{α : Type*} [MeasurableSpace α] (μ : Measure α)` (`isoPairing`) | ruled (plan.md, section 14) | General measure space for the Hölder pairing helper `isoPairing`, which holds for any measure $\mu$ by Mathlib's `ContinuousLinearMap.lpPairing` (instantiated at `torusMeasure d` in `regularizerIso`). |
| `h` | `(h : Lp ℝ (ENNReal.ofReal (Real.conjExponent p)) μ)` (`isoPairing`) | typing | Element of the conjugate space $L^q(\mu)$ paired against $L^p(\mu)$. |
| `i` | `(i : Fin d)` (`isoFluxCoord`, `continuous_isoFluxCoord`, `abs_isoFluxCoord_le`, `isoFluxCoord_growth`, `memLp_isoFluxCoord`, `isoFlux`) | source | Coordinate index $i \in \{1, \dots, d\}$ of the gradient flux $\lvert Du \rvert^{p - 2} \partial_i u$. |
| `w` | `(w : EuclideanSpace ℝ (Fin d))` (`isoFluxCoord`, `abs_isoFluxCoord_le`, `isoFluxCoord_growth`) | source | Gradient vector $w \in \mathbb{R}^d$ with Euclidean norm. |
| `u` | `(u : W1p d (ENNReal.ofReal p))` (`memLp_isoFluxCoord`, `isoFlux`, `regularizerIso`) | source | Input Sobolev function $u \in W^{1,p}(\mathbb{T}^d)$. |

No `excess` hypotheses appear.

## Separate definition verdicts (`regularizerIso`, `isoPairing`, `isoFluxCoord`, `isoFlux`)

1. **Body — PASS:**
   - `isoPairing μ hp h` applies `(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal (Real.conjExponent p)) (ENNReal.ofReal p) h`, producing the exact continuous linear functional $g \mapsto \int h g \, d\mu$ on $L^p(\mu)$.
   - `isoFluxCoord p i w := EuclideanSpace.proj i (powerMap p w)` computes the $i$th coordinate $\lVert w \rVert^{p - 2} w_i$ using the Euclidean norm on `EuclideanSpace ℝ (Fin d)` (vanishing at $w = 0$ for all $p$).
   - `isoFlux hp u i := (memLp_isoFluxCoord hp u i).toLp _` lifts $x \mapsto \lVert Du(x) \rVert^{p - 2} \partial_i u(x)$ into $L^q(\mathbb{T}^d)$.
   - `regularizerIso hp u := (AnalysisBase.Lp.dualityMap hp (value u)).comp value + ∑ i : Fin d, (isoPairing (torusMeasure d) hp (isoFlux hp u i)).comp (gradient i)` yields the exact functional $v \mapsto \int_{\mathbb{T}^d} \lvert u \rvert^{p - 2} u v + \int_{\mathbb{T}^d} \lVert Du \rVert^{p - 2} \langle Du, Dv \rangle$, verified by `regularizerIso_apply` (`lean/AnalysisBase/Sobolev/TorusRegularizerIsotropic.lean:274–283`).
2. **Carrier / type — PASS:**
   - `regularizerIso` maps `W1p d (ENNReal.ofReal p)` to `StrongDual ℝ (W1p d (ENNReal.ofReal p))` (i.e. $(W^{1,p}(\mathbb{T}^d))^*$). All helper definitions carry exact `Lp` / `StrongDual` / `EuclideanSpace` types.
3. **Well-defined independently of representatives — PASS:**
   - Although `memLp_isoFluxCoord` evaluates `gradientField u` (which uses chosen representatives of `gradient i u`), changing representatives on a null set changes `isoFluxCoord p i (gradientField u x)` only on a null set, and `.toLp` in `isoFlux` quotients back to a canonical class in `Lp ℝ (ENNReal.ofReal q) (torusMeasure d)`. Both `dualityMap` and `isoPairing` depend only on `Lp` equivalence classes, so `regularizerIso hp u` is completely independent of representatives.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of the isotropic regularizer in `\eqref{defAepsi}` of Ferreira–Gomes–Üçer (2025) (with Euclidean $\lvert Du \rvert$, distinct from the coordinatewise $\sum_i \lvert \partial_i u \rvert^{p - 2} \partial_i u \partial_i v$ regularizer for $d \ge 2, p \neq 2$). Every theorem cited in `## Behaviour` (`regularizerIso_apply`, `regularizerIso_self`, `isMonotoneOperator_regularizerIso`, `isHemicontinuousOperator_regularizerIso`, `norm_rpow_le_regularizerIso_self`) exists with the stated meaning in `lean/AnalysisBase/Sobolev/TorusRegularizerIsotropic.lean`.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` appears in the definitions (internal `Lp` representatives are quotiented away by `.toLp` and `lpPairing`).
   - At $w = 0$ (and $u(x) = 0$), `powerMap p 0 = 0` by `smul_zero` for every $p$, so `isoFluxCoord p i 0 = 0` without relying on `0 ^ (p - 2)`.
   - All integrands in `regularizerIso_apply` are proved integrable (`integrable_dualityMap`, `integrable_regularizerIso_gradient`), so Bochner integration never hits the non-integrable junk value `0`.

## Theorem checks (`continuous_isoFluxCoord`, `abs_isoFluxCoord_le`, `isoFluxCoord_growth`, `memLp_isoFluxCoord`)

- **Constants and witnesses:** None of the four helper lemmas introduces existential constants or hidden parameter dependencies: `abs_isoFluxCoord_le` has exact constant `1`, `isoFluxCoord_growth` has exact constants `(0, 1)` and exponent `p / Real.conjExponent p = p - 1`, and `continuous_isoFluxCoord` and `memLp_isoFluxCoord` hold for every `d`, `1 < p`, `i`, and `u`.

## Vault note and mechanical `mfg.py coherence` check

- `vault/AnalysisBase/Sobolev/Torus-Isotropic-Regularizer.md` accurately describes `regularizerIso` and all seven helpers, links `[[Torus-Sobolev-Space]]`, `[[Torus-Measure]]`, `[[Torus-Gradient-Field]]`, `[[Lp-Duality-Map]]`, and `[[Power-Map]]`, and matches `FGU-monotone_revised.tex` `\eqref{defAepsi}` (minor citation range note: the `+ |u|^{\bar\gamma-2} u \nu` continuation line of `\eqref{defAepsi}` is on line 931 rather than 930).
- `mfg.py coherence` reports `1401 notes, 0 problems` with zero mechanical warnings and no zero-argument `Prop` in the closure of `Torus-Isotropic-Regularizer`.
