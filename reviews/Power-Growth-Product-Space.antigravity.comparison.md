# Fidelity audit: Power-Growth-Product-Space

- **Note:** `vault/MFG/Weak/Power-Growth-Product-Space.md`
- **Declarations:** `MFG.Weak.PowerGrowth.X`, `MFG.Weak.PowerGrowth.K`, `MFG.Weak.PowerGrowth.densityRep`, `MFG.Weak.PowerGrowth.valueRep`, `MFG.Weak.PowerGrowth.gradientRep` (`lean/MFG/Spec/Weak/PowerGrowthSpace.lean`)
- **Source:** Ferreira, Gomes, and Üçer (2025), `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Section `sec:proof-power-growth`, lines 901–903 (`\mathcal K`) and lines 924–933 (`defAepsi`)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `c5dbca8338d4d3d744f8b287fd68c7cc6ed73b9dca571cb372ad0808207e69e5`
- **Date:** 2026-12-13

## Independent source reading

In the proof of the simple power-growth theorem (`sec:proof-power-growth`), Ferreira–Gomes–Üçer introduce the ambient Banach space $L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ (line 924) and the closed convex cone of admissible pairs
$$\mathcal{K} = L^{\bar\beta}(\mathbb{T}^d; \mathbb{R}^+_0) \times W^{1,\bar\gamma}(\mathbb{T}^d)$$
(lines 901–903), where $\bar\beta = \beta + 1 > 1$ and $\bar\gamma = \alpha(\beta + 1)/\beta > 1$ are determined by the simple power-growth exponents $\alpha > 1$ and $\beta > 0$, and $\mathbb{T}^d = \mathbb{R}^d/\mathbb{Z}^d$ carries normalized Lebesgue (Haar) measure of total mass $1$. The paper does not fix a particular equivalent norm on the product space or on $W^{1,\bar\gamma}(\mathbb{T}^d)$, and evaluates the Hamiltonian and flux integrands pointwise on $\mathbb{T}^d$ (identified with the unit cube $Q = [0,1)^d$ via integer-periodic representatives).

## Declarations and mathematical check

1. **`MFG.Weak.PowerGrowth.X`** (`abbrev`, `lean/MFG/Spec/Weak/PowerGrowthSpace.lean:52–54`):
   `Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d) × AnalysisBase.Sobolev.Torus.W1p d (ENNReal.ofReal (gammaBar hpow.α hpow.β))`.
   - The `Fact (1 ≤ ...)` instances required by `W1p` and the normed `Lp` space are provided by `densityExponentFact hpow` and `gradientExponentFact hpow`, using `betaBar_gt_one hpow.hβ` and `gammaBar_gt_one hpow.hα hpow.hβ`.
   - `torusMeasure d` is normalized product Haar measure on `UnitAddTorus (Fin d)`.
   - `Prod` carries the maximum norm $\|(m, u)\|_X = \max(\|m\|_{L^{\bar\beta}}, \|u\|_{W^{1,\bar\gamma}})$, and `W1p` carries the maximum graph norm; both choices are equivalent to standard norms and are explicitly disclosed in `## Statement` and `## Fidelity`.
2. **`MFG.Weak.PowerGrowth.K`** (`abbrev`, `lean/MFG/Spec/Weak/PowerGrowthSpace.lean:57–58`):
   The set of `w : X hpow` satisfying `0 ≤ᵐ[torusMeasure d] (w.1 : UnitAddTorus (Fin d) → ℝ)`.
   - Matches $\mathcal{K} = L^{\bar\beta}(\mathbb{T}^d; \mathbb{R}^+_0) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ exactly.
   - Well-defined and invariant under representative choice because any two representatives of the `Lp` class `w.1` agree almost everywhere with respect to `torusMeasure d`.
3. **`MFG.Weak.PowerGrowth.densityRep`**, **`valueRep`**, **`gradientRep`** (`def`, `lean/MFG/Spec/Weak/PowerGrowthSpace.lean:61–70`):
   - `densityRep hpow w := fun x => w.1 (torusQuotient d (WithLp.toLp 2 x))` (`Field d`).
   - `valueRep hpow w := fun x => AnalysisBase.Sobolev.Torus.value w.2 (torusQuotient d (WithLp.toLp 2 x))` (`Field d`).
   - `gradientRep hpow w := fun x i => AnalysisBase.Sobolev.Torus.gradient i w.2 (torusQuotient d (WithLp.toLp 2 x))` (`Gradient d`).
   - Each composes Mathlib's chosen `Lp` representative (for `w.1`, `value w.2`, and each weak derivative `gradient i w.2`) with `torusQuotient d (WithLp.toLp 2 ·)`, i.e. $x \mapsto x \bmod \mathbb{Z}^d$.
   - Representative dependence is explicitly disclosed in `## Statement`: each fixes the representative chosen by Lean's `Lp` construction, and any two choices agree almost everywhere.

## Binder and hypothesis table

| Binder or hypothesis | Source | Classification | Notes |
|---|---|---|---|
| `d : ℕ` | Ambient torus dimension $\mathbb{T}^d$ (lines 901–903, 924) | source | Dimension of the torus and coordinate space `Point d` (`d = 0` gives the trivial 0-dimensional torus with no hidden vacuity) |
| `H : Point d → Point d → ℝ → ℝ` | Implicit index for `hpow : HypothesisPowerGrowth H DpH` | typing | Indexes `hpow`; does not enter the body of `X`, `K`, or the representatives, disclosed in `## Statement` ("Only the exponents of the structure enter") |
| `DpH : Point d → Point d → ℝ → Point d` | Implicit index for `hpow : HypothesisPowerGrowth H DpH` | typing | Indexes `hpow`; does not enter the bodies, disclosed in `## Statement` |
| `hpow : HypothesisPowerGrowth H DpH` | Power-growth structure (Assumption `onH.powergrowth`) | source | Supplies `α`, `β`, `hα`, `hβ` for the exponents and `Fact (1 ≤ ...)` instances; unused fields are disclosed in `## Statement` |
| `hpow.C : ℝ` | Growth constant $C$ in Assumption `onH.powergrowth` | standing | Standing growth constant bundled in `hpow`; does not enter `X`, `K`, or representatives, disclosed in `## Statement` |
| `hpow.α : ℝ` | Momentum growth exponent $\alpha$ | source | Enters $\bar\gamma = \alpha(\beta + 1)/\beta$ in `X` |
| `hpow.β : ℝ` | Density growth exponent $\beta$ | source | Enters $\bar\beta = \beta + 1$ and $\bar\gamma = \alpha(\beta + 1)/\beta$ in `X` |
| `hpow.hC : 0 < C` | Positivity of growth constant | standing | Standing assumption bundled in `hpow`; does not enter definitions, disclosed |
| `hpow.hα : 1 < α` | Exponent assumption $\alpha > 1$ | source | Used in `gradientExponentFact` to guarantee $\bar\gamma > 1 \ge 1$ so `W1p` is normed |
| `hpow.hβ : 0 < β` | Exponent assumption $\beta > 0$ | source | Used in `densityExponentFact` and `gradientExponentFact` to guarantee $\bar\beta, \bar\gamma > 1 \ge 1$ |
| `hpow.H_zero_momentum_upper` | Upper bound on $H(x,0,m)$ | standing | Standing power-growth bound bundled in `hpow`; does not enter definitions, disclosed |
| `hpow.DpH_upper` | Upper bound on $D_p H(x,p,m)$ | standing | Standing power-growth bound bundled in `hpow`; does not enter definitions, disclosed |
| `hpow.H_lower` | Lower bound on $H(x,p,m)$ | standing | Standing power-growth bound bundled in `hpow`; does not enter definitions, disclosed |
| `w : X hpow` | Pair $(m, u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ (`densityRep`, `valueRep`, `gradientRep`) | source | The pair whose density, value, and weak-gradient representatives on $\mathbb{R}^d$ are extracted |

No `excess` hypotheses appear.

## Characterization, vacuity, and note fidelity

- **Behaviour theorems verified in `lean/MFG/Weak/PowerGrowthSpace.lean`:** Every theorem named in `## Behaviour` exists and is proved: `reflexive_X` (line 42), `convex_K` (line 51), `isClosed_K` (line 55), `nonempty_K` (line 67), `periodic_densityRep` / `periodic_valueRep` / `periodic_gradientRep` (lines 195, 209, 225), `memLp_densityRep` / `memLp_valueRep` / `memLp_gradientRep` (lines 111, 117, 123), `eLpNorm_densityRep` / `eLpNorm_valueRep` / `eLpNorm_gradientRep` (lines 201, 216, 233), and `hasWeakDeriv_valueRep` (line 138). `densityExponentFact` and `gradientExponentFact` are in `lean/MFG/Spec/Weak/PowerGrowthSpace.lean` (lines 42, 47).
- **Vacuity and junk values:** No unguarded divisions or vacuous conditions; `hpow.hα` and `hpow.hβ` guarantee $\bar\beta, \bar\gamma > 1$, so `ENNReal.ofReal` is finite and strictly greater than $1$. The fixed representatives use Mathlib's `Lp` `CoeFun` choice, are globally integer-periodic and measurable, and are characterized a.e. on `cubeMeasure d` by the `## Behaviour` theorems.
- **Note fidelity:** Statement, norm disclosure, exponent-only dependence, representative disclosure, behaviour summary, and source attribution all agree with the Lean code and the paper. (Minor note: `\mathcal K` appears on lines 901–903 just above the lines 905–930 cited around `defAepsi`.)

Verdict: PASS
