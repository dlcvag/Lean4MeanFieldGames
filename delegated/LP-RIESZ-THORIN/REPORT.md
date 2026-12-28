# Report for `LP-RIESZ-THORIN`

## What was done

- Proposed and proved **Theorem 4.32** (`Riesz-Thorin-Interpolation`) from Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, §4.5, Comment 5, printed p. 117) as `AnalysisBase.Lp.riesz_thorin_interpolation` in `lean/AnalysisBase/Lp/RieszThorin.lean`, with the matching specification in `docs/proposals/LP-RIESZ-THORIN.md`.
- No new public definitions were needed; the statement uses only Mathlib's `MeasurableSpace`, `Measure`, `IsFiniteMeasure`, `ENNReal.HolderConjugate`, `Lp`, `ContinuousLinearMap`, `MemLp`, `MemLp.toLp`, and `Filter.EventuallyEq`.
- Verified that the theorem signature in `docs/proposals/LP-RIESZ-THORIN.md` and `lean/AnalysisBase/Lp/RieszThorin.lean` match character for character.

### Proof overview

1. **Norm-preserving two-component complexification on real `L¹(μ)` and `L∞(μ)`.**
   Rather than incurring a factor of $2$ by splitting real and imaginary parts crudely, we equip pairs $(a, b) \in \mathbb{R}^2$ with the Euclidean modulus `cNorm a b = ‖(⟨a, b⟩ : ℂ)‖`:
   - On `L¹(μ)` (`integral_cNorm_T1_le`), averaging $|a \cos\theta + b \sin\theta|$ over $\theta \in [0, 2\pi]$ gives $C_0 \, \|(a, b)\|_2$ with $C_0 = \int_0^{2\pi} |\cos\theta|\,d\theta > 0$; applying `T₁` to $(\cos\theta) u + (\sin\theta) v$ and swapping integrals via Tonelli's theorem preserves `‖T₁‖` with constant $1$.
   - On `L∞(μ)` (`ae_cNorm_Tinfty_le`), testing $(\cos q) u + (\sin q) v$ over countable rational angles $q \in \mathbb{Q}$ and closing by continuity/density preserves `‖T_top‖` with constant $1$.
2. **Hadamard three-lines estimate on simple functions (`abs_integral_T1_simpleFunc_le_unit`, `abs_integral_T1_simpleFunc_le`).**
   For real simple functions $s, t$ in the unit balls of `Lᵖ(μ)` and `L^q(μ)`, decomposing each over its finite nonzero range `s.range.erase 0` and `t.range.erase 0` defines an entire function $\Phi(z)$ bounded on `verticalClosedStrip 0 1`. Applying Mathlib's `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'` at $z_0 = 1/q$ yields
   $$\left|\int (T_1 s)\, t\, d\mu\right| \le \|T_1\|^{1/p} \|T_\infty\|^{1/q} \|s\|_{L^p} \|t\|_{L^q}.$$
3. **Conjugate norm saturation and continuous extension (`riesz_thorin_interpolation`).**
   On a finite measure space, simple functions embed into `L∞(μ) ⊆ Lᵖ(μ)`, giving a linear map `L : SimpleFunc α ℝ →ₗ[ℝ] Lp ℝ p μ` agreeing a.e. with `T₁`. Pairing `L s` against `Lp ℝ q μ` and applying `AnalysisBase.Lp.representer_memLp_and_norm_le` from `AnalysisBase.Lp.DualitySaturation` gives `‖L s‖ ≤ M * ‖s‖_{L^p}` with $M = \|T_1\|^{1/p} \|T_\infty\|^{1/q}$. Extending continuously from dense simple functions via `LinearMap.extendOfNorm` produces `Tₚ : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` with `‖Tₚ‖ ≤ M`, and density of simple functions in `Lᵖ(μ)` gives `(lpInclusion 1 p) ∘ Tₚ = T₁ ∘ (lpInclusion 1 p)` and hence a.e. agreement on all common `L¹ ∩ Lᵖ` representatives.

## Uncertainties / design choices

- **Real scalars (`ℝ`) vs. complex scalars (`ℂ`):** Following Brezis Chapter 4 (where $L^p(\Omega)$ spaces are real Banach spaces and complex scalars are introduced only internally in the proof of Riesz–Thorin; see Problem 22 on pp. 465–466) and the rest of `lean/AnalysisBase/Lp/` (`Duality.lean`), the theorem is stated for real `Lp ℝ · μ` spaces with exact constant $1$ ($\|T_p\| \le \|T_1\|^{1/p} \|T_\infty\|^{1/q}$).
- **Compatibility between `T₁`, `T_top`, and `Tₚ`:** Because `Lp ℝ 1 μ`, `Lp ℝ p μ`, and `Lp ℝ ∞ μ` are distinct quotient types in Mathlib, compatibility is expressed via a.e. agreement on common representatives `f : α → ℝ` (`MemLp f 1 μ`, `MemLp f ∞ μ`, `MemLp f p μ`), avoiding any auxiliary custom inclusion definitions in the public statement. Because `[IsFiniteMeasure μ]` implies `Lᵖ(μ) ⊆ L¹(μ)`, the conclusion uniquely determines `Tₚ` on all of `Lp ℝ p μ`.

## Surprises

- The sibling repository `LpSpaces/LpSpaces/LpInterpolation.lean` did not yet contain a proof of operator Riesz–Thorin interpolation (only function-level Lyapunov log-convexity and real/Marcinkiewicz scaffolding), whereas Mathlib already had the exact vertical-strip Hadamard three-lines inequality `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'` on `[0, 1]`. Combining that directly with `AnalysisBase.Lp.DualitySaturation.representer_memLp_and_norm_le` avoided complexifying `Lp` quotient spaces altogether.
