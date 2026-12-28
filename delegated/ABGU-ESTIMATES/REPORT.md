# ABGU-ESTIMATES report

Proved, with no `sorry`: Remark 3.18 (`refEnergy_finite_energy`, ReferenceEnergy.lean) and Proposition 3.19
(`exists_uniform_estimates`, Estimates.lean); signatures in PROPOSAL.md. Both modules build.
New definitions: none. Everything used from the library/paper package by name (OperatorBounds,
Monotone, Perspective, `RectW1p0.ibp_snd`, `integral_derivSnd_mul_value_eq_zero`, `regularizer_self`).

## Deviations / gaps in the paper's argument
1. The paper's last rearrangement of Step 2 drops the constant `c` of Assumption 4: from
   `M[(1/c)|J/M|^κ - c]` one gets `E ≤ c·C + c²·∫M`, not `C + c∫M`. The constant here is
   `c(T/2 + c̃) + 2c²T`.
2. `ε ≤ 1` is needed (mass `T(1+ε) ≤ 2T`, and Remark 3.18 for `s = ε ∈ [0,1]`); `ε < 1` also works.
3. Integrability the paper does not state: `F̃_j ψ_t`, `F̃_m ψ_x` (Hölder, from `memLp_Gj/Gm`), the
   energy density (measurability plus the pointwise bound), `φ⁰ψ_x` (`ibp_snd`). The energy
   integrability is part of the conclusion, so the integral is not 0 by default.
4. `∫φ⁰φ⁰_x = T/2` and `∫φ⁰_x = T` are computed by slice FTC and Fubini (the paper uses the
   boundary values `φ⁰(t,0)=0`, `φ⁰(t,1)=1`); `∫ψ_x = 0` via `ibp_snd` with `ζ = 1`.
5. Step 3's Young step is done with the weighted AM-GM inequality (weights 1/κ, (κ-1)/κ).
6. In Remark 3.18 positivity of the mass argument uses only `φ⁰_x > 0` (continuity on a compact set),
   not the explicit `c_*`. The paper's `‖φ⁰_t‖_∞ T` is a compactness bound `Bt` (`refEnergy_abs_partialT_le`).

## Not done
Nothing. Not run: `mfg.py check` (told not to). Unsure: nothing mathematically; style warnings only.
