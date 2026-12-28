# BREZIS-EASY-2 report

All seven results are proved (the convolution one to the extent described below); no `sorry`, no
`axiom`. Each file compiles with `lake env lean` without errors or warnings, and `#print axioms`
on scratch copies (every declaration) shows only `propext`, `Classical.choice`, `Quot.sound`.
Imports are `Mathlib` only. Book pages checked in the PDF (offset 15) for all seven.

| Brezis | Declaration | File |
|---|---|---|
| Prop 11.26 | `exists_unique_norm_sub_eq_iInf_complex` | ComplexHilbert |
| Prop 11.29 | `bijective_of_norm_inner_ge` | ComplexHilbert |
| Prop 11.32 (21) | `eigenvalues_aeval_eq` | SpectrumBasics |
| Prop 11.32 (22) | `spectrum_aeval_eq` (helper `mem_spectrum_iff_not_bijective`) | SpectrumBasics |
| Prop 11.37 | `eigenvalues_subset_sphere_of_isometry`, `spectrum_subset_sphere_of_unitary`, `spectrum_eq_closedBall_of_isometry` | SpectrumBasics |
| Thm 5.11 | `exists_countable_orthonormal_basis` (helper `countable_of_orthonormal_set`) | HilbertBasisCountable |
| Prop 4.20 | `contDiff_conv`, `fderiv_conv_apply`, `iteratedFDeriv_conv` | ConvolutionDerivatives |
| Thm 7.3 | `exists_unique_solution_of_lipschitz` (helpers `exists_local_step`, `glue`, `glue_hasDerivWithinAt`) | GlobalCauchyLipschitz |

Left out: nothing.

## Differences from the book's wording
- Prop 11.26: "unique minimizer" and the characterization are stated as in the book, with the
  minimum written `‖f - u‖ = ⨅ v : K, ‖f - v‖`. Convexity is real convexity (the book's meaning).
- Prop 11.29: `|(Tu,u)| ≥ α|u|²` is `α * ‖u‖^2 ≤ ‖⟪T u, u⟫_ℂ‖`.
- Prop 11.32 (21): the book's proof factors `Q - μ` with leading coefficient `α ≠ 0`, i.e. it
  assumes `deg Q ≥ 1`. For constant `Q = c` the equality `Q(EV(T)) = EV(Q(T))` is false when `T`
  has no eigenvalue and `E ≠ 0` (right shift on `ℓ²`: `∅` versus `{c}`). The Lean statement adds
  `0 < Q.natDegree`; this is the only added hypothesis of the batch, and it is necessary.
  Equation (22) needs no such assumption (the case `E = 0`, both sides empty, is covered).
- Prop 11.32 and 11.37: `EV(T)` and `σ(T)` are written out as sets (`∃ x ≠ 0, T x = μ x`;
  `T - μ I` not bijective); `mem_spectrum_iff_not_bijective` identifies the latter with
  Mathlib's `spectrum ℂ T`.
- Prop 11.37: stated on a complex Banach space (more general than the book's Hilbert space; the
  proof uses only norms). The first assertion needs not even completeness. "Unitary" is a
  surjective isometry, as in the book. The three assertions are three theorems. `S¹` is
  `Metric.sphere 0 1`, the closed disc is `Metric.closedBall 0 1`.
- Thm 5.11: for `𝕜 = ℝ` or `ℂ` (the book: real; Section 11.4 says the complex case is unchanged).
  The sequence is indexed by a subset `S ⊆ ℕ` (finite sequences allowed, as the book's proof
  does for finite-dimensional `H`), and "basis" is `Orthonormal` plus dense span.
- Prop 4.20: real-valued `f`, `g` on `EuclideanSpace ℝ (Fin N)` with Lebesgue measure; the
  convolution is the book's `∫ f(x - y) g(y) dy` (`conv`), proved equal to Mathlib's
  `f ⋆[mul] g`. The gap to the book's statement: `D^α f` is not written with multi-index
  notation. Instead the `j`-th derivative is the iterated Fréchet derivative applied to `j`
  directions `m`: `D^j(f⋆g)(x) m = ((D^j f)(·) m ⋆ g)(x)` for `j ≤ k`; choosing `m` among the
  coordinate vectors gives every `D^α`, `|α| = j`. Smoothness `f⋆g ∈ C^k` is for `k ∈ ℕ∞`
  (covers the book's `C_c^∞` remark); the derivative formula is for finite `j` (apply it for
  each `j` when `k = ∞`).
- Thm 7.3: `u : ℝ → E`; only `[0, ∞)` matters, so uniqueness is `EqOn w u (Ici 0)` among
  functions satisfying `IsSolution` (C¹ on `[0,∞)` with one-sided derivative at 0). Lipschitz
  is `LipschitzWith L F` (`L : ℝ≥0`); `E` is a real Banach space. The proof differs from the
  book's (no weighted space): local Picard-Lindelöf glued over steps of length `1/(2 max(L,1))`.

## Mathlib already had
Prop 11.26: `exists_norm_eq_iInf_of_complete_convex`, `norm_eq_iInf_iff_real_inner_le_zero`
(uniqueness proved here). Prop 11.29: `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`.
Prop 11.32 (22): `spectrum.map_polynomial_aeval`; (21) was done by hand (Mathlib's
`Module.End.aeval_apply_of_hasEigenvector` was not needed). Prop 11.37: `spectrum.norm_le_norm_of_mem`,
`Units.add` (Mathlib's `spectrum.subset_circle_of_unitary` is for C*-algebra unitaries and was
not used; the isometry statements were proved directly). Thm 5.11: `exists_hilbertBasis`
(countability proved here). Prop 4.20: `HasCompactSupport.contDiff_convolution_left`,
`HasCompactSupport.hasFDerivAt_convolution_left`; the iteration to all orders is proved here.
Thm 7.3: `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀` and
`ODE_solution_unique_of_mem_Icc_right`; the global statement (gluing) is proved here.
