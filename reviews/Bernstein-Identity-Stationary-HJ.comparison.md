# Fidelity comparison: Bernstein-Identity-Stationary-HJ

Source premises reconstructed before reading the note body, Lean, or challenge (2026-11-24, codex).

The GPV bibliography entry is Gomes, Pimentel and Voskanyan, Regularity Theory for Mean-Field Game Systems (2016). I read literature/books/GomesPimentelVoskanyan2016.pdf, section 3.3, printed pp. 25-26, especially (3.16), Theorem 3.11 and (3.18)-(3.19), and visually checked p. 26. The standing domain is the flat periodic torus T^d with the ordinary Euclidean coordinate derivatives. For every C^3 real-valued solution u of -Delta u + |Du|^2/2 + V = Hbar, with V C^1 and Hbar a real spatial constant, set v = |Du|^2. At every point, differentiating the equation gives Delta u_i = v_i/2 + V_i. Expanding Delta v gives -Delta v = -2 sum_(i,j) u_ij^2 - Du dot Dv - 2 Du dot DV. There is no existential constant or integrability assumption in this pointwise identity. The later L^q estimate has p > 1, dimensional Sobolev restrictions and constants; these are not premises of the differential identity. Periodicity is used later for integration by parts, not for this local computation. A localization to a Euclidean neighbourhood must be justified independently rather than claimed to be literally the book's setting.

Verdict: PASS

The pointwise theorem and independent challenge have precisely the correct signs and coefficients from GPV (3.19). The note openly distinguishes its local Euclidean formulation from the periodic source. One source-description correction is needed: the inspected source actually assumes u C^3 and V C^1, not C^infinity as its Fidelity paragraph says. This does not change the note's mathematical assertion or exclude any source case.

## Binders and hypotheses

All binders are universal, including the implicit ones. The table includes the binders inside the neighbourhood condition and the displayed finite sums. There is no project-defined structure or bundle in this statement.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | plan.md section 14, concrete Euclidean calculus; local identity works in every finite dimension, including zero; proof below. |
| `u : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | plan.md section 14; Euclidean local version of the source's periodic scalar function, justified below. |
| `V : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | plan.md section 14; same local potential, no global periodicity needed. |
| `x : EuclideanSpace ℝ (Fin d)` | source | Arbitrary point of the differential identity. |
| `dV : EuclideanSpace ℝ (Fin d)` | typing | Explicit name for the uniquely determined derivative of V at x, identified by hV; no freedom to choose a different vector. |
| `Hbar : ℝ` | source | Spatially constant effective Hamiltonian in (3.16); arbitrary real value. |
| `hu : ContDiffAt ℝ 3 u x` | ruled | plan.md section 14; localization of C^3 smoothness to a neighbourhood, sufficient for all derivatives below. |
| `hV : HasGradientAt V dV x` | ruled | plan.md section 14; localization of source C^1 potential to its derivative at the evaluation point; proof below needs only this derivative. |
| `hhj` (the PDE holds eventually in `𝓝 x`) | ruled | plan.md section 14; neighbourhood PDE is sufficient to differentiate at x, rather than requiring it globally on the torus. |
| `y` quantified in `hhj` | source | All points where the PDE holds; eventual quantification expresses the explicitly stated local setting. |
| `y` in the function `fun y => ‖gradient u y‖ ^ 2` | typing | Argument of the source function v. |
| `i : Fin d` in the Hessian sum | standing | Standard orthonormal coordinate index. |
| `j : Fin d` in the Hessian sum | standing | Standard orthonormal coordinate index. |

## Source, note, Lean and independent proof

Checked `lean/PDEBase/HamiltonJacobi/BochnerIdentity.lean:275` and `Challenges/PDEBase/HamiltonJacobi/BochnerIdentity.lean:48`. Their complete signatures agree. The challenge imports only Mathlib and contains no implementation hypothesis. The prose Statement expresses every hypothesis, especially that the PDE holds on a neighbourhood, not merely at x. It does not silently assume an estimate, periodicity, a maximum point, a positive dimension, or a Hessian bound.

Here is an independent justification of all section 14 localizations. Write u_i = partial_i u, v = sum_i u_i^2. On a neighbourhood where u is C^3, the product rule and commuting third partial derivatives give Delta v = 2 sum_(i,j) u_ij^2 + 2 sum_i u_i partial_i(Delta u). Equality of the PDE functions near x gives D(Delta u)(x) = Dv(x)/2 + DV(x), since Hbar is constant. Substitute, multiply out the factor 2, and move terms to obtain exactly -Delta v + 2 sum u_ij^2 + Du dot Dv + 2 Du dot dV = 0. This proof is local, so it applies on Euclidean neighbourhoods, in torus charts and to periodic lifts. This identified use is the Bernstein estimate for stationary HJ/MFG equations. For d=0 the finite sums and derivatives vanish and the conclusion is 0=0. No source integral estimate is claimed as proved by this identity.

The coefficients 2, 1 and 2 in the conclusion are universal numeric constants. There are no existential witnesses and no constants permitted to depend on u, V, x or Hbar. `dV` is uniquely fixed by V and x through hV. Removing Hbar from the differentiated equality is valid precisely because it is a scalar binder, not a function of y.

## Definitions, vacuity and junk values

Definition body: PASS. Mathlib's `gradient` is the Riesz representative of `fderiv`; `Laplacian.laplacian` is the Euclidean trace of second derivatives; the displayed double sum is the squared Frobenius Hessian norm in the standard orthonormal basis. Carrier/type: PASS, real-valued functions on finite-dimensional Euclidean space. Representative independence: PASS, no quotient representatives are involved. Characterization: PASS, these are the ordinary operators in GPV. Choice dependence: PASS under the hypotheses; arbitrary default derivatives cannot enter the conclusion.

I inspected Mathlib's `ContDiffAt` definition in `Analysis/Calculus/ContDiff/Defs.lean`: at finite order 3 it supplies a neighbourhood with the requisite Taylor derivatives. Thus u is genuinely twice differentiable near x, its gradient is C^2 at x, v is C^2 at x and Delta u is differentiable at x. hV supplies a genuine derivative of V. The local PDE does not become an identity involving bogus derivatives away from its smooth neighbourhood: intersecting the two neighbourhoods suffices. Division is only by the nonzero numeral 2; there are no integrals.

A nontrivial satisfiability check is d=1, u(y)=y^2, Hbar=0, V(y)=2-2y^2 and dV=-4x. The PDE holds globally. Its conclusion reads -8+8+16x^2-16x^2=0. Constant u and V=Hbar also work in every dimension. All hypotheses have ordinary mathematical readings. The compact-support, L-infinity duality, vector-valued completeness and L1 weak-compactness traps do not occur.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` printed no warning for this statement, in particular no zero-argument Prop warning. It exited 1 because the generated book and status editions are out of date; three GPSM task-status warnings and the global upstream-coverage notice are unrelated. This audit does not certify those global gates and made no generated-file edits. This is a source/signature audit, not a new build or kernel replay. No other system's comparison was read before this comparison was written.
