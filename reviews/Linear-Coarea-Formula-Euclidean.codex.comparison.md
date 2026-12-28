# Fidelity comparison: Linear-Coarea-Formula-Euclidean

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

Evans–Gariepy §3.2 and Theorem 3.10 (§3.4.2 pp.134–135): n≥m, Lipschitz f:Rⁿ→Rᵐ, every Lebesgue measurable A⊆Rⁿ, ∫_A Jf dx=∫ Hⁿ⁻ᵐ(A∩f⁻¹{y})dy. For a linear L, J is constant sqrt(det(LL*)); no surjectivity, boundedness or finite-volume assumption is imposed. Singular L has J=0; its image has codomain measure zero. The integrals are nonnegative extended integrals. The Euclidean Hausdorff normalization must make Hᵏ equal k-dimensional volume on k-planes.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| n : ℕ | standing | Ambient dimension. |
| m : ℕ | standing | Target dimension. |
| hmn : m ≤ n | standing | Standing assumption of Evans–Gariepy §3.4. |
| L : ℝⁿ →ₗ[ℝ] ℝᵐ | source | Arbitrary linear map in Lemma 3.4; not assumed onto. |
| A : Set ℝⁿ | source | Arbitrary source-measurable set. |
| hA : NullMeasurableSet A volume | source | Lebesgue completion measurability, not only Borel measurability. |
| y : ℝᵐ in the slice function | source | All codomain fiber labels. |

## Comparison and checks

The precise source is Evans–Gariepy Lemma 3.4(ii), printed p.126, checked together with its three-case proof. It states the identity with the linear coarea Jacobian. The source's polar form L=S O* with O*O=id gives LL*=S² and hence sqrt(det(LL*))=|det S|, so the determinant expression in the note is exactly the source Jacobian, not the area Jacobian sqrt(det(L*L)).

Note → Lean: `AnalysisBase/Lp/LinearCoarea.lean:267` and the matching challenge at line 60 agree on every binder, null-measurability assumption and expression. The left side is an ENNReal lower Lebesgue integral. The right is `ENNReal.ofReal (Real.sqrt (LinearMap.det (L ∘ₗ adjoint L))) * volume A`. The composition acts on the m-dimensional codomain. There is no surjectivity or finite-volume assumption and no reduction to Borel sets only.

Definition check: `μHE[k]` in Mathlib `Geometry/Euclidean/Volume/Measure.lean:68` is normalized Hausdorff measure agreeing with Euclidean k-volume, including counting measure at k=0. `adjoint L` uses the Euclidean inner products. LL* is positive semidefinite, so its determinant is nonnegative: Real.sqrt and ENNReal.ofReal are not concealing a negative determinant. The slice measurability is separately supplied by Lemma 3.4(i), mirrored by the immediately preceding Lean theorem, so the lower integral expresses the measurable source integral.

Constants/witnesses: the coefficient is explicitly determined by L. There is no arbitrary C, no dependency on A hidden in that coefficient, and no selected fiber representatives or optimizers.

Independent proof/check: for projection, Fubini yields the formula with Jacobian 1. Orthogonal changes of domain preserve both volume and Hausdorff slice size. An invertible linear codomain change contributes |det S|. For rank-deficient L, the image is a null subspace and slices vanish off it; the integral is zero. In that case ENNReal 0·∞=0 when A has infinite volume is exactly correct, rather than an integral fallback. For m=n and invertible L it is the linear change-of-variables formula with counting fibers; for m=0 the singleton codomain has mass 1 and the identity reduces to μHE[n](A)=volume A, determinant of the empty endomorphism being 1.

Vacuity/junk: take a projection and a nonempty product box to get a positive finite equality; take the whole space for a nonzero Jacobian to obtain ∞ on both sides. No Bochner integral can collapse nonintegrability to zero. Hypotheses are satisfiable and no project bundles occur. This is the full linear coarea lemma, not a claim to have formalized the nonlinear theorem. None of the compact-support density, L∞ duality or L¹ compactness traps applies.

Verdict: PASS

## Mechanical checks

`python3 tools/mfg.py coherence` printed no warning for this target, including no argument-free `Prop` warning. Its two errors are stale generated book editions; its task warnings are unrelated. No book, note, declaration or record was changed. This audit does not claim a fresh build or kernel replay.
