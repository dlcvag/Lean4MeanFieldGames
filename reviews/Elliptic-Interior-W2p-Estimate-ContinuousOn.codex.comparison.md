# Fidelity comparison: Elliptic-Interior-W2p-Estimate-ContinuousOn

Auditor: codex. Scope: the requested statement and its defining predicates.

## Source premises reconstructed first

Gilbarg–Trudinger, literature/books/foundations/GilbargTrudinger2001.pdf, Theorem 9.11, printed pp. 235–236 (PDF pp. 247–248): Ω is open in R^n; 1 < p < ∞; u ∈ W^{2,p}_loc(Ω) ∩ L^p(Ω); f ∈ L^p(Ω); Lu = f almost everywhere. The nondivergence operator is a^{ij} D_ij + b^i D_i + c. The leading coefficients are continuous, uniformly elliptic with λ > 0 and bounded; b,c are essentially bounded measurable coefficients, with a common bound Λ. For every Ω′ compactly contained in Ω there is C depending only on n,p,λ,Λ,Ω′,Ω and the leading coefficients' continuity moduli, such that the W^{2,p}(Ω′) norm is bounded by C times the sum of the L^p norms of u and f on Ω. C is independent of u,f. The printed theorem does not assume n ≥ 3 or global W^{2,p}(Ω). Those would be restrictions, not source premises.

These source premises were recorded before opening the target Lean or challenge and before reading the full note.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | source |
| p : ENNReal | source |
| Fact (1 ≤ p); redundant typing evidence from hp | typing |
| hn : 3 ≤ n | ruled (plan.md section 7, disclosed restricted case of GT 9.11) |
| hp : 1 < p | source |
| hp_top : p ≠ ⊤ | source |
| Omega : Opens R^n; carrier | source |
| Omega.isOpen | source |
| Omega′ : Opens R^n; carrier | source |
| Omega′.isOpen | source |
| hK : IsCompact (closure Omega′) | source |
| hsub : closure Omega′ ⊆ Omega | source |
| lam : ℝ | source |
| hlam : 0 < lam | source |
| Mb : ℝ; lower-order drift bound | source |
| Mc : ℝ; zeroth-order bound | source |
| hMb : 0 ≤ Mb | source |
| hMc : 0 ≤ Mc | source |
| a : R^n → Matrix n n ℝ | source |
| b : R^n → R^n | source |
| c : R^n → ℝ | source |
| ha_cont : ContinuousOn a Omega | source |
| b a.e. strongly measurable on Omega | source |
| c a.e. strongly measurable on Omega | source |
| ha_ellip / ellipticity premise: ∀ x∈Omega, ∀ ξ, lam ‖ξ‖² ≤ ξᵀ a(x) ξ | source |
| ∀ᵐ x∈Omega, ‖b x‖ ≤ Mb | source |
| ∀ᵐ x∈Omega, abs(c x) ≤ Mc | source |
| u : Wkp volume Omega p 2; global Sobolev membership | ruled (plan.md section 7, disclosed restricted case of GT 9.11) |
| f : Lp ℝ p (volume.restrict Omega) | source |
| PDE equality almost everywhere on Omega | source |
| x : R^n in coefficient bounds, PDE and integrals | source |
| ξ : R^n; every ellipticity test vector | source |
| i : Fin n; every first matrix index | typing |
| j : Fin n; every second matrix index | typing |
| C : ℝ; existential estimate constant before u,f (and before the indicated coefficients) | source |
| 0 ≤ C | source |
| Wkp/W1p value Lp component | source |
| Wkp/W1p gradient Lp component | source |
| W1p subtype property: every test integration-by-parts identity | source |
| WeakDerivStep lower-order component | source |
| WeakDerivStep highest derivative in Lp (here the Hessian) | source |
| WeakDerivStep subtype property: distributional derivative identity | source |
| SobolevStage.Space; fixed recursive carrier | typing |
| SobolevStage.normedAddCommGroup | typing |
| SobolevStage.normedSpace | typing |
| SobolevStage.completeSpace | typing |
| SobolevStage.iteratedGradientL; fixed projection | typing |
| weak derivative test phi : smooth with compact support inside Omega | source |
| weak derivative direction v : R^n; every direction | source |

## Source against note and Lean

The signature at `lean/PDEBase/Elliptic/W2pContinuousCoefficients.lean:1373` agrees with its target in `Challenges/PDEBase/Elliptic/W2pContinuousCoefficients.lean`, checked as text ignoring whitespace. The note discloses both genuine restrictions: n≥3 rather than all dimensions, and global W²,p rather than W²,p_loc∩Lp. Its Statement names both, so plan.md section 7 permits this as a stepping stone; it must not be counted as full GT 9.11 coverage.

The PDE is nondivergence form with the **weak** Hessian, weak gradient and value of u, and is imposed almost everywhere. `toQuadraticForm′` is ξᵀaξ. A nonsymmetric a has the same contraction with the symmetric weak Hessian as its symmetric part; its quadratic form also ignores the skew part. Hence symmetry need not be added. Separate Mb,Mc bounds instead of a common Λ are harmless: Euclidean/component norms are equivalent with constants depending only on n. Unspecified positive constants absorb the fixed equivalence between the iterated graph Sobolev norm and the source's multiindex norm.

## Independent proof and dependency order

Freeze the leading matrix at each point of the compact inner closure. A small oscillation on a ball permits absorption of the error term in the constant-coefficient Calderón–Zygmund estimate for a cutoff times u. Cover the inner closure by finitely many such balls. Cutoff derivatives introduce lower-order terms, bounded by Mb,Mc and the radii. Interpolation absorbs the gradient norms at the cost of an Lp norm of u. This proves the actual interior estimate, rather than assuming it in a structure.

Choose a compact closed thickening of the inner closure contained in Omega. Continuity of a gives a finite bound and a uniform continuity modulus on that thickening; freeze and localize there. No global bound on a is required. This proves the note's disclosed relaxation of GT's bound on all of Omega. The existential C may depend on a, λ,Mb,Mc,n,p,Omega,Omega′; it is nevertheless chosen **before** b,c,u,f, which matches the Statement. It cannot absorb the particular solution's norm. The finite cover and localization are also valid when Omega is unbounded.

## Definitions, vacuity, endpoints and traps

The `Wkp` wrapper unfolds to the fixed TauCeti weak-derivative graph construction, not an arbitrary Sobolev bundle. Its value, gradient and Hessian are Lp classes with true distributional identities (`W1p/Basic.lean:321`, `GraphStep.lean:161`, `Wkp/Basic.lean:145` in TauCeti). The tests are compactly supported **inside** the open domain. A.e. equality of representatives preserves the PDE and all norms. `wkp_restrictL` is the canonical restriction: its value and derivative projections restrict a.e., and its internal choice is unique by value extensionality. There is no extra field asserting an elliptic estimate.

All norms are finite by membership in Lp and Wkp. No totalized classical `fderiv` of a nonsmooth u is used. There is no division in the public target, and ellipticity has a strictly positive constant. Nonvacuity: a=I, ω=0 in the modulus case, b=c=0 and any smooth compactly supported u with f=Δu give a real estimate. Empty inner domains give zero on the left without making the general claim vacuous.

The exponent range 1<p<∞ is the genuine strong Calderón–Zygmund range, not an unexplained loss of a valid endpoint. In n≥2, a cutoff of (x₁²−x₂²) log|x| near zero has bounded Laplacian but unbounded Hessian, showing why an L∞ Hessian estimate is false; smooth approximations rule out a uniform endpoint estimate even for smooth u. At p=1 the relevant singular integral has only weak-type bounds in general. The n=1 exception is outside the expressly restricted dimension. No L∞ duality, L¹ weak compactness, or unjustified infinite-dimensional target hypothesis is involved.

## Mechanical checks

`mfg.py coherence` reported stale built book/status editions and 475 upstream declarations without notes. No target-specific zero-argument Prop warning was emitted. No other auditor's comparison was read and no build was run.

Verdict: PASS — the note faithfully states the disclosed n≥3, global-W²,p restriction, with correct uniformity in b,c,u,f and a justified localization of the leading coefficients.

Validation: `mfg.py audit-form` checked this comparison after the final edits.
