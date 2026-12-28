# Fidelity comparison — AG-Strict-Recovery

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, authors' version, SHA256 `c493b0e2e0f7fea4b3a20808b763f4057cdd44aeb08636cffef443bddb5fecf2` (verified). Section 2, lines 360–405, fixes a bounded simply connected Lipschitz domain Ω in R², real scalars, Lebesgue measure, Sobolev equivalence classes, and zero scalar trace. A2 (611–620) fixes an integrable signed boundary flux of integral zero and its boundary primitive, with additive constant fixed. A3 (726–740) fixes a W¹,¹ lifting ψ_b with integrable distributional TD² and that trace. TD²ψ = (2ψ_xy, ψ_xx − ψ_yy). Section 5 (1102–1169) defines X_T by finite vector Radon TD², B by ψ ∈ X_T and ψ−ψ_b ∈ W¹,¹₀, and energy |TD²ψ|(Ω)/π. The source's measure weak-* topology is explicitly duality against C₀(Ω;R²), not merely smooth or compactly supported tests.

Theorem 5.5 (1398–1645) universally quantifies ψ ∈ B under A2–A3. There exists ψ_k ∈ A ∩ C∞(Ω), with ψ_k−ψ ∈ W¹,¹₀ for every k, strong W¹,¹ convergence, weak-* TD² convergence, convergence of total variations, and J[ψ_k]→calJ[ψ]. The sequence may depend on ψ, Ω and the datum. Smoothness is interior only; neither full Hessian L¹ nor boundary smoothness is asserted. The remark at 1647–1658 extends the construction to arbitrary bounded open sets and every ψ ∈ X_T, with the zero-boundary condition understood as W¹,¹₀ membership. The proof uses locally finite interior mollification and summable W¹,¹ and commutator errors, preserving the scalar trace exactly.

This source reconstruction was written before opening the audited notes, their Lean, or their challenge.

Verdict: PASS

The current theorem provides the entire strict recovery sequence and exact scalar trace preservation. The recorded arbitrary-open-set extension is valid. The citation to the paper's remark is slightly imprecise: that remark expressly says “bounded open set”, while the further extension to unbounded open sets requires the proof argument given below.

## Binder and hypothesis inventory

All sequence requirements are conclusions, not assumptions of a recovery package. The table expands the classA, classB, Sobolev, trace and weak-* predicates; there is no hidden smoothness, approximability, or compactness premise on the given ψ.

| Binder or hypothesis | Classification |
|---|---|
| `Ω : Set (ℝ × ℝ)`: arbitrary open set, including unbounded sets | ruled (docs/SPEC_CHANGES.md, 10 December 2026, Section 5 and Proposition 4.4 of AshrafyanGomes2026) |
| `hΩ : IsOpen Ω` | source |
| `ψb : ℝ × ℝ → ℝ`: arbitrary reference function; no independent A3 | ruled (docs/SPEC_CHANGES.md, 10 December 2026, Section 5 and Proposition 4.4 of AshrafyanGomes2026) |
| `ψ : ℝ × ℝ → ℝ`: prescribed relaxed stream function | source |
| `hψ : ψ ∈ classB Ω ψb` | source |
| Existential approximating sequence `ψs : ℕ → ℝ × ℝ → ℝ` | source |
| `k : ℕ` in each approximant condition | typing |
| `ψs k ∈ classA Ω ψb` for every k | source |
| `ContDiffOn ℝ ∞ (ψs k) Ω` for every k | source |
| `MemW110 Ω (ψs k−ψ)` for every k | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner decision of 29 November 2026) |
| `TendstoW11 Ω ψs ψ` | source |
| `TD2WeakStar Ω ψs ψ` | source |
| Variation sequence tends to `TD2Variation Ω ψ` in ENNReal | source |
| `ofReal (energyA Ω (ψs k))` tends to `energyB Ω ψ` | source |
| Density pair `g` and existential branch witness in `energyA`: selection of an a.e.-unique density | typing |
| `classA.1`: `MemW11 Ω u` | source |
| `classA.2.1`: existential TD² density component g₁ | source |
| `classA.2.1`: existential TD² density component g₂ | source |
| `HasTD2Density`: `IntegrableOn g₁ Ω` | source |
| `HasTD2Density`: `IntegrableOn g₂ Ω` | source |
| `HasTD2Density`: universal test component Φ₁ | source |
| `HasTD2Density`: universal test component Φ₂ | source |
| `HasTD2Density`: `IsTestFn Ω Φ₁` | source |
| `HasTD2Density`: `IsTestFn Ω Φ₂` | source |
| `HasTD2Density`: distributional pairing equals pairing with density | source |
| `classA.2.2`: `MemW110 Ω (u−ψb)` | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner decision of 29 November 2026) |
| `classB.1`: `MemW11 Ω u`, for each asserted member u | source |
| `classB.2.1`: `TD2Variation Ω u < ⊤` | source |
| `classB.2.2`: `MemW110 Ω (u−ψb)` | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner decision of 29 November 2026) |
| `MemW11.1`: `IntegrableOn u Ω` | source |
| `g₁ : ℝ × ℝ → ℝ`: existential first weak derivative | source |
| `g₂ : ℝ × ℝ → ℝ`: existential second weak derivative | source |
| `IntegrableOn g₁ Ω` | source |
| `IntegrableOn g₂ Ω` | source |
| `HasWeakGrad Ω u g₁ g₂`: both integration-by-parts identities | source |
| `φ` universally quantified in `HasWeakGrad` | source |
| `IsTestFn Ω φ` in `HasWeakGrad` | source |
| `MemW110`: integrability of the zero-boundary function u | source |
| `MemW110`: existential derivative component g₁ | source |
| `MemW110`: integrability of derivative component g₁ | source |
| `MemW110`: existential derivative component g₂ | source |
| `MemW110`: integrability of derivative component g₂ | source |
| `MemW110`: existential approximating sequence φ of smooth compactly supported functions | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner decision of 29 November 2026) |
| `MemW110`: `∀ n, IsTestFn Ω (φ n)` | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner decision of 29 November 2026) |
| `MemW110`: L¹ convergence of φ_n and both derivative components to u and g | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner decision of 29 November 2026) |
| `TD2Variation`: universally indexed test component Φ₁ | source |
| `TD2Variation`: universally indexed test component Φ₂ | source |
| `TD2Variation`: `IsTestFn Ω Φ₁` | source |
| `TD2Variation`: `IsTestFn Ω Φ₂` | source |
| `TD2Variation`: `∀ p, Φ₁ p ^ 2 + Φ₂ p ^ 2 ≤ 1` | source |
| `p : ℝ × ℝ` in the pointwise test-field bound | typing |
| `TendstoW11`: existential sequence g₁ of first weak derivatives | source |
| `TendstoW11`: existential sequence g₂ of second weak derivatives | source |
| `TendstoW11`: existential limit derivative h₁ | source |
| `TendstoW11`: existential limit derivative h₂ | source |
| `TendstoW11`: integrability of limit ψ | source |
| `TendstoW11`: integrability of limit h₁ | source |
| `TendstoW11`: integrability of limit h₂ | source |
| `TendstoW11`: `HasWeakGrad Ω ψ h₁ h₂` | source |
| `TendstoW11`: for every n, integrability of ψs n | source |
| `TendstoW11`: for every n, integrability of g₁ n | source |
| `TendstoW11`: for every n, integrability of g₂ n | source |
| `TendstoW11`: for every n, `HasWeakGrad Ω (ψs n) (g₁ n) (g₂ n)` | source |
| `TendstoW11`: integrated sum of absolute function and gradient differences tends to zero | source |
| `μs : ℕ → VectorMeasure (ℝ × ℝ) Plane`: existential representing measures | source |
| `μ : VectorMeasure (ℝ × ℝ) Plane`: existential limit measure | source |
| `n : ℕ` in every sequence clause | typing |
| `∀ n, RepresentsTD2 Ω (ψs n) (μs n)` | source |
| `RepresentsTD2 Ω ψ μ` | source |
| `C : ENNReal`: existential uniform total-variation bound, equivalent to a finite real bound | source |
| `C < ⊤`: finiteness required by C₀ weak-* convergence, by uniform boundedness | source |
| `∀ n, (μs n).variation Set.univ ≤ C`: same bound for all n | source |
| `Φ₁ : ℝ × ℝ → ℝ`: universally quantified first test component | source |
| `Φ₂ : ℝ × ℝ → ℝ`: universally quantified second test component | source |
| `Continuous Φ₁` | source |
| `Continuous Φ₂` | source |
| `HasCompactSupport Φ₁` | source |
| `HasCompactSupport Φ₂` | source |
| `tsupport Φ₁ ⊆ Ω` | source |
| `tsupport Φ₂ ⊆ Ω` | source |
| `Tendsto` of each measure pairing along `atTop` to the pairing with μ | source |
| `Plane = EuclideanSpace ℝ (Fin 2)`: finite-dimensional Euclidean value space | standing |
| `Fin 2` coordinate indices 0 and 1 in `measurePairing` | typing |
| `RepresentsTD2.1`: μ has finite total variation on `Set.univ` | source |
| `RepresentsTD2.2.1`: zero variation on Ωᶜ; realizes a measure on Ω by zero extension | typing |
| `RepresentsTD2.2.2`: equality of TD² and measure pairings for every smooth test field | source |
| Inner `Φ₁` binder in `RepresentsTD2` | source |
| Inner `Φ₂` binder in `RepresentsTD2` | source |
| `IsTestFn Ω Φ₁` in that equality | source |
| `IsTestFn Ω Φ₂` in that equality | source |
| `IsTestFn.1`: `ContDiff ℝ ∞` for each scalar test | source |
| `IsTestFn.2.1`: compact support for each scalar test | source |
| `IsTestFn.2.2`: topological support contained in Ω for each scalar test | source |
| Integration variable `p : ℝ × ℝ` and evaluation points in `dx`, `dy`, `TD2Pairing`, `measurePairing` | typing |

## Source against note; note against Lean

The signatures at `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Recovery.lean:37` and `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:649` are identical after whitespace normalization. The conjunction has all five source requirements: membership in A and smoothness, exact zero-trace difference from ψ, strong W¹,¹ convergence, TD² weak-* convergence, variation convergence, followed by the energy consequence. Smoothness is `ContDiffOn` on Ω, not global smoothness or smoothness up to the boundary. There is no false requirement that the whole Hessian be integrable.

The note openly labels removal of A2–A3 a strengthening; `docs/SPEC_CHANGES.md`, the 10 December Section 5 entry, records arbitrary open Ω. The source remark at lines 1647–1651 says “arbitrary bounded open set”, not literally “any open set”. Therefore the note's wording “as the paper itself remarks” overstates what that sentence says. This citation precision issue does not conceal a restriction or invalidate the explicitly disclosed stronger statement: the complete local proof extends to unbounded open Ω, as checked next. It would be clearer to cite the remark for the bounded-open extension and the proof for removal of boundedness.

## Independent proof of the generalization and dependence

On any open Ω⊆R² choose a countable, locally finite, nonnegative smooth partition of unity with supports compactly contained in Ω. For each k and each piece i choose a sufficiently small positive interior mollification radius. Local W¹,¹ convergence controls the error multiplied by that cutoff and the TD² product-rule commutator; uniform convergence of mollified cutoffs controls their supremum-norm error. Require each error to be at most η_k 2^(−i), with η_k→0. These choices are possible on unbounded Ω because each individual support is compact, and ψ and its weak gradient are globally integrable by membership in B.

Let ψ_k be the locally finite sum of cutoff times mollified ψ. It is smooth on Ω. The difference from ψ is the absolutely W¹,¹-summable series of the cutoff errors. Each error has compact support inside Ω and belongs to W¹,¹₀, so their sum is in W¹,¹₀ and its norm tends to zero. Adding ψ−ψ_b preserves the fixed affine trace class. The product rule splits TD²ψ_k into the locally mollified measure part and a summably small L¹ commutator. Evenness and nonnegativity of the mollifier, Tonelli, and the cutoff approximation give

    ∫Ω |TD²ψ_k| ≤ (1+η_k)|TD²ψ|(Ω)+η_k.

Only finiteness of the original total variation, not boundedness of Ω or finite volume, is used here. This proves integrable TD² and membership in A. Lower semicontinuity supplies the opposite limiting inequality; together they give strict variation convergence. The uniform bound and closedness give the genuine TD² weak-* convergence. Finally J=calJ on A and multiplication by 1/π give the energy convergence. The same construction is implemented through an exhaustion of arbitrary open Ω in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RecoveryExh.lean:32`. No A3 premise is needed because the supplied ψ itself determines the affine trace class.

The recovery sequence may depend on ψ, Ω and chosen cutoffs/radii; ψ_b enters only through the trace-class membership. The theorem neither asserts a canonical choice nor a convergence rate uniform over all ψ. These dependencies match the source. Existential representing measures and density choices affect neither the energy nor the convergence claims. Uniform variation is supplied in the implementation via the bound 2V+1 (V=|TD²ψ|(Ω)) and Lemma 5.1, not postulated as a premise.

## Energy choices, endpoints, and nonvacuity

`energyA` has a zero fallback when no L¹ density exists, but every output term lies in A, so that branch is unreachable. On open Ω densities of the distribution are unique almost everywhere. The chosen density has integrable Euclidean norm because √(g₁²+g₂²) ≤ |g₁|+|g₂|, so `Classical.choose`, the real integral and `ENNReal.ofReal` cannot erase energy. The identity with energyB is the theorem at `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedEnergy.lean:98`. The input's finite variation follows from B, so convergence in ENNReal is ordinary finite nonnegative convergence here, not convergence to an unnoticed infinity. There is no arbitrary p endpoint to omit.

For nonvacuity, ψ_b=ψ=0 works on any open set, with ψ_k=0. On a disk, a nonzero compactly supported smooth ψ can be recovered by the constant sequence. The intended nonsmooth domain is also substantive: ψ(x,y)=max(x,0) on a disk is W¹,¹, has finite line-measure TD² and can be used as its own reference datum in this generalized theorem. Recovery does not assume this ψ is smooth or has absolutely continuous TD². The target therefore asks for the full theorem, not an easy smooth-input special case.
## Definitions, junk values, and known traps

The reachable definitions were read in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:101`–183 and 285–357, including their bodies. Twenty-five reachable definitions were compared as text, removing comments and whitespace, against the standalone challenge and agreed. There is no assumed compactness or recovery theorem hidden in a project bundle. In particular `DenseAssumptions`, where used, contains geometry and lifting data, not the desired conclusion. Proof-internal bundles are not statement premises.

`MemW11` requires integrable functions and integrable weak gradients. `MemW110` requires integrable function and derivative candidates and an approximating sequence; passage to the limit in its test identities gives genuine weak derivatives. Thus it really is the Sobolev closure, not an arbitrary derivative chosen to make a norm zero. `TendstoW11` sums the absolute values of the two gradient components. This is equivalent to the Euclidean gradient norm: |v|₂ ≤ |v₁|+|v₂| ≤ √2 |v|₂. The convergence topology and zero-trace closure therefore agree exactly with the source, even though numerical norms differ. The note's Euclidean-norm description of convergence is correct as a topology, not a literal formula for the displayed Lean integral.

For integrable u, the distributional TD² test integrand is integrable because all test derivatives are bounded with compact support. The second derivatives in `TD2Pairing` apply to globally smooth tests, not to a nonsmooth Sobolev u; there is no junk `fderiv u = 0`. The support condition is explicitly `tsupport φ ⊆ Ω`, not compact support relative to restricted volume. The definition has the correct factor 2, order of partials, positive second-derivative sign and difference xx−yy. The supremum defining `TD2Variation` uses Euclidean unit test fields; negating tests shows that `ENNReal.ofReal` does not lose the negative half of the dual norm. Riesz representation on open Ω identifies this supremum with the finite Radon measure norm, not a different seminorm. This bridge is stated and proved in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedEnergy.lean:34`.

In `RepresentsTD2`, finiteness is on the whole plane and variation outside Ω is zero. Finite Borel measures on the plane are regular, so no Radon condition is lost. `Plane` has the Euclidean norm, unlike the sup norm of the coordinate product used as the base. Continuous compactly supported fields are bounded and integrable against the finite variation, so vector-integral fallbacks are inactive. For `TD2WeakStar`, let C bound the sequence's total variations and let V be that of the limit. Approximate any F ∈ C₀ uniformly by F_j ∈ C_c. The error in the difference of pairings is at most (C+V)‖F−F_j‖∞; first pass n→∞ and then j→∞. Conversely convergence for all C₀ tests implies uniform boundedness of the representing functionals. The added bound therefore fixes the former vague-convergence weakness, without adding an excessive premise to any theorem.

The Sobolev predicates, TD² representation predicates and energies respect equality almost everywhere on Ω on their stated Sobolev domain. Interior smoothness is separately a condition on the selected recovery representatives. Uniqueness of weak derivatives and of representing measures removes dependence on representatives or existential witnesses. No claim identifies (L∞)* with L¹. The only measure duality is C₀* with finite vector measures, with finite-dimensional Euclidean values. No use is made of the false assertion that a bounded L¹ sequence has a weakly convergent subsequence.
## Mechanical checks and scope of this audit

`mfg.py coherence` was run without `--write`. It printed no argument-free-Prop warning for this statement (or any other statement). Its five failures were stale generated book entries for AG-Relaxed-Closedness, AG-Relaxed-Compactness, AG-Strict-Recovery and AG-TD2-Weak-Star, and an out-of-date `docs/ledger.csv`. It also reported the project-wide backlog of 476 upstream declarations without notes; this is not a new hidden premise of this statement. These are recorded here, not repaired: only the four requested comparison files may change. The reachable source definitions were independently inspected for fixed claims; none was found. This is a fidelity audit of the current text, not a fresh compilation, kernel replay, or certification that generated records are current.

The bibliography key `ashrafyanQuantifyingMinimizingCollision2026` matches the authors and title in the local source. The source hash matches `paper_registry/AshrafyanGomes2026.toml`; no arXiv-version substitution was made. No other system's comparison or seeded fixture was read. The final form was checked with `mfg.py audit-form`.
