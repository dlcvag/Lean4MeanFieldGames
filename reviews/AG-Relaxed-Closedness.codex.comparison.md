# Fidelity comparison — AG-Relaxed-Closedness

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, authors' version, SHA256 `c493b0e2e0f7fea4b3a20808b763f4057cdd44aeb08636cffef443bddb5fecf2` (verified). Section 2, lines 360–405, fixes a bounded simply connected Lipschitz domain Ω in R², real scalars, Lebesgue measure, Sobolev equivalence classes, and zero scalar trace. A2 (611–620) fixes an integrable signed boundary flux of integral zero and its boundary primitive, with additive constant fixed. A3 (726–740) fixes a W¹,¹ lifting ψ_b with integrable distributional TD² and that trace. TD²ψ = (2ψ_xy, ψ_xx − ψ_yy). Section 5 (1102–1169) defines X_T by finite vector Radon TD², B by ψ ∈ X_T and ψ−ψ_b ∈ W¹,¹₀, and energy |TD²ψ|(Ω)/π. The source's measure weak-* topology is explicitly duality against C₀(Ω;R²), not merely smooth or compactly supported tests.

Lemma 5.1 (1177–1231) universally quantifies ψ_n ∈ B and ψ ∈ W¹,¹, assuming strong W¹,¹ convergence and a finite uniform energy bound. It concludes ψ ∈ B, weak-* convergence of the entire original TD² sequence, and energy at ψ at most the liminf. There is no extracted subsequence in the conclusion and no additional regularity premise on ψ. The proof uses closure of W¹,¹₀, weak-* compactness of uniformly bounded finite measures, distributional identification, and total-variation lower semicontinuity.

This source reconstruction was written before opening the audited notes, their Lean, or their challenge.

Verdict: PASS

The full conclusion of Lemma 5.1 is preserved, with a justified and recorded extension to arbitrary open sets and arbitrary reference functions. In particular the current conclusion contains genuine weak-* convergence of the entire sequence, including a uniform measure-variation bound.

## Binder and hypothesis inventory

The table expands each project predicate, including predicates in the conclusion. Repeated fields have the same classification for every indicated sequence term or limit; no project structure is hidden behind the theorem's arguments.

| Binder or hypothesis | Classification |
|---|---|
| `Ω : Set (ℝ × ℝ)`: arbitrary open domain, with boundedness and A2 removed | ruled (docs/SPEC_CHANGES.md, 10 December 2026, Section 5 and Proposition 4.4 of AshrafyanGomes2026) |
| `hΩ : IsOpen Ω` | source |
| `ψb : ℝ × ℝ → ℝ`: arbitrary datum, without a separate A3 premise | ruled (docs/SPEC_CHANGES.md, 10 December 2026, Section 5 and Proposition 4.4 of AshrafyanGomes2026) |
| `ψ : ℝ × ℝ → ℝ`: prescribed limit | source |
| `ψs : ℕ → ℝ × ℝ → ℝ`: given sequence | source |
| `hψs : ∀ n, ψs n ∈ classB Ω ψb` | source |
| `hconv : TendstoW11 Ω ψs ψ` | source |
| `hbd`: existence of a uniform finite energy bound | source |
| `M : ENNReal` in hbd | source |
| `M < ⊤` in hbd | source |
| `∀ n, energyB Ω (ψs n) ≤ M` | source |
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

The note explicitly identifies removal of A2–A3 as a stronger statement, rather than silently claiming an exact transcription. `docs/SPEC_CHANGES.md`, the 10 December Section 5 entry, records this change. The word “lifting” in its Statement is clarified in Fidelity as an arbitrary function ψ_b. Membership of one ψ_n in B already forces ψ_b ∈ W¹,¹: subtract the W¹,¹₀ difference from ψ_n. No finite-energy lifting is needed to close this affine class.

The signatures at `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedClosedness.lean:449` and `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:599` agree as text after whitespace normalization. They give precisely membership, TD² weak-* convergence and the energy liminf inequality. The bound is finite ENNReal, not the vacuous choice M=∞. The liminf is over the original sequence at infinity. No subsequence or unproved convergence premise replaces the conclusion.

## Independent proof sketch and dependence

For any open Ω, strong W¹,¹ convergence implies L¹ convergence. On each fixed smooth compact test, its second derivatives are bounded, so TD² pairings converge. Write c=1/π>0. The energy bound gives variation at most πM, with πM finite. Taking the supremum of the limiting pairings yields variation(ψ) ≤ liminf variation(ψ_n), hence a finite Radon TD² measure by Riesz. The affine space ψ_b+W¹,¹₀ is closed, so ψ has the same scalar trace in the closure sense. Represent each TD²ψ_n and TD²ψ by its finite measure, pass from smooth tests to continuous compact tests by uniform approximation with the common variation bound, and then to all C₀ tests. This proves whole-sequence convergence without extracting a subsequence. Multiply the variation inequality by 1/π for the energy inequality. Neither finite volume, Lipschitz boundary, connectedness nor integrable TD²ψ_b occurs in this argument; it works on unbounded open sets as well. This supplies an independent justification of the recorded generalization.

There is no new external constant or selected limit in the conclusion. Its representing measures and their bound may depend on Ω, the given sequence and its limit. A bound πM is available, matching the source; no stronger uniformity is asserted. The proof at lines 449 onward explicitly constructs this bound as `ENNReal.ofReal π * M` and supplies it to the new `TD2WeakStar` clause.

Vacuity: choose ψ_b=ψ_n=ψ=0 on a nonempty disk (or any open Ω), with M=0. All hypotheses and conclusions hold. More generally any fixed compactly supported smooth function gives a constant finite-energy sequence with its own boundary datum. Infinite measures and false “integral equals zero” cases cannot satisfy the substantive W¹,¹ and finite-variation requirements accidentally.

This is the full closedness/lower-semicontinuity lemma, not just its lsc component. The use of ENNReal preserves both zero energy and finite positive energies; the assumptions exclude infinity while allowing the zero endpoint. There is no missing p endpoint or boundary term.
## Definitions, junk values, and known traps

The reachable definitions were read in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:101`–183 and 285–357, including their bodies. Twenty-five reachable definitions were compared as text, removing comments and whitespace, against the standalone challenge and agreed. There is no assumed compactness or recovery theorem hidden in a project bundle. In particular `DenseAssumptions`, where used, contains geometry and lifting data, not the desired conclusion. Proof-internal bundles are not statement premises.

`MemW11` requires integrable functions and integrable weak gradients. `MemW110` requires integrable function and derivative candidates and an approximating sequence; passage to the limit in its test identities gives genuine weak derivatives. Thus it really is the Sobolev closure, not an arbitrary derivative chosen to make a norm zero. `TendstoW11` sums the absolute values of the two gradient components. This is equivalent to the Euclidean gradient norm: |v|₂ ≤ |v₁|+|v₂| ≤ √2 |v|₂. The convergence topology and zero-trace closure therefore agree exactly with the source, even though numerical norms differ. The note's Euclidean-norm description of convergence is correct as a topology, not a literal formula for the displayed Lean integral.

For integrable u, the distributional TD² test integrand is integrable because all test derivatives are bounded with compact support. The second derivatives in `TD2Pairing` apply to globally smooth tests, not to a nonsmooth Sobolev u; there is no junk `fderiv u = 0`. The support condition is explicitly `tsupport φ ⊆ Ω`, not compact support relative to restricted volume. The definition has the correct factor 2, order of partials, positive second-derivative sign and difference xx−yy. The supremum defining `TD2Variation` uses Euclidean unit test fields; negating tests shows that `ENNReal.ofReal` does not lose the negative half of the dual norm. Riesz representation on open Ω identifies this supremum with the finite Radon measure norm, not a different seminorm. This bridge is stated and proved in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedEnergy.lean:34`.

In `RepresentsTD2`, finiteness is on the whole plane and variation outside Ω is zero. Finite Borel measures on the plane are regular, so no Radon condition is lost. `Plane` has the Euclidean norm, unlike the sup norm of the coordinate product used as the base. Continuous compactly supported fields are bounded and integrable against the finite variation, so vector-integral fallbacks are inactive. For `TD2WeakStar`, let C bound the sequence's total variations and let V be that of the limit. Approximate any F ∈ C₀ uniformly by F_j ∈ C_c. The error in the difference of pairings is at most (C+V)‖F−F_j‖∞; first pass n→∞ and then j→∞. Conversely convergence for all C₀ tests implies uniform boundedness of the representing functionals. The added bound therefore fixes the former vague-convergence weakness, without adding an excessive premise to any theorem.

The Sobolev predicates, TD² representation predicates and energies respect equality almost everywhere on Ω on their stated Sobolev domain. Interior smoothness is separately a condition on the selected recovery representatives. Uniqueness of weak derivatives and of representing measures removes dependence on representatives or existential witnesses. No claim identifies (L∞)* with L¹. The only measure duality is C₀* with finite vector measures, with finite-dimensional Euclidean values. No use is made of the false assertion that a bounded L¹ sequence has a weakly convergent subsequence.
## Mechanical checks and scope of this audit

`mfg.py coherence` was run without `--write`. It printed no argument-free-Prop warning for this statement (or any other statement). Its five failures were stale generated book entries for AG-Relaxed-Closedness, AG-Relaxed-Compactness, AG-Strict-Recovery and AG-TD2-Weak-Star, and an out-of-date `docs/ledger.csv`. It also reported the project-wide backlog of 476 upstream declarations without notes; this is not a new hidden premise of this statement. These are recorded here, not repaired: only the four requested comparison files may change. The reachable source definitions were independently inspected for fixed claims; none was found. This is a fidelity audit of the current text, not a fresh compilation, kernel replay, or certification that generated records are current.

The bibliography key `ashrafyanQuantifyingMinimizingCollision2026` matches the authors and title in the local source. The source hash matches `paper_registry/AshrafyanGomes2026.toml`; no arXiv-version substitution was made. No other system's comparison or seeded fixture was read. The final form was checked with `mfg.py audit-form`.
